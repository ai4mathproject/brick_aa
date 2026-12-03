import {fieldModel,embeddingChain,cubePolynomial} from './field-models.js';

export const towerCoordinates = `open Lean.Grind
def pairList {I J : Type} (xs : List I) (ys : List J) := xs.flatMap (fun i => ys.map (fun j => (i,j)))

theorem lengthPairList {I J : Type} (xs : List I) (ys : List J) :
    (pairList xs ys).length=xs.length*ys.length := by
  induction xs with
  | nil => simp [pairList]
  | cons a xs ih => change (_++pairList xs ys).length=_; simp [ih,Nat.succ_mul,Nat.add_comm]

def pairTable {I J : Type} (A : ElementList I) (B : ElementList J) : ElementList (I × J) where
  items := pairList A.items B.items
  distinct := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a ha
      apply List.pairwise_map.mpr
      exact B.distinct.imp (fun ne eq => ne (congrArg Prod.snd eq))
    · apply A.distinct.imp
      intro a b ne x hx y hy eq
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact ne (congrArg Prod.fst eq)
  covers p := List.mem_flatMap.mpr ⟨p.1,A.covers _,List.mem_map.mpr ⟨p.2,B.covers _,rfl⟩⟩

def sumOn {K I : Type} [CommRing K] : List I → (I → K) → K
  | [], _ => 0
  | i::xs, f => f i + sumOn xs f

theorem sumOnAppend {K I : Type} [CommRing K] (xs ys : List I) (f : I → K) :
    sumOn (xs++ys) f=sumOn xs f+sumOn ys f := by
  induction xs with
  | nil => exact (AddCommMonoid.zero_add _).symm
  | cons i xs ih => simp only [List.cons_append,sumOn,ih,Semiring.add_assoc]

theorem sumOnMapped {K I J : Type} [CommRing K] (xs : List I) (f : I → J) (v : J → K) :
    sumOn (xs.map f) v = sumOn xs (fun i => v (f i)) := by induction xs <;> simp [sumOn, *]

theorem sumOnPairs {K I J : Type} [CommRing K] (xs : List I) (ys : List J) (v : I × J → K) :
    sumOn (pairList xs ys) v=sumOn xs (fun i => sumOn ys (fun j => v (i,j))) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    change sumOn (_++pairList xs ys) v=_
    rw [sumOnAppend,sumOnMapped,ih]
    rfl

${embeddingChain}

def coordinatesSum {K E I : Type} [Field K] [Field E] (inc : RingEmbedding K E) (indices : ElementList I)
    (vectors : I → E) (coeff : I → K) : E := sumOn indices.items (fun i => inc.toFun (coeff i)*vectors i)

structure FieldBasis {K E I : Type} [Field K] [Field E] (inc : RingEmbedding K E) (indices : ElementList I) where
  vectors : I → E
  coord : E → I → K
  expand (x : E) : coordinatesSum inc indices vectors (coord x)=x
  read (c : I → K) : coord (coordinatesSum inc indices vectors c)=c

theorem mapWeightedSum {L E I : Type} [Field L] [Field E] (j : RingEmbedding L E) (xs : List I)
    (f : I → L) (z : E) : j.toFun (sumOn xs f)*z=sumOn xs (fun i => j.toFun (f i)*z) := by
  induction xs with
  | nil => change j.toFun 0*z=0; rw [ringMapZero j.toRingMap,Semiring.zero_mul]
  | cons i xs ih => simp only [sumOn,j.map_add,Semiring.right_distrib,ih]

theorem towerExpansion {K L E I J : Type} [Field K] [Field L] [Field E]
    (i : RingEmbedding K L) (j : RingEmbedding L E) (A : ElementList I) (B : ElementList J)
    (u : I → L) (v : J → E) (c : J × I → K) :
    coordinatesSum (chainEmbedding i j) (pairTable B A) (fun p => j.toFun (u p.2)*v p.1) c =
    coordinatesSum j B v (fun k => coordinatesSum i A u (fun h => c (k,h))) := by
  unfold coordinatesSum
  change sumOn (pairList B.items A.items) _=_
  rw [sumOnPairs]
  apply congrArg (sumOn B.items)
  funext k
  rw [mapWeightedSum]
  apply congrArg (sumOn A.items)
  funext h
  change j.toFun (i.toFun (c (k,h))) * (j.toFun (u h)*v k) = j.toFun (i.toFun (c (k,h))*u h)*v k
  rw [j.map_mul,Semiring.mul_assoc]`;

export const basedFields = `def towerBasis {K L E I J : Type} [Field K] [Field L] [Field E]
    (i : RingEmbedding K L) (j : RingEmbedding L E) (A : ElementList I) (B : ElementList J)
    (U : FieldBasis i A) (V : FieldBasis j B) : FieldBasis (chainEmbedding i j) (pairTable B A) where
  vectors p := j.toFun (U.vectors p.2)*V.vectors p.1
  coord x p := U.coord (V.coord x p.1) p.2
  expand := towerSpanning i j A B U V
  read := towerIndependent i j A B U V
open Lean.Grind
${fieldModel}

structure BasedExtension (K E : FieldModel) where
  embed : RingEmbedding K.values E.values
  Index : Type
  indices : ElementList Index
  basis : FieldBasis embed indices
def BasedExtension.degree {K L : FieldModel} (step : BasedExtension K L) : Nat := step.indices.items.length

def joinExtensions {K L E : FieldModel} (a : BasedExtension K L) (b : BasedExtension L E) : BasedExtension K E where
  embed := chainEmbedding a.embed b.embed
  Index := b.Index × a.Index
  indices := pairTable b.indices a.indices
  basis := towerBasis a.embed b.embed a.indices b.indices a.basis b.basis

theorem degreeProduct {K L E : FieldModel} (a : BasedExtension K L) (b : BasedExtension L E) :
    (joinExtensions a b).degree=b.degree*a.degree := lengthPairList ..

def oneIndex : ElementList Unit := ⟨[()],by decide,fun u => by cases u; simp⟩
def identityEmbedding (K : FieldModel) : RingEmbedding K.values K.values where
  toFun x := x
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_one := rfl
  injective := fun {_ _} h => h
def baseExtension (K : FieldModel) : BasedExtension K K where
  embed := identityEmbedding K
  Index := Unit
  indices := oneIndex
  basis := {
    vectors := fun _ => 1
    coord := fun x _ => x
    expand := fun x => by change x*1+0=x; rw [Semiring.mul_one,Semiring.add_zero]
    read := fun c => funext fun u => by
      cases u
      change c ()*1+0=c ()
      rw [Semiring.mul_one,Semiring.add_zero] }

inductive ConstructionTower (K : FieldModel) : FieldModel → Type 1 where
  | start : ConstructionTower K K
  | adjoin {L E : FieldModel} (lower : ConstructionTower K L) (step : BasedExtension L E)
      (atMostQuadratic : step.degree=1 ∨ step.degree=2) : ConstructionTower K E

def ConstructionTower.total {K E : FieldModel} : ConstructionTower K E → BasedExtension K E
  | .start => baseExtension K
  | .adjoin lower step _ => joinExtensions lower.total step

theorem multiplyOneOrTwo {n v : Nat} (size : ∃ k, n=2^k) (allowed : v=1 ∨ v=2) :
    ∃ m,v*n=2^m := by
  obtain ⟨k,eq⟩ := size
  rcases allowed with one | two
  · exact ⟨k,by rw [one,Nat.one_mul,eq]⟩
  · exact ⟨k+1,by rw [two,eq,Nat.pow_succ,Nat.mul_comm]⟩`;

export const countingObstruction = `theorem threeCannotDivideTwoPower (n : Nat) : ¬3∣2^n := by
  intro divides
  have cop : Nat.Coprime 3 2 := by decide
  have one := (cop.pow_right n).eq_one_of_dvd divides
  contradiction`;

export const quadraticSteps = `open Lean.Grind
def inImage {K E : FieldModel} (i : RingEmbedding K.values E.values) (x : E.values) : Prop :=
  ∃ a, i.toFun a=x

theorem outsideGivesQuadraticIrreducible {K E : FieldModel} (i : RingEmbedding K.values E.values)
    (x : E.values) (s t : K.values) (relation : x*x=i.toFun s+i.toFun t*x)
    (outside : ¬inImage i x) : Quad.NoRoot s t := by
  intro z root
  have eq := congrArg i.toFun root
  change i.toFun (z*z)=i.toFun (s+t*z) at eq
  rw [i.map_mul,i.map_add,i.map_mul] at eq
  have product : (x-i.toFun z)*(x-(i.toFun t-i.toFun z))=0 := by grind
  rcases Field.of_mul_eq_zero product with first | second
  · exact outside ⟨z,(AddCommGroup.sub_eq_zero_iff.mp first).symm⟩
  · apply outside
    refine ⟨t + -z,?_⟩
    rw [i.map_add,ringMapNeg i.toRingMap]
    have xx := AddCommGroup.sub_eq_zero_iff.mp second
    grind

def quadValue {K E : FieldModel} (i : RingEmbedding K.values E.values) (x : E.values)
    {s t : K.values} (p : Quad K.values s t) := i.toFun p.base+i.toFun p.root*x

def quadMapAt {K E : FieldModel} (i : RingEmbedding K.values E.values) (x : E.values) (s t : K.values)
    (rel : x*x=i.toFun s+i.toFun t*x) : RingMap (Quad K.values s t) E.values where
  toFun := quadValue i x
  map_add a b := by
    change quadValue i x (Quad.plus a b)=_
    simp only [quadValue,Quad.plus,i.map_add]; grind
  map_mul a b := by
    change quadValue i x (Quad.times a b)=_
    simp only [quadValue,Quad.times,i.map_add,i.map_mul]; grind

theorem quadValueScalar {K E : FieldModel} (i : RingEmbedding K.values E.values) (x : E.values)
    (s t a : K.values) : quadValue i x (Quad.scalar a : Quad K.values s t)=i.toFun a := by
  change i.toFun a+i.toFun 0*x=i.toFun a
  rw [ringMapZero i.toRingMap,Semiring.zero_mul,Semiring.add_zero]

theorem quadValueRoot {K E : FieldModel} (i : RingEmbedding K.values E.values) (x : E.values)
    (s t : K.values) : quadValue i x (Quad.gen s t)=x := by
  change i.toFun 0+i.toFun 1*x=x
  rw [ringMapZero i.toRingMap,i.map_one,Semiring.one_mul,AddCommMonoid.zero_add]

def quadraticIndex : ElementList Bool :=
  ⟨[false,true],by decide,fun b => by cases b <;> simp⟩

def quadraticExtension (K : FieldModel) (s t : K.values) (irr : Quad.NoRoot s t) :
    BasedExtension K ⟨Quad K.values s t,Quad.asField s t irr⟩ := by
  letI : Field (Quad K.values s t) := Quad.asField s t irr
  exact {
    embed := Quad.inclusion s t
    Index := Bool
    indices := quadraticIndex
    basis := {
      vectors := fun b => if b then Quad.gen s t else 1
      coord := fun x b => if b then x.root else x.base
      expand := fun x => by
        change Quad.scalar x.base * 1+(Quad.scalar x.root*Quad.gen s t+0)=x
        change Quad.plus (Quad.times (Quad.scalar x.base) (Quad.scalar 1)) (Quad.plus (Quad.times (Quad.scalar x.root) (Quad.gen s t)) (Quad.scalar 0))=x
        apply Quad.ext <;> simp only [Quad.plus,Quad.times,Quad.gen,Quad.scalar] <;> grind
      read := fun c => by
        funext b
        change (if b then _ else _) = c b
        have e : coordinatesSum (Quad.inclusion s t) quadraticIndex (fun b : Bool => if b then Quad.gen s t else 1) c =
            (⟨c false,c true⟩ : Quad K.values s t) := by
          change Quad.scalar (c false)*1+(Quad.scalar (c true)*Quad.gen s t+0)=_
          change Quad.plus (Quad.times (Quad.scalar (c false)) (Quad.scalar 1)) (Quad.plus (Quad.times (Quad.scalar (c true)) (Quad.gen s t)) (Quad.scalar 0))=_
          apply Quad.ext <;> simp only [Quad.plus,Quad.times,Quad.gen,Quad.scalar] <;> grind
        cases b <;> simp only [e] <;> rfl } }

structure LocatedStep {K E : FieldModel} (i : RingEmbedding K.values E.values) (x : E.values) where
  next : FieldModel
  extension : BasedExtension K next
  into : RingEmbedding next.values E.values
  commutes (a : K.values) : into.toFun (extension.embed.toFun a)=i.toFun a
  contains : inImage into x
  small : extension.degree=1 ∨ extension.degree=2

theorem mapWithUnitsInjects {R E : Type} [RingLaws R] [RingWithOne R] [Field E]
    (f : RingMap R E) (one : f.toFun 1=1) (inverse : ∀ a : R, a≠0 → ∃ b, a*b=1) :
    Function.Injective f.toFun := by
  intro a b eq
  apply differenceZero
  apply Classical.byContradiction
  intro nonzero
  obtain ⟨v,hv⟩ := inverse (a + -b) nonzero
  have zero : f.toFun (a + -b)=0 := by rw [f.map_add,ringMapNeg f,eq,ringAddNeg]
  have bad := f.map_mul (a + -b) v
  rw [hv,one,zero,Semiring.zero_mul] at bad
  exact Field.zero_ne_one bad.symm

theorem encloseQuadratic {K E : FieldModel} (i : RingEmbedding K.values E.values) (x : E.values)
    (s t : K.values) (root : x*x=i.toFun s+i.toFun t*x) : Nonempty (LocatedStep i x) := by
  classical
  by_cases old : inImage i x
  · exact ⟨⟨K,baseExtension K,i,fun _ => rfl,old,Or.inl rfl⟩⟩
  · have irr := outsideGivesQuadraticIrreducible i x s t root old
    let L : FieldModel := ⟨Quad K.values s t,Quad.asField s t irr⟩
    let g : RingMap L.values E.values := quadMapAt i x s t root
    have one : g.toFun 1=1 := (quadValueScalar i x s t 1).trans i.map_one
    have inj : Function.Injective g.toFun := by
      apply mapWithUnitsInjects g one
      intro a nz
      exact ⟨Quad.reciprocal a,@Field.mul_inv_cancel _ (Quad.asField s t irr) a nz⟩
    let j : RingEmbedding L.values E.values := ⟨g,one,inj⟩
    exact ⟨⟨L,quadraticExtension K s t irr,j,quadValueScalar i x s t,
      ⟨Quad.gen s t,quadValueRoot i x s t⟩,Or.inr rfl⟩⟩
open Lean.Grind
inductive Available {K E : FieldModel} (i : RingEmbedding K.values E.values) (xs : List E.values) :
    E.values → Prop where
  | base (k : K.values) : Available i xs (i.toFun k)
  | previous {x} : x∈xs → Available i xs x
  | sum {x y} : Available i xs x → Available i xs y → Available i xs (x+y)
  | neg {x} : Available i xs x → Available i xs (-x)
  | product {x y} : Available i xs x → Available i xs y → Available i xs (x*y)
  | inverse {x} : Available i xs x → x≠0 → Available i xs x⁻¹

inductive Drawn {K E : FieldModel} (i : RingEmbedding K.values E.values) : List E.values → Prop where
  | start : Drawn i []
  | arithmetic {xs x} : Drawn i xs → Available i xs x → Drawn i (x::xs)
  | quadratic {xs x a b} : Drawn i xs → Available i xs a → Available i xs b →
      x*x=a+b*x → Drawn i (x::xs)

def Enclosed {K E : FieldModel} (i : RingEmbedding K.values E.values) (xs : List E.values) : Prop :=
  ∃ (L : FieldModel) (T : ConstructionTower K L) (j : RingEmbedding L.values E.values),
    (∀ k, j.toFun (T.total.embed.toFun k)=i.toFun k) ∧ ∀ x,x∈xs → inImage j x

theorem availableInImage {K L E : FieldModel} (i : RingEmbedding K.values E.values)
    (T : ConstructionTower K L) (j : RingEmbedding L.values E.values) {xs}
    (base : ∀ k,j.toFun (T.total.embed.toFun k)=i.toFun k) (old : ∀ x,x∈xs → inImage j x)
    {x} (known : Available i xs x) : inImage j x := by
  induction known with
  | base k => exact ⟨_,base k⟩
  | previous hx => exact old _ hx
  | sum _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a+b,j.map_add a b⟩
  | neg _ hx =>
    obtain ⟨a,rfl⟩ := hx
    exact ⟨-a,ringMapNeg j.toRingMap a⟩
  | product _ _ hx hy =>
    obtain ⟨a,rfl⟩ := hx
    obtain ⟨b,rfl⟩ := hy
    exact ⟨a*b,j.map_mul a b⟩
  | inverse _ nz hx =>
    obtain ⟨a,rfl⟩ := hx
    have ne : a≠0 := fun h => nz (h ▸ ringMapZero j.toRingMap)
    have inv := j.map_mul a⁻¹ a
    rw [Field.inv_mul_cancel ne,j.map_one] at inv
    exact ⟨a⁻¹,Field.eq_inv_of_mul_eq_one inv.symm⟩

theorem extendArithmetic {K E : FieldModel} (i : RingEmbedding K.values E.values) {xs x}
    (inside : Enclosed i xs) (known : Available i xs x) : Enclosed i (x::xs) := by
  obtain ⟨L,T,j,agree,all⟩ := inside
  exact ⟨L,T,j,agree,fun z hz => (List.mem_cons.mp hz).elim
    (fun eq => eq ▸ availableInImage i T j agree all known) (all z)⟩

theorem extendIntersection {K E : FieldModel} (i : RingEmbedding K.values E.values) {xs a b x}
    (inside : Enclosed i xs) (ha : Available i xs a) (hb : Available i xs b)
    (rule : x*x=a+b*x) : Enclosed i (x::xs) := by
  obtain ⟨L,T,j,agree,all⟩ := inside
  obtain ⟨s,hs⟩ := availableInImage i T j agree all ha
  obtain ⟨t,ht⟩ := availableInImage i T j agree all hb
  obtain ⟨stage⟩ := encloseQuadratic j x s t (by rw [hs,ht]; exact rule)
  refine ⟨stage.next,.adjoin T stage.extension stage.small,stage.into,?_,?_⟩
  · intro k
    exact (stage.commutes _).trans (agree k)
  · intro z hz
    rcases List.mem_cons.mp hz with eq | old
    · exact eq ▸ stage.contains
    · obtain ⟨v,hv⟩ := all z old
      exact ⟨stage.extension.embed.toFun v,(stage.commutes v).trans hv⟩`;

export const enclosureAndLines = `theorem drawnEnclosed {K E : FieldModel} (i : RingEmbedding K.values E.values) {xs} (drawing : Drawn i xs) :
    Enclosed i xs := by
  induction drawing with
  | start => exact ⟨K,.start,i,fun _ => rfl,fun _ h => False.elim (List.not_mem_nil h)⟩
  | arithmetic prior known ih => exact extendArithmetic i ih known
  | quadratic prior u v rel ih => exact extendIntersection i ih u v rel

theorem lineCircle {K : Type} [Field K] (x y m b u v r : K) (line : y=m*x+b)
    (circle : (x-u)*(x-u)+(y-v)*(y-v)=r) :
    (1+m*m)*(x*x)+(2*m*(b-v)-2*u)*x+((u*u+(b-v)*(b-v))-r)=0 := by
  subst y
  grind

theorem subtractCircles {K : Type} [Field K] (x y a b c d r s : K)
    (first : (x-a)*(x-a)+(y-b)*(y-b)=r) (second : (x-c)*(x-c)+(y-d)*(y-d)=s) :
    (2*(c-a))*x+(2*(d-b))*y=r-s-a*a-b*b+c*c+d*d := by grind

def DimensionInvariant : Prop := ∀ {K E : FieldModel} (a b : BasedExtension K E),
    (∀ x,a.embed.toFun x=b.embed.toFun x) → a.degree=b.degree`;

export const cubicConstruction = `open Lean.Grind PolyFactors
${cubePolynomial}

def evaluateOver {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) :
    DenseNonzero Rat → E.values → E.values
  | .constant c _, _ => i.toFun c
  | .next c p, x => evaluateOver i p x*x+i.toFun c

def SimpleExtensionDegree : Prop :=
  ∀ {E : FieldModel} (B : BasedExtension rationalBase E) (p : DenseNonzero Rat),
    Irreducible p → ∀ x, evaluateOver B.embed p x=0 →
      ∃ (M : FieldModel) (lower : BasedExtension rationalBase M) (upper : BasedExtension M E),
        lower.degree=p.degree ∧ ∀ r,B.embed.toFun r=(joinExtensions lower upper).embed.toFun r

theorem cubicVanishes {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) (x : E.values)
    (cube : x*x*x=i.toFun 2) : evaluateOver i cubicOverQ x=0 := by
  change ((i.toFun 1*x+i.toFun 0)*x+i.toFun 0)*x+i.toFun (-2)=0
  rw [i.map_one,ringMapZero i.toRingMap,ringMapNeg i.toRingMap,Semiring.one_mul,Semiring.add_zero,Semiring.add_zero,cube,ringAddNeg]

def CanDoubleCube : Prop := ∃ (E : FieldModel) (i : RingEmbedding rationalBase.values E.values)
    (xs : List E.values), Drawn i xs ∧ ∃ x, x∈xs ∧ x*x*x=i.toFun 2

theorem cubeInPastTower {E : FieldModel} (i : RingEmbedding rationalBase.values E.values)
    {xs : List E.values} (encl : Enclosed i xs) (x : E.values) (hx : x∈xs) (cube : x*x*x=i.toFun 2) :
    ∃ (L : FieldModel) (T : ConstructionTower rationalBase L) (z : L.values), z*z*z=T.total.embed.toFun 2 := by
  obtain ⟨L,T,j,base,old⟩ := encl
  obtain ⟨z,hz⟩ := old x hx
  refine ⟨L,T,z,j.injective ?_⟩
  rw [j.map_mul,j.map_mul,hz,base,cube]`;

export const finiteDegreeRelations = `def finiteLinearRelation {K E : Type} [Field K] [Field E] (i : RingEmbedding K E) (a : E) : Prop :=
  ∃ (N : Nat) (c : Fin N → K), (∃ j,c j≠0) ∧ sumValues (List.finRange N) (fun j=>i.toFun (c j)*a^j.val)=0

def BoundByDimension {K E : Type} [Field K] [Field E] (i : RingEmbedding K E) (n : Nat) : Prop :=
  ∀ list : Fin (n+1) → E, ∃ c : Fin (n+1) → K,(∃ j,c j≠0) ∧ sumValues (List.finRange (n+1)) (fun j=>i.toFun (c j)*list j)=0`;
