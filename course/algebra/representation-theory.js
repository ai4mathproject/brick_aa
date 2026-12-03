export const groupAlgebra = `open Lean.Grind
structure GroupAlgebra (K : Type) {G : Type} (table : ElementList G) where
  coeff : G → K
theorem groupAlgebraExt {K G : Type} {table : ElementList G} {a b : GroupAlgebra K table}
    (h : ∀ x,a.coeff x=b.coeff x) : a=b := by cases a;cases b;congr;exact funext h

theorem leftTranslationPerm {G : Type} [Group G] (table : ElementList G) (g : G) :
    (table.items.map (fun x=>g*x)).Perm table.items := by
  have cancel {a b : G} (eq : g*a=g*b) : a=b := by
    have same:=congrArg (fun z=>Group.inv g*z) eq
    simpa only [←mul_assoc,inv_mul,one_mul] using same
  apply (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr (table.distinct.imp (fun ne eq=>ne (cancel eq)))) table.distinct).mpr
  intro y
  exact ⟨fun _=>table.covers y,fun _=>List.mem_map.mpr ⟨Group.inv g*y,table.covers _,by rw [←mul_assoc,mul_inv,one_mul]⟩⟩

theorem inverseProductGroup {G : Type} [Group G] (a b : G) : Group.inv (a*b)=Group.inv b*Group.inv a := by
  calc
    Group.inv (a*b)=Group.inv (a*b)*1 := (mul_one _).symm
    _=Group.inv (a*b)*((a*b)*(Group.inv b*Group.inv a)) := by rw [mul_assoc a b,←mul_assoc b,mul_inv,one_mul,mul_inv]
    _=Group.inv b*Group.inv a := by rw [←mul_assoc,inv_mul,one_mul]

theorem scalarSumPerm {K I : Type} [CommRing K] {xs ys : List I} (h : xs.Perm ys) (f : I→K) :
    sumValues xs f=sumValues ys f := by
  induction h with
  | nil => rfl
  | cons i _ ih => exact congrArg (fun z=>f i+z) ih
  | swap i j xs => simp only [sumValues];grind
  | trans _ _ a b=>exact a.trans b

theorem scalarSumMap {K I J : Type} [CommRing K] (xs : List I) (s : I→J) (f : J→K) :
    sumValues (xs.map s) f=sumValues xs (fun i=>f (s i)) := by induction xs <;> simp [sumValues, *]
theorem translateScalarSum {G K : Type} [Group G] [CommRing K] (T : ElementList G) (a : G) (f : G→K) :
    sumValues T.items (fun h=>f (a*h))=sumValues T.items f :=
  (scalarSumMap ..).symm.trans (scalarSumPerm (leftTranslationPerm T a) f)

namespace GroupAlgebra
def sum {G K} (T : ElementList G) [Field K] (a b : GroupAlgebra K T) : GroupAlgebra K T := ⟨fun g=>a.coeff g+b.coeff g⟩
def neg {G K} (T : ElementList G) [Field K] (a : GroupAlgebra K T) : GroupAlgebra K T := ⟨fun g=> -a.coeff g⟩
def convolve {G K} [Group G] (T : ElementList G) [Field K] (a b : GroupAlgebra K T) : GroupAlgebra K T :=
  ⟨fun z=>sumValues T.items (fun x=>a.coeff x*b.coeff (Group.inv x*z))⟩
noncomputable def delta {G K} (T : ElementList G) [Field K] (g : G) : GroupAlgebra K T := by
  classical
  exact ⟨fun x=>if x=g then 1 else 0⟩
theorem leftBasis {G K} [Group G] (T : ElementList G) [Field K] (g z : G) (b : GroupAlgebra K T) :
    (convolve T (delta T g) b).coeff z=b.coeff (Group.inv g*z) := by
  classical
  change sumValues T.items (fun x=>(if x=g then 1 else 0)*b.coeff (Group.inv x*z))=_
  have term (x : G) : (if x=g then 1 else 0)*b.coeff (Group.inv x*z)=
      (if x=g then b.coeff (Group.inv x*z) else 0) := by by_cases h:x=g <;> simp [h,Semiring.zero_mul,Semiring.one_mul]
  rw [congrArg (sumValues T.items) (funext term),selectSummand _ T.distinct,if_pos (T.covers g)]

theorem basisMul {G K} [Group G] (T : ElementList G) [Field K] (g h : G) :
    convolve T (delta T g) (delta T h)=delta (K:=K) T (g*h) := by
  classical
  apply groupAlgebraExt
  intro z
  rw [leftBasis]
  change (if Group.inv g*z=h then (1:K) else 0)=if z=g*h then 1 else 0
  have eq : Group.inv g*z=h ↔ z=g*h := by
    constructor
    · intro e; rw [←e,←mul_assoc,mul_inv,one_mul]
    · rintro rfl;rw [←mul_assoc,inv_mul,one_mul]
  simp only [eq]

theorem associative {G K} [Group G] (T : ElementList G) [Field K] (a b c : GroupAlgebra K T) :
    convolve T (convolve T a b) c=convolve T a (convolve T b c) := by
  apply groupAlgebraExt
  intro z
  change sumValues _ (fun v=>sumValues _ (fun u=>a.coeff u*b.coeff (Group.inv u*v))*c.coeff (Group.inv v*z)) =
    sumValues _ (fun u=>a.coeff u*sumValues _ (fun v=>b.coeff v*c.coeff (Group.inv v*(Group.inv u*z))))
  simp only [←sumValuesRight,←sumValuesScale]
  rw [swapSums]
  apply congrArg (sumValues T.items)
  funext u
  let f (v : G) := a.coeff u*b.coeff (Group.inv u*v)*c.coeff (Group.inv v*z)
  change sumValues T.items f=_
  rw [←translateScalarSum T u f]
  apply congrArg (sumValues T.items)
  funext v
  simp only [f,inverseProductGroup,mul_assoc,Semiring.mul_assoc]
  rw [←mul_assoc (Group.inv u) u,inv_mul,one_mul]

noncomputable instance algebraRing {G K} [Group G] (T : ElementList G) [Field K] : RingLaws (GroupAlgebra K T) where
  add := sum T
  neg := neg T
  ofNat := ⟨fun _=>0⟩
  mul := convolve T
  add_assoc a b c := groupAlgebraExt (fun _=>Semiring.add_assoc ..)
  add_comm a b := groupAlgebraExt (fun _=>Semiring.add_comm ..)
  zero_add a := groupAlgebraExt (fun _=>AddCommMonoid.zero_add _)
  neg_add a := groupAlgebraExt (fun _=>AddCommGroup.neg_add_cancel _)
  mul_assoc := associative T
  mul_add a b c := by apply groupAlgebraExt;intro z;change sumValues _ (fun u=>_ * (_+_))=_+_;simp only [Semiring.left_distrib,sumValuesAdd];rfl
  add_mul a b c := by apply groupAlgebraExt;intro z;change sumValues _ (fun u=>(_+_) * _)=_+_;simp only [Semiring.right_distrib,sumValuesAdd];rfl

theorem inverseOne {G} [Group G] : Group.inv (1:G)=1 :=
  (mul_one (Group.inv (1:G))).symm.trans (inv_mul 1)

noncomputable instance algebraOne {G K} [Group G] (T : ElementList G) [Field K] : RingWithOne (GroupAlgebra K T) where
  ofNat := delta T 1
  one_mul b := groupAlgebraExt (fun g=>(leftBasis T 1 g b).trans (congrArg b.coeff (by rw [inverseOne,one_mul])))
  mul_one a := by
    classical
    apply groupAlgebraExt
    intro g
    change sumValues T.items (fun z=>a.coeff z*(if Group.inv z*g=1 then 1 else 0))=a.coeff g
    have eq (z : G) : Group.inv z*g=1 ↔ z=g := by
      constructor
      · intro h
        have k:=congrArg (fun w=>z*w) h
        simpa only [←mul_assoc,mul_inv,one_mul,mul_one] using k.symm
      · rintro rfl;exact inv_mul _
    have one (z : G) : a.coeff z*(if Group.inv z*g=1 then 1 else 0)=(if z=g then a.coeff z else 0) := by
      rw [eq];by_cases h:z=g <;> simp [h,Semiring.mul_one,Semiring.mul_zero]
    rw [congrArg (sumValues T.items) (funext one),selectSummand _ T.distinct,if_pos (T.covers g)]
end GroupAlgebra`;

export const averagingTheory = `open Lean.Grind
def sumVector {I M : Type} [AdditiveGroup M] : List I → (I → M) → M
  | [],_ => 0
  | a::xs,f => f a + sumVector xs f

theorem abelianShuffle {M : Type} [AdditiveGroup M] (a b c d : M) : (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [AdditiveGroup.assoc,←AdditiveGroup.assoc b c d,AdditiveGroup.comm b c,AdditiveGroup.assoc,←AdditiveGroup.assoc]
theorem sumVectorAdd {I M : Type} [AdditiveGroup M] (xs : List I) (f g : I→M) :
    sumVector xs (fun i=>f i+g i)=sumVector xs f+sumVector xs g := by
  induction xs with
  | nil => exact (additiveRightZero 0).symm
  | cons i xs ih => simp only [sumVector,ih,abelianShuffle (f i) (g i)]
theorem sumVectorScalar {K M I : Type} [Field K] [AdditiveGroup M] [LeftModule K M] (xs : List I) (c : K) (f : I→M) :
    sumVector xs (fun i=>c • f i)=c • sumVector xs f := by
  induction xs with
  | nil => exact (moduleZeroScalarValue c).symm
  | cons i l h => rw [sumVector,sumVector,h,LeftModule.smul_add]

theorem zeroVectorScalar {K M : Type} [Field K] [AdditiveGroup M] [LeftModule K M] (x : M) : (0:K) • x=0 := by
  have eq := LeftModule.add_smul (0:K) 0 x
  rw [AddCommMonoid.zero_add] at eq
  exact additiveCancel (eq.symm.trans (additiveRightZero _).symm)
theorem expandScalarSum {K M I : Type} [Field K] [AdditiveGroup M] [LeftModule K M] (xs : List I) (f : I→K) (x : M) :
    sumValues xs f • x = sumVector xs (fun i=>f i • x) := by
  induction xs with
  | nil => exact zeroVectorScalar x
  | cons i l h => rw [sumValues,sumVector,LeftModule.add_smul,h]

theorem vectorMapSum {K M N I : Type} [Field K] [AdditiveGroup M] [AdditiveGroup N] [LeftModule K M] [LeftModule K N]
    (f : LinearMap K M N) (xs : List I) (v : I→M) : f.run (sumVector xs v)=sumVector xs (fun i=>f.run (v i)) := by
  induction xs with
  | nil => exact mapZeroLinear f
  | cons i l h => rw [sumVector,sumVector,f.add,h]

theorem vectorSumPerm {M I : Type} [AdditiveGroup M] {xs ys : List I} (h : xs.Perm ys) (v : I→M) :
    sumVector xs v=sumVector ys v := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg (fun z=>v a+z) ih
  | swap a b l => simp only [sumVector];rw [←AdditiveGroup.assoc,AdditiveGroup.comm (v b) (v a),AdditiveGroup.assoc]
  | trans _ _ h k=>exact h.trans k

theorem vectorSumMap {M I J : Type} [AdditiveGroup M] (xs : List I) (s : I→J) (v : J→M) :
    sumVector (xs.map s) v=sumVector xs (fun i=>v (s i)) := by induction xs <;> simp [sumVector, *]
theorem reindexVectorSum {G M : Type} [Group G] [AdditiveGroup M] (T : ElementList G) (h : G) (v : G→M) :
    sumVector T.items (fun g=>v (h*g))=sumVector T.items v :=
  (vectorSumMap ..).symm.trans (vectorSumPerm (leftTranslationPerm T h) v)

structure Representation (G K V : Type) [Group G] [Field K] [AdditiveGroup V] [LeftModule K V] where
  act : G → LinearMap K V V
  identity (v : V) : (act 1).run v=v
  compose (a b : G) (v : V) : (act (a*b)).run v=(act a).run ((act b).run v)
def Invariant {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (rho : Representation G K V) (W : Submodule K V) := ∀ g w,W.mem w → W.mem ((rho.act g).run w)
def conjugateProjection {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (rho : Representation G K V) (P : LinearMap K V V) (x : V) (g : G) :=
  (rho.act g).run (P.run ((rho.act (Group.inv g)).run x))
def averaged {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (T : ElementList G) (rho : Representation G K V) (P : LinearMap K V V) (weight : K) (x : V) :=
  weight • sumVector T.items (conjugateProjection rho P x)

def averageLinear {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (T : ElementList G) (rho : Representation G K V) (P : LinearMap K V V) (weight : K) : LinearMap K V V where
  run := averaged T rho P weight
  add x y := by
    have term : conjugateProjection rho P (x+y)=(fun g=>conjugateProjection rho P x g+conjugateProjection rho P y g) := by
      funext g; simp only [conjugateProjection,LinearMap.add]
    unfold averaged; rw [term,sumVectorAdd,LeftModule.smul_add]
  scalar r x := by
    have term : conjugateProjection rho P (r • x)=(fun g=>r • conjugateProjection rho P x g) := by
      funext g; simp only [conjugateProjection,LinearMap.scalar]
    unfold averaged
    rw [term,sumVectorScalar]
    rw [←LeftModule.mul_smul,CommSemiring.mul_comm weight r,LeftModule.mul_smul]

theorem sumInSubmodule {K M I : Type} [Field K] [AdditiveGroup M] [LeftModule K M] (W : Submodule K M) (xs : List I) (f : I→M)
    (all : ∀ i,W.mem (f i)) : W.mem (sumVector xs f) := by
  induction xs with
  | nil=>exact W.zero
  | cons a xs h=>exact W.add (all a) h

theorem averageInSubmodule {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (T : ElementList G) (rho : Representation G K V) (P : LinearMap K V V) (w : K) (W : Submodule K V)
    (stable : Invariant rho W) (range : ∀ x,W.mem (P.run x)) (x : V) :
    W.mem ((averageLinear T rho P w).run x) := W.scalar w (sumInSubmodule W T.items _ (fun g=>stable g _ (range _)))

theorem fixedConjugate {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (rho : Representation G K V) (P : LinearMap K V V) (W : Submodule K V) (stable : Invariant rho W)
    (fixes : ∀ x,W.mem x → P.run x=x) (v : V) (hv : W.mem v) (g : G) : conjugateProjection rho P v g=v := by
  unfold conjugateProjection
  rw [fixes _ (stable _ _ hv),←rho.compose,mul_inv,rho.identity]

theorem averageFixes {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (T : ElementList G) (rho : Representation G K V) (P : LinearMap K V V) (weight : K)
    (valid : weight*sumValues T.items (fun _=>(1:K))=1) (W : Submodule K V) (stable : Invariant rho W)
    (Pfix : ∀ x,W.mem x → P.run x=x) (v : V) (hv : W.mem v) : (averageLinear T rho P weight).run v=v := by
  change weight • sumVector T.items (conjugateProjection rho P v)=v
  have eq : conjugateProjection rho P v=fun _=>v := funext (fixedConjugate rho P W stable Pfix v hv)
  have norm := expandScalarSum T.items (fun _=>(1:K)) v
  simp only [LeftModule.one_smul] at norm
  rw [eq,←norm,←LeftModule.mul_smul,valid,LeftModule.one_smul]

theorem conjugateReindex {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (rho : Representation G K V) (P : LinearMap K V V) (x : V) (h g : G) :
    conjugateProjection rho P ((rho.act h).run x) (h*g)=(rho.act h).run (conjugateProjection rho P x g) := by
  simp only [conjugateProjection,inverseProductGroup]
  rw [←rho.compose (Group.inv g*Group.inv h) h, mul_assoc,inv_mul,mul_one,rho.compose]`;

export const linearExtension = `open Lean.Grind
theorem swapVectorSums {V I J : Type} [AdditiveGroup V] (xs : List I) (ys : List J) (f : I → J → V) :
    sumVector xs (fun i=>sumVector ys (f i))=sumVector ys (fun j=>sumVector xs (fun i=>f i j)) := by
  induction xs with
  | nil =>
    have zeros : sumVector ys (fun _=>(0:V))=0 := by induction ys <;> simp [sumVector, *, additiveRightZero]
    exact zeros.symm
  | cons i l ih => change _+_=sumVector ys (fun j=>_+_);rw [sumVectorAdd,ih]
def actCoefficients {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (T : ElementList G) (rho : Representation G K V) (a : GroupAlgebra K T) (x : V) : V :=
  sumVector T.items (fun g=>a.coeff g • (rho.act g).run x)
theorem convolutionActs {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (T : ElementList G) (rho : Representation G K V) (a b : GroupAlgebra K T) (x : V) :
    actCoefficients T rho (a*b) x=actCoefficients T rho a (actCoefficients T rho b x) := by
  change sumVector _ (fun z=>sumValues _ (fun g=>a.coeff g*b.coeff (Group.inv g*z)) • (rho.act z).run x)=
    sumVector _ (fun g=>a.coeff g • (rho.act g).run (sumVector _ (fun h=>b.coeff h • (rho.act h).run x)))
  simp only [expandScalarSum,vectorMapSum,LinearMap.scalar,←sumVectorScalar]
  rw [swapVectorSums]
  apply congrArg (sumVector T.items)
  funext g
  let weights (z : G) := (a.coeff g*b.coeff (Group.inv g*z)) • (rho.act z).run x
  change sumVector _ weights=_
  rw [←reindexVectorSum T g weights]
  apply congrArg (sumVector T.items)
  funext h
  change (a.coeff g*b.coeff (Group.inv g*(g*h))) • (rho.act (g*h)).run x=_
  rw [←mul_assoc (Group.inv g) g,inv_mul,one_mul,rho.compose,LeftModule.mul_smul]

theorem vectorSelect {G V : Type} [DecidableEq G] [AdditiveGroup V] (xs : List G) (nd : xs.Nodup) (a : G) (v : G→V) :
    sumVector xs (fun g=>if g=a then v g else 0)=if a∈xs then v a else 0 := by
  induction xs with
  | nil => simp [sumVector]
  | cons g l ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    rw [sumVector,ih rest]
    by_cases eq:g=a
    · subst g; simp [fresh,additiveRightZero]
    · simp [eq,Ne.symm eq,AdditiveGroup.zero_add]
theorem basisActs {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (T : ElementList G) (rho : Representation G K V) (a : G) (v : V) :
    actCoefficients T rho (GroupAlgebra.delta T a) v=(rho.act a).run v := by
  classical
  change sumVector _ (fun g=>(if g=a then (1:K) else 0) • (rho.act g).run v)=_
  have term (g : G) : (if g=a then (1:K) else 0) • (rho.act g).run v =
      (if g=a then (rho.act g).run v else 0) := by by_cases h:g=a <;> simp [h,LeftModule.one_smul,zeroVectorScalar]
  rw [congrArg (sumVector T.items) (funext term),vectorSelect _ T.distinct,if_pos (T.covers a)]

def moduleOfRepresentation {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (T : ElementList G) (rho : Representation G K V) : LeftModule (GroupAlgebra K T) V where
  smul := actCoefficients T rho
  one_smul v := (basisActs T rho 1 v).trans (rho.identity v)
  mul_smul := convolutionActs T rho
  add_smul a b x := by
    change sumVector _ (fun g=>(a.coeff g+b.coeff g) • _) = _+_
    simp only [LeftModule.add_smul,sumVectorAdd];rfl
  smul_add a x y := by
    change sumVector _ (fun g=>a.coeff g • (rho.act g).run (x+y)) = _+_
    simp only [LinearMap.add,LeftModule.smul_add,sumVectorAdd];rfl

theorem restrictBasis {G K V : Type} [Group G] [Field K] [AdditiveGroup V]
    (T : ElementList G) [LeftModule (GroupAlgebra K T) V] (g h : G) (v : V) :
    (GroupAlgebra.delta (K:=K) T (g*h)) • v = GroupAlgebra.delta (K:=K) T g • (GroupAlgebra.delta (K:=K) T h • v) := by
  rw [← LeftModule.mul_smul]
  exact congrArg (fun a : GroupAlgebra K T=>a • v) (GroupAlgebra.basisMul T g h).symm

open Lean.Grind
namespace GroupAlgebra
def scaled {G K} (T : ElementList G) [Field K] (c : K) (a : GroupAlgebra K T) : GroupAlgebra K T :=
  ⟨fun g=>c*a.coeff g⟩
noncomputable def scalarBasis {G K} [Group G] (T : ElementList G) [Field K] (c : K) : GroupAlgebra K T := scaled T c (delta T 1)
theorem scaledLeft {G K} [Group G] (T : ElementList G) [Field K] (c : K) (a b : GroupAlgebra K T) :
    (scaled T c a)*b=scaled T c (a*b) := by
  apply groupAlgebraExt;intro z
  change sumValues _ (fun h=>(c*a.coeff h)*b.coeff (Group.inv h*z))=c*sumValues _ _
  simp only [Semiring.mul_assoc,sumValuesScale]

theorem scaledRight {G K} [Group G] (T : ElementList G) [Field K] (c : K) (a b : GroupAlgebra K T) :
    a*scaled T c b=scaled T c (a*b) := by
  apply groupAlgebraExt;intro z
  change sumValues _ (fun h=>a.coeff h*(c*b.coeff (Group.inv h*z)))=c*sumValues _ _
  rw [←sumValuesScale]
  apply congrArg (sumValues T.items)
  funext h
  grind

noncomputable def scalarMap {G K} [Group G] (T : ElementList G) [Field K] : RingMap K (GroupAlgebra K T) where
  toFun := scalarBasis T
  map_add c d := groupAlgebraExt (fun z=>Semiring.right_distrib c d _)
  map_mul c d := by
    change scaled T (c*d) 1=scaled T c 1*scaled T d 1
    rw [scaledLeft,RingWithOne.one_mul]
    exact groupAlgebraExt (fun z=>Semiring.mul_assoc ..)
theorem embeddedOne {G K} [Group G] (T : ElementList G) [Field K] :
    (scalarMap (K:=K) T).toFun 1=1 := groupAlgebraExt fun z=>Semiring.one_mul _

theorem centralScalars {G K} [Group G] (T : ElementList G) [Field K] (c : K) (a : GroupAlgebra K T) :
    scalarBasis T c*a=a*scalarBasis T c := by
  change scaled T c 1*a=a*scaled T c 1
  rw [scaledLeft,scaledRight,RingWithOne.one_mul,RingWithOne.mul_one]

theorem basisInjective {G K} (T : ElementList G) [Field K] : Function.Injective (delta (K:=K) T) := by
  classical
  intro g h eq
  apply Classical.byContradiction
  intro ne
  have val:=congrArg (fun a:GroupAlgebra K T=>a.coeff g) eq
  simp [delta,ne] at val
  exact Field.zero_ne_one val.symm
end GroupAlgebra

def restrictModule {R S M : Type} [RingLaws R] [RingWithOne R] [RingLaws S] [RingWithOne S] [AdditiveGroup M] [LeftModule S M]
    (f : RingMap R S) (one : f.toFun 1=1) : LeftModule R M where
  smul r x := f.toFun r • x
  one_smul x := (congrArg (fun v:S=>v • x) one).trans (LeftModule.one_smul x)
  mul_smul a b x := (congrArg (fun v:S=>v • x) (f.map_mul a b)).trans (LeftModule.mul_smul ..)
  add_smul a b x := (congrArg (fun v:S=>v • x) (f.map_add a b)).trans (LeftModule.add_smul ..)
  smul_add a x y := LeftModule.smul_add (f.toFun a) x y

noncomputable def representationOfModule {G K V : Type} [Group G] [Field K] [AdditiveGroup V]
    (T : ElementList G) [LeftModule (GroupAlgebra K T) V] :
    @Representation G K V _ _ _ (restrictModule (GroupAlgebra.scalarMap T) (GroupAlgebra.embeddedOne T)) := by
  letI : LeftModule K V := restrictModule (GroupAlgebra.scalarMap T) (GroupAlgebra.embeddedOne T)
  exact {
    act := fun g => {
      run := fun v=>(GroupAlgebra.delta (K:=K) T g) • v
      add := LeftModule.smul_add _
      scalar := fun r x=>by
        change GroupAlgebra.delta (K:=K) T g • (GroupAlgebra.scalarBasis T r • x)=GroupAlgebra.scalarBasis T r • (GroupAlgebra.delta (K:=K) T g • x)
        rw [←LeftModule.mul_smul,←LeftModule.mul_smul,GroupAlgebra.centralScalars] }
    identity := fun v=>LeftModule.one_smul (R:=GroupAlgebra K T) v
    compose := restrictBasis T }`;

export const complementProof = `open Lean.Grind
def Complements {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (W U : Submodule R M) := (∀ v,∃ w u,W.mem w ∧ U.mem u ∧ v=w+u) ∧ ∀ x,W.mem x → U.mem x → x=0

theorem kernelStable {G K V : Type} [Group G] [Field K] [AdditiveGroup V] [LeftModule K V]
    (rho : Representation G K V) (A : LinearMap K V V) (equiv : ∀ g x,A.run ((rho.act g).run x)=(rho.act g).run (A.run x)) :
    Invariant rho (linearKernel A) := by
  intro g x zero
  change A.run x=0 at zero
  change A.run ((rho.act g).run x)=0
  rw [equiv,zero,mapZeroLinear]
theorem kernelComplement {K V : Type} [Field K] [AdditiveGroup V] [LeftModule K V]
    (W : Submodule K V) (A : LinearMap K V V) (range : ∀ x,W.mem (A.run x))
    (fixes : ∀ x,W.mem x → A.run x=x) : Complements W (linearKernel A) := by
  constructor
  · intro v
    refine ⟨A.run v,v + -(A.run v),range v,?_,?_⟩
    · change A.run (v + -(A.run v))=0
      rw [A.add,linearNeg,fixes _ (range v),additiveRightNeg]
    · rw [AdditiveGroup.comm v,←AdditiveGroup.assoc,additiveRightNeg,AdditiveGroup.zero_add]
  · intro x hx zero
    exact (fixes x hx).symm.trans zero`;

export const modularRepresentation = `instance switchGroup : Group Bool where
  mul := xor
  ofNat := false
  inv := id
  mul_assoc := Bool.xor_assoc
  mul_one := Bool.xor_false
  one_mul := Bool.false_xor
  mul_inv := Bool.xor_self
  inv_mul := Bool.xor_self
def switches : ElementList Bool := ⟨[false,true],by decide,fun s=>by cases s <;> simp⟩
abbrev SwitchRing := GroupAlgebra (Fin 2) switches
def augment (a : SwitchRing) := a.coeff false + a.coeff true
def augmentation : RingMap SwitchRing (Fin 2) where
  toFun := augment
  map_add a b := by
    change (a.coeff false+b.coeff false)+(a.coeff true+b.coeff true)=_+_
    exact abelianShuffle ..
  map_mul a b := by
    change (a.coeff false*b.coeff false+(a.coeff true*b.coeff true+0))+(a.coeff false*b.coeff true+(a.coeff true*b.coeff false+0))=(a.coeff false+a.coeff true)*(b.coeff false+b.coeff true)
    exact (by decide : ∀ a b c d : Fin 2,(a*c+(b*d+0))+(a*d+(b*c+0))=(a+b)*(c+d)) _ _ _ _
theorem augmentBasis (g : Bool) : augment (GroupAlgebra.delta switches g)=1 := by
  classical
  cases g <;> simp [augment,GroupAlgebra.delta,Fin.zero_add,Fin.add_zero]
noncomputable instance trivialSwitchModule : LeftModule SwitchRing (Fin 2) := restrictScalars augmentation (augmentBasis false)`;

export const sectionOnOne = `theorem generatorFixesLift (s : LinearMap SwitchRing (Fin 2) SwitchRing) :
    GroupAlgebra.delta switches true*s.run 1=s.run 1 := by
  have eq := s.scalar (GroupAlgebra.delta switches true) 1
  change s.run (augment (GroupAlgebra.delta switches true)*1)=GroupAlgebra.delta switches true*s.run 1 at eq
  rw [augmentBasis,Fin.mul_one] at eq
  exact eq.symm`;
