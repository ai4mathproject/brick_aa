export const quarticSymmetries = `theorem sameSquare {F : Type} [Field F] {a b : F} (equal : a*a=b*b) : a=b ∨ a= -b := by
  have zero : (a-b)*(a+b)=0 := by grind
  rcases Field.of_mul_eq_zero zero with diff | sum
  · exact Or.inl (AddCommGroup.sub_eq_zero_iff.mp diff)
  · right; grind

open Lean.Grind
def quarticRootAt {F : Type} [Field F] (a i : F) (x : Fin 4) : F :=
  if x=0 then a else if x=1 then i*a else if x=2 then -a else -(i*a)
theorem splittingFour {F : Type} [Field F] {a i x : F} (imag : i*i= -1)
    (eq : x*x*(x*x)=a*a*(a*a)) : ∃ k : Fin 4,x=quarticRootAt a i k := by
  have prod : (x*x-a*a)*(x*x+a*a)=0 := by grind
  rcases Field.of_mul_eq_zero prod with pos | neg
  · rcases sameSquare (AddCommGroup.sub_eq_zero_iff.mp pos) with h|h
    · exact ⟨0,h⟩
    · exact ⟨2,h⟩
  · have second : x*x=(i*a)*(i*a) := by grind
    rcases sameSquare second with h|h
    · exact ⟨1,h⟩
    · exact ⟨3,h⟩

theorem nextRoot4 {F : Type} [Field F] (a i : F) (imag : i*i= -1) (k : Fin 4) :
    quarticRootAt a i (k+1)=i*quarticRootAt a i k := by
  match k with
  | ⟨0,_⟩ => rfl
  | ⟨1,_⟩ => change -a=i*(i*a); grind
  | ⟨2,_⟩ => change -(i*a)=i*(-a); grind
  | ⟨3,_⟩ => change a=i*(-(i*a)); grind

theorem shiftedRoot {F : Type} [Field F] (a i : F) (imag : i*i= -1) (k : Fin 4) (e : Bool) :
    quarticRootAt a i (k+dSign e 1)=(if e then -i else i)*quarticRootAt a i k := by
  cases e
  · exact nextRoot4 a i imag k
  · have back := nextRoot4 a i imag (k + -1)
    have eq : k + -1 + 1 = k := (by decide : ∀ k : Fin 4,k + -1 + 1=k) k
    rw [eq] at back
    change quarticRootAt a i (k + -1)=(-i)*quarticRootAt a i k
    grind

theorem actOnFour {F : Type} [Field F] (f : RingIso F F) (a i : F) (imag : i*i= -1)
    (k : Fin 4) (e : Bool) (ha : f.toFun a=quarticRootAt a i k)
    (hi : f.toFun i=(if e then -i else i)) (j : Fin 4) :
    f.toFun (quarticRootAt a i j)=quarticRootAt a i (dAct (k,e) j) := by
  have start : f.toFun (quarticRootAt a i 0)=quarticRootAt a i (dAct (k,e) 0) := by
    change f.toFun a=quarticRootAt a i (k+dSign e 0)
    rw [dSignZero,Fin.add_zero]
    exact ha
  have next (p : Fin 4) (h : f.toFun (quarticRootAt a i p)=quarticRootAt a i (dAct (k,e) p)) :
      f.toFun (quarticRootAt a i (p+1))=quarticRootAt a i (dAct (k,e) (p+1)) := by
    have step : dAct (k,e) (p+1)=dAct (k,e) p+dSign e 1 := by
      change k+dSign e (p+1)=(k+dSign e p)+dSign e 1
      rw [dSignAdd,dAddAssoc]
    rw [nextRoot4 a i imag p,f.map_mul,hi,h,step,shiftedRoot a i imag]
  match j with
  | ⟨0,_⟩ => exact start
  | ⟨1,_⟩ => exact next 0 start
  | ⟨2,_⟩ => exact next 1 (next 0 start)
  | ⟨3,_⟩ => exact next 2 (next 1 (next 0 start))

def dihedralEight : ElementList (Dih 4) where
  items := [(0,false),(1,false),(2,false),(3,false),(0,true),(1,true),(2,true),(3,true)]
  distinct := by decide
  covers := fun ⟨k,s⟩ => (by decide : ∀ k : Fin 4, ∀ s : Bool,(k,s)∈[(0,false),(1,false),(2,false),(3,false),(0,true),(1,true),(2,true),(3,true)]) k s
theorem fullDihedralImage {G : Type} (all : ElementList G) (degree : all.items.length=8)
    (label : G → Dih 4) (faithful : Function.Injective label) : Function.Surjective label := by
  intro d
  have fresh := injectiveImageDistinct label faithful all.distinct
  have count : (all.items.map label).length=dihedralEight.items.length := (List.length_map label).trans degree
  obtain ⟨g,h,hit⟩ := List.mem_map.mp (cannotAddMissing dihedralEight _ fresh count d)
  exact ⟨g,hit⟩

open Lean.Grind
theorem actionFaithfulSquare {x y : Dih 4} (h : ∀ j,dAct x j=dAct y j) : x=y := by
  obtain ⟨u,s⟩ := x
  obtain ⟨v,t⟩ := y
  exact (by decide : ∀ u v : Fin 4, ∀ s t : Bool,(∀ j,dAct (u,s) j=dAct (v,t) j) → (u,s)=(v,t)) u v s t h
theorem actionComposeSquare (x y : Dih 4) (j : Fin 4) : dAct (dMul x y) j=dAct x (dAct y j) := by
  unfold dAct dMul
  rw [dSignAdd,dSignCompose,dAddAssoc]

structure QuarticSymmetries (G E : Type) [Group G] [Field E] (a i : E) where
  move (g : G) : RingIso E E
  imageFourth (g : G) : (move g).toFun a*(move g).toFun a*((move g).toFun a*(move g).toFun a)=a*a*(a*a)
  imageSquare (g : G) : (move g).toFun i*(move g).toFun i=i*i
  compose (g h : G) (x : E) : (move (g*h)).toFun x=(move g).toFun ((move h).toFun x)
  determined {g h : G} : (∀ j,(move g).toFun (quarticRootAt a i j)=(move h).toFun (quarticRootAt a i j)) → g=h`;

export const quarticBijection = `theorem quarticGroupIso {G E : Type} [Group G] [Field E] (a i : E) (imag : i*i= -1)
    (data : QuarticSymmetries G E a i) (roots : Function.Injective (quarticRootAt a i))
    (table : ElementList G) (degree : table.items.length=8) :
    ∃ f : G → Dih 4, Function.Injective f ∧ Function.Surjective f ∧ ∀ x y,f (x*y)=dMul (f x) (f y) := by
  classical
  let f := fun g=>Classical.choose (encodeQuartic a i imag data g)
  have action g := Classical.choose_spec (encodeQuartic a i imag data g)
  have inj : Function.Injective f := by
    intro g h same
    apply data.determined
    intro j
    exact (action g j).trans ((congrArg (fun d=>quarticRootAt a i (dAct d j)) same).trans (action h j).symm)
  refine ⟨f,inj,fullDihedralImage table degree f inj,?_⟩
  intro g h
  apply actionFaithfulSquare
  intro j
  apply roots
  rw [actionComposeSquare]
  exact (action (g*h) j).symm.trans ((data.compose g h _).trans ((congrArg (data.move g).toFun (action h j)).trans (action g _)))`;

export const permutationGeneration = `def flip5 (a b z : Fin 5) : Fin 5 := if z=a then b else if z=b then a else z
def rotate5 (k z : Fin 5) : Fin 5 := z+k
structure PermutationFamily where
  has : (Fin 5 → Fin 5) → Prop
  id : has (fun z=>z)
  comp {f g} : has f → has g → has (fun x => f (g x))

theorem flipTwice (a b x : Fin 5) : flip5 a b (flip5 a b x)=x :=
  (by decide : ∀ a b x : Fin 5, flip5 a b (flip5 a b x)=x) a b x

theorem rotateFlip (a b k : Fin 5) : (fun x=>rotate5 k (flip5 a b (rotate5 (-k) x)))=flip5 (a+k) (b+k) := by
  funext x
  exact (by decide : ∀ a b k x : Fin 5, rotate5 k (flip5 a b (rotate5 (-k) x))=flip5 (a+k) (b+k) x) a b k x

theorem rotateAll (H : PermutationFamily) (once : H.has (rotate5 1)) (k : Fin 5) : H.has (rotate5 k) := by
  have extend (i : Fin 5) (hi : H.has (rotate5 i)) : H.has (rotate5 (i+1)) := by
    have h := H.comp once hi
    have eq : (fun x => rotate5 1 (rotate5 i x))=rotate5 (i+1) :=
      funext fun x => (by decide : ∀ x i : Fin 5,rotate5 1 (rotate5 i x)=rotate5 (i+1) x) x i
    exact eq ▸ h
  match k with
  | ⟨0,_⟩ => exact (show rotate5 0=(fun z=>z) from funext Fin.add_zero).symm ▸ H.id
  | ⟨1,_⟩ => exact once
  | ⟨2,_⟩ => exact extend 1 once
  | ⟨3,_⟩ => exact extend 2 (extend 1 once)
  | ⟨4,_⟩ => exact extend 3 (extend 2 (extend 1 once))

theorem everyEdge (H : PermutationFamily) {a b : Fin 5} (once : H.has (rotate5 1))
    (edge : H.has (flip5 a b)) (u : Fin 5) : H.has (flip5 u (u+(b-a))) := by
  let k := u-a
  have h := H.comp (rotateAll H once k) (H.comp edge (rotateAll H once (-k)))
  change H.has (fun z=>rotate5 k (flip5 a b (rotate5 (-k) z))) at h
  rw [rotateFlip] at h
  have p : a+k=u ∧ b+k=u+(b-a) := (by decide : ∀ a b u : Fin 5, a+(u-a)=u ∧ b+(u-a)=u+(b-a)) a b u
  rw [p.1,p.2] at h
  exact h

theorem linkSwaps (H : PermutationFamily) (u v w : Fin 5)
    (uv : H.has (flip5 u v)) (vw : H.has (flip5 v w)) : H.has (flip5 u w) := by
  by_cases eq : u=w
  · subst w
    have same : flip5 u u=(fun z=>z) := funext fun z => by simp [flip5]; split <;> simp_all
    rw [same]; exact H.id
  by_cases first : u=v
  · exact first ▸ vw
  by_cases last : v=w
  · exact last ▸ uv
  have composed := H.comp uv (H.comp vw uv)
  have same : (fun x=> flip5 u v (flip5 v w (flip5 u v x)))=flip5 u w :=
    funext fun x => (by decide : ∀ u v w x : Fin 5,u≠v → v≠w → u≠w →
      flip5 u v (flip5 v w (flip5 u v x))=flip5 u w x) u v w x first last eq
  exact same ▸ composed

theorem fiveCycleAndSwap (H : PermutationFamily) {a b : Fin 5} (apart : a≠b)
    (cycle : H.has (rotate5 1)) (swap : H.has (flip5 a b)) (u v : Fin 5) : H.has (flip5 u v) := by
  let stride:=b-a
  let walk : Nat → Fin 5 := fun n => u + (Fin.ofNat 5 n)*stride
  have start : walk 0=u := (by decide : ∀ u k : Fin 5,u+0*k=u) u stride
  have step n : walk (n+1)=walk n+stride := by
    change u+(Fin.ofNat 5 (n+1))*stride=(u+(Fin.ofNat 5 n)*stride)+stride
    have red : Fin.ofNat 5 (n+1)=Fin.ofNat 5 n+1 := Fin.ext ((Nat.mod_add_mod n 5 1).symm)
    rw [red]
    exact (by decide : ∀ u n k : Fin 5,u+(n+1)*k=(u+n*k)+k) u _ stride
  have reach (n : Nat) : H.has (flip5 u (walk n)) := by
    induction n with
    | zero =>
      rw [start]
      have same : flip5 u u=(fun z=>z) := funext fun z => by by_cases h:z=u <;> simp [flip5,h]
      exact same.symm ▸ H.id
    | succ n ih => rw [step]; exact linkSwaps H u (walk n) _ ih (everyEdge H cycle swap (walk n))
  obtain ⟨k,hk⟩ := (by decide : ∀ a b u v : Fin 5,a≠b → ∃ k : Fin 5,u+k*(b-a)=v) a b u v apart
  have hit : walk k.val=v := by change u+Fin.ofNat 5 k.val*stride=v; rw [show Fin.ofNat 5 k.val=k from Fin.ext (Nat.mod_eq_of_lt k.isLt)]; exact hk
  exact hit ▸ reach k.val

def AllPermutations (H : PermutationFamily) : Prop := ∀ f : Fin 5 → Fin 5, Function.Injective f → H.has f

theorem allFromTranspositions (H : PermutationFamily) (all : ∀ a b,H.has (flip5 a b)) : AllPermutations H := by
  have sort (xs : List (Fin 5)) (f : Fin 5 → Fin 5) (inj : Function.Injective f)
      (fixed : ∀ j,j∉xs → f j=j) : H.has f := by
    induction xs generalizing f with
    | nil => have eq := funext fun j=>fixed j (List.not_mem_nil); exact eq ▸ H.id
    | cons a xs ih =>
      by_cases dup : a∈xs
      · exact ih f inj (fun j h => fixed j fun mem => (List.mem_cons.mp mem).elim (fun eq=>h (eq ▸ dup)) h)
      let g := fun j=>flip5 a (f a) (f j)
      have gi : Function.Injective g := fun {p q} h => inj ((flipTwice a (f a) (f p)).symm.trans ((congrArg (flip5 a (f a)) h).trans (flipTwice a (f a) (f q))))
      have sorted := ih g gi (by
        intro j old
        by_cases hit : j=a
        · subst j; simp [g,flip5]
        · have val := fixed j fun mem => (List.mem_cons.mp mem).elim hit old
          have other : j≠f a := fun eq=>hit (inj (val.trans eq))
          simp [g,val,flip5,hit,other])
      have done := H.comp (all a (f a)) sorted
      have cancel : (fun j=>flip5 a (f a) (g j))=f := funext fun j => flipTwice a (f a) (f j)
      exact cancel ▸ done
  exact fun f h => sort (List.finRange 5) f h (fun j hj=>False.elim (hj (List.mem_finRange j)))`;

export const commutatorsFive = `def inversions5 (f : Fin 5 → Fin 5) : Nat :=
  ((List.finRange 5).flatMap (fun i => (List.finRange 5).filter (fun j => decide (i<j ∧ f j<f i)))).length
def EvenPerm (f : Fin 5 → Fin 5) : Prop := Function.Injective f ∧ inversions5 f % 2=0
def reverse5 (f : Fin 5 → Fin 5) (z : Fin 5) : Fin 5 :=
  ((List.finRange 5).find? (fun x=>decide (f x=z))).getD z
def comm5 (a b : Fin 5 → Fin 5) (z : Fin 5) : Fin 5 := a (b (reverse5 a (reverse5 b z)))

inductive Derived (S : (Fin 5 → Fin 5) → Prop) : (Fin 5 → Fin 5) → Prop where
  | identity : Derived S (fun j=>j)
  | comm {a b} : S a → S b → Derived S (comm5 a b)
  | multiply {a b} : Derived S a → Derived S b → Derived S (fun j=>a (b j))
  | inverse {a} : Derived S a → Derived S (reverse5 a)

def derivedStage (S : (Fin 5 → Fin 5) → Prop) : Nat → (Fin 5 → Fin 5) → Prop
  | 0 => S
  | n+1 => Derived (derivedStage S n)
def Solvable5 (H : PermutationFamily) := ∃ n,∀ f,derivedStage H.has n f → ∀ x,f x=x
def NormalInAlternating (N : (Fin 5 → Fin 5) → Prop) : Prop :=
  N (fun x=>x) ∧ (∀ f,N f → EvenPerm f) ∧ (∀ f g,N f → N g → N (fun x=>f (g x))) ∧
    (∀ f,N f → N (reverse5 f)) ∧ (∀ f g,EvenPerm f → N g → N (fun x=>f (g (reverse5 f x))))
def SimpleAlternatingFive : Prop := ∀ N, NormalInAlternating N →
  (∀ f,N f → ∀ x,f x=x) ∨ (∀ f,EvenPerm f → N f)

def firstThree : Fin 5 → Fin 5 := fun x=>flip5 0 1 (flip5 1 2 x)
def lastThree : Fin 5 → Fin 5 := fun x=>flip5 2 3 (flip5 3 4 x)
theorem firstEven : EvenPerm firstThree := by
  constructor
  · intro a b
    exact (by decide : ∀ a b : Fin 5,firstThree a=firstThree b → a=b) a b
  · decide
theorem lastEven : EvenPerm lastThree := by
  constructor
  · intro a b
    exact (by decide : ∀ a b : Fin 5,lastThree a=lastThree b → a=b) a b
  · decide
theorem commMoves : ∃ x,comm5 firstThree lastThree x≠x := by decide
theorem firstMoves : ∃ x,firstThree x≠x := by decide

theorem derivedMonotone {S T : (Fin 5 → Fin 5) → Prop} (inc : ∀ f,S f → T f)
    {f} (proof : Derived S f) : Derived T f := by
  induction proof with
  | identity => exact .identity
  | comm ha hb => exact .comm (inc _ ha) (inc _ hb)
  | multiply _ _ a b => exact .multiply a b
  | inverse _ a => exact .inverse a`;

export const derivedPersistence = `theorem survives (H : PermutationFamily) (full : AllPermutations H)
    (perfect : ∀ f,EvenPerm f → Derived EvenPerm f) (n : Nat) : ∀ f,EvenPerm f → derivedStage H.has n f := by
  induction n with
  | zero => exact fun f hf=>full f hf.1
  | succ n ih => exact fun f hf=>derivedMonotone ih (perfect f hf)`;

export const quinticPolynomial = `def quinticInt : DenseNonzero Int := .next 2 (.next (-4) (.next 0 (.next 0 (.next 0 (.constant 1 (by decide))))))
def quinticRat := toRationalPolynomial quinticInt
def atQuint (x : Int) := x^5-4*x+2
theorem quintTest : EisensteinAt 2 quinticInt := by
  refine ⟨twoPrime,by decide,?_,by decide⟩
  intro i hi
  change i<5 at hi
  match i with
  | 0 | 1 | 2 | 3 | 4 => decide
  | k+5 => omega
abbrev IntervalSigns := atQuint (-2)<0 ∧ 0<atQuint (-1) ∧ 0<atQuint 0 ∧ atQuint 1<0 ∧ 0<atQuint 2
theorem countedIntervals : IntervalSigns := by decide`;

export const radicalExtensions = `def identityEmbedding (K : FieldModel) : RingEmbedding K.values K.values where
  toFun x := x
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_one := rfl
  injective := fun {_ _} h => h
structure RootStep (K E : FieldModel) where
  embed : RingEmbedding K.values E.values
  root : E.values
  exponent : Nat
  positive : 0<exponent
  powerInBase : ∃ c,root^exponent=embed.toFun c
  generated : GeneratedBy embed (fun x=>x=root)

inductive RadicalTower (K : FieldModel) : FieldModel → Type 1 where
  | start : RadicalTower K K
  | next {M E : FieldModel} : RadicalTower K M → RootStep M E → RadicalTower K E

def RadicalTower.inclusion {K E : FieldModel} : RadicalTower K E → RingEmbedding K.values E.values
  | .start => identityEmbedding K
  | .next t s => chainEmbedding t.inclusion s.embed

def productOfLinear {K : Type} [Field K] : List K → List K
  | [] => [1]
  | x::xs => times [-x,1] (productOfLinear xs)

def SolvableByRadicals (p : DenseNonzero Rat) : Prop := ∃ (E : FieldModel) (t : RadicalTower rationalBase E)
    (roots : List E.values), (denseCoefficients p).map t.inclusion.toFun =
      scale (t.inclusion.toFun (p.coeff p.degree)) (productOfLinear roots)

structure QuinticPermutationRules (H : PermutationFamily) where
  positive : Nat
  negative : Nat
  intervals : IntervalSigns → 2 ≤ positive ∧ 1 ≤ negative
  descartes : positive ≤ 2 ∧ negative ≤ 1
  conjugation : positive+negative=3 → ∃ a b : Fin 5,a≠b ∧ H.has (flip5 a b)
  primeDegreeCycle : Irreducible quinticRat → H.has (rotate5 1)
  radicals : SolvableByRadicals quinticRat ↔ Solvable5 H`;
