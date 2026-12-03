export const schurModules = `open Lean.Grind
def SimpleModule (R M : Type) [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M] :=
  (∃ v : M,v≠0) ∧ ∀ S : Submodule R M,(∀ x,S.mem x → x=0) ∨ (∀ x,S.mem x)

theorem linearNeg {R M N : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] (f : LinearMap R M N) (x : M) : f.run (-x)= -(f.run x) := by
  apply additiveCancel (a:=f.run x)
  rw [←f.add,additiveRightNeg,mapZeroLinear,additiveRightNeg]

def linearKernel {R M N : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] (f : LinearMap R M N) : Submodule R M where
  mem x := f.run x=0
  zero := mapZeroLinear f
  add {x y} hx hy := by rw [f.add,hx,hy,AdditiveGroup.zero_add]
  neg {x} hx := by rw [linearNeg,hx]; have h := AdditiveGroup.neg_add (0:N); rw [additiveRightZero] at h; exact h
  scalar r {x} hx := by rw [f.scalar,hx,moduleZeroScalarValue]

def linearImage {R M N : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] (f : LinearMap R M N) : Submodule R N where
  mem y := ∃ x,f.run x=y
  zero := ⟨0,mapZeroLinear _⟩
  add := fun ⟨x,h⟩ ⟨y,k⟩=>⟨x+y,(f.add x y).trans (by rw [h,k])⟩
  neg := fun ⟨x,h⟩=>⟨-x,(linearNeg f x).trans (congrArg Neg.neg h)⟩
  scalar r {_} := fun ⟨x,h⟩=>⟨r • x,(f.scalar r x).trans (congrArg (fun z=>r • z) h)⟩

theorem trivialKernelInjects {R M N : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] (f : LinearMap R M N) (trivial : ∀ x,(linearKernel f).mem x → x=0) : Function.Injective f.run := by
  intro x y eq
  have ker : (linearKernel f).mem (x + -y) := by
    change f.run (x + -y)=0
    rw [f.add,linearNeg,eq,additiveRightNeg]
  have zero := congrArg (fun z=>z+y) (trivial _ ker)
  simpa only [AdditiveGroup.assoc,AdditiveGroup.neg_add,additiveRightZero,AdditiveGroup.zero_add] using zero`;

export const inverseLinear = `noncomputable def linearInverse {R M N : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] (f : LinearMap R M N) (inj : Function.Injective f.run) (surj : Function.Surjective f.run) : LinearMap R N M where
  run y := Classical.choose (surj y)
  add x y := inj ((Classical.choose_spec (surj (x+y))).trans ((f.add _ _).trans (by rw [Classical.choose_spec (surj x),Classical.choose_spec (surj y)])).symm)
  scalar r x := inj ((Classical.choose_spec (surj (r • x))).trans ((f.scalar _ _).trans (by rw [Classical.choose_spec (surj x)])).symm)
theorem inverseReturns {R M N : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] (f : LinearMap R M N) (i : Function.Injective f.run) (s : Function.Surjective f.run) :
    (∀ x,(linearInverse f i s).run (f.run x)=x) ∧ (∀ y,f.run ((linearInverse f i s).run y)=y) :=
  ⟨fun x=>i (Classical.choose_spec (s (f.run x))),fun y=>Classical.choose_spec (s y)⟩`;

export const simpleMatrixIdeals = `namespace Mat
theorem sandwich {K n} [Field K] (A : Mat K n) (r i j s : Fin n) :
    (basis r i*A)*basis j s = scalarMul (A.entry i j) (basis r s) := by
  apply matrixExt;intro a b
  rw [basisRight,basisLeft]
  by_cases h:a=r <;> by_cases k:b=s <;> simp [h,k,scalarMul,basis,Semiring.mul_zero,Semiring.mul_one]

theorem unscale {K n} [Field K] {c : K} (nz : c≠0) (B : Mat K n) :
    diagonal c⁻¹*scalarMul c B=B := by
  change times (diagonal c⁻¹) (scalarMul c B)=B
  rw [diagonalLeft]
  apply matrixExt;intro a b
  change c⁻¹*(c*B.entry a b)=B.entry a b
  rw [←Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.one_mul]

def finiteSum {K n} [Field K] (f : Fin n → Mat K n) : List (Fin n) → Mat K n
  | [] => 0
  | i::xs => f i+finiteSum f xs
theorem entriesSum {K n} [Field K] (f : Fin n → Mat K n) (xs : List (Fin n)) (i j : Fin n) :
    (finiteSum f xs).entry i j=sumValues xs (fun k=>(f k).entry i j) := by
  induction xs with
  | nil => rfl
  | cons k l ih => exact congrArg (fun z=>(f k).entry i j+z) ih

theorem diagonalSum (K : Type) [Field K] (n : Nat) :
    finiteSum (fun i=>basis i i) (List.finRange n)=(1:Mat K n) := by
  apply matrixExt;intro i j
  rw [entriesSum]
  by_cases h:i=j
  · subst j
    have same (k : Fin n) : (basis k k : Mat K n).entry i i=(if k=i then (1:K) else 0) := by
      by_cases z:k=i <;> simp [basis,z,Ne.symm]
    simp only [same]
    exact (chooseFin i (fun _=>(1:K))).trans (if_pos rfl).symm
  · have same (k : Fin n) : (basis k k : Mat K n).entry i j=0 :=
      if_neg (fun ⟨a,b⟩=>h (a.trans b.symm))
    simp only [same]
    exact (sumValuesZero _).trans (if_neg h).symm

theorem idealFiniteSum {K n} [Field K] (J : Ideal (Mat K n)) (f : Fin n → Mat K n) (xs : List (Fin n))
    (all : ∀ i,J.mem (f i)) : J.mem (finiteSum f xs) := by
  induction xs with
  | nil => exact J.zero
  | cons i xs ih => exact J.add (all i) ih

def SimpleRing (R : Type) [RingLaws R] [RingWithOne R] :=
  (1:R)≠0 ∧ ∀ J : Ideal R,(∀ x,J.mem x → x=0) ∨ ∀ x,J.mem x
theorem nonzeroEntry {K n} [Field K] (A : Mat K n) (nz : A≠0) : ∃i j,A.entry i j≠0 := by
  classical
  apply Classical.byContradiction
  intro absent
  apply nz
  apply matrixExt
  intro i j
  exact Classical.byContradiction (fun h=>absent ⟨i,j,h⟩)

end Mat`;

export const simpleMatrixRing = `namespace Mat
theorem matricesSimple {K : Type} [Field K] {n : Nat} (pos : 0<n) : SimpleRing (Mat K n) := by
  constructor
  · intro eq
    exact Field.zero_ne_one (congrArg (fun B:Mat K n=>B.entry ⟨0,pos⟩ ⟨0,pos⟩) eq).symm
  intro J
  classical
  by_cases nz : ∃ A,J.mem A ∧ A≠0
  · right
    obtain ⟨A,member,active⟩ := nz
    obtain ⟨i,j,entry⟩ := nonzeroEntry A active
    have one := idealFiniteSum J (fun r=>basis r r) (List.finRange n) (fun r=>extractMatrixUnit J A member i j r r entry)
    rw [diagonalSum] at one
    exact fun x => (RingWithOne.mul_one x) ▸ J.left x one
  · left
    exact fun x hx=>Classical.byContradiction (fun h=>nz ⟨x,hx,h⟩)

end Mat`;

export const matrixNonunits = `namespace Mat
theorem nilpotentNonunit {R : Type} [RingLaws R] [RingWithOne R] (a : R) (nz : a≠0) (sq : a*a=0) : ¬TwoSidedUnit a := by
  rintro ⟨b,ab,ba⟩
  have eq := RingLaws.mul_assoc a a b
  rw [sq,ringZeroMul,ab,RingWithOne.mul_one] at eq
  exact nz eq.symm
theorem elementaryNonunit {K : Type} [Field K] {n : Nat} (two : 2≤n) :
    ∃ A : Mat K n,A≠0 ∧ ¬TwoSidedUnit A := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have apart : j≠i := fun h=> by have e:=congrArg Fin.val h; change 1=0 at e; contradiction
  have nz : (basis i j : Mat K n)≠0 := by
    intro eq
    exact Field.zero_ne_one (congrArg (fun B:Mat K n=>B.entry i j) eq).symm
  exact ⟨basis i j,nz,nilpotentNonunit _ nz ((matrixUnits ..).trans (if_neg apart))⟩
end Mat`;

export const columns = `open Lean.Grind
def applyMatrix {K n} [Field K] (A : Mat K n) (v : Fin n → K) (i : Fin n) := totalFin (fun j=>A.entry i j*v j)
theorem applyComposite {K n} [Field K] (a b : Mat K n) (x : Fin n → K) : applyMatrix (a*b) x=applyMatrix a (applyMatrix b x) := by
  funext i
  change sumValues _ (fun k=>sumValues _ (fun l=>a.entry i l*b.entry l k)*x k)=
    sumValues _ (fun l=>a.entry i l*sumValues _ (fun k=>b.entry l k*x k))
  simp only [←sumValuesRight,←sumValuesScale,Semiring.mul_assoc]
  exact swapSums _ _ _

instance columnAction {K n} [Field K] : LeftModule (Mat K n) (Fin n → K) where
  smul := applyMatrix
  one_smul v := by
    funext i
    change totalFin (fun j=>(if i=j then 1 else 0)*v j)=v i
    have eq (j:Fin n) : (if i=j then 1 else 0)*v j=if j=i then v j else 0 := by
      by_cases h:j=i <;> simp [h,Ne.symm,Semiring.one_mul,Semiring.zero_mul]
    exact (congrArg totalFin (funext eq)).trans (chooseFin i v)
  mul_smul := applyComposite
  add_smul a b v := by funext i; change sumValues _ (fun j=>(a.entry i j+b.entry i j)*v j)=_+_;simp only [Semiring.right_distrib,sumValuesAdd];rfl
  smul_add a v w := by funext i; change sumValues _ (fun j=>a.entry i j*(v j+w j))=_+_;simp only [Semiring.left_distrib,sumValuesAdd];rfl

def sendColumn {K n} [Field K] (v w : Fin n → K) (j : Fin n) : Mat K n :=
  ⟨fun i k => if k=j then w i*(v j)⁻¹ else 0⟩
theorem columnHits {K n} [Field K] (v w : Fin n → K) (j : Fin n) (nz : v j≠0) :
    applyMatrix (sendColumn v w j) v=w := by
  funext i
  change totalFin (fun k=>(if k=j then w i*(v j)⁻¹ else 0)*v k)=w i
  have eq (k : Fin n) : (if k=j then w i*(v j)⁻¹ else 0)*v k=if k=j then w i else 0 := by
    by_cases h:k=j <;> simp [h,Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.mul_one,Semiring.zero_mul]
  exact (congrArg totalFin (funext eq)).trans (chooseFin j (fun _=>w i))

theorem nonzeroComponent {K n} [Field K] (v : Fin n → K) (nz : v≠0) : ∃ j,v j≠0 := by
  apply Classical.byContradiction
  intro absent
  apply nz
  funext i
  exact Classical.byContradiction (fun h=>absent ⟨i,h⟩)`;
