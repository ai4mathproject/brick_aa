export const scalarSums = `open Lean.Grind
def sumValues {K I : Type} [CommRing K] : List I → (I → K) → K
  | [],_ => 0
  | i::xs,f => f i + sumValues xs f
theorem sumValuesZero {K I : Type} [CommRing K] (xs : List I) : sumValues xs (fun _=>(0:K))=0 := by
  induction xs <;> simp [sumValues,Semiring.add_zero, *]
theorem sumValuesAdd {K I : Type} [CommRing K] (xs : List I) (f g : I→K) :
    sumValues xs (fun i=>f i+g i)=sumValues xs f+sumValues xs g := by
  induction xs <;> simp only [sumValues, *] <;> grind
theorem sumValuesScale {K I : Type} [CommRing K] (xs : List I) (c : K) (f : I→K) :
    sumValues xs (fun i=>c*f i)=c*sumValues xs f := by induction xs <;> simp [sumValues,Semiring.left_distrib,Semiring.mul_zero, *]
theorem sumValuesRight {K I : Type} [CommRing K] (xs : List I) (c : K) (f : I→K) :
    sumValues xs (fun i=>f i*c)=sumValues xs f*c := by induction xs <;> simp [sumValues,Semiring.right_distrib,Semiring.zero_mul, *]
theorem swapSums {K I J : Type} [CommRing K] (xs : List I) (ys : List J) (f : I → J → K) :
    sumValues xs (fun i=>sumValues ys (f i))=sumValues ys (fun j=>sumValues xs (fun i=>f i j)) := by
  induction xs with
  | nil => exact (sumValuesZero ys).symm
  | cons i xs ih =>
    change sumValues ys (f i)+_=sumValues ys (fun j=>f i j+_)
    rw [sumValuesAdd,ih]
theorem selectSummand {K I : Type} [CommRing K] [DecidableEq I] (xs : List I) (distinct : xs.Nodup) (i : I) (f : I → K) :
    sumValues xs (fun j=>if j=i then f j else 0)=(if i∈xs then f i else 0) := by
  induction xs with
  | nil => simp [sumValues]
  | cons j xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    simp only [sumValues,ih tail,List.mem_cons]
    by_cases eq:j=i
    · subst i; simp [absent,Semiring.add_zero]
    · simp [eq,Ne.symm eq,AddCommMonoid.zero_add]
def totalFin {K : Type} [CommRing K] {n : Nat} (f : Fin n → K) := sumValues (List.finRange n) f
theorem chooseFin {K : Type} [CommRing K] {n : Nat} (a : Fin n) (f : Fin n → K) :
    totalFin (fun j=>if j=a then f j else 0)=f a := by
  unfold totalFin
  rw [selectSummand _ (List.nodup_finRange n),if_pos (List.mem_finRange a)]`;

export const matrixTheory = `${scalarSums}

structure Mat (K : Type) (n : Nat) where
  entry : Fin n → Fin n → K
theorem matrixExt {K n} {A B : Mat K n} (equal : ∀ i j,A.entry i j=B.entry i j) : A=B := by
  cases A; cases B; congr; exact funext (fun i=>funext (equal i))
namespace Mat
def plus {K n} [CommRing K] (A B : Mat K n) : Mat K n := ⟨fun i j=>A.entry i j+B.entry i j⟩
def negative {K n} [CommRing K] (A : Mat K n) : Mat K n := ⟨fun i j=> -(A.entry i j)⟩
def times {K n} [CommRing K] (A B : Mat K n) : Mat K n := ⟨fun i j=>totalFin (fun k=>A.entry i k*B.entry k j)⟩
def diagonal {K n} [CommRing K] (c : K) : Mat K n := ⟨fun i j=>if i=j then c else 0⟩
def zeroMatrix (K : Type) [CommRing K] (n : Nat) : Mat K n := ⟨fun _ _=>0⟩
def basis {K n} [CommRing K] (i j : Fin n) : Mat K n := ⟨fun a b=>if a=i ∧ b=j then 1 else 0⟩
def scalarMul {K n} [CommRing K] (c : K) (A : Mat K n) : Mat K n := ⟨fun i j=>c*A.entry i j⟩
theorem timesAssoc {K n} [CommRing K] (A B C : Mat K n) : times (times A B) C=times A (times B C) := by
  apply matrixExt
  intro i j
  change sumValues _ (fun k=>sumValues _ (fun l=>A.entry i l*B.entry l k)*C.entry k j)=
    sumValues _ (fun l=>A.entry i l*sumValues _ (fun k=>B.entry l k*C.entry k j))
  simp only [←sumValuesRight,←sumValuesScale,Semiring.mul_assoc]
  exact swapSums _ _ _
theorem diagonalLeft {K n} [CommRing K] (c : K) (A : Mat K n) : times (diagonal c) A=scalarMul c A := by
  apply matrixExt
  intro i j
  change totalFin (fun k=>(if i=k then c else 0)*A.entry k j)=_
  have eq (k : Fin n) : (if i=k then c else 0)*A.entry k j=(if k=i then c*A.entry k j else 0) := by
    by_cases h:k=i <;> simp [h,Ne.symm,Semiring.zero_mul]
  simp only [eq]
  exact chooseFin i (fun k=>c*A.entry k j)
theorem diagonalRight {K n} [CommRing K] (c : K) (A : Mat K n) : times A (diagonal c)=scalarMul c A := by
  apply matrixExt
  intro i j
  change totalFin (fun k=>A.entry i k*(if k=j then c else 0))=_
  have eq (k : Fin n) : A.entry i k*(if k=j then c else 0)=(if k=j then c*A.entry i k else 0) := by
    by_cases h:k=j <;> simp [h,Semiring.mul_zero,CommSemiring.mul_comm c]
  simp only [eq]
  exact chooseFin j (fun k=>c*A.entry i k)
instance matrixRing (K : Type) [CommRing K] (n : Nat) : RingLaws (Mat K n) where
  add := plus
  neg := negative
  mul := times
  ofNat := zeroMatrix K n
  add_assoc a b c := matrixExt fun _ _=>Semiring.add_assoc ..
  add_comm a b := matrixExt fun _ _=>Semiring.add_comm ..
  zero_add a := matrixExt fun _ _=>AddCommMonoid.zero_add _
  neg_add a := matrixExt fun _ _=>AddCommGroup.neg_add_cancel _
  mul_assoc := timesAssoc
  mul_add a b c := by
    apply matrixExt; intro i j
    change sumValues _ (fun k=>a.entry i k*(b.entry k j+c.entry k j))=_+_
    simp only [Semiring.left_distrib,sumValuesAdd]; rfl
  add_mul a b c := by
    apply matrixExt; intro i j
    change sumValues _ (fun k=>(a.entry i k+b.entry i k)*c.entry k j)=_+_
    simp only [Semiring.right_distrib,sumValuesAdd]; rfl
instance matrixOne (K : Type) [CommRing K] (n : Nat) : RingWithOne (Mat K n) where
  ofNat := diagonal 1
  one_mul a := (diagonalLeft 1 a).trans (matrixExt fun _ _=>Semiring.one_mul _)
  mul_one a := (diagonalRight 1 a).trans (matrixExt fun _ _=>Semiring.one_mul _)

theorem basisLeft {K n} [CommRing K] (a b i j : Fin n) (A : Mat K n) :
    ((basis a b)*A).entry i j=if i=a then A.entry b j else 0 := by
  change totalFin (fun k=>(if i=a ∧ k=b then 1 else 0)*A.entry k j)=_
  by_cases h:i=a
  · subst i
    have eq (k : Fin n) : (if a=a ∧ k=b then 1 else 0)*A.entry k j=if k=b then A.entry k j else 0 := by
      by_cases e:k=b <;> simp [e,Semiring.one_mul,Semiring.zero_mul]
    exact ((congrArg totalFin (funext eq)).trans (chooseFin b (fun k=>A.entry k j))).trans (if_pos rfl).symm
  · simp [h,Semiring.zero_mul,totalFin,sumValuesZero]

theorem basisRight {K n} [CommRing K] (A : Mat K n) (a b i j : Fin n) :
    (A*basis a b).entry i j=if j=b then A.entry i a else 0 := by
  change totalFin (fun k=>A.entry i k*(if k=a ∧ j=b then 1 else 0))=_
  by_cases h:j=b
  · subst j
    have eq (k : Fin n) : A.entry i k*(if k=a ∧ b=b then 1 else 0)=if k=a then A.entry i k else 0 := by
      by_cases e:k=a <;> simp [e,Semiring.mul_one,Semiring.mul_zero]
    exact ((congrArg totalFin (funext eq)).trans (chooseFin a (fun k=>A.entry i k))).trans (if_pos rfl).symm
  · simp [h,Semiring.mul_zero,totalFin,sumValuesZero]

theorem matrixUnits {K n} [CommRing K] (a b c d : Fin n) :
    (basis a b : Mat K n)*basis c d=if b=c then basis a d else 0 := by
  apply matrixExt; intro i j
  rw [basisLeft]
  by_cases h:b=c <;> by_cases v:i=a <;> by_cases z:j=d <;> simp [h,v,z,basis] <;> rfl

def central {K n} [CommRing K] (A : Mat K n) := ∀ B:Mat K n,A*B=B*A
theorem scalarCentral {K n} [CommRing K] (c : K) : central (diagonal (n:=n) c) := fun B=>(diagonalLeft c B).trans (diagonalRight c B).symm

theorem commutingEntry {K n} [CommRing K] {A : Mat K n} (a b : Fin n) (eq : A*basis a b=basis a b*A)
    (i j : Fin n) : (if j=b then A.entry i a else 0)=(if i=a then A.entry b j else 0) :=
  (basisRight A a b i j).symm.trans ((congrArg (fun m:Mat K n=>m.entry i j) eq).trans (basisLeft a b i j A))

theorem scalarFromEntries {K : Type} [Field K] (A : Mat K 2) (lo : A.entry 1 0=0)
    (hi : A.entry 0 1=0) (same : A.entry 0 0=A.entry 1 1) : A=diagonal (A.entry 0 0) := by
  apply matrixExt
  intro i j
  match i,j with
  | ⟨0,_⟩,⟨0,_⟩ => rfl
  | ⟨0,_⟩,⟨1,_⟩ => exact hi
  | ⟨1,_⟩,⟨0,_⟩ => exact lo
  | ⟨1,_⟩,⟨1,_⟩ => exact same.symm
end Mat`;

export const oneSidedMatrices = `open Lean.Grind
def firstColumns {K : Type} [Field K] (A : Mat K 2) := ∃ B : Mat K 2,A=B*Mat.basis 0 0

theorem columnCriterion {K : Type} [Field K] (A : Mat K 2) : firstColumns A ↔ ∀ i,A.entry i 1=0 := by
  constructor
  · rintro ⟨B,rfl⟩ i
    exact Mat.basisRight B 0 0 i 1
  · intro zero
    use A
    apply matrixExt
    intro i j
    rw [Mat.basisRight]
    match j with
    | ⟨0,_⟩ => rfl
    | ⟨1,_⟩ => exact zero i
theorem columnLeft {K : Type} [Field K] {A : Mat K 2} (B : Mat K 2) (h : firstColumns A) : firstColumns (B*A) := by
  obtain ⟨C,rfl⟩ := h
  exact ⟨B*C,(RingLaws.mul_assoc ..).symm⟩
theorem columnAdd {K : Type} [Field K] {A B : Mat K 2} (a : firstColumns A) (b : firstColumns B) : firstColumns (A+B) := by
  obtain ⟨C,rfl⟩ := a
  obtain ⟨D,rfl⟩ := b
  exact ⟨C+D,(RingLaws.add_mul ..).symm⟩
theorem outsideColumn {K : Type} [Field K] : ¬firstColumns (Mat.basis 0 1 : Mat K 2) := by
  intro h
  have zero := (columnCriterion _).mp h 0
  exact Field.zero_ne_one zero.symm
theorem rightProductUnit {K : Type} [Field K] : (Mat.basis 0 0 : Mat K 2)*Mat.basis 0 1=Mat.basis 0 1 :=
  (Mat.matrixUnits 0 0 0 1).trans (if_pos rfl)`;

export const matrixTranspose = `def transpose {K n} (A : Mat K n) : Mat K n := ⟨fun i j=>A.entry j i⟩`;
