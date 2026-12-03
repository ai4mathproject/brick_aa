export const idealDefinitions = `class CommProduct (R : Type) [RingLaws R] : Prop where
  comm (a b : R) : a*b=b*a

instance : CommProduct Int := ⟨Int.mul_comm⟩
instance {R : Type} [RingLaws R] [CommProduct R] (I : Ideal R) :
    CommProduct (FactorRing I) where
  comm x y := fromRepresentativePairs I (P:=fun x y => x*y=y*x) x y fun a b =>
    congrArg (classOf I) (CommProduct.comm a b)

def LiesIn {R : Type} [RingLaws R] (I J : Ideal R) : Prop := ∀ x, I.mem x → J.mem x
def ProperIdeal {R : Type} [RingLaws R] [RingWithOne R] (I : Ideal R) : Prop := ¬I.mem 1
def PrimeIdeal {R : Type} [RingLaws R] [RingWithOne R] (I : Ideal R) : Prop :=
  ProperIdeal I ∧ ∀ a b, I.mem (a*b) → I.mem a ∨ I.mem b
def MaximalIdeal {R : Type} [RingLaws R] [RingWithOne R] (I : Ideal R) : Prop :=
  ProperIdeal I ∧ ∀ J, LiesIn I J → ProperIdeal J → LiesIn J I
def HasDomainLaws (R : Type) [RingLaws R] [RingWithOne R] [CommProduct R] : Prop :=
  (1:R)≠0 ∧ ∀ a b : R, a*b=0 → a=0 ∨ b=0
def HasFieldLaws (R : Type) [RingLaws R] [RingWithOne R] [CommProduct R] : Prop :=
  (1:R)≠0 ∧ ∀ a : R, a≠0 → ∃ r : R, r*a=1

def enlargeIdeal {R : Type} [RingLaws R] [RingWithOne R] [CommProduct R]
    (I : Ideal R) (a : R) : Ideal R where
  mem y := ∃ i r : R, I.mem i ∧ y=i+r*a
  zero := ⟨0,0,I.zero,by rw [ringZeroMul,RingLaws.zero_add]⟩
  add {x y} hx hy := by
    obtain ⟨i,r,hi,rfl⟩ := hx
    obtain ⟨j,s,hj,rfl⟩ := hy
    exact ⟨i+j,r+s,I.add hi hj,by rw [RingLaws.add_mul,shuffledSum i (r*a) j (s*a)]⟩
  neg {x} hx := by
    obtain ⟨i,r,hi,rfl⟩ := hx
    exact ⟨-i,-r,I.neg hi,by rw [negativeSum,CommProduct.comm (-r) a,ringMulNeg,CommProduct.comm r a]⟩
  left c {x} hx := by
    obtain ⟨i,r,hi,rfl⟩ := hx
    exact ⟨c*i,c*r,I.left c hi,by rw [RingLaws.mul_add,RingLaws.mul_assoc]⟩
  right c {x} hx := by
    obtain ⟨i,r,hi,rfl⟩ := hx
    exact ⟨c*i,c*r,I.left c hi,by rw [CommProduct.comm (i+r*a) c,RingLaws.mul_add,RingLaws.mul_assoc]⟩

theorem enlargeContains {R : Type} [RingLaws R] [RingWithOne R] [CommProduct R]
    (I : Ideal R) (a : R) : LiesIn I (enlargeIdeal I a) := by
  intro x hx
  exact ⟨x,0,hx,by rw [ringZeroMul,ringAddZero]⟩

theorem enlargeHasGenerator {R : Type} [RingLaws R] [RingWithOne R] [CommProduct R]
    (I : Ideal R) (a : R) : (enlargeIdeal I a).mem a :=
  ⟨0,1,I.zero,by rw [RingWithOne.one_mul,RingLaws.zero_add]⟩

def principalIdeal {R : Type} [RingLaws R] [RingWithOne R] [CommProduct R] (d : R) : Ideal R where
  mem x := ∃ r, x=r*d
  zero := ⟨0,(ringZeroMul d).symm⟩
  add {a b} ha hb := by
    obtain ⟨r,rfl⟩ := ha
    obtain ⟨s,rfl⟩ := hb
    exact ⟨r+s,(RingLaws.add_mul r s d).symm⟩
  neg {a} ha := by
    obtain ⟨r,rfl⟩ := ha
    exact ⟨-r,by rw [CommProduct.comm (-r) d,ringMulNeg,CommProduct.comm d r]⟩
  left c {a} ha := by
    obtain ⟨r,rfl⟩ := ha
    exact ⟨c*r,(RingLaws.mul_assoc c r d).symm⟩
  right c {a} ha := by
    obtain ⟨r,rfl⟩ := ha
    exact ⟨c*r,by rw [CommProduct.comm (r*d) c,RingLaws.mul_assoc]⟩

theorem generatorBelongs {R : Type} [RingLaws R] [RingWithOne R] [CommProduct R] (a : R) :
    (principalIdeal a).mem a := ⟨1,(RingWithOne.one_mul a).symm⟩

theorem bezoutOrMultiple {R : Type} [RingLaws R] [RingWithOne R] [CommProduct R]
    (d : R) (tests : ∀ x : R, (∃ t, x=t*d) ∨ ∃ r s, r*x+s*d=1)
    (J : Ideal R) (proper : ProperIdeal J) (hd : J.mem d) (x : R) :
    J.mem x ↔ (principalIdeal d).mem x := by
  constructor
  · intro hx
    rcases tests x with multiple | ⟨r,s,eq⟩
    · exact multiple
    · exact False.elim (proper (eq ▸ J.add (J.left r hx) (J.left s hd)))
  · rintro ⟨r,rfl⟩
    exact J.left r hd`;

export const twelveTests = `instance clockCommProduct (n : Nat) : CommProduct (Fin (n+1)) := ⟨Fin.mul_comm⟩

abbrev BezoutTest12 (d : Fin 12) := ∀ x : Fin 12,
  (∃ t : Fin 12, x=t*d) ∨ ∃ r s : Fin 12, r*x+s*d=1

theorem clockTwoTest : BezoutTest12 2 := by decide
theorem clockThreeTest : BezoutTest12 3 := by decide
theorem twoProper : ¬ ∃ r : Fin 12, 1=r*2 := by decide
theorem threeProper : ¬ ∃ r : Fin 12, 1=r*3 := by decide
theorem twoSplits : ∀ a b : Fin 12, (∃ r : Fin 12, a*b=r*2) →
    (∃ r : Fin 12, a=r*2) ∨ (∃ r : Fin 12, b=r*2) := by decide
theorem threeSplits : ∀ a b : Fin 12, (∃ r : Fin 12, a*b=r*3) →
    (∃ r : Fin 12, a=r*3) ∨ (∃ r : Fin 12, b=r*3) := by decide`;
