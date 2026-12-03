// Multiplicative identity and commutativity are introduced separately.
export const ringLaws = `class RingLaws (R : Type) extends Add R, Neg R, Mul R, OfNat R 0 where
  add_assoc (a b c : R) : (a+b)+c = a+(b+c)
  add_comm (a b : R) : a+b = b+a
  zero_add (a : R) : 0+a = a
  neg_add (a : R) : -a+a = 0
  mul_assoc (a b c : R) : (a*b)*c = a*(b*c)
  mul_add (a b c : R) : a*(b+c) = a*b+a*c
  add_mul (a b c : R) : (a+b)*c = a*c+b*c

class RingWithOne (R : Type) [RingLaws R] extends OfNat R 1 where
  one_mul (a : R) : 1*a = a
  mul_one (a : R) : a*1 = a

theorem ringAddZero {R : Type} [RingLaws R] (a : R) : a+0=a := by
  rw [RingLaws.add_comm, RingLaws.zero_add]

theorem ringAddNeg {R : Type} [RingLaws R] (a : R) : a + -a = 0 := by
  rw [RingLaws.add_comm, RingLaws.neg_add]

theorem cancelSum {R : Type} [RingLaws R] {a b c : R} (h : a+b=a+c) : b=c := by
  have e := congrArg (fun z => -a+z) h
  simpa only [← RingLaws.add_assoc, RingLaws.neg_add, RingLaws.zero_add] using e

theorem differenceZero {R : Type} [RingLaws R] {x y : R} (h : x + -y = 0) : x=y := by
  have e := congrArg (fun z => z+y) h
  simpa only [RingLaws.add_assoc, RingLaws.neg_add, ringAddZero, RingLaws.zero_add] using e

instance : RingLaws Int where
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  ofNat := 0
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  mul_add := Int.mul_add
  add_mul := Int.add_mul

instance : RingWithOne Int where
  ofNat := 1
  one_mul := Int.one_mul
  mul_one := Int.mul_one

def EvenInteger (a : Int) : Prop := 2 ∣ a`;

export const unitLaws = `def TwoSidedUnit {R : Type} [RingLaws R] [RingWithOne R] (a : R) : Prop :=
  ∃ b : R, a*b=1 ∧ b*a=1

class DomainLaws (R : Type) [RingLaws R] [RingWithOne R] : Prop where
  distinct : (1:R) ≠ 0
  mul_comm (a b : R) : a*b=b*a
  product_zero {a b : R} : a*b=0 → a=0 ∨ b=0

structure ElementList (A : Type) where
  items : List A
  distinct : items.Nodup
  covers (a : A) : a ∈ items

theorem injectiveImageDistinct {A B : Type} (f : A → B) (inj : Function.Injective f)
    {xs : List A} (nodup : xs.Nodup) : (xs.map f).Nodup := by
  apply List.pairwise_map.mpr
  exact nodup.imp (fun h e => h (inj e))

theorem cannotAddMissing {A : Type} (univ : ElementList A) (xs : List A) (fresh : xs.Nodup)
    (size : xs.length=univ.items.length) (a : A) : a ∈ xs := by
  apply Classical.byContradiction
  intro absent
  have extra : (a::xs).Nodup := List.nodup_cons.mpr ⟨absent, fresh⟩
  have sub : a::xs ⊆ univ.items := fun {x} _ => univ.covers x
  have bound := extra.length_le_of_subset sub
  rw [List.length_cons, size] at bound
  exact Nat.not_succ_le_self _ bound`;
