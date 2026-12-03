import {primeSize} from './theory.js';

export const clockArithmetic = primeSize + `

theorem bezoutIntegerCoefficients (a n : Nat) :
    ∃ u v : Int, (a:Int)*u + (n:Int)*v = (a.gcd n : Int) := by
  induction a, n using Nat.gcd.induction with
  | H0 n => exact ⟨0,1, by simp⟩
  | H1 a n _ ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨v - (n/a:Nat)*u, u, ?_⟩
    have divEq := congrArg Int.ofNat (Nat.mod_add_div n a)
    change ((n%a:Nat):Int) + (a:Int)*((n/a:Nat):Int) = n at divEq
    have remainder : ((n%a:Nat):Int) = n - (a:Int)*((n/a:Nat):Int) := by omega
    rw [Nat.gcd_rec a n, ← h, remainder]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_assoc]
    omega

def ClockUnit (n a : Nat) : Prop := ∃ b : Int, ((a:Int)*b) % n = 1 % (n:Int)
def ClockIsField (n : Nat) : Prop := 1<n ∧ ∀ a, 0<a → a<n → ClockUnit n a

theorem inverseToBezout {n a : Nat} {u : Int} (h : ((a:Int)*u) % n = 1 % (n:Int)) :
    ∃ v : Int, (a:Int)*u + (n:Int)*v = 1 := by
  have dvd := Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h)
  obtain ⟨k, eq⟩ := dvd
  exact ⟨-k, by rw [Int.mul_neg]; omega⟩`;

export const characteristic = `open Lean.Grind
attribute [local instance] Semiring.natCast
theorem splittingPrimeFactors {p : Nat} (pos : 1<p) (law : ∀ a b : Nat,p∣a*b → p∣a ∨ p∣b) : PrimeSize p := by
  constructor
  · exact pos
  · rintro d ⟨k,eq⟩
    have pd : p∣d*k := eq ▸ Nat.dvd_refl p
    rcases law d k pd with left|right
    · right
      exact Nat.dvd_antisymm ⟨k,eq⟩ left
    · have kp : k=p := Nat.dvd_antisymm ⟨d,eq.trans (Nat.mul_comm ..)⟩ right
      rw [kp] at eq
      left
      exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt pos) (eq.symm.trans (Nat.one_mul p).symm)

theorem characteristicFactor {K : Type} [Field K] (p : Nat) (kernel : ∀ n : Nat, (n:K)=0 ↔ p∣n)
    (a b : Nat) (divides : p∣a*b) : p∣a ∨ p∣b := by
  have product := (kernel _).mpr divides
  rw [Semiring.natCast_mul] at product
  exact (Field.of_mul_eq_zero product).imp (kernel a).mp (kernel b).mp

theorem characteristicNotOne {K : Type} [Field K] (p : Nat) (kernel : ∀ n : Nat, (n:K)=0 ↔ p∣n) : p≠1 := by
  intro h
  have bad := (kernel 1).mpr (h ▸ Nat.dvd_refl 1)
  rw [Semiring.natCast_one] at bad
  exact Field.zero_ne_one bad.symm`;
