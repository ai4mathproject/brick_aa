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
