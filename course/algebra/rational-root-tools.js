export const periodIrrational = `theorem irrationalPeriod (x : Rat) : x*x+x≠1 := by
  intro root
  have n := clearRationalDen x
  have pair : x.num*x.num+x.num*(x.den:Int)=(x.den:Int)*(x.den:Int) := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_mul,n]
    have eq := congrArg (fun v : Rat => v*(((x.den:Int):Rat)*((x.den:Int):Rat))) root
    grind
  have parity := congrArg (fun z : Int => z%2) pair
  change (_+_)%2=(_*_)%2 at parity
  rw [Int.add_emod,Int.mul_emod x.num x.num,Int.mul_emod x.num (x.den:Int),Int.mul_emod (x.den:Int) (x.den:Int)] at parity
  have evens : x.num%2=0 ∧ (x.den:Int)%2=0 := by
    rcases Int.emod_two_eq x.num with hn|hn <;> rcases Int.emod_two_eq (x.den:Int) with hd|hd <;> rw [hn,hd] at parity ⊢ <;> omega
  have a : (2:Nat)∣x.num.natAbs := Int.natAbs_dvd_natAbs.mpr (Int.dvd_iff_emod_eq_zero.mpr evens.1)
  have b : (2:Nat)∣x.den := Int.natCast_dvd_natCast.mp (Int.dvd_iff_emod_eq_zero.mpr evens.2)
  have bad := Nat.dvd_gcd a b
  rw [x.reduced.gcd_eq_one] at bad
  exact (by decide : ¬(2:Nat)∣1) bad`;
