export const fifthPolynomial = `open Lean.Grind PolyFactors
def translateOne : List Int → List Int
  | [] => []
  | [a] => [a]
  | a::b::ps => plus [a] (times [1,1] (translateOne (b::ps)))
def phiFive : List Int := [1,1,1,1,1]
theorem shiftedFifth : translateOne phiFive=[5,10,10,5,1] := by decide
def shiftedFifthDense : DenseNonzero Int := .next 5 (.next 10 (.next 10 (.next 5 (.constant 1 (by decide)))))
theorem primeFive : PrimeSize 5 := by
  constructor
  · decide
  · intro d h
    have pos := Nat.pos_of_dvd_of_pos h (by decide : 0<5)
    have small := Nat.le_of_dvd (by decide : 0<5) h
    have options : d=1∨d=2∨d=3∨d=4∨d=5 := by omega
    rcases options with e|e|e|e|e <;> subst d <;> first | assumption | omega | decide
theorem fifthPattern : EisensteinAt 5 shiftedFifthDense := by
  refine ⟨primeFive,by decide,?_,by decide⟩
  exact lowFour _ (by decide) (by decide) (by decide) (by decide)

abbrev Unit5 := {x : Fin 5 // x≠0}
def exponent5 (u : Unit5) := u.val.val
def combine5 (u v : Unit5) : Unit5 := ⟨u.val*v.val,by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact (by decide : ∀ a b : Fin 5,a≠0 → b≠0 → a*b≠0) i j hi hj⟩
def generator5 : Unit5 := ⟨2,by decide⟩
def conjugation5 : Unit5 := ⟨4,by decide⟩
theorem squareUnit5 (u : Unit5) : (combine5 u u).val=1 → u.val=1 ∨ u=conjugation5 := by
  intro h
  have options := (by decide : ∀ a : Fin 5, a*a=1 → a=1∨a=4) u.val h
  exact options.imp id (fun eq => Subtype.ext eq)
theorem fourExponents (u : Unit5) : ∃ j : Fin 4, (2:Fin 5)^j.val=u.val :=
  (by decide : ∀ a : Fin 5,a≠0 → ∃ j : Fin 4, (2:Fin 5)^j.val=a) u.val u.property

def RootPrimitive {K : Type} [Field K] (z : K) (n : Nat) := ∀ k : Nat,z^k=1 ↔ n∣k
theorem powersOfGenerator {K : Type} [Field K] (n : Nat) (z : K) (prim : RootPrimitive z n) : z^n=1 :=
  (prim n).mpr (Nat.dvd_refl _)

def realPeriod {K : Type} [Field K] (z : K) := z+z⁻¹`;

export const periodCalculations = `theorem periodEquation {K : Type} [Field K] (z : K) (nz : z≠0)
    (poly : z*z*z*z+z*z*z+z*z+z+1=0) : realPeriod z*realPeriod z+realPeriod z=1 := by
  unfold realPeriod
  have inv := Field.mul_inv_cancel nz
  have eq := congrArg (fun v : K => v*(z⁻¹*z⁻¹)) poly
  grind

theorem irrationalPeriod (x : Rat) : x*x+x≠1 := by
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
  exact (by decide : ¬(2:Nat)∣1) bad

theorem rootFiveFromPeriod {K : Type} [Field K] (r : K) (eq : r*r+r=1) :
    (2*r+1)*(2*r+1)=5 := by grind`;

export const fifthAutomorphisms = `def RationalQuadratic {E : FieldModel} (i : RingEmbedding rationalBase.values E.values)
    (S : SubfieldIn E.values) := ∃ r : E.values, (¬∃ a,i.toFun a=r) ∧
      ∀ x,S.mem x ↔ ∃ a b : Rat,x=i.toFun a+i.toFun b*r

structure FifthCyclotomicLaws (E : FieldModel) (i : RingEmbedding rationalBase.values E.values) (z : E.values) where
  automorphism : Unit5 → RingIso E.values E.values
  power (u) : (automorphism u).toFun z=z^(exponent5 u)
  enumerate (g : RingIso E.values E.values) (fixed : ∀ x,g.toFun (i.toFun x)=i.toFun x) :
    ∃ u,∀ x,g.toFun x=(automorphism u).toFun x
  faithful (u v : Unit5) : (∀ x,(automorphism u).toFun x=(automorphism v).toFun x) → u=v
  multiply (u v : Unit5) (x) : (automorphism (combine5 u v)).toFun x=(automorphism u).toFun ((automorphism v).toFun x)
  quadraticFixed (S : SubfieldIn E.values) : RationalQuadratic i S ↔
    ∃ u : Unit5, u.val≠1 ∧ (combine5 u u).val=1 ∧ ∀ x,S.mem x ↔ (automorphism u).toFun x=x
open Lean.Grind
theorem mapNatPower {K : Type} [Field K] (f : RingIso K K) (one : f.toFun 1=1) (z : K) (n : Nat) :
    f.toFun (z^n)=(f.toFun z)^n := by
  induction n with
  | zero => rw [Semiring.pow_zero,one,Semiring.pow_zero]
  | succ n ih => rw [Semiring.pow_succ,f.map_mul,ih,Semiring.pow_succ]

theorem primitiveFiveNonidentity {K : Type} [Field K] (z : K) (prim : RootPrimitive z 5) : z≠1 := by
  intro eq
  have h : z^(1:Nat)=1 := by rw [eq,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul]
  exact (by decide : ¬5∣1) ((prim 1).mp h)

def FixesRationals {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) (g : RingIso E.values E.values) :=
  ∀ a,g.toFun (i.toFun a)=i.toFun a

structure FifthRootExtensions (E : FieldModel) (i : RingEmbedding rationalBase.values E.values) (z : E.values) where
  primitive : RootPrimitive z 5
  listRoots (w : E.values) : w^(5:Nat)=1 → w≠1 → ∃ u : Unit5,w=z^(exponent5 u)
  extend (u : Unit5) : ∃ g : RingIso E.values E.values, FixesRationals i g ∧ g.toFun z=z^(exponent5 u)
  determined (g h : RingIso E.values E.values) : FixesRationals i g → FixesRationals i h → g.toFun z=h.toFun z → ∀ x,g.toFun x=h.toFun x`;

export const fifthFixed = `theorem inverseResidue5 : conjugation5.val≠1 := by decide
theorem squareConjugation5 : (combine5 conjugation5 conjugation5).val=1 := by decide

theorem periodOutsideBase {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) (r : E.values)
    (eq : r*r+r=1) : ¬∃ x : Rat,i.toFun x=r := by
  rintro ⟨x,h⟩
  apply irrationalPeriod x
  apply i.injective
  calc
    i.toFun (x*x+x) = i.toFun (x*x)+i.toFun x := i.map_add (x*x) x
    _ = i.toFun x*i.toFun x+i.toFun x := congrArg (fun y => y+i.toFun x) (i.map_mul x x)
    _ = i.toFun 1 := by rw [h,eq,i.map_one]

theorem spanWithPeriod {E : FieldModel} (i : RingEmbedding rationalBase.values E.values)
    (S : SubfieldIn E.values) (dim : RationalQuadratic i S) (r : E.values) (inside : S.mem r)
    (out : ¬∃ a : Rat,i.toFun a=r) (base : ∀ a,S.mem (i.toFun a)) :
    ∀ x,S.mem x ↔ ∃ a b : Rat,x=i.toFun a+i.toFun b*r := by
  obtain ⟨v,_,span⟩ := dim
  obtain ⟨A,B,rel⟩ := (span r).mp inside
  have nz : B≠0 := by
    intro h
    rw [h,ringMapZero i.toRingMap,Semiring.zero_mul,Semiring.add_zero] at rel
    exact out ⟨A,rel.symm⟩
  intro x
  constructor
  · intro hx
    obtain ⟨c,d,eq⟩ := (span x).mp hx
    let b : rationalBase.values := d*B⁻¹
    have scaled : b*B=d := by change (d*B⁻¹)*B=d; rw [Semiring.mul_assoc,Field.inv_mul_cancel nz,Semiring.mul_one]
    have eb : i.toFun b*i.toFun B=i.toFun d := (i.map_mul b B).symm.trans (congrArg i.toFun scaled)
    use c + -(b*A)
    use b
    have ec := i.map_add c (-(b*A))
    rw [ringMapNeg i.toRingMap,i.map_mul b A] at ec
    rw [ec,rel,eq]
    grind
  · rintro ⟨a,b,eq⟩
    rw [eq]
    exact S.plus (base a) (S.times (base b) inside)`;
