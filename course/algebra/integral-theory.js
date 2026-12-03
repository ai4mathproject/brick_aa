export const monicEvaluation = `open Lean.Grind
def lowerValue {R T : Type} [RingLaws R] [RingLaws T] (f : RingMap R T) (x : T) : List R → T
  | [] => 0
  | a::cs => f.toFun a+x*lowerValue f x cs
def IntegralElement {R T : Type} [RingLaws R] [RingLaws T] [RingWithOne T] (f : RingMap R T) (x : T) :=
  ∃ coefficients : List R,ringPower x coefficients.length=lowerValue f x coefficients
def IntegrallyClosed (D : Type) [CommRing D] [DomainLaws D] := ∀ x : Fractions D,
  IntegralElement embedFraction.toRingMap x → ∃ d : D,embedFraction.toFun d=x`;

export const orderingFive = `theorem fiveNonsquare : Quad.NoRoot (5:Rat) 0 := by
  intro q eq
  have inv := Field.inv_mul_cancel (by decide : (2:Rat)≠0)
  let r := (q-1)*(2:Rat)⁻¹
  apply irrationalPeriod r
  have lin : 2*r+1=q := by dsimp [r]; grind
  grind
abbrev FiveOrder := Quad Int 5 0
abbrev FiveField := Quad Rat 5 0
instance fiveField : Field FiveField := Quad.asField _ _ fiveNonsquare

def liftCoordinates (p : FiveOrder) : FiveField := ⟨(p.base:Rat),(p.root:Rat)⟩
theorem liftCInjective : Function.Injective liftCoordinates := by
  intro x y eq
  apply Quad.ext
  · exact Rat.intCast_inj.mp (congrArg Quad.base eq)
  · exact Rat.intCast_inj.mp (congrArg Quad.root eq)
theorem liftCProduct (a b : FiveOrder) : liftCoordinates (a*b)=liftCoordinates a*liftCoordinates b := by
  change liftCoordinates (Quad.times a b)=Quad.times (liftCoordinates a) (liftCoordinates b)
  apply Quad.ext <;> simp [liftCoordinates,Quad.times,Rat.intCast_add,Rat.intCast_mul] <;> grind

instance fiveDomain : @DomainLaws FiveOrder (bridgeRing _) (bridgeOne _) where
  distinct h := (by decide : (1:Int)≠0) (congrArg Quad.base h)
  mul_comm := Quad.comm
  product_zero {a b} eq := by
    have zero : liftCoordinates a*liftCoordinates b=0 := (liftCProduct a b).symm.trans (congrArg liftCoordinates eq)
    rcases @Field.of_mul_eq_zero _ fiveField _ _ zero with h|h
    · exact Or.inl (liftCInjective h)
    · exact Or.inr (liftCInjective h)

def goldenPair : FractionPair FiveOrder :=
  ⟨⟨1,1⟩,⟨2,0⟩,fun h=>(by decide : (2:Int)≠0) (congrArg Quad.base h)⟩
def golden : Fractions FiveOrder := fraction goldenPair
theorem goldenEquation : golden*golden=golden+1 := by
  apply Quotient.sound
  rfl

theorem insideRingIntegral {D : Type} [CommRing D] [DomainLaws D] (a : D) :
    IntegralElement embedFraction.toRingMap (embedFraction.toFun a) := by
  use [a]
  change 1*embedFraction.toFun a = embedFraction.toFun a + embedFraction.toFun a*0
  rw [RingWithOne.one_mul,ringMulZero,ringAddZero]

theorem degreeTwoIntegral {R T : Type} [RingLaws R] [RingWithOne R] [RingLaws T] [RingWithOne T]
    (f : RingMap R T) (one : f.toFun 1=1) (x : T) (h : x*x=x+1) :
    ringPower x [1,1].length=lowerValue f x [1,1] := by
  change (1*x)*x=f.toFun 1+x*(f.toFun 1+x*0)
  rw [RingWithOne.one_mul,h,one,ringMulZero,ringAddZero,RingWithOne.mul_one,RingLaws.add_comm x 1]

theorem noHalfInteger (a : Int) : a*2≠1 := by omega`;

export const rationalIntegrality = `open Lean.Grind
def baseIntegers : RingMap Int Rat where
  toFun z := z
  map_add := Rat.intCast_add
  map_mul := Rat.intCast_mul
def clearedLower (a b : Int) : List Int → Int
  | [] => 0
  | c::cs => c*b^cs.length + a*clearedLower a b cs

theorem clearLowerValue (q : Rat) (cs : List Int) :
    lowerValue baseIntegers q cs*((q.den:Int):Rat)^cs.length =
      (((q.den:Int)*clearedLower q.num q.den cs:Int):Rat) := by
  induction cs with
  | nil => change 0*_= _; simp [clearedLower,Rat.zero_mul]
  | cons c cs ih =>
    have pair := clearRationalDen q
    simp only [lowerValue,List.length_cons,Semiring.pow_succ,clearedLower,Rat.intCast_mul,Rat.intCast_add,Rat.intCast_pow] at ih ⊢
    change ((c:Rat)+q*lowerValue baseIntegers q cs)*_ = _
    grind

theorem powersAgree {R : Type} [CommRing R] (x : R) (n : Nat) : ringPower x n=x^n := by
  induction n with
  | zero => exact (Semiring.pow_zero _).symm
  | succ n ih => rw [ringPower,ih,Semiring.pow_succ]
theorem productPowers {R : Type} [CommRing R] (x y : R) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp only [Semiring.pow_zero,Semiring.one_mul]
  | succ n ih => simp only [Semiring.pow_succ,ih]; grind

theorem denominatorDividesPower (q : Rat) (cs : List Int) (eq : ringPower q cs.length=lowerValue baseIntegers q cs) :
    q.den ∣ q.num.natAbs ^ cs.length := by
  have clear := clearLowerValue q cs
  rw [←eq,powersAgree,←productPowers,←clearRationalDen] at clear
  have eqn : q.num^cs.length=(q.den:Int)*clearedLower q.num q.den cs := Rat.intCast_inj.mp ((Rat.intCast_pow ..).trans clear)
  have dvd : (q.den:Int)∣q.num^cs.length := ⟨_,eqn⟩
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr dvd`;

export const ufdDenominators = `theorem denominatorInUFD {R : Type} [RingLaws R] [RingWithOne R] [DomainLaws R] (a b p : R) (n : Nat)
    (cleared : DividesElement b (ringPower a n)) (prime : PrimeElement p) (bad : DividesElement p b)
    (coprime : ¬DividesElement p a) : False := by
  obtain ⟨q,eq⟩ := bad
  obtain ⟨r,eq'⟩ := cleared
  have contains : DividesElement p (ringPower a n) := ⟨q*r,by rw [eq',eq,RingLaws.mul_assoc]⟩
  have noPower (j : Nat) : ¬DividesElement p (ringPower a j) := by
    induction j with
    | zero =>
      rintro ⟨v,inverse⟩
      apply prime.2.1
      exact ⟨v,inverse.symm,by rw [DomainLaws.mul_comm v p];exact inverse.symm⟩
    | succ j ih => intro h; exact (prime.2.2 _ _ h).elim ih coprime
  exact noPower n contains`;
