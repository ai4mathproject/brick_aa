export const coreRingBridge = `open Lean.Grind

instance (priority := low) bridgeRing (A : Type) [Ring A] : RingLaws A where
  add := (·+·)
  neg := Neg.neg
  mul := (·*·)
  ofNat := 0
  add_assoc := Semiring.add_assoc
  add_comm := Semiring.add_comm
  zero_add := AddCommMonoid.zero_add
  neg_add := AddCommGroup.neg_add_cancel
  mul_assoc := Semiring.mul_assoc
  mul_add := Semiring.left_distrib
  add_mul := Semiring.right_distrib

instance (priority := low) bridgeOne (A : Type) [Ring A] : RingWithOne A where
  ofNat := 1
  one_mul := Semiring.one_mul
  mul_one := Semiring.mul_one

instance (priority := low) fieldDomain (A : Type) [Field A] : DomainLaws A where
  distinct := Ne.symm Field.zero_ne_one
  mul_comm := CommSemiring.mul_comm
  product_zero := Field.of_mul_eq_zero

instance : DomainLaws Int where
  distinct := by decide
  mul_comm := Int.mul_comm
  product_zero := Int.mul_eq_zero.mp

structure RingEmbedding (R S : Type) [RingLaws R] [RingLaws S] [RingWithOne R] [RingWithOne S]
    extends RingMap R S where
  map_one : toFun 1=1
  injective : Function.Injective toFun`;

export const fractionPairs = `structure FractionPair (D : Type) [CommRing D] where
  num : D
  den : D
  nonzero : den≠0

def SameFraction {D : Type} [CommRing D] (p q : FractionPair D) : Prop :=
  p.num*q.den=q.num*p.den

theorem domainProductNonzero {D : Type} [CommRing D] [DomainLaws D] {a b : D}
    (ha : a≠0) (hb : b≠0) : a*b≠0 := fun z => (DomainLaws.product_zero z).elim ha hb

theorem crossChain {D : Type} [CommRing D] {p q r : FractionPair D}
    (h : SameFraction p q) (k : SameFraction q r) :
    q.den*(p.num*r.den)=q.den*(r.num*p.den) := by
  have h₁ := congrArg (fun x => x*r.den) h
  have h₂ := congrArg (fun x => x*p.den) k
  grind [SameFraction]`;

export const fractionArithmetic = `def fractionRelation (D : Type) [CommRing D] [DomainLaws D] : Setoid (FractionPair D) where
  r := SameFraction
  iseqv := ⟨fun _ => rfl,fun h => Eq.symm h,fractionTrans⟩

abbrev Fractions (D : Type) [CommRing D] [DomainLaws D] := Quotient (fractionRelation D)
def fraction {D : Type} [CommRing D] [DomainLaws D] (p : FractionPair D) : Fractions D :=
  Quotient.mk _ p

def denominatorOne {D : Type} [CommRing D] [DomainLaws D] (a : D) : FractionPair D :=
  ⟨a,1,DomainLaws.distinct⟩

def timesPairs {D : Type} [CommRing D] [DomainLaws D] (p q : FractionPair D) : FractionPair D :=
  ⟨p.num*q.num,p.den*q.den,domainProductNonzero p.nonzero q.nonzero⟩

def addPairs {D : Type} [CommRing D] [DomainLaws D] (p q : FractionPair D) : FractionPair D :=
  ⟨p.num*q.den + q.num*p.den,p.den*q.den,domainProductNonzero p.nonzero q.nonzero⟩

def minusPair {D : Type} [CommRing D] (p : FractionPair D) : FractionPair D :=
  ⟨-p.num,p.den,p.nonzero⟩

theorem sameTimes {D : Type} [CommRing D] [DomainLaws D] {p p' q q' : FractionPair D}
    (h : SameFraction p p') (k : SameFraction q q') : SameFraction (timesPairs p q) (timesPairs p' q') := by
  change p.num*p'.den=p'.num*p.den at h
  change q.num*q'.den=q'.num*q.den at k
  have eq : (p.num*p'.den)*(q.num*q'.den)=(p'.num*p.den)*(q'.num*q.den) := by rw [h,k]
  change (p.num*q.num)*(p'.den*q'.den)=(p'.num*q'.num)*(p.den*q.den)
  grind

theorem sameAddition {D : Type} [CommRing D] [DomainLaws D] {p p' q q' : FractionPair D}
    (h : SameFraction p p') (k : SameFraction q q') : SameFraction (addPairs p q) (addPairs p' q') := by
  change p.num*p'.den=p'.num*p.den at h
  change q.num*q'.den=q'.num*q.den at k
  have e := congrArg (fun z => z*(q.den*q'.den)) h
  have t := congrArg (fun z => z*(p.den*p'.den)) k
  simp only [SameFraction,addPairs]
  grind

def pairOp {D : Type} [CommRing D] [DomainLaws D]
    (op : FractionPair D → FractionPair D → FractionPair D)
    (compat : ∀ {p p' q q'}, SameFraction p p' → SameFraction q q' → SameFraction (op p q) (op p' q'))
    (x y : Fractions D) : Fractions D :=
  Quotient.liftOn₂ x y (fun p q => fraction (op p q)) (fun _ _ _ _ h k => Quotient.sound (compat h k))

theorem sameNeg {D : Type} [CommRing D] {p q : FractionPair D} (h : SameFraction p q) :
    SameFraction (minusPair p) (minusPair q) := by
  simp only [SameFraction,minusPair] at h ⊢
  grind

instance fractionRing (D : Type) [CommRing D] [DomainLaws D] : RingLaws (Fractions D) where
  ofNat := fraction (denominatorOne 0)
  neg := Quotient.lift (fun p => fraction (minusPair p)) (fun _ _ h => Quotient.sound (sameNeg h))
  mul := pairOp timesPairs sameTimes
  add := pairOp addPairs sameAddition
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => Quotient.sound
    (show SameFraction (addPairs (addPairs a b) c) (addPairs a (addPairs b c)) by
      simp only [SameFraction,addPairs]; grind)
  add_comm x y := Quotient.inductionOn₂ x y fun a b => Quotient.sound
    (show SameFraction (addPairs a b) (addPairs b a) by simp only [SameFraction,addPairs]; grind)
  zero_add x := Quotient.inductionOn x fun a => Quotient.sound
    (show SameFraction (addPairs (denominatorOne 0) a) a by simp only [SameFraction,addPairs,denominatorOne]; grind)
  neg_add x := Quotient.inductionOn x fun a => Quotient.sound
    (show SameFraction (addPairs (minusPair a) a) (denominatorOne 0) by simp only [SameFraction,addPairs,minusPair,denominatorOne]; grind)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => Quotient.sound
    (show SameFraction (timesPairs (timesPairs a b) c) (timesPairs a (timesPairs b c)) by simp only [SameFraction,timesPairs]; grind)
  mul_add x y z := Quotient.inductionOn₃ x y z fun a b c => Quotient.sound
    (show SameFraction (timesPairs a (addPairs b c)) (addPairs (timesPairs a b) (timesPairs a c)) by simp only [SameFraction,timesPairs,addPairs]; grind)
  add_mul x y z := Quotient.inductionOn₃ x y z fun a b c => Quotient.sound
    (show SameFraction (timesPairs (addPairs a b) c) (addPairs (timesPairs a c) (timesPairs b c)) by simp only [SameFraction,timesPairs,addPairs]; grind)

instance fractionOne (D : Type) [CommRing D] [DomainLaws D] : RingWithOne (Fractions D) where
  ofNat := fraction (denominatorOne 1)
  mul_one q := Quotient.inductionOn q fun a => Quotient.sound
    (show SameFraction (timesPairs a (denominatorOne 1)) a by simp only [SameFraction,timesPairs,denominatorOne]; grind)
  one_mul q := Quotient.inductionOn q fun a => Quotient.sound
    (show SameFraction (timesPairs (denominatorOne 1) a) a by simp only [SameFraction,timesPairs,denominatorOne]; grind)

theorem fracZeroIff {D : Type} [CommRing D] [DomainLaws D] (p : FractionPair D) :
    fraction p=0 ↔ p.num=0 := by
  constructor
  · intro eq
    have cross := Quotient.exact eq
    change p.num*1=0*p.den at cross
    simpa only [Semiring.mul_one,Semiring.zero_mul] using cross
  · intro h
    apply Quotient.sound
    change p.num*1=0*p.den
    rw [h,Semiring.zero_mul,Semiring.zero_mul]

theorem fracComm {D : Type} [CommRing D] [DomainLaws D] (x y : Fractions D) : x*y=y*x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound
    (show SameFraction (timesPairs a b) (timesPairs b a) by simp only [SameFraction,timesPairs]; grind)

instance fractionsDomain (D : Type) [CommRing D] [DomainLaws D] : DomainLaws (Fractions D) where
  distinct h := DomainLaws.distinct ((fracZeroIff (denominatorOne 1 : FractionPair D)).mp h)
  mul_comm := fracComm
  product_zero {x y} := Quotient.inductionOn₂ x y (motive:=fun a b => a*b=0 → a=0 ∨ b=0) fun a b h => by
    rcases DomainLaws.product_zero ((fracZeroIff (timesPairs a b)).mp h) with ha | hb
    · exact Or.inl ((fracZeroIff a).mpr ha)
    · exact Or.inr ((fracZeroIff b).mpr hb)

def swapFraction {D : Type} [CommRing D] (p : FractionPair D) (nz : p.num≠0) : FractionPair D :=
  ⟨p.den,p.num,nz⟩

theorem multiplySwap {D : Type} [CommRing D] [DomainLaws D] (p : FractionPair D) (nz : p.num≠0) :
    fraction p * fraction (swapFraction p nz)=1 := by
  apply Quotient.sound
  change (p.num*p.den)*1=1*(p.den*p.num)
  grind

def embedFraction {D : Type} [CommRing D] [DomainLaws D] : RingEmbedding D (Fractions D) where
  toFun a := fraction (denominatorOne a)
  map_add a b := Quotient.sound
    (show SameFraction (denominatorOne (a+b)) (addPairs (denominatorOne a) (denominatorOne b)) by simp only [SameFraction,denominatorOne,addPairs]; grind)
  map_mul a b := Quotient.sound
    (show SameFraction (denominatorOne (a*b)) (timesPairs (denominatorOne a) (denominatorOne b)) by simp only [SameFraction,denominatorOne,timesPairs]; grind)
  map_one := rfl
  injective {a b} h := by
    have cross := Quotient.exact h
    change a*1=b*1 at cross
    simpa only [Semiring.mul_one] using cross

theorem clearFraction {D : Type} [CommRing D] [DomainLaws D] (p : FractionPair D) :
    fraction p * embedFraction.toFun p.den = embedFraction.toFun p.num := by
  apply Quotient.sound
  change (p.num*p.den)*1=p.num*(p.den*1)
  grind

theorem fractionCases {D : Type} [CommRing D] [DomainLaws D] {P : Fractions D → Prop}
    (x : Fractions D) (cases : ∀ p, P (fraction p)) : P x := Quotient.inductionOn x cases`;

export const valueTools = `def fractionValue {D K : Type} [CommRing D] [DomainLaws D] [Field K]
    (f : RingEmbedding D K) (p : FractionPair D) : K := f.toFun p.num*(f.toFun p.den)⁻¹

theorem valueClears {D K : Type} [CommRing D] [DomainLaws D] [Field K]
    (f : RingEmbedding D K) (p : FractionPair D) :
    fractionValue f p * f.toFun p.den = f.toFun p.num := by
  unfold fractionValue
  rw [Semiring.mul_assoc,Field.inv_mul_cancel (denominatorNonzero f p),Semiring.mul_one]

theorem cancelFieldRight {K : Type} [Field K] {x y c : K} (nc : c≠0) (h : x*c=y*c) : x=y := by
  have eq := congrArg (fun z => z*c⁻¹) h
  simpa only [Semiring.mul_assoc,Field.mul_inv_cancel nc,Semiring.mul_one] using eq

theorem valueCompatible {D K : Type} [CommRing D] [DomainLaws D] [Field K]
    (f : RingEmbedding D K) {p q : FractionPair D} (h : SameFraction p q) :
    fractionValue f p=fractionValue f q := by
  apply cancelFieldRight (domainProductNonzero (denominatorNonzero f p) (denominatorNonzero f q))
  have cross := congrArg f.toFun h
  change f.toFun (p.num*q.den)=f.toFun (q.num*p.den) at cross
  rw [f.map_mul,f.map_mul] at cross
  have hp := valueClears f p
  have hq := valueClears f q
  grind

def liftFractionValue {D K : Type} [CommRing D] [DomainLaws D] [Field K]
    (f : RingEmbedding D K) : Fractions D → K :=
  Quotient.lift (fractionValue f) (fun _ _ h => valueCompatible f h)

theorem valueAdd {D K : Type} [CommRing D] [DomainLaws D] [Field K]
    (f : RingEmbedding D K) (p q : FractionPair D) :
    fractionValue f (addPairs p q)=fractionValue f p+fractionValue f q := by
  apply cancelFieldRight (denominatorNonzero f (addPairs p q))
  rw [valueClears]
  change f.toFun (p.num*q.den+q.num*p.den)=_ * f.toFun (p.den*q.den)
  rw [f.map_add,f.map_mul,f.map_mul,f.map_mul]
  have hp := valueClears f p
  have hq := valueClears f q
  grind

theorem valueTimes {D K : Type} [CommRing D] [DomainLaws D] [Field K]
    (f : RingEmbedding D K) (p q : FractionPair D) :
    fractionValue f (timesPairs p q)=fractionValue f p*fractionValue f q := by
  apply cancelFieldRight (denominatorNonzero f (timesPairs p q))
  rw [valueClears]
  change f.toFun (p.num*q.num)=_ * f.toFun (p.den*q.den)
  rw [f.map_mul,f.map_mul]
  have hp := valueClears f p
  have hq := valueClears f q
  grind

def extensionToField {D K : Type} [CommRing D] [DomainLaws D] [Field K]
    (f : RingEmbedding D K) : RingMap (Fractions D) K where
  toFun := liftFractionValue f
  map_add x y := Quotient.inductionOn₂ x y (motive:=fun x y => liftFractionValue f (x+y)=liftFractionValue f x+liftFractionValue f y) (valueAdd f)
  map_mul x y := Quotient.inductionOn₂ x y (motive:=fun x y => liftFractionValue f (x*y)=liftFractionValue f x*liftFractionValue f y) (valueTimes f)

theorem extensionAgrees {D K : Type} [CommRing D] [DomainLaws D] [Field K]
    (f : RingEmbedding D K) (a : D) : (extensionToField f).toFun (embedFraction.toFun a)=f.toFun a := by
  change f.toFun a * (f.toFun 1)⁻¹=f.toFun a
  rw [f.map_one,Field.inv_one,Semiring.mul_one]`;

export const rationalRealization = `def integerInRationals : RingEmbedding Int Rat where
  toFun a := a
  map_add := Rat.intCast_add
  map_mul := Rat.intCast_mul
  map_one := rfl
  injective := fun _ _ h => Rat.intCast_inj.mp h

def numeratorDenominator (r : Rat) : FractionPair Int :=
  ⟨r.num,r.den,by have h:=r.den_nz; omega⟩

theorem recoverRational (r : Rat) : fractionValue integerInRationals (numeratorDenominator r)=r := by
  change (r.num:Rat)*((r.den:Int):Rat)⁻¹=r
  rw [← Field.div_eq_mul_inv,← Rat.divInt_eq_div,Rat.divInt_ofNat,Rat.mkRat_self]`;
