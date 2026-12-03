export const equipCoreRing = `def naturalValue {R : Type} [RingLaws R] [RingWithOne R] : Nat → R
  | 0 => 0
  | 1 => 1
  | n+2 => naturalValue (n+1) + 1

def signedValue {R : Type} [RingLaws R] [RingWithOne R] : Int → R
  | .ofNat n => naturalValue n
  | .negSucc n => -(naturalValue (n+1))

def ringPower {R : Type} [RingLaws R] [RingWithOne R] (a : R) : Nat → R
  | 0 => 1
  | n+1 => ringPower a n * a

theorem naturalValueStep {R : Type} [RingLaws R] [RingWithOne R] (n : Nat) :
    naturalValue (n+1)=(naturalValue n:R)+1 := by
  cases n with
  | zero => exact (RingLaws.zero_add 1).symm
  | succ n => rfl

theorem ringNegNeg {R : Type} [RingLaws R] (a : R) : -(-a)=a := by
  apply cancelSum (a := -a)
  rw [ringAddNeg,RingLaws.neg_add]

theorem signedValueNeg {R : Type} [RingLaws R] [RingWithOne R] (z : Int) :
    signedValue (-z)= -(signedValue z:R) := by
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have eq := RingLaws.neg_add (0:R)
      rw [ringAddZero] at eq
      exact eq.symm
    | succ n => rfl
  | negSucc n => exact (ringNegNeg (naturalValue (n+1))).symm

def equipCoreRing (R : Type) [RingLaws R] [RingWithOne R]
    (comm : ∀ a b : R, a*b=b*a) : Lean.Grind.CommRing R where
  add := (·+·)
  neg := Neg.neg
  sub x y := x + -y
  mul := (·*·)
  natCast := ⟨naturalValue⟩
  ofNat n := ⟨naturalValue n⟩
  intCast := ⟨signedValue⟩
  nsmul := ⟨fun n x => naturalValue n*x⟩
  zsmul := ⟨fun z x => signedValue z*x⟩
  npow := ⟨ringPower⟩
  add_zero := ringAddZero
  add_comm := RingLaws.add_comm
  add_assoc := RingLaws.add_assoc
  neg_add_cancel := RingLaws.neg_add
  sub_eq_add_neg _ _ := rfl
  mul_assoc := RingLaws.mul_assoc
  one_mul := RingWithOne.one_mul
  mul_one := RingWithOne.mul_one
  left_distrib := RingLaws.mul_add
  right_distrib := RingLaws.add_mul
  zero_mul := ringZeroMul
  mul_zero := ringMulZero
  mul_comm := comm
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := naturalValueStep
  intCast_neg := signedValueNeg
  neg_zsmul z a := by
    change signedValue (-z)*a= -(signedValue z*a)
    rw [signedValueNeg,comm (-signedValue z) a,ringMulNeg,comm a (signedValue z)]`;

export const coefficientProducts = `open Lean.Grind
namespace Coefficients
def tail (f : Nat → K) (i : Nat) := f (i+1)

theorem sumAgrees {K : Type} [CommRing K] (f g : Nat → K) (n : Nat)
    (same : ∀ i,i<n → f i=g i) : sumPrefix f n=sumPrefix g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPrefix,sumPrefix,ih (fun i h => same i (by omega)),same n (by omega)]

theorem sumFromFirst {K : Type} [CommRing K] (f : Nat → K) (n : Nat) :
    sumPrefix f (n+1)=f 0+sumPrefix (tail f) n := by
  induction n with
  | zero => change 0+f 0=f 0+0; grind
  | succ n ih =>
    change sumPrefix f (n+1)+f (n+1)=f 0+(sumPrefix (tail f) n+f (n+1))
    rw [ih,Semiring.add_assoc]

theorem sumScale {K : Type} [CommRing K] (c : K) (f : Nat → K) (n : Nat) :
    sumPrefix (fun i => c*f i) n=c*sumPrefix f n := by
  induction n with
  | zero => exact (Semiring.mul_zero c).symm
  | succ n ih => simp only [sumPrefix,ih,Semiring.left_distrib]

theorem productScale {K : Type} [CommRing K] (c : K) (f g : Nat → K) (j : Nat) :
    product (fun i => c*f i) g j=c*product f g j := by
  simp only [product,Semiring.mul_assoc,sumScale]

theorem productZeroIndex {K : Type} [CommRing K] (f g : Nat → K) : product f g 0=f 0*g 0 :=
  AddCommMonoid.zero_add _

theorem productNextLeft {K : Type} [CommRing K] (f g : Nat → K) (j : Nat) :
    product f g (j+1)=f 0*g (j+1)+product (tail f) g j := by
  unfold product
  rw [sumFromFirst]
  apply congrArg (fun v => f 0*g (j+1)+v)
  apply sumAgrees
  intro i hi
  change f (i+1)*g (j+1-(i+1))=f (i+1)*g (j-i)
  rw [Nat.add_sub_add_right]

theorem productNextRight {K : Type} [CommRing K] (f g : Nat → K) (j : Nat) :
    product f g (j+1)=product f (tail g) j+f (j+1)*g 0 := by
  change _+_=_
  simp only [Nat.sub_self]
  apply congrArg (fun z => z+_)
  apply sumAgrees
  intro i hi
  change f i*g (j+1-i)=f i*g ((j-i)+1)
  rw [show j+1-i=(j-i)+1 by omega]

theorem productComm {K : Type} [CommRing K] (f g : Nat → K) (j : Nat) :
    product f g j=product g f j := by
  induction j generalizing f g with
  | zero => rw [productZeroIndex,productZeroIndex,CommSemiring.mul_comm]
  | succ j ih =>
    rw [productNextRight,productNextLeft g,ih f (tail g)]
    grind

theorem productAssoc {K : Type} [CommRing K] (f g h : Nat → K) (j : Nat) :
    product (product f g) h j=product f (product g h) j := by
  induction j generalizing f g h with
  | zero => simp only [productZeroIndex,Semiring.mul_assoc]
  | succ j ih =>
    have split : tail (product f g)=(fun i => f 0 * tail g i + product (tail f) g i) :=
      funext (productNextLeft f g)
    rw [productNextLeft,productZeroIndex,split,productAdd,productScale,ih (tail f) g h,
      productNextLeft f (product g h),productNextLeft g h]
    grind

theorem finiteProduct {K : Type} [CommRing K] {f g : Nat → K} (hf : Finite f) (hg : Finite g) :
    Finite (product f g) := by
  obtain ⟨n,fn⟩ := hf
  obtain ⟨m,gm⟩ := hg
  refine ⟨n+m,?_⟩
  intro j hj
  apply sumZero
  intro i hi
  by_cases high : n≤i
  · rw [fn i high,Semiring.zero_mul]
  · rw [gm (j-i) (by omega),Semiring.mul_zero]
end Coefficients`;

export const coefficientRing = `open Lean.Grind
namespace Coefficients
theorem extPolynomial {K : Type} [OfNat K 0] {f g : Polynomial K} (eq : ∀ j,f.coeff j=g.coeff j) : f=g := by
  cases f
  cases g
  congr
  exact funext eq

def constant {K : Type} [CommRing K] (c : K) : Polynomial K :=
  ⟨single 0 c,1,fun i hi => if_neg (by omega)⟩

instance polynomialRing (K : Type) [CommRing K] : RingLaws (Polynomial K) where
  add x y := ⟨fun j => x.coeff j+y.coeff j, PolyCoordinates.finiteSum x.finite y.finite⟩
  neg x := ⟨fun j => 0-x.coeff j,PolyCoordinates.finiteNeg x.finite⟩
  mul x y := ⟨product x.coeff y.coeff,finiteProduct x.finite y.finite⟩
  ofNat := PolyCoordinates.zeroPolynomial K
  add_assoc a b c := extPolynomial (fun j => Semiring.add_assoc (a.coeff j) (b.coeff j) (c.coeff j))
  add_comm a b := extPolynomial (fun j => Semiring.add_comm (a.coeff j) (b.coeff j))
  zero_add a := extPolynomial (fun j => AddCommMonoid.zero_add (a.coeff j))
  neg_add a := extPolynomial (fun j => by change (0-a.coeff j)+a.coeff j=0; grind)
  mul_assoc a b c := extPolynomial (productAssoc a.coeff b.coeff c.coeff)
  mul_add a b c := extPolynomial (fun j => by
    change product a.coeff (fun i => b.coeff i+c.coeff i) j = product a.coeff b.coeff j+product a.coeff c.coeff j
    rw [productComm a.coeff,productAdd,productComm b.coeff,productComm c.coeff])
  add_mul a b c := extPolynomial (productAdd a.coeff b.coeff c.coeff)

theorem polyComm {K : Type} [CommRing K] (f g : Polynomial K) : f*g=g*f :=
  extPolynomial (productComm f.coeff g.coeff)

theorem constantTimes {K : Type} [CommRing K] (c : K) (f : Polynomial K) (i : Nat) :
    (constant c*f).coeff i=c*f.coeff i := by
  change product (single 0 c) f.coeff i=_
  rw [productSingle,if_pos (Nat.zero_le i),Nat.sub_zero]

instance polynomialOne (K : Type) [CommRing K] : RingWithOne (Polynomial K) where
  ofNat := constant 1
  one_mul f := extPolynomial fun j => (constantTimes 1 f j).trans (Semiring.one_mul _)
  mul_one f := (polyComm f (constant 1)).trans (extPolynomial fun j => (constantTimes 1 f j).trans (Semiring.one_mul _))

instance polynomialDomain (K : Type) [Field K] : DomainLaws (Polynomial K) where
  distinct eq := Field.zero_ne_one (congrArg (fun p : Polynomial K => p.coeff 0) eq).symm
  mul_comm := polyComm
  product_zero {a b} eq := by
    classical
    by_cases ha : a=0
    · exact Or.inl ha
    right
    apply extPolynomial
    intro i
    apply Classical.byContradiction
    intro nonzero
    have witness : ∃ k, a.coeff k≠0 := by
      apply Classical.byContradiction
      intro missing
      apply ha
      apply extPolynomial
      intro j
      exact Classical.byContradiction (fun nz => missing ⟨j,nz⟩)
    obtain ⟨k,hk⟩ := witness
    obtain ⟨na,ba⟩ := a.finite
    obtain ⟨nb,bb⟩ := b.finite
    obtain ⟨e,he,ea⟩ := lastNonzero _ _ ba k hk
    obtain ⟨d,hd,db⟩ := lastNonzero _ _ bb i nonzero
    have atTop := congrArg (fun p : Polynomial K => p.coeff (e+d)) eq
    change product a.coeff b.coeff (e+d)=0 at atTop
    rw [productTop _ _ _ _ ea db] at atTop
    exact (Field.of_mul_eq_zero atTop).elim he hd

def X (K : Type) [CommRing K] : Polynomial K :=
  ⟨single 1 1,2,fun i hi => if_neg (by omega)⟩

def constantRingMap (K : Type) [CommRing K] : RingMap K (Polynomial K) where
  toFun := constant
  map_add a b := extPolynomial fun j => by
    change single 0 (a+b) j=single 0 a j+single 0 b j
    by_cases z : j=0 <;> simp [single,z,Semiring.add_zero]
  map_mul a b := extPolynomial fun j => by
    change single 0 (a*b) j=(constant a*constant b).coeff j
    rw [constantTimes]
    by_cases z : j=0 <;> simp [constant,single,z,Semiring.mul_zero]
end Coefficients`;
