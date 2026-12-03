export const irrationalityTools = `open Lean.Grind

theorem evenSquareRoot {a : Int} (h : (2:Int) ∣ a*a) : (2:Int) ∣ a := by
  have z := Int.dvd_iff_emod_eq_zero.mp h
  rw [Int.mul_emod] at z
  rcases Int.emod_two_eq a with even | odd
  · exact Int.dvd_iff_emod_eq_zero.mpr even
  · rw [odd] at z
    contradiction

theorem clearRationalDen (x : Rat) : (x.num : Rat)=x*((x.den:Int):Rat) := by
  have den : ((x.den:Int):Rat)≠0 := fun h => x.den_nz (Int.natCast_eq_zero.mp (Rat.intCast_eq_zero_iff.mp h))
  have rep := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Field.div_eq_mul_inv] at rep
  have eq := congrArg (fun t : Rat => t*((x.den:Int):Rat)) rep
  simpa only [Semiring.mul_assoc,Field.inv_mul_cancel den,Semiring.mul_one] using eq

theorem rationalSquareTwoPair (x : Rat) (square : x*x=2) :
    x.num*x.num=2*(x.den:Int)*(x.den:Int) := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_mul,clearRationalDen]
  have scaled := congrArg (fun t : Rat => t*(((x.den:Int):Rat)*((x.den:Int):Rat))) square
  change (x*_) * (x*_) = (2:Rat)*_*_
  grind

theorem reducedParity {a b : Int} (square : a*a=2*b*b) : (2:Int) ∣ a ∧ (2:Int) ∣ b := by
  have left : (2:Int) ∣ a*a := ⟨b*b,square.trans (Int.mul_assoc ..)⟩
  have even := evenSquareRoot left
  obtain ⟨k,eq⟩ := even
  have twice : 2*(b*b)=2*(2*(k*k)) := by rw [eq] at square; grind
  have other := Int.eq_of_mul_eq_mul_left (by decide : (2:Int)≠0) twice
  exact ⟨⟨k,eq⟩,evenSquareRoot ⟨k*k,other⟩⟩`;

export const buildField = `open Lean.Grind
def withReciprocal (E : Type) [CommRing E] (inverse : E → E) (nontrivial : (0:E)≠1)
    (zero : inverse 0=0) (cancel : ∀ x : E, x≠0 → x*inverse x=1) : Field E := by
  have one : inverse 1=1 := by simpa only [Semiring.one_mul] using cancel 1 nontrivial.symm
  have twice (x : E) : inverse (inverse x)=x := by
    by_cases z : x=0
    · rw [z,zero,zero]
    have nx : inverse x≠0 := by
      intro h
      have bad := cancel x z
      rw [h,Semiring.mul_zero] at bad
      exact nontrivial bad
    calc
      inverse (inverse x) = 1*inverse (inverse x) := (Semiring.one_mul _).symm
      _ = (x*inverse x)*inverse (inverse x) := by rw [cancel x z]
      _ = x := by rw [Semiring.mul_assoc,cancel _ nx,Semiring.mul_one]
  let power : E → Int → E := fun a n => match n with
    | .ofNat m => a^m
    | .negSucc m => inverse (a^(m+1))
  exact {
    toCommRing := inferInstance
    inv := inverse
    div := fun a b => a*inverse b
    zpow := ⟨power⟩
    div_eq_mul_inv := fun _ _ => rfl
    zero_ne_one := nontrivial
    inv_zero := zero
    mul_inv_cancel := fun {a} h => cancel a h
    zpow_zero := fun a => Semiring.pow_zero a
    zpow_succ := fun a n => Semiring.pow_succ a n
    zpow_neg := by
      intro a z
      cases z with
      | ofNat n =>
        cases n with
        | zero => change a^(0:Nat)=inverse (a^(0:Nat)); rw [Semiring.pow_zero,one]
        | succ n => rfl
      | negSucc n => exact (twice (a^(n+1))).symm }`;

export const quadraticAlgebra = `open Lean.Grind
@[ext] structure Quad (K : Type) (s t : K) where
  base : K
  root : K
deriving DecidableEq

namespace Quad
def plus {K : Type} [CommRing K] {s t : K} (x y : Quad K s t) : Quad K s t :=
  ⟨x.base+y.base,x.root+y.root⟩
def negative {K : Type} [CommRing K] {s t : K} (x : Quad K s t) : Quad K s t :=
  ⟨-x.base,-x.root⟩
def times {K : Type} [CommRing K] {s t : K} (x y : Quad K s t) : Quad K s t :=
  ⟨x.base*y.base+s*x.root*y.root,x.base*y.root+x.root*y.base+t*x.root*y.root⟩
def scalar {K : Type} [CommRing K] {s t : K} (a : K) : Quad K s t := ⟨a,0⟩
def gen {K : Type} [CommRing K] (s t : K) : Quad K s t := ⟨0,1⟩

instance quadRing {K : Type} [CommRing K] (s t : K) : RingLaws (Quad K s t) where
  add := plus
  neg := negative
  mul := times
  ofNat := scalar 0
  add_assoc a b c := by apply Quad.ext <;> change (_+_)+_=_+(_+_) <;> apply Semiring.add_assoc
  add_comm a b := by apply Quad.ext <;> apply Semiring.add_comm
  zero_add a := by apply Quad.ext <;> apply AddCommMonoid.zero_add
  neg_add a := by apply Quad.ext <;> apply AddCommGroup.neg_add_cancel
  mul_assoc a b c := by
    change times (times a b) c=times a (times b c)
    apply Quad.ext <;> simp only [times] <;> grind
  mul_add a b c := by
    change times a (plus b c)=plus (times a b) (times a c)
    apply Quad.ext <;> simp only [times,plus] <;> grind
  add_mul a b c := by
    change times (plus a b) c=plus (times a c) (times b c)
    apply Quad.ext <;> simp only [times,plus] <;> grind

theorem comm {K : Type} [CommRing K] {s t : K} (x y : Quad K s t) : x*y=y*x := by
  change times x y=times y x
  apply Quad.ext <;> simp only [times] <;> grind

instance quadOne {K : Type} [CommRing K] (s t : K) : RingWithOne (Quad K s t) where
  ofNat := scalar 1
  one_mul x := by change times (scalar 1) x=x; apply Quad.ext <;> simp only [times,scalar] <;> grind
  mul_one x := by change times x (scalar 1)=x; apply Quad.ext <;> simp only [times,scalar] <;> grind

instance quadCore {K : Type} [CommRing K] (s t : K) : CommRing (Quad K s t) := equipCoreRing _ comm

def inclusion {K : Type} [CommRing K] (s t : K) : RingEmbedding K (Quad K s t) where
  toFun := scalar
  map_add a b := by change scalar (a+b)=plus (scalar a) (scalar b); apply Quad.ext <;> simp only [plus,scalar] <;> grind
  map_mul a b := by change scalar (a*b)=times (scalar a) (scalar b); apply Quad.ext <;> simp only [times,scalar] <;> grind
  map_one := rfl
  injective := fun {a b} h => congrArg Quad.base h

theorem relation {K : Type} [CommRing K] (s t : K) :
    gen s t * gen s t = scalar s + scalar t * gen s t := by
  change times (gen s t) (gen s t)=plus (scalar s) (times (scalar t) (gen s t))
  apply Quad.ext <;> simp only [times,plus,gen,scalar] <;> grind

def norm {K : Type} [CommRing K] {s t : K} (x : Quad K s t) : K :=
  x.base*x.base+t*x.base*x.root-s*x.root*x.root

def conjugate {K : Type} [CommRing K] {s t : K} (x : Quad K s t) : Quad K s t :=
  ⟨x.base+t*x.root,-x.root⟩

theorem multiplyConjugate {K : Type} [CommRing K] {s t : K} (x : Quad K s t) :
    x*conjugate x=scalar (norm x) := by
  change times x (conjugate x)=scalar (norm x)
  apply Quad.ext <;> simp only [times,conjugate,scalar,norm] <;> grind

def NoRoot {K : Type} [CommRing K] (s t : K) : Prop := ∀ z : K, z*z≠s+t*z

theorem normNonzero {K : Type} [Field K] {s t : K} (irr : NoRoot s t) (x : Quad K s t)
    (nz : x≠0) : norm x≠0 := by
  intro equation
  change x.base*x.base+t*x.base*x.root-s*x.root*x.root=0 at equation
  by_cases h : x.root=0
  · have sq : x.base*x.base=0 := by grind
    have a : x.base=0 := (Field.of_mul_eq_zero sq).elim id id
    exact nz (Quad.ext a h)
  · apply irr (-x.base * x.root⁻¹)
    have prod := Field.mul_inv_cancel h
    have scaled := congrArg (fun z : K => z*(x.root⁻¹*x.root⁻¹)) equation
    grind

def reciprocal {K : Type} [Field K] {s t : K} (x : Quad K s t) : Quad K s t :=
  scalar (norm x)⁻¹ * conjugate x

def asField {K : Type} [Field K] (s t : K) (irr : NoRoot s t) : Field (Quad K s t) :=
  withReciprocal _ reciprocal
    (fun h => Field.zero_ne_one (congrArg Quad.base h))
    (by change times (scalar (norm (0:Quad K s t))⁻¹) (conjugate 0)=0
        apply Quad.ext <;> simp only [times,scalar,conjugate] <;>
          change _=0 <;> simp [show (0 : Quad K s t).base=0 from rfl,show (0 : Quad K s t).root=0 from rfl,
            Semiring.mul_zero,Semiring.zero_mul,Semiring.add_zero,AddCommGroup.neg_zero])
    (fun x nz => by
      have h := Field.mul_inv_cancel (normNonzero irr x nz)
      change times x (times (scalar (norm x)⁻¹) (conjugate x))=scalar 1
      apply Quad.ext <;> simp only [times,conjugate,scalar,norm] at h ⊢ <;> grind)

theorem coordinates {K : Type} [CommRing K] {s t : K} (x : Quad K s t) :
    scalar x.base + scalar x.root * gen s t = x := by
  change plus (scalar x.base) (times (scalar x.root) (gen s t))=x
  apply Quad.ext <;> simp only [plus,times,gen,scalar] <;> grind
end Quad`;

export const quadraticQuotient = `open Lean.Grind Coefficients PolyCoordinates

instance {K : Type} [CommRing K] : CommProduct (Polynomial K) := ⟨polyComm⟩
def quadraticModulus {K : Type} [CommRing K] (s t : K) : Polynomial K where
  coeff
    | 0 => -s
    | 1 => -t
    | 2 => 1
    | _+3 => 0
  finite := ⟨3,fun j h => by match j with | 0 | 1 | 2 => omega | _+3 => rfl⟩

theorem quadraticBound {K : Type} [CommRing K] (s t : K) : Below (quadraticModulus s t).coeff 3 := by
  intro j high
  match j with
  | 0 | 1 | 2 => omega
  | _+3 => rfl

def linearRepresentative {K : Type} [CommRing K] {s t : K} (x : Quad K s t) : Polynomial K where
  coeff
    | 0 => x.base
    | 1 => x.root
    | _+2 => 0
  finite := ⟨2,fun j h => by match j with | 0 | 1 => omega | _+2 => rfl⟩

theorem linearHigh {K : Type} [CommRing K] {s t : K} (x : Quad K s t) : Below (linearRepresentative x).coeff 2 := by
  intro j high
  match j with
  | 0 | 1 => omega
  | _+2 => rfl

theorem linearTimesHigh {K : Type} [CommRing K] {s t : K} (x y : Quad K s t) (n : Nat) :
    ((linearRepresentative x)*(linearRepresentative y)).coeff (n+3)=0 := by
  apply sumZero
  intro i hi
  by_cases small : i<2
  · rw [linearHigh y (n+3-i) (by omega),Semiring.mul_zero]
  · rw [linearHigh x i (by omega),Semiring.zero_mul]

theorem principalCongruent {K : Type} [CommRing K] (g a b : Polynomial K) :
    SameMod (principalIdeal g) a b ↔ Congruent g a b := by
  constructor
  · rintro ⟨i,⟨q,rfl⟩,eq⟩
    refine ⟨q,fun j => ?_⟩
    rw [eq]
    exact Semiring.add_comm _ _
  · rintro ⟨q,eq⟩
    refine ⟨q*g,⟨q,rfl⟩,extPolynomial fun j => ?_⟩
    exact (eq j).trans (Semiring.add_comm ..)

theorem normalizeProduct {K : Type} [CommRing K] {s t : K} (x y : Quad K s t) :
    Congruent (quadraticModulus s t) (linearRepresentative x*linearRepresentative y)
      (linearRepresentative (x*y)) := by
  refine ⟨constant (x.root*y.root),?_⟩
  intro j
  change _=((constant (x.root*y.root))*(quadraticModulus s t)).coeff j+_
  rw [constantTimes]
  match j with
  | 0 | 1 | 2 =>
    change product (linearRepresentative x).coeff (linearRepresentative y).coeff _ = _ + (linearRepresentative (Quad.times x y)).coeff _
    simp only [product,sumPrefix,linearRepresentative,quadraticModulus,Quad.times]
    grind
  | n+3 =>
    rw [linearTimesHigh]
    change 0=x.root*y.root*0+0
    grind

abbrev QuadraticQuotient {K : Type} [CommRing K] (s t : K) :=
  FactorRing (principalIdeal (quadraticModulus s t))

def sendCoordinates {K : Type} [CommRing K] {s t : K} : RingMap (Quad K s t) (QuadraticQuotient s t) where
  toFun x := classOf _ (linearRepresentative x)
  map_add x y := by
    apply congrArg (classOf _)
    apply extPolynomial
    intro j
    match j with
    | 0 | 1 => rfl
    | _+2 => exact (Semiring.add_zero (0:K)).symm
  map_mul x y := by
    symm
    apply Quotient.sound
    exact (principalCongruent _ _ _).mpr (normalizeProduct x y)

theorem readLinearCoordinates {K : Type} [CommRing K] (s t : K) (f : Nat → K) (small : Below f 2) :
    (linearRepresentative (⟨f 0,f 1⟩ : Quad K s t)).coeff=f := by
  funext j
  match j with
  | 0 | 1 => rfl
  | n+2 => exact (small (n+2) (by omega)).symm`;

export const quadraticInjection = `theorem twoCoordinateInjection {K : Type} [Field K] (s t : K) :
    Function.Injective (sendCoordinates (s:=s) (t:=t)).toFun := by
  intro x y eq
  obtain ⟨p,h⟩ := (principalCongruent _ _ _).mp (Quotient.exact eq)
  obtain ⟨z,hz⟩ := multipleRefl (quadraticModulus s t) (linearRepresentative x)
  have same := (divisionUnique _ _ _ _ _ _ 2 (quadraticBound s t) (Ne.symm Field.zero_ne_one)
    p.finite z.finite (linearHigh y) (linearHigh x) h hz).2
  exact Quad.ext (congrFun same.symm 0) (congrFun same.symm 1)`;
