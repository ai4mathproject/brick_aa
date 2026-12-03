export const moduleLaws = `class AdditiveGroup (M : Type) extends Add M, Neg M, OfNat M 0 where
  assoc (x y z : M) : (x+y)+z=x+(y+z)
  comm (x y : M) : x+y=y+x
  zero_add (x : M) : 0+x=x
  neg_add (x : M) : -x+x=0
instance (priority := low) additiveOfRing (R : Type) [RingLaws R] : AdditiveGroup R where
  add := (·+·)
  neg := Neg.neg
  ofNat := 0
  assoc := RingLaws.add_assoc
  comm := RingLaws.add_comm
  zero_add := RingLaws.zero_add
  neg_add := RingLaws.neg_add

class LeftModule (R M : Type) [RingLaws R] [RingWithOne R] [AdditiveGroup M] extends SMul R M where
  one_smul (x : M) : (1:R) • x=x
  mul_smul (r s : R) (x : M) : (r*s) • x=r • (s • x)
  add_smul (r s : R) (x : M) : (r+s) • x=r • x+s • x
  smul_add (r : R) (x y : M) : r • (x+y)=r • x+r • y

instance regularModule (R : Type) [RingLaws R] [RingWithOne R] : LeftModule R R where
  smul := (·*·)
  one_smul := RingWithOne.one_mul
  mul_smul := RingLaws.mul_assoc
  add_smul := RingLaws.add_mul
  smul_add := RingLaws.mul_add

instance coordinateAddition (I M : Type) [AdditiveGroup M] : AdditiveGroup (I → M) where
  add x y i := x i+y i
  neg x i := -x i
  ofNat _ := 0
  assoc _ _ _ := funext fun _ => AdditiveGroup.assoc ..
  comm _ _ := funext fun _ => AdditiveGroup.comm ..
  zero_add _ := funext fun _ => AdditiveGroup.zero_add _
  neg_add _ := funext fun _ => AdditiveGroup.neg_add _

instance coordinateModule (I R M : Type) [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M] :
    LeftModule R (I → M) where
  smul r x i := r • x i
  one_smul _ := funext fun _ => LeftModule.one_smul _
  mul_smul _ _ _ := funext fun _ => LeftModule.mul_smul ..
  add_smul _ _ _ := funext fun _ => LeftModule.add_smul ..
  smul_add _ _ _ := funext fun _ => LeftModule.smul_add ..

structure LinearMap (R M N : Type) [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] where
  run : M → N
  add (x y : M) : run (x+y)=run x+run y
  scalar (r : R) (x : M) : run (r • x)=r • run x

structure Submodule (R M : Type) [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M] where
  mem : M → Prop
  zero : mem 0
  add {x y} : mem x → mem y → mem (x+y)
  neg {x} : mem x → mem (-x)
  scalar (r : R) {x} : mem x → mem (r • x)

theorem additiveCancel {M : Type} [AdditiveGroup M] {a b c : M} (h : a+b=a+c) : b=c := by
  have eq := congrArg (fun x => (-a)+x) h
  simpa only [← AdditiveGroup.assoc,AdditiveGroup.neg_add,AdditiveGroup.zero_add] using eq

theorem additiveRightZero {M : Type} [AdditiveGroup M] (x : M) : x+0=x :=
  (AdditiveGroup.comm x 0).trans (AdditiveGroup.zero_add x)

theorem additiveRightNeg {M : Type} [AdditiveGroup M] (x : M) : x + -x=0 :=
  (AdditiveGroup.comm x (-x)).trans (AdditiveGroup.neg_add x)

theorem mapZeroLinear {R M N : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] (f : LinearMap R M N) : f.run 0=0 := by
  have eq := f.add 0 0
  rw [AdditiveGroup.zero_add] at eq
  apply additiveCancel (a:=f.run 0)
  rw [additiveRightZero]
  exact eq.symm`;

export const planeCoordinates = `def combineTwo {K : Type} [Lean.Grind.CommRing K] (s t : K) (u v : K × K) : K × K :=
  (s*u.1+t*v.1,s*u.2+t*v.2)

def IsPlaneBasis {K : Type} [Lean.Grind.CommRing K] (u v : K × K) : Prop :=
  (∀ x : K × K, ∃ s t, combineTwo s t u v=x) ∧
  ∀ s t a b, combineTwo s t u v=combineTwo a b u v → s=a ∧ t=b

def linearFromColumns {K : Type} [Lean.Grind.CommRing K] (u v x : K × K) : K × K :=
  combineTwo x.1 x.2 u v
open Lean.Grind
theorem shearFormula {K : Type} [CommRing K] (s t : K) :
    combineTwo s t (1,0) (1,1)=(s+t,t) := by
  apply Prod.ext <;> simp [combineTwo,Semiring.mul_one,Semiring.mul_zero,AddCommMonoid.zero_add]

theorem unshift {K : Type} [CommRing K] (a b : K) : a-b+b=a := by grind

theorem equalTranslated {K : Type} [CommRing K] {a b t : K} (h : a+t=b+t) : a=b := by grind`;

export const polynomialCoordinates = `open Lean.Grind Coefficients
namespace PolyCoordinates
def combine {K : Type} [CommRing K] {d : Nat} (v : Fin d → K) : Polynomial K where
  coeff j := if h : j<d then v ⟨j,h⟩ else 0
  finite := ⟨d,fun j hj => dif_neg (Nat.not_lt_of_ge hj)⟩

theorem smallCombine {K : Type} [CommRing K] {d : Nat} (v : Fin d → K) : Below (combine v).coeff d :=
  fun _ h => dif_neg (Nat.not_lt_of_ge h)

theorem readCombine {K : Type} [CommRing K] {d : Nat} (v : Fin d → K) (i : Fin d) :
    (combine v).coeff i.val=v i := dif_pos i.isLt

theorem boundedByCoordinates {K : Type} [CommRing K] {d : Nat} (r : Nat → K) (bound : Below r d) (j : Nat) :
    (combine (fun i : Fin d => r i.val)).coeff j=r j := by
  unfold combine
  by_cases h : j<d
  · simp [h]
  · simp [h,bound j (Nat.le_of_not_gt h)]

def Congruent {K : Type} [CommRing K] (g f r : Polynomial K) : Prop :=
  ∃ q : Polynomial K, ∀ j, f.coeff j=product q.coeff g.coeff j+r.coeff j

def zeroPolynomial (K : Type) [CommRing K] : Polynomial K :=
  ⟨fun _ => 0,0,fun _ _ => rfl⟩

theorem multipleRefl {K : Type} [CommRing K] (g f : Polynomial K) : Congruent g f f :=
  ⟨zeroPolynomial K,fun j => by change _=product (fun _ => 0) g.coeff j+_; rw [zeroProductRow,AddCommMonoid.zero_add]⟩

theorem finiteNeg {K : Type} [CommRing K] {q : Nat → K} (h : Finite q) :
    Finite (fun i => 0-q i) := by
  obtain ⟨n,b⟩ := h
  exact ⟨n,fun i hi => by change 0-q i=0; rw [b i hi]; grind⟩

theorem finiteSum {K : Type} [CommRing K] {p q : Nat → K} (hp : Finite p) (hq : Finite q) :
    Finite (fun i => p i+q i) := by
  obtain ⟨m,b⟩ := hp
  obtain ⟨n,c⟩ := hq
  exact ⟨max m n,fun i hi => by change p i+q i=0; rw [b i (by omega),c i (by omega),Semiring.add_zero]⟩

def moduloPolynomial {K : Type} [CommRing K] (g : Polynomial K) : Setoid (Polynomial K) where
  r := Congruent g
  iseqv := {
    refl := multipleRefl g
    symm := by
      rintro a b ⟨q,eq⟩
      refine ⟨⟨fun i => 0-q.coeff i,finiteNeg q.finite⟩,?_⟩
      intro j
      change _=product (fun i => (0:K)-q.coeff i) g.coeff j + _
      rw [productSub,zeroProductRow]
      have h := eq j
      grind
    trans := by
      rintro a b c ⟨p,eq⟩ ⟨q,eq'⟩
      refine ⟨⟨fun i => p.coeff i+q.coeff i,finiteSum p.finite q.finite⟩,?_⟩
      intro j
      change _=product (fun i => p.coeff i+q.coeff i) g.coeff j+_
      rw [productAdd,eq j,eq' j,Semiring.add_assoc] }

abbrev ModPolynomial {K : Type} [CommRing K] (g : Polynomial K) := Quotient (moduloPolynomial g)
def eqClass {K : Type} [CommRing K] (g f : Polynomial K) : ModPolynomial g := Quotient.mk _ f

theorem sameSmall {K : Type} [Field K] (g : Polynomial K) (d : Nat) (bound : Below g.coeff (d+1))
    (lead : g.coeff d≠0) (x y : Fin d → K) (eq : eqClass g (combine x)=eqClass g (combine y)) :
    (combine y).coeff=(combine x).coeff := by
  obtain ⟨q,h⟩ := Quotient.exact eq
  obtain ⟨z,hz⟩ := multipleRefl g (combine x)
  exact (divisionUnique g.coeff (combine x).coeff q.coeff z.coeff (combine y).coeff (combine x).coeff d
    bound lead q.finite z.finite (smallCombine y) (smallCombine x) h hz).2

theorem onPolynomialClass {K : Type} [CommRing K] (g : Polynomial K) {P : ModPolynomial g → Prop}
    (q : ModPolynomial g) (cases : ∀ f, P (eqClass g f)) : P q := Quotient.inductionOn q cases
end PolyCoordinates`;

export const zeroScalarAction = `theorem moduleZeroScalarValue {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (r : R) : r • (0:M)=0 := by
  have eq := LeftModule.smul_add r (0:M) 0
  rw [AdditiveGroup.zero_add] at eq
  exact additiveCancel (eq.symm.trans (additiveRightZero _).symm)`;
