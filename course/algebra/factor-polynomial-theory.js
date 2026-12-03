export const factorTools = `open Lean.Grind
namespace PolyFactors
def plus {K : Type} [CommRing K] : List K → List K → List K
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y) :: plus xs ys

def scale {K : Type} [CommRing K] (k : K) (xs : List K) := xs.map (fun x => k*x)

def times {K : Type} [CommRing K] : List K → List K → List K
  | [], _ => []
  | [a], ys => scale a ys
  | a::b::xs, ys => plus (scale a ys) (0::times (b::xs) ys)

theorem evalPlus {K : Type} [CommRing K] (xs ys : List K) (t : K) :
    listEval (plus xs ys) t=listEval xs t+listEval ys t := by
  induction xs generalizing ys with
  | nil => simp [plus,listEval,AddCommMonoid.zero_add]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,listEval,Semiring.add_zero]
    | cons b ys => simp only [plus,listEval,ih]; grind

theorem evalScale {K : Type} [CommRing K] (c : K) (xs : List K) (t : K) :
    listEval (scale c xs) t=c*listEval xs t := by
  induction xs with
  | nil => simp [scale,listEval,Semiring.mul_zero]
  | cons a xs ih =>
    change listEval (scale c xs) t*t+(c*a)=c*(listEval xs t*t+a)
    rw [ih]
    grind

theorem evalTimes {K : Type} [CommRing K] (xs ys : List K) (t : K) :
    listEval (times xs ys) t=listEval xs t*listEval ys t := by
  induction xs with
  | nil => simp [times,listEval,Semiring.zero_mul]
  | cons a xs ih =>
    cases xs with
    | nil => simp [times,evalScale,listEval,Semiring.zero_mul,AddCommMonoid.zero_add]
    | cons b xs =>
      rw [times,evalPlus,evalScale]
      change a*listEval ys t + (listEval (times (b::xs) ys) t*t+0) = (listEval (b::xs) t*t+a)*listEval ys t
      rw [ih]
      grind

theorem sizePlus {K : Type} [CommRing K] (xs ys : List K) : (plus xs ys).length=max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [plus]
  | cons a xs ih => cases ys <;> simp [plus,ih] <;> omega

theorem sizeTimes {K : Type} [CommRing K] (xs ys : List K) (hx : xs≠[]) (hy : ys≠[]) :
    (times xs ys).length+1=xs.length+ys.length := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    cases xs with
    | nil => simp [times,scale]; omega
    | cons b xs =>
      have h := ih (by simp)
      simp only [times,sizePlus,scale,List.length_map,List.length_cons] at ⊢
      simp only [List.length_cons] at h
      omega

theorem coefficientCount {K : Type} [OfNat K 0] (p : DenseNonzero K) :
    (denseCoefficients p).length=p.degree+1 := by
  induction p <;> simp [denseCoefficients,DenseNonzero.degree, *]

def Factors {K : Type} [CommRing K] (f p q : DenseNonzero K) : Prop :=
  denseCoefficients f = times (denseCoefficients p) (denseCoefficients q)
def Irreducible {K : Type} [CommRing K] (f : DenseNonzero K) : Prop :=
  0<f.degree ∧ ¬∃ p q, 0<p.degree ∧ 0<q.degree ∧ Factors f p q

theorem factorDegrees {K : Type} [CommRing K] {f p q : DenseNonzero K} (h : Factors f p q) :
    f.degree=p.degree+q.degree := by
  have ne (a : DenseNonzero K) : denseCoefficients a≠[] := by cases a <;> simp [denseCoefficients]
  have cnt := sizeTimes _ _ (ne p) (ne q)
  rw [← h,coefficientCount,coefficientCount,coefficientCount] at cnt
  omega

theorem evaluateFactors {K : Type} [CommRing K] {f p q : DenseNonzero K} (h : Factors f p q) (x : K) :
    f.eval x=p.eval x*q.eval x := by
  rw [← evalCoefficients f,← evalCoefficients p,← evalCoefficients q,h,evalTimes]

theorem linearHasRoot {K : Type} [Field K] (p : DenseNonzero K) (deg : p.degree=1) : ∃ x, p.eval x=0 := by
  cases p with
  | constant c ne => contradiction
  | next c q =>
    cases q with
    | constant a nz =>
      refine ⟨(-c)*a⁻¹,?_⟩
      have inv := Field.mul_inv_cancel nz
      change a*((-c)*a⁻¹)+c=0
      grind
    | next b q => simp [DenseNonzero.degree] at deg

theorem oneDegree {n e d : Nat} (small : n=2 ∨ n=3) (sum : n=e+d) (p : 0<e) (q : 0<d) :
    e=1 ∨ d=1 := by omega
end PolyFactors
namespace PolyFactors
def readAt {K : Type} [OfNat K 0] (xs : List K) (i : Nat) : K := xs[i]?.getD 0
theorem plusAt {K : Type} [CommRing K] (xs ys : List K) (i : Nat) :
    readAt (plus xs ys) i=readAt xs i+readAt ys i := by
  induction xs generalizing ys i with
  | nil => simp [plus,readAt,AddCommMonoid.zero_add]
  | cons a xs ih =>
    cases ys with
    | nil => simp [plus,readAt,Semiring.add_zero]
    | cons b ys => cases i with
      | zero => rfl
      | succ i => exact ih ys i
theorem scaleAt {K : Type} [CommRing K] (c : K) (xs : List K) (i : Nat) :
    readAt (scale c xs) i=c*readAt xs i := by
  induction xs generalizing i with
  | nil => simp [scale,readAt,Semiring.mul_zero]
  | cons a xs ih => cases i with
    | zero => rfl
    | succ n => exact ih n
theorem denseAt {K : Type} [OfNat K 0] (p : DenseNonzero K) (i : Nat) :
    readAt (denseCoefficients p) i=p.coeff i := by
  induction p generalizing i with
  | constant c h => cases i <;> rfl
  | next c p ih => cases i with
    | zero => rfl
    | succ n => exact ih n

theorem linearTimesAt {K : Type} [CommRing K] (q : DenseNonzero K) (a : K) (i : Nat) :
    readAt (times [-a,1] (denseCoefficients q)) i = DenseNonzero.linearProduct a q i := by
  rw [times,times,plusAt,scaleAt,denseAt]
  cases i with
  | zero => change -a*q.coeff 0 + 0 = _; rw [Semiring.add_zero]; rfl
  | succ j =>
    change -a*q.coeff (j+1) + readAt (scale 1 (denseCoefficients q)) j = _
    rw [scaleAt,denseAt,Semiring.one_mul,DenseNonzero.linearProduct]
    grind

theorem listExt {K : Type} [OfNat K 0] (xs ys : List K) (size : xs.length=ys.length)
    (eq : ∀ j, readAt xs j=readAt ys j) : xs=ys := by
  apply List.ext_getElem size
  intro j hx hy
  simpa [readAt,hx,hy] using eq j

def linear {K : Type} [Field K] (a : K) : DenseNonzero K :=
  .next (-a) (.constant 1 (Ne.symm Field.zero_ne_one))

theorem factorFromRoot {K : Type} [Field K] (p : DenseNonzero K) (c a : K)
    (root : (DenseNonzero.next c p).eval a=0) :
    Factors (.next c p) (linear a) (p.synthetic a) := by
  apply listExt
  · have len := sizeTimes [-a,(1:K)] (denseCoefficients (p.synthetic a)) (by simp)
      (by have h:=coefficientCount (p.synthetic a); intro eq; rw [eq] at h; simp at h)
    change (denseCoefficients (.next c p)).length=(times [-a,1] (denseCoefficients (p.synthetic a))).length
    rw [coefficientCount,DenseNonzero.degree]
    rw [coefficientCount,DenseNonzero.syntheticDegree] at len
    simp at len
    omega
  · intro j
    change readAt (denseCoefficients (.next c p)) j = readAt (times [-a,1] (denseCoefficients (p.synthetic a))) j
    rw [denseAt,linearTimesAt]
    simpa [root,Semiring.add_zero] using DenseNonzero.linearDivision p a c j
end PolyFactors

open PolyFactors`;

export const twoElementField = `open Lean.Grind
instance twoElementField : Field (Fin 2) where
  toCommRing := inferInstance
  inv := id
  div := (·*·)
  zpow := ⟨fun a n => a^n.natAbs⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := by decide
  inv_zero := rfl
  mul_inv_cancel := by decide
  zpow_zero a := Semiring.pow_zero a
  zpow_succ a n := Semiring.pow_succ a n
  zpow_neg a n := by change a^(-n).natAbs=a^n.natAbs; rw [Int.natAbs_neg]`;

export const factorExamples = `def monicQuadratic (c : Rat) : DenseNonzero Rat :=
  .next c (.next 0 (.constant 1 (by decide)))
def quarticCounterexample : DenseNonzero Rat :=
  .next 2 (.next 0 (.next 3 (.next 0 (.constant 1 (by decide)))))

theorem squarePlusPositive (x : Rat) (c : Rat) (hc : 0<c) : (monicQuadratic c).eval x≠0 := by
  change ((1*x+0)*x+c)≠0
  have square : 0 ≤ x*x := by
    by_cases pos : 0≤x
    · exact Rat.mul_nonneg pos pos
    · have neg : 0 ≤ -x := by grind
      have sq := Rat.mul_nonneg neg neg
      grind
  grind
theorem counterProduct : Factors quarticCounterexample (monicQuadratic 1) (monicQuadratic 2) := by
  simp [Factors,quarticCounterexample,monicQuadratic,denseCoefficients,times,scale,plus]
  grind

def toRationalPolynomial : DenseNonzero Int → DenseNonzero Rat
  | .constant c h => .constant (c:Rat) (fun eq => h (Rat.intCast_eq_zero_iff.mp eq))
  | .next c p => .next (c:Rat) (toRationalPolynomial p)
def quarticTwo : DenseNonzero Int := .next (-2) (.next 0 (.next 0 (.next 0 (.constant 1 (by decide)))))
def EisensteinAt (p : Nat) (f : DenseNonzero Int) : Prop :=
  PrimeSize p ∧ ¬(p:Int) ∣ f.coeff f.degree ∧
  (∀ i, i<f.degree → (p:Int) ∣ f.coeff i) ∧ ¬((p:Int)*(p:Int)) ∣ f.coeff 0
theorem twoPrime : PrimeSize 2 := by
  constructor
  · decide
  · intro d hd
    have ub := Nat.le_of_dvd (by decide : 0<2) hd
    have lb := Nat.pos_of_dvd_of_pos hd (by decide : 0<2)
    omega
theorem lowFour (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (i : Nat) (hi : i<4) : P i := by
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | n+4 => omega
theorem evenBelow : ∀ i, i<quarticTwo.degree → (2:Int) ∣ quarticTwo.coeff i := by
  apply lowFour <;> decide`;

export const eisensteinCriterion = `def EisensteinCriterion : Prop := ∀ (f : DenseNonzero Int) (p : Nat),
  EisensteinAt p f → Irreducible (toRationalPolynomial f)`;
