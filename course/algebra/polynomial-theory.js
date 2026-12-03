export const densePolynomials = `open Lean.Grind

inductive DenseNonzero (K : Type) [OfNat K 0] where
  | constant (c : K) (nonzero : c ≠ 0)
  | next (c : K) (higher : DenseNonzero K)

namespace DenseNonzero
def degree {K : Type} [OfNat K 0] : DenseNonzero K → Nat
  | .constant _ _ => 0
  | .next _ p => p.degree+1

def eval {K : Type} [CommRing K] : DenseNonzero K → K → K
  | .constant c _, _ => c
  | .next c p, x => p.eval x*x+c

-- Synthetic division of c+X*p by X-a. The quotient is independent of c.
def synthetic {K : Type} [CommRing K] : DenseNonzero K → K → DenseNonzero K
  | .constant c h, _ => .constant c h
  | .next c p, a => .next ((DenseNonzero.next c p).eval a) (p.synthetic a)

theorem syntheticDegree {K : Type} [CommRing K] (p : DenseNonzero K) (a : K) :
    (p.synthetic a).degree=p.degree := by
  induction p <;> simp [synthetic,degree, *]

theorem syntheticIdentity {K : Type} [CommRing K] (p : DenseNonzero K) (a x c : K) :
    (next c p).eval x = (x-a)*(p.synthetic a).eval x + (next c p).eval a := by
  induction p generalizing c with
  | constant b h => simp only [eval,synthetic]; grind
  | next b p ih =>
    have h := ih b
    simp only [eval,synthetic] at h ⊢
    grind
end DenseNonzero

def listEval {K : Type} [CommRing K] : List K → K → K
  | [], _ => 0
  | c::p, x => listEval p x*x+c

def denseCoefficients {K : Type} [OfNat K 0] : DenseNonzero K → List K
  | .constant c _ => [c]
  | .next c p => c::denseCoefficients p

theorem evalCoefficients {K : Type} [CommRing K] (p : DenseNonzero K) (x : K) :
    listEval (denseCoefficients p) x=p.eval x := by
  induction p <;> simp [denseCoefficients,listEval,DenseNonzero.eval, *,Semiring.zero_mul,AddCommMonoid.zero_add]

namespace DenseNonzero
def coeff {K : Type} [OfNat K 0] : DenseNonzero K → Nat → K
  | .constant c _, 0 => c
  | .constant _ _, _+1 => 0
  | .next c _, 0 => c
  | .next _ p, j+1 => p.coeff j

theorem syntheticFirst {K : Type} [CommRing K] (p : DenseNonzero K) (a : K) :
    (p.synthetic a).coeff 0 = p.eval a := by cases p <;> rfl

theorem syntheticRecurrence {K : Type} [CommRing K] (p : DenseNonzero K) (a : K) (i : Nat) :
    (p.synthetic a).coeff i = p.coeff i + a*(p.synthetic a).coeff (i+1) := by
  induction p generalizing i with
  | constant c h => cases i <;> simp only [synthetic,coeff,Semiring.mul_zero,Semiring.add_zero]
  | next c p ih =>
    cases i with
    | zero => simp only [coeff,synthetic,eval,syntheticFirst]; grind
    | succ i => exact ih i

def linearProduct {K : Type} [CommRing K] (a : K) (q : DenseNonzero K) : Nat → K
  | 0 => -a*q.coeff 0
  | i+1 => q.coeff i - a*q.coeff (i+1)

theorem linearDivision {K : Type} [CommRing K] (p : DenseNonzero K) (a c : K) (i : Nat) :
    (next c p).coeff i = linearProduct a (p.synthetic a) i +
      (if i=0 then (next c p).eval a else 0) := by
  cases i with
  | zero => simp only [coeff,linearProduct,syntheticFirst,eval]; grind
  | succ j =>
    have recurrence := syntheticRecurrence p a j
    simp only [coeff,linearProduct,Nat.succ_ne_zero,if_false,Semiring.add_zero]
    grind

theorem coeffBound {K : Type} [OfNat K 0] (p : DenseNonzero K) (i : Nat) :
    p.degree<i → p.coeff i=0 := by
  induction p generalizing i with
  | constant c h => cases i <;> simp [degree,coeff]
  | next c p ih =>
    cases i with
    | zero => simp
    | succ i => intro h; exact ih i (Nat.lt_of_succ_lt_succ h)

theorem leadingNonzero {K : Type} [OfNat K 0] (p : DenseNonzero K) : p.coeff p.degree ≠ 0 := by
  induction p with
  | constant c h => exact h
  | next c p ih => exact ih
end DenseNonzero`;

export const divisionAlgorithms = `open Lean.Grind
namespace Coefficients
abbrev Below {K : Type} [OfNat K 0] (f : Nat → K) (n : Nat) : Prop :=
  ∀ i, n ≤ i → f i=0
def Finite {K : Type} [OfNat K 0] (f : Nat → K) : Prop := ∃ n, Below f n
structure Polynomial (K : Type) [OfNat K 0] where
  coeff : Nat → K
  finite : Finite coeff

def sumPrefix {K : Type} [CommRing K] (f : Nat → K) : Nat → K
  | 0 => 0
  | n+1 => sumPrefix f n + f n

def product {K : Type} [CommRing K] (q b : Nat → K) (j : Nat) : K :=
  sumPrefix (fun i => q i * b (j-i)) (j+1)
def single {K : Type} [OfNat K 0] (k : Nat) (c : K) (i : Nat) := if i=k then c else 0

theorem sumZero {K : Type} [CommRing K] (f : Nat → K) (n : Nat)
    (all : ∀ i, i<n → f i=0) : sumPrefix f n=0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPrefix,ih (fun i hi => all i (Nat.lt_trans hi (Nat.lt_succ_self n))),all n (Nat.lt_succ_self n),Semiring.add_zero]

theorem sumSingle {K : Type} [CommRing K] (f : Nat → K) (n k : Nat)
    (inside : k<n) (others : ∀ i, i<n → i≠k → f i=0) : sumPrefix f n = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [sumPrefix]
    by_cases same : n=k
    · subst k
      rw [sumZero f n (fun i hi => others i (by omega) (by omega)),AddCommMonoid.zero_add]
    · rw [ih (by omega) (fun i hi => others i (by omega)),others n (by omega) same,Semiring.add_zero]

theorem sumAdd {K : Type} [CommRing K] (f g : Nat → K) (n : Nat) :
    sumPrefix (fun i => f i + g i) n = sumPrefix f n + sumPrefix g n := by
  induction n with
  | zero => simp only [sumPrefix,Semiring.add_zero]
  | succ n ih => simp only [sumPrefix,ih]; grind

theorem sumSub {K : Type} [CommRing K] (f g : Nat → K) (n : Nat) :
    sumPrefix (fun i => f i - g i) n = sumPrefix f n - sumPrefix g n := by
  induction n with
  | zero => simp only [sumPrefix]; grind
  | succ n ih => simp only [sumPrefix,ih]; grind

theorem productAdd {K : Type} [CommRing K] (f g b : Nat → K) (j : Nat) :
    product (fun i => f i+g i) b j = product f b j + product g b j := by
  simp only [product,Semiring.right_distrib,sumAdd]

theorem productSub {K : Type} [CommRing K] (f g b : Nat → K) (j : Nat) :
    product (fun i => f i-g i) b j = product f b j - product g b j := by
  have dist (u v t : K) : (u-v)*t=u*t-v*t := by grind
  simp only [product,dist,sumSub]

theorem productSingle {K : Type} [CommRing K] (b : Nat → K) (k j : Nat) (c : K) :
    product (single k c) b j = if k≤j then c*b (j-k) else 0 := by
  unfold product
  split <;> rename_i h
  · rw [sumSingle _ _ k (by omega) (fun i hi ne => by simp [single,ne,Semiring.zero_mul])]
    simp [single]
  · apply sumZero
    intro i hi
    have ne : i≠k := by omega
    simp [single,ne,Semiring.zero_mul]

theorem productTop {K : Type} [CommRing K] (f b : Nat → K) (e d : Nat)
    (fb : Below f (e+1)) (bb : Below b (d+1)) : product f b (e+d)=f e*b d := by
  unfold product
  rw [sumSingle _ _ e (by omega)]
  · simp
  · intro i hi ne
    by_cases gt : e<i
    · rw [fb i (by omega),Semiring.zero_mul]
    · rw [bb (e+d-i) (by omega),Semiring.mul_zero]

theorem zeroProductRow {K : Type} [CommRing K] (b : Nat → K) (j : Nat) :
    product (fun _ => (0:K)) b j=0 := sumZero _ _ (fun _ _ => Semiring.zero_mul _)

theorem correctionDrops {K : Type} [Field K] (f b : Nat → K) (n d : Nat)
    (fb : Below f (n+1)) (bb : Below b (d+1)) (lead : b d≠0) (large : d≤n) :
    Below (fun j => f j - product (single (n-d) (f n * (b d)⁻¹)) b j) n := by
  intro j hj
  change f j - product (single (n-d) (f n * (b d)⁻¹)) b j=0
  rw [productSingle,if_pos (by omega)]
  by_cases eq : j=n
  · subst j
    have index : n-(n-d)=d := by omega
    rw [index,Semiring.mul_assoc,Field.inv_mul_cancel lead,Semiring.mul_one]
    grind
  · rw [fb j (by omega),bb (j-(n-d)) (by omega),Semiring.mul_zero]
    grind

theorem longDivision {K : Type} [Field K] (b : Nat → K) (d : Nat)
    (bb : Below b (d+1)) (lead : b d≠0) (n : Nat) (f : Nat → K) (fb : Below f n) :
    ∃ q r : Nat → K, Finite q ∧ Below r d ∧ ∀ j, f j=product q b j+r j := by
  induction n generalizing f with
  | zero =>
    exact ⟨fun _ => 0,f,⟨0,fun _ _ => rfl⟩,fun j _ => fb j (Nat.zero_le _),
      fun j => by rw [zeroProductRow,AddCommMonoid.zero_add]⟩
  | succ n ih =>
    by_cases small : n<d
    · exact ⟨fun _ => 0,f,⟨0,fun _ _ => rfl⟩,fun j hj => fb j (by omega),
        fun j => by rw [zeroProductRow,AddCommMonoid.zero_add]⟩
    · let term := single (n-d) (f n * (b d)⁻¹)
      obtain ⟨q,r,⟨bound,hq⟩,hr,eq⟩ := ih _ (correctionDrops f b n d fb bb lead (by omega))
      refine ⟨fun i => term i+q i,r,⟨max (n+1) bound,?_⟩,hr,?_⟩
      · intro i hi
        have ne : i≠n-d := by omega
        simp [term,single,ne,hq i (by omega),Semiring.add_zero]
      · intro j
        have h : f j - product term b j = product q b j+r j := eq j
        rw [productAdd]
        grind

theorem lastNonzero {K : Type} [OfNat K 0] (f : Nat → K) (n : Nat) (bound : Below f n)
    (i : Nat) (active : f i≠0) : ∃ e, f e≠0 ∧ Below f (e+1) := by
  classical
  induction n with
  | zero => exact False.elim (active (bound i (Nat.zero_le _)))
  | succ n ih =>
    by_cases h : f n=0
    · apply ih
      intro j hj
      by_cases eq : j=n
      · exact eq ▸ h
      · exact bound j (by omega)
    · exact ⟨n,h,bound⟩

theorem divisionUnique {K : Type} [Field K] (b f q t r s : Nat → K) (d : Nat)
    (bb : Below b (d+1)) (lead : b d≠0) (fq : Finite q) (ft : Finite t)
    (rb : Below r d) (sb : Below s d) (first : ∀ j, f j=product q b j+r j)
    (second : ∀ j, f j=product t b j+s j) : q=t ∧ r=s := by
  classical
  have eq : q=t := by
    funext i
    apply Classical.byContradiction
    intro apart
    obtain ⟨m,hq⟩ := fq
    obtain ⟨n,ht⟩ := ft
    let diff := fun j => q j - t j
    have bound : Below diff (max m n) := by
      intro j hj
      simp only [diff,hq j (by omega),ht j (by omega)]
      grind
    have nonzero : diff i≠0 := fun h => apart (AddCommGroup.sub_eq_zero_iff.mp h)
    obtain ⟨e,he,tail⟩ := lastNonzero diff _ bound i nonzero
    have top := productTop diff b e d tail bb
    rw [show diff=(fun j => q j-t j) from rfl,productSub] at top
    have eq := (first (e+d)).symm.trans (second (e+d))
    rw [rb _ (by omega),sb _ (by omega),Semiring.add_zero,Semiring.add_zero] at eq
    rw [eq] at top
    have bad : diff e*b d=0 := by change (q e - t e)*b d=0; grind
    exact (Field.of_mul_eq_zero bad).elim he lead
  refine ⟨eq,?_⟩
  funext j
  have h := (first j).symm.trans (second j)
  rw [eq] at h
  grind
end Coefficients`;

export const rootTail = `theorem rootsInTail {K : Type} [Field K] (p : DenseNonzero K) (c a : K) (rs : List K)
    (distinct : (a::rs).Nodup) (roots : ∀ x, x∈a::rs → (DenseNonzero.next c p).eval x=0) :
    ∀ x, x∈rs → (p.synthetic a).eval x=0 := by
  intro x hx
  apply remainingRoots p c a x (roots a (List.mem_cons_self ..)) (roots x (List.mem_cons_of_mem _ hx))
  rintro rfl
  exact (List.nodup_cons.mp distinct).1 hx`;
