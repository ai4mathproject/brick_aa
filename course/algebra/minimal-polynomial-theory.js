export const minimalPolynomialTools = `open Lean.Grind Coefficients
structure Evaluation (K E : Type) [Field K] [Field E] (incl : RingEmbedding K E) (a : E)
    extends RingMap (Polynomial K) E where
  onConstant (k : K) : toFun (constant k)=incl.toFun k
  onVariable : toFun (X K)=a

def Vanishing {K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E}
    (ev : Evaluation K E incl a) (f : Polynomial K) : Prop := ev.toFun f=0

def AlgebraicAt {K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E}
    (ev : Evaluation K E incl a) : Prop := ∃ f : Polynomial K, f ≠ 0 ∧ Vanishing ev f

structure MinimalAt {K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E}
    (ev : Evaluation K E incl a) (m : Polynomial K) (d : Nat) : Prop where
  monic : m.coeff d=1
  bounded : Below m.coeff (d+1)
  vanishes : Vanishing ev m
  least (r : Polynomial K) : Below r.coeff d → Vanishing ev r → r=0

theorem minimalLead {K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E}
    {ev : Evaluation K E incl a} {m : Polynomial K} {d : Nat} (h : MinimalAt ev m d) : m.coeff d≠0 := by
  rw [h.monic]
  exact Ne.symm Field.zero_ne_one

theorem divideFormal {K : Type} [Field K] (f m : Polynomial K) (d : Nat) (bound : Below m.coeff (d+1))
    (lead : m.coeff d≠0) : ∃ q r : Polynomial K, Below r.coeff d ∧ f=q*m+r := by
  obtain ⟨n,hf⟩ := f.finite
  obtain ⟨q,r,hq,small,eq⟩ := longDivision m.coeff d bound lead n f.coeff hf
  exact ⟨⟨q,hq⟩,⟨r,d,small⟩,small,extPolynomial eq⟩

theorem vanishRemainder {K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E}
    (ev : Evaluation K E incl a) {f q m r : Polynomial K} (split : f=q*m+r)
    (zeroM : Vanishing ev m) (zeroF : Vanishing ev f) : Vanishing ev r := by
  change ev.toFun m=0 at zeroM
  change ev.toFun f=0 at zeroF
  rw [split,ev.map_add,ev.map_mul,zeroM,Semiring.mul_zero,AddCommMonoid.zero_add] at zeroF
  exact zeroF`;

export const fieldModels = `theorem orderedMinusOneNonsquare {K : Type} [Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] : Quad.NoRoot (-1:K) 0 := by
  intro x eq
  have sq := OrderedRing.sq_nonneg (a:=x)
  rw [Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at sq
  rw [Semiring.zero_mul,Semiring.add_zero] at eq
  rw [eq] at sq
  have pos : (0:K)<1 := OrderedRing.zero_lt_one
  grind

theorem rootTwoCondition : Quad.NoRoot (2:Rat) 0 := by
  intro x
  rw [Semiring.zero_mul,Semiring.add_zero]
  exact sqrtTwoNotRational x

def rootTwoField : Field (Quad Rat 2 0) := Quad.asField 2 0 rootTwoCondition

def inverseIso {A B : Type} [RingLaws A] [RingLaws B] (e : RingIso A B) :
    Nonempty (RingIso B A) := by
  classical
  let g (b : B) := Classical.choose (e.surjective b)
  have hit (b : B) : e.toFun (g b)=b := Classical.choose_spec (e.surjective b)
  let map : RingMap B A := {
    toFun := g
    map_add := fun x y => e.injective (by rw [hit,e.map_add,hit,hit])
    map_mul := fun x y => e.injective (by rw [hit,e.map_mul,hit,hit]) }
  refine ⟨asRingIso map ?_ ?_⟩
  · intro x y eq
    exact (hit x).symm.trans ((congrArg e.toFun eq).trans (hit y))
  · intro a
    exact ⟨e.toFun a,e.injective (hit _)⟩`;

export const leastPolynomialDegree = `open Lean.Grind Coefficients
theorem leastDegreeWitness (P : Nat → Prop) (w : ∃ n,P n) : ∃ d,P d ∧ ∀ e,P e → d≤e := by
  classical
  obtain ⟨n,h⟩ := w
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ e,e<n ∧ P e
    · obtain ⟨e,below,he⟩ := smaller
      exact ih e below he
    · exact ⟨n,h,fun e he => Nat.le_of_not_gt (fun lt => smaller ⟨e,lt,he⟩)⟩

theorem polynomialHasTop {K : Type} [Field K] (f : Polynomial K) (nz : f≠0) :
    ∃ d, f.coeff d≠0 ∧ Below f.coeff (d+1) := by
  classical
  have someCoeff : ∃ i, f.coeff i≠0 := by
    apply Classical.byContradiction
    intro all
    apply nz
    apply extPolynomial
    intro i
    exact Classical.byContradiction fun bad => all ⟨i,bad⟩
  obtain ⟨i,hi⟩ := someCoeff
  obtain ⟨n,hn⟩ := f.finite
  exact lastNonzero f.coeff n hn i hi`;

export const polynomialPrincipalIdeals = `theorem idealGeneratedByLeast {K : Type} [Field K] (I : Ideal (Polynomial K))
    (m : Polynomial K) (hm : I.mem m) (nz : m≠0) :
    ∃ g, I.mem g ∧ ∀ f, I.mem f → ∃ q, f=q*g := by
  let P (d : Nat) := ∃ g : Polynomial K, I.mem g ∧ g.coeff d≠0 ∧ Below g.coeff (d+1)
  obtain ⟨n,top,bound⟩ := polynomialHasTop m nz
  obtain ⟨d,⟨g,member,lead,upper⟩,least⟩ := leastDegreeWitness P ⟨n,m,hm,top,bound⟩
  refine ⟨g,member,?_⟩
  intro f inside
  obtain ⟨q,r,small,eq⟩ := divideFormal f g d upper lead
  have undo : f + -(q*g)=r := by rw [eq,RingLaws.add_comm (q*g) r,RingLaws.add_assoc,ringAddNeg,ringAddZero]
  have ir := I.add inside (I.neg (I.left q member))
  rw [undo] at ir
  have zero : r=0 := by
    apply Classical.byContradiction
    intro nonzero
    obtain ⟨e,he,tail⟩ := polynomialHasTop r nonzero
    exact he (small e (least e ⟨r,ir,he,tail⟩))
  exact ⟨q,by rw [eq,zero,ringAddZero]⟩

theorem maximalNonzeroPrincipalPrime {R : Type} [RingLaws R] [RingWithOne R] [DomainLaws R] [CommProduct R]
    (P : Ideal R) (prime : PrimeIdeal P) (m : R) (member : P.mem m) (nz : m≠0)
    (multiples : ∀ f, P.mem f → ∃ q,f=q*m)
    (principal : ∀ J : Ideal R,J.mem m → ∃ j,J.mem j ∧ ∀ f,J.mem f → ∃ q,f=q*j) :
    MaximalIdeal P := by
  refine ⟨prime.1,?_⟩
  intro J contains proper a ha
  obtain ⟨j,hj,gen⟩ := principal J (contains m member)
  obtain ⟨t,eq⟩ := gen m (contains m member)
  have jt : P.mem (t*j) := eq ▸ member
  rcases prime.2 t j jt with factor | generator
  · obtain ⟨u,hu⟩ := multiples t factor
    have relation : m*(u*j)=m*1 := by
      rw [RingWithOne.mul_one,← RingLaws.mul_assoc,CommProduct.comm m u,← hu,← eq]
    have unit := domainLeftInjective m nz relation
    exact False.elim (proper (unit ▸ J.left u hj))
  · obtain ⟨q,rfl⟩ := gen a ha
    exact P.left q generator`;

export const algebraicInverses = `theorem kernelPrimeField {K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E}
    (ev : Evaluation K E incl a) : PrimeIdeal (kernelIdeal ev.toRingMap) := by
  constructor
  · intro atOne
    change ev.toFun (constant 1)=0 at atOne
    rw [ev.onConstant,incl.map_one] at atOne
    exact Field.zero_ne_one atOne.symm
  · intro x y z
    change ev.toFun (x*y)=0 at z
    rw [ev.map_mul] at z
    exact Field.of_mul_eq_zero z

theorem polynomialValueInverse {K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E}
    (ev : Evaluation K E incl a) (m : Polynomial K) (d : Nat) (minimal : MinimalAt ev m d)
    (f : Polynomial K) (nonzero : ev.toFun f≠0) : ∃ r : Polynomial K, ev.toFun r*ev.toFun f=1 := by
  let I := kernelIdeal ev.toRingMap
  have nz : m≠0 := fun eq => minimalLead minimal (congrArg (fun z : Polynomial K => z.coeff d) eq)
  have max := maximalNonzeroPrincipalPrime I (kernelPrimeField ev) m minimal.vanishes nz
    (fun z hz => (minimalDivides ev m d minimal z).mp hz) (fun J h => idealGeneratedByLeast J m h nz)
  have one : (enlargeIdeal I f).mem 1 := by
    apply Classical.byContradiction
    intro proper
    exact nonzero (max.2 (enlargeIdeal I f) (enlargeContains I f) proper f (enlargeHasGenerator I f))
  obtain ⟨i,r,hi,eq⟩ := one
  have hit := congrArg ev.toFun eq
  change ev.toFun i=0 at hi
  change ev.toFun (constant 1)=ev.toFun (i+r*f) at hit
  rw [ev.onConstant,incl.map_one,ev.map_add,ev.map_mul,hi,AddCommMonoid.zero_add] at hit
  exact ⟨r,hit.symm⟩`;

export const minimalExistence = `open Lean.Grind Coefficients
theorem chooseMinimal {K E : Type} [Field K] [Field E] {incl : RingEmbedding K E} {a : E}
    (ev : Evaluation K E incl a) (alg : AlgebraicAt ev) : ∃ m d, MinimalAt ev m d := by
  obtain ⟨f,nz,zero⟩ := alg
  obtain ⟨n,top,upper⟩ := polynomialHasTop f nz
  let P (j : Nat) := ∃ g : Polynomial K, Vanishing ev g ∧ g.coeff j≠0 ∧ Below g.coeff (j+1)
  obtain ⟨d,⟨g,hg,lead,bound⟩,least⟩ := leastDegreeWitness P ⟨n,f,zero,top,upper⟩
  let m := constant (g.coeff d)⁻¹ * g
  refine ⟨m,d,?_⟩
  constructor
  · exact (constantTimes _ _ _).trans (Field.inv_mul_cancel lead)
  · intro i hi
    rw [show m=constant (g.coeff d)⁻¹*g from rfl,constantTimes,bound i hi,Semiring.mul_zero]
  · change ev.toFun (constant (g.coeff d)⁻¹*g)=0
    change ev.toFun g=0 at hg
    rw [ev.map_mul,hg,Semiring.mul_zero]
  · intro r small vanishes
    apply Classical.byContradiction
    intro nonzero
    obtain ⟨j,hj,tail⟩ := polynomialHasTop r nonzero
    exact hj (small j (least j ⟨r,vanishes,hj,tail⟩))`;
