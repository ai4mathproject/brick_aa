export const buchbergerTools = `open Lean.Grind
abbrev PlanePoly (K : Type) [CommRing K] := PolynomialAlgebra K Bool
def firstVar (K : Type) [CommRing K] : PlanePoly K := variablePoly K false
def secondVar (K : Type) [CommRing K] : PlanePoly K := variablePoly K true
def pairIdeal {R : Type} [RingLaws R] (u v : R) := generatedIdeal (fun x=>x=u ∨ x=v)
theorem leftGenerator {R : Type} [RingLaws R] (u v : R) : (pairIdeal u v).mem u := IdealSpan.generator (Or.inl rfl)
theorem rightGenerator {R : Type} [RingLaws R] (u v : R) : (pairIdeal u v).mem v := IdealSpan.generator (Or.inr rfl)

def MonomialDivides (u v : Nat × Nat) := u.1≤v.1 ∧ u.2≤v.2
def lexEarlier (u v : Nat × Nat) := u.1<v.1 ∨ (u.1=v.1 ∧ u.2<v.2)
def monomialLCM (u v : Nat × Nat) := (max u.1 v.1,max u.2 v.2)

theorem firstOverlap {R : Type} [CommRing R] (x y : R) :
    y*(x*y-1)-x*(y*y-1)=x-y := by grind
theorem reverseReduction {R : Type} [CommRing R] (x y : R) :
    x*y-1=y*(x-y)+(y*y-1) := by grind
theorem secondOverlap {R : Type} [CommRing R] (x y : R) :
    (y*y)*(x-y)-x*(y*y-1)=(x-y)-y*(y*y-1) := by grind
theorem reduceSquare {R : Type} [CommRing R] (x y : R) :
    x*x-1=(x+y)*(x-y)+(y*y-1) := by grind

theorem idealSubtract {R : Type} [CommRing R] (I : Ideal R) {a b : R} (ha : I.mem a) (hb : I.mem b) :
    I.mem (a-b) := (Ring.sub_eq_add_neg a b).symm ▸ I.add ha (I.neg hb)`;

export const groebnerRemainders = `theorem noReduction (a b : Nat) (x : ¬MonomialDivides (1,0) (a,b)) (yy : ¬MonomialDivides (0,2) (a,b)) :
    (a,b)=(0,0) ∨ (a,b)=(0,1) := by
  change ¬(1≤a ∧ 0≤b) at x
  change ¬(0≤a ∧ 2≤b) at yy
  have az : a=0 := by omega
  have choice : b=0 ∨ b=1 := by omega
  rcases choice with h|h <;> simp [az,h]

theorem evalAtBothOne (K : Type) [Field K] :
    let x := firstVar K
    let y := secondVar K
    ¬(pairIdeal (x*y-1) (y*y-1)).mem y := by
  dsimp only
  let f := formalEvaluation (identityPolynomialBase K) rfl (fun _ : Bool => (1:K))
  intro h
  have zero : f.toFun (secondVar K)=0 := by
    apply extendGenerators (kernelIdeal f) _ h
    rintro v (rfl|rfl)
    all_goals
      change f.toFun (_ + -_)=0
      rw [f.map_add,ringMapNeg f,f.map_mul]
      change 1*1+ -(1:K)=0
      rw [Semiring.one_mul,ringAddNeg]
  exact Field.zero_ne_one zero.symm`;

export const secondReduction = `theorem reduceOverlapCertificate {R : Type} [CommRing R] (x y : R) :
    (y*y)*(x-y)-x*(y*y-1) = (1:R)*(x-y)+(-y)*(y*y-1) := by grind`;
