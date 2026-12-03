export const idealCorrespondence = `def IdealInclusion {R : Type} [RingLaws R] (I J : Ideal R) := ∀ x,I.mem x → J.mem x

theorem membershipRespects {R : Type} [RingLaws R] (I J : Ideal R) (le : IdealInclusion I J)
    {a b : R} (rel : SameMod I a b) : J.mem a ↔ J.mem b := by
  have back {u v : R} (h : SameMod I u v) (hv : J.mem v) : J.mem u := by
    obtain ⟨j,hj,rfl⟩ := h
    exact J.add hv (le j hj)
  exact ⟨back (modSymm I rel),back rel⟩
def downwardIdeal {R : Type} [RingLaws R] (I J : Ideal R) (le : IdealInclusion I J) : Ideal (FactorRing I) where
  mem := Quotient.lift J.mem (fun _ _ h=>propext (membershipRespects I J le h))
  zero := J.zero
  add {p q} := Quotient.inductionOn₂ p q fun _ _=>J.add
  neg {p} := Quotient.inductionOn p fun _=>J.neg
  left r {q} := Quotient.inductionOn₂ r q fun a _=>J.left a
  right r {q} := Quotient.inductionOn₂ r q fun a _=>J.right a

def upwardIdeal {R : Type} [RingLaws R] (I : Ideal R) (A : Ideal (FactorRing I)) : Ideal R where
  mem x:=A.mem (classOf I x)
  zero:=A.zero
  add:=A.add
  neg:=A.neg
  left r {_} := A.left (classOf I r)
  right r {_} := A.right (classOf I r)

theorem pullIncludes {R : Type} [RingLaws R] (I : Ideal R) (A : Ideal (FactorRing I)) : IdealInclusion I (upwardIdeal I A) := by
  intro a ha
  change A.mem (classOf I a)
  rw [(projectionKernel I a).mpr ha]
  exact A.zero

def betweenQuotients {R : Type} [RingLaws R] (I J : Ideal R) (le : IdealInclusion I J) :
    RingMap (FactorRing I) (FactorRing J) where
  toFun := Quotient.lift (classOf J) (by
    rintro a b ⟨j,h,eq⟩
    exact Quotient.sound ⟨j,le _ h,eq⟩)
  map_add x y := Quotient.inductionOn₂ x y fun _ _=>rfl
  map_mul x y := Quotient.inductionOn₂ x y fun _ _=>rfl

theorem sameIdealByMembers {R : Type} [RingLaws R] {A B : Ideal R} (same : ∀x,A.mem x ↔ B.mem x) : A=B := by
  cases A;cases B;congr;exact funext (fun x=>propext (same x))`;

export const idealProductLaws = `theorem productIdealIntoIntersection {R : Type} [RingLaws R] (I J : Ideal R) {x : R}
    (h : IdealSpan (fun w=>∃ a b,I.mem a ∧ J.mem b ∧ w=a*b) x) : I.mem x ∧ J.mem x := by
  apply extendGenerators (meetIdeal I J) _ h
  rintro _ ⟨a,b,ha,hb,rfl⟩
  exact ⟨I.right b ha,J.left a hb⟩`;
