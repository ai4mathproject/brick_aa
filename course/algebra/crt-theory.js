export const productRing = `instance {R S : Type} [RingLaws R] [RingLaws S] : RingLaws (R × S) where
  add x y := (x.1+y.1,x.2+y.2)
  neg x := (-x.1,-x.2)
  mul x y := (x.1*y.1,x.2*y.2)
  ofNat := (0,0)
  add_assoc a b c := Prod.ext (RingLaws.add_assoc a.1 b.1 c.1) (RingLaws.add_assoc a.2 b.2 c.2)
  add_comm a b := Prod.ext (RingLaws.add_comm a.1 b.1) (RingLaws.add_comm a.2 b.2)
  zero_add a := Prod.ext (RingLaws.zero_add a.1) (RingLaws.zero_add a.2)
  neg_add a := Prod.ext (RingLaws.neg_add a.1) (RingLaws.neg_add a.2)
  mul_assoc a b c := Prod.ext (RingLaws.mul_assoc a.1 b.1 c.1) (RingLaws.mul_assoc a.2 b.2 c.2)
  mul_add a b c := Prod.ext (RingLaws.mul_add a.1 b.1 c.1) (RingLaws.mul_add a.2 b.2 c.2)
  add_mul a b c := Prod.ext (RingLaws.add_mul a.1 b.1 c.1) (RingLaws.add_mul a.2 b.2 c.2)`;

export const crtDefinitions = `${productRing}

def meetIdeal {R : Type} [RingLaws R] (I J : Ideal R) : Ideal R where
  mem x := I.mem x ∧ J.mem x
  zero := ⟨I.zero,J.zero⟩
  add h k := ⟨I.add h.1 k.1,J.add h.2 k.2⟩
  neg h := ⟨I.neg h.1,J.neg h.2⟩
  left r {a} h := ⟨I.left r h.1,J.left r h.2⟩
  right r {a} h := ⟨I.right r h.1,J.right r h.2⟩

def Comaximal {R : Type} [RingLaws R] [RingWithOne R] (I J : Ideal R) : Prop :=
  ∃ u v, I.mem u ∧ J.mem v ∧ u+v=1

theorem combineClasses {R : Type} [RingLaws R] {I J : Ideal R} {a b : R}
    (h : SameMod (meetIdeal I J) a b) : classOf I a=classOf I b ∧ classOf J a=classOf J b := by
  obtain ⟨i,hi,eq⟩ := h
  exact ⟨Quotient.sound ⟨i,hi.1,eq⟩,Quotient.sound ⟨i,hi.2,eq⟩⟩

def splitResidues {R : Type} [RingLaws R] (I J : Ideal R) : RingMap (FactorRing (meetIdeal I J)) (FactorRing I × FactorRing J) where
  toFun := Quotient.lift (fun a => (classOf I a,classOf J a)) fun _ _ h =>
    Prod.ext (combineClasses h).1 (combineClasses h).2
  map_add p q := Quotient.inductionOn₂ p q fun _ _ => rfl
  map_mul p q := Quotient.inductionOn₂ p q fun _ _ => rfl

theorem inDifference {R : Type} [RingLaws R] (I : Ideal R) {a b : R}
    (eq : classOf I a=classOf I b) : I.mem (a + -b) := by
  obtain ⟨i,hi,h⟩ := Quotient.exact eq
  rw [h,RingLaws.add_comm b i,RingLaws.add_assoc,ringAddNeg,ringAddZero]
  exact hi

theorem classSum {R : Type} [RingLaws R] (I : Ideal R) (a b : R) :
    classOf I (a+b)=classOf I a+classOf I b := rfl
theorem classProduct {R : Type} [RingLaws R] (I : Ideal R) (a b : R) :
    classOf I (a*b)=classOf I a*classOf I b := rfl`;
