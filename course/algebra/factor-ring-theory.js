export const factorRelation = `theorem shuffledSum {R : Type} [RingLaws R] (a b c d : R) :
    (a+b)+(c+d)=(a+c)+(b+d) := by
  rw [RingLaws.add_assoc, ← RingLaws.add_assoc b c d, RingLaws.add_comm b c,
    RingLaws.add_assoc c b d, ← RingLaws.add_assoc]

theorem negativeSum {R : Type} [RingLaws R] (a b : R) : -(a+b)=(-a)+(-b) := by
  apply cancelSum (a:=a+b)
  rw [ringAddNeg, shuffledSum, ringAddNeg, ringAddNeg, ringAddZero]

def kernelIdeal {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) : Ideal R where
  mem := ringKernel f
  zero := ringMapZero f
  add {a b} ha hb := by
    change f.toFun a=0 at ha
    change f.toFun b=0 at hb
    change f.toFun (a+b)=0
    rw [f.map_add, ha, hb, RingLaws.zero_add]
  neg {a} ha := by
    change f.toFun a=0 at ha
    change f.toFun (-a)=0
    have atZero := RingLaws.neg_add (0:S)
    rw [ringAddZero] at atZero
    rw [ringMapNeg, ha, atZero]
  left r {a} ha := (kernelAbsorb f r _ ha).1
  right r {a} ha := (kernelAbsorb f r _ ha).2

def SameMod {R : Type} [RingLaws R] (I : Ideal R) (a b : R) : Prop :=
  ∃ i, I.mem i ∧ a=b+i

theorem modSymm {R : Type} [RingLaws R] (I : Ideal R) {a b : R}
    (h : SameMod I a b) : SameMod I b a := by
  obtain ⟨i,hi,eq⟩ := h
  exact ⟨-i,I.neg hi,by rw [eq,RingLaws.add_assoc,ringAddNeg,ringAddZero]⟩

theorem modTrans {R : Type} [RingLaws R] (I : Ideal R) {a b c : R}
    (ab : SameMod I a b) (bc : SameMod I b c) : SameMod I a c := by
  obtain ⟨i,hi,eq⟩ := ab
  obtain ⟨j,hj,eq'⟩ := bc
  exact ⟨j+i,I.add hj hi,by rw [eq,eq',RingLaws.add_assoc]⟩

def idealRelation {R : Type} [RingLaws R] (I : Ideal R) : Setoid R where
  r := SameMod I
  iseqv := ⟨fun x => ⟨0,I.zero,(ringAddZero x).symm⟩,modSymm I,modTrans I⟩

abbrev FactorRing {R : Type} [RingLaws R] (I : Ideal R) := Quotient (idealRelation I)
def classOf {R : Type} [RingLaws R] (I : Ideal R) (a : R) : FactorRing I :=
  Quotient.mk (idealRelation I) a

theorem sumSameMod {R : Type} [RingLaws R] (I : Ideal R) {a b c d : R}
    (ab : SameMod I a b) (cd : SameMod I c d) : SameMod I (a+c) (b+d) := by
  obtain ⟨i,hi,h⟩ := ab
  obtain ⟨j,hj,k⟩ := cd
  exact ⟨i+j,I.add hi hj,by rw [h,k,shuffledSum]⟩

theorem negSameMod {R : Type} [RingLaws R] (I : Ideal R) {a b : R}
    (ab : SameMod I a b) : SameMod I (-a) (-b) := by
  obtain ⟨i,hi,h⟩ := ab
  exact ⟨-i,I.neg hi,by rw [h,negativeSum]⟩`;

export const factorOperations = `def factorOp {R : Type} [RingLaws R] (I : Ideal R) (op : R → R → R)
    (compat : ∀ {a b c d}, SameMod I a b → SameMod I c d → SameMod I (op a c) (op b d))
    (x y : FactorRing I) : FactorRing I :=
  Quotient.liftOn₂ x y (fun a c => classOf I (op a c))
    (fun _ _ _ _ h k => Quotient.sound (compat h k))

instance {R : Type} [RingLaws R] (I : Ideal R) : RingLaws (FactorRing I) where
  add := factorOp I (·+·) (sumSameMod I)
  neg := Quotient.lift (fun a => classOf I (-a)) (fun _ _ h => Quotient.sound (negSameMod I h))
  mul := factorOp I (·*·) (productSameMod I)
  ofNat := classOf I 0
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => congrArg (classOf I) (RingLaws.add_assoc a b c)
  add_comm x y := Quotient.inductionOn₂ x y fun a b => congrArg (classOf I) (RingLaws.add_comm a b)
  zero_add x := Quotient.inductionOn x fun a => congrArg (classOf I) (RingLaws.zero_add a)
  neg_add x := Quotient.inductionOn x fun a => congrArg (classOf I) (RingLaws.neg_add a)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c => congrArg (classOf I) (RingLaws.mul_assoc a b c)
  mul_add x y z := Quotient.inductionOn₃ x y z fun a b c => congrArg (classOf I) (RingLaws.mul_add a b c)
  add_mul x y z := Quotient.inductionOn₃ x y z fun a b c => congrArg (classOf I) (RingLaws.add_mul a b c)

instance {R : Type} [RingLaws R] [RingWithOne R] (I : Ideal R) : RingWithOne (FactorRing I) where
  ofNat := classOf I 1
  one_mul x := Quotient.inductionOn x fun a => congrArg (classOf I) (RingWithOne.one_mul a)
  mul_one x := Quotient.inductionOn x fun a => congrArg (classOf I) (RingWithOne.mul_one a)

def quotientProjection {R : Type} [RingLaws R] (I : Ideal R) : RingMap R (FactorRing I) where
  toFun := classOf I
  map_add _ _ := rfl
  map_mul _ _ := rfl

theorem diffUndo {R : Type} [RingLaws R] (a b : R) : b+(a + -b)=a := by
  rw [RingLaws.add_comm a (-b), ← RingLaws.add_assoc, ringAddNeg, RingLaws.zero_add]

theorem mapDifference {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) (a b : R) :
    f.toFun (a + -b)=f.toFun a + -f.toFun b := by rw [f.map_add,ringMapNeg]

theorem fromRepresentatives {R : Type} [RingLaws R] (I : Ideal R)
    {P : FactorRing I → Prop} (q : FactorRing I) (h : ∀ a, P (classOf I a)) : P q :=
  Quotient.inductionOn q h

theorem fromRepresentativePairs {R : Type} [RingLaws R] (I : Ideal R)
    {P : FactorRing I → FactorRing I → Prop} (q t : FactorRing I)
    (h : ∀ a b, P (classOf I a) (classOf I b)) : P q t := Quotient.inductionOn₂ q t h`;

export const mapToImage = `abbrev ImageRing {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) :=
  {y : S // ringImage f y}

theorem imageSum {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) {y z : S}
    (hy : ringImage f y) (hz : ringImage f z) : ringImage f (y+z) := by
  obtain ⟨a,rfl⟩ := hy
  obtain ⟨b,rfl⟩ := hz
  exact ⟨a+b,f.map_add a b⟩

instance {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) : RingLaws (ImageRing f) where
  add x y := ⟨x.val+y.val, imageSum f x.property y.property⟩
  neg x := ⟨-x.val, by obtain ⟨a,ha⟩ := x.property; exact ⟨-a, (ringMapNeg f a).trans (congrArg Neg.neg ha)⟩⟩
  mul x y := ⟨x.val*y.val, ringImageProduct f x.property y.property⟩
  ofNat := ⟨0,0,ringMapZero f⟩
  add_assoc x y z := Subtype.ext (RingLaws.add_assoc x.val y.val z.val)
  add_comm x y := Subtype.ext (RingLaws.add_comm x.val y.val)
  zero_add x := Subtype.ext (RingLaws.zero_add x.val)
  neg_add x := Subtype.ext (RingLaws.neg_add x.val)
  mul_assoc x y z := Subtype.ext (RingLaws.mul_assoc x.val y.val z.val)
  mul_add x y z := Subtype.ext (RingLaws.mul_add x.val y.val z.val)
  add_mul x y z := Subtype.ext (RingLaws.add_mul x.val y.val z.val)

def kernelLift {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) :
    FactorRing (kernelIdeal f) → ImageRing f :=
  Quotient.lift (fun a => ⟨f.toFun a,a,rfl⟩)
    (fun a b h => Subtype.ext ((kernelCongruence f a b).mp h))

def kernelRingMap {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) :
    RingMap (FactorRing (kernelIdeal f)) (ImageRing f) where
  toFun := kernelLift f
  map_add p q := fromRepresentativePairs _ (P:=fun x y => kernelLift f (x+y)=kernelLift f x + kernelLift f y) p q fun a b => Subtype.ext (f.map_add a b)
  map_mul p q := fromRepresentativePairs _ (P:=fun x y => kernelLift f (x*y)=kernelLift f x * kernelLift f y) p q fun a b => Subtype.ext (f.map_mul a b)`;

export const isoConstructor = `structure RingIso (R S : Type) [RingLaws R] [RingLaws S] extends RingMap R S where
  injective : Function.Injective toFun
  surjective : Function.Surjective toFun

def asRingIso {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S)
    (hi : Function.Injective f.toFun) (hs : Function.Surjective f.toFun) : RingIso R S :=
  ⟨f,hi,hs⟩`;

export const quotientOnto = `theorem quotientOntoIso {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S)
    (onto : Function.Surjective f.toFun) : ∃ e : RingIso (FactorRing (kernelIdeal f)) S,∀ x,e.toFun (classOf _ x)=f.toFun x := by
  let e : RingMap (FactorRing (kernelIdeal f)) S := {
    toFun := fun q=>(kernelLift f q).val
    map_add := fun a b=>congrArg Subtype.val ((kernelRingMap f).map_add a b)
    map_mul := fun a b=>congrArg Subtype.val ((kernelRingMap f).map_mul a b) }
  have inj : Function.Injective e.toFun := fun {_ _} h=>liftInjective f (Subtype.ext h)
  have sur : Function.Surjective e.toFun := by
    intro y
    obtain ⟨x,h⟩ := onto y
    exact ⟨classOf _ x,h⟩
  exact ⟨asRingIso e inj sur,fun _=>rfl⟩`;
