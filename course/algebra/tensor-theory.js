import {zeroScalarAction} from './module-theory.js';

export const tensorPairings = `structure AddMap (M N : Type) [AdditiveGroup M] [AdditiveGroup N] where
  run : M → N
  add (x y : M) : run (x+y)=run x+run y
structure Biadditive (X Y T : Type) [AdditiveGroup X] [AdditiveGroup Y] [AdditiveGroup T] where
  pair : X → Y → T
  left (a b : X) (c : Y) : pair (a+b) c=pair a c+pair b c
  right (a : X) (b c : Y) : pair a (b+c)=pair a b+pair a c

theorem addMapZero {M N : Type} [AdditiveGroup M] [AdditiveGroup N] (f : AddMap M N) : f.run 0=0 := by
  have eq := f.add 0 0
  rw [AdditiveGroup.zero_add] at eq
  apply additiveCancel (a:=f.run 0)
  exact eq.symm.trans (additiveRightZero _).symm

def RepresentsTensor {X Y T : Type} [AdditiveGroup X] [AdditiveGroup Y] [AdditiveGroup T]
    (j : Biadditive X Y T) := ∀ (M : Type) [AdditiveGroup M] (b : Biadditive X Y M),
    ∃ f : AddMap T M, (∀ x y,f.run (j.pair x y)=b.pair x y) ∧
      ∀ g : AddMap T M,(∀ x y,g.run (j.pair x y)=b.pair x y) → ∀ t,g.run t=f.run t

abbrev CycleZ (n : Nat) := FactorRing (principalIdeal (n:Int))
def barZ (n : Nat) (z : Int) : CycleZ n := classOf _ z
theorem clockEquality (n : Nat) (z v : Int) : barZ n z=barZ n v ↔ (n:Int)∣z-v := by
  change classOf _ z=classOf _ v ↔ _
  rw [classDiff]
  constructor
  · rintro ⟨r,h⟩
    exact ⟨r,(Int.sub_eq_add_neg ..).trans (h.trans (Int.mul_comm ..))⟩
  · rintro ⟨r,h⟩
    exact ⟨r,(Int.sub_eq_add_neg ..).symm.trans (h.trans (Int.mul_comm ..))⟩

def smallerCycle {m d : Nat} (div : d∣m) : RingMap (CycleZ m) (CycleZ d) where
  toFun := Quotient.lift (barZ d) fun a b h => (clockEquality d a b).mpr
    (Int.dvd_trans (Int.natCast_dvd_natCast.mpr div) ((clockEquality m a b).mp (Quotient.sound h)))
  map_add x y := Quotient.inductionOn₂ x y fun _ _=>rfl
  map_mul x y := Quotient.inductionOn₂ x y fun _ _=>rfl

def cyclicPair (m n : Nat) : Biadditive (CycleZ m) (CycleZ n) (CycleZ (m.gcd n)) where
  pair x y := (smallerCycle (Nat.gcd_dvd_left m n)).toFun x*(smallerCycle (Nat.gcd_dvd_right m n)).toFun y
  left x y c := by
    change (smallerCycle _).toFun (x+y)*_=_+_
    rw [(smallerCycle (Nat.gcd_dvd_left m n)).map_add,RingLaws.add_mul]
  right x y z := by
    change _*(smallerCycle _).toFun (y+z)=_+_
    rw [(smallerCycle (Nat.gcd_dvd_right m n)).map_add,RingLaws.mul_add]

theorem copiesZero {A : Type} [AdditiveGroup A] (n : Int) : signedCopies n (0:A)=0 := by
  have eq := copiesDistribute n (0:A) 0
  rw [AdditiveGroup.zero_add] at eq
  apply additiveCancel (a:=signedCopies n 0)
  exact eq.symm.trans (additiveRightZero _).symm

theorem ensureDescends {m : Nat} {A : Type} [AdditiveGroup A] (t : A) (kill : signedCopies m t=0)
    {a b : Int} (h : SameMod (principalIdeal (m:Int)) a b) : signedCopies a t=signedCopies b t := by
  obtain ⟨_,⟨r,rfl⟩,eq⟩ := h
  rw [eq,sumCopies,timesCopies,kill,copiesZero,additiveRightZero]

def liftGenerator {m : Nat} {A : Type} [AdditiveGroup A] (t : A) (kill : signedCopies m t=0) : AddMap (CycleZ m) A where
  run := Quotient.lift (fun a=>signedCopies a t) (fun _ _ h=>ensureDescends t kill h)
  add x y := Quotient.inductionOn₂ x y fun a b=>sumCopies a b t

theorem mapCopies {d : Nat} {A : Type} [AdditiveGroup A] (f : AddMap (CycleZ d) A) (a : Int) :
    f.run (barZ d a)=signedCopies a (f.run (barZ d 1)) := by
  apply sameWalk (fun z=>f.run (barZ d z)) (fun z=>signedCopies z (f.run (barZ d 1))) (f.run (barZ d 1)) _ _ _ a
  · exact addMapZero f
  · exact fun z=>f.add (barZ d z) (barZ d 1)
  · exact fun z=>oneMoreCopy z _

def tensorGen {m n : Nat} {A : Type} [AdditiveGroup A] (b : Biadditive (CycleZ m) (CycleZ n) A) :=
  b.pair (barZ m 1) (barZ n 1)

theorem evaluatePair {m n : Nat} {A : Type} [AdditiveGroup A] (b : Biadditive (CycleZ m) (CycleZ n) A) (u v : Int) :
    b.pair (barZ m u) (barZ n v)=signedCopies (u*v) (tensorGen b) := by
  let left : AddMap (CycleZ m) A := ⟨fun x=>b.pair x (barZ n v),fun x y=>b.left x y _⟩
  let right : AddMap (CycleZ n) A := ⟨b.pair (barZ m 1),b.right _⟩
  exact (mapCopies left u).trans ((congrArg (signedCopies u) (mapCopies right v)).trans (timesCopies u v _).symm)

theorem barModulus (m : Nat) : barZ m m=0 :=
  (clockEquality m m 0).mpr (by rw [Int.sub_zero]; exact Int.dvd_refl _)

theorem annihilators {m n : Nat} {A : Type} [AdditiveGroup A] (b : Biadditive (CycleZ m) (CycleZ n) A) :
    signedCopies m (tensorGen b)=0 ∧ signedCopies n (tensorGen b)=0 := by
  let l : AddMap (CycleZ m) A := ⟨fun x=>b.pair x (barZ n 1),fun x y=>b.left x y _⟩
  let r : AddMap (CycleZ n) A := ⟨b.pair (barZ m 1),b.right _⟩
  have left := (mapCopies l (m:Int)).symm.trans ((congrArg l.run (barModulus m)).trans (addMapZero l))
  have right := (mapCopies r (n:Int)).symm.trans ((congrArg r.run (barModulus n)).trans (addMapZero r))
  exact ⟨left,right⟩`;

export const liftTensorMap = `theorem factorPure {m n : Nat} {A : Type} [AdditiveGroup A] (b : Biadditive (CycleZ m) (CycleZ n) A)
    (kill : signedCopies (m.gcd n:Int) (tensorGen b)=0) (x : CycleZ m) (y : CycleZ n) :
    (liftGenerator (tensorGen b) kill).run ((cyclicPair m n).pair x y)=b.pair x y :=
  Quotient.inductionOn₂ x y fun a c=>(evaluatePair b a c).symm

theorem tensorMapUnique {m n : Nat} {A : Type} [AdditiveGroup A] (b : Biadditive (CycleZ m) (CycleZ n) A)
    (kill : signedCopies (m.gcd n:Int) (tensorGen b)=0) (g : AddMap (CycleZ (m.gcd n)) A)
    (agrees : ∀ x y,g.run ((cyclicPair m n).pair x y)=b.pair x y) (t : CycleZ (m.gcd n)) :
    g.run t=(liftGenerator (tensorGen b) kill).run t := by
  apply fromRepresentatives _ t
  intro k
  have atOne := agrees (barZ m 1) (barZ n 1)
  change g.run (barZ (m.gcd n) 1)=tensorGen b at atOne
  exact (mapCopies g k).trans (congrArg (signedCopies k) atOne)`;

export const coprimeTensor = `theorem coprimeTensorZero {m n : Nat} (cop : m.Coprime n) (z : CycleZ (m.gcd n)) : z=0 := by
  apply fromRepresentatives _ z
  intro a
  apply (clockEquality _ a 0).mpr
  rw [cop.gcd_eq_one]
  exact Int.one_dvd _`;

export const idealProducts = `inductive IMem {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (I : Ideal R) : M → Prop where
  | generator (r : R) (x : M) : I.mem r → IMem I (r • x)
  | zero : IMem I 0
  | sum {x y} : IMem I x → IMem I y → IMem I (x+y)
  | neg {x} : IMem I x → IMem I (-x)

${zeroScalarAction}

theorem moduleScalarNeg {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (r : R) (x : M) : r • (-x)= -(r • x) := by
  apply additiveCancel (a:=r • x)
  rw [← LeftModule.smul_add,additiveRightNeg,moduleZeroScalarValue,additiveRightNeg]

def idealTimesModule {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (I : Ideal R) : Submodule R M where
  mem := IMem I
  zero := .zero
  add := .sum
  neg := .neg
  scalar r {x} h := by
    induction h with
    | generator a x ha => rw [←LeftModule.mul_smul]; exact .generator _ _ (I.left r ha)
    | zero => rw [moduleZeroScalarValue]; exact .zero
    | sum h k ih jh => rw [LeftModule.smul_add]; exact .sum ih jh
    | neg h ih => rw [moduleScalarNeg]; exact .neg ih

abbrev ReducedModule {R : Type} (M : Type) [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (I : Ideal R) := ModuleQuotient (idealTimesModule (M:=M) I)
def reduceVector {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (I : Ideal R) (x : M) : ReducedModule M I := modClass _ x`;

export const reducedTensors = `${idealProducts}

def quotientPairing {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (I : Ideal R) (x : M) : FactorRing I → ReducedModule M I :=
  Quotient.lift (fun r=>reduceVector I (r • x)) (by
    rintro a b ⟨j,hj,eq⟩
    apply Quotient.sound
    exact ⟨j • x,IMem.generator j x hj,by rw [eq,LeftModule.add_smul]⟩)

structure BalancedReduction {R : Type} (M A : Type) [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    [AdditiveGroup A] (I : Ideal R) extends Biadditive M (FactorRing I) A where
  balance (r : R) (x : M) (q : FactorRing I) : pair (r • x) q=pair x (classOf I r*q)

theorem reduceOnePair {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (I : Ideal R) (x : M) : quotientPairing I x 1=reduceVector I x :=
  congrArg (reduceVector I) (LeftModule.one_smul (R:=R) x)

def balancedProduct {R M : Type} [RingLaws R] [RingWithOne R] [CommProduct R] [AdditiveGroup M] [LeftModule R M]
    (I : Ideal R) : BalancedReduction M (ReducedModule M I) I where
  pair := quotientPairing I
  left a b q := fromRepresentatives I (P:=fun q=>quotientPairing I (a+b) q=quotientPairing I a q+quotientPairing I b q) q fun r=>congrArg (reduceVector I) (LeftModule.smul_add r a b)
  right x p q := fromRepresentativePairs I (P:=fun p q=>quotientPairing I x (p+q)=quotientPairing I x p+quotientPairing I x q) p q fun a b=>congrArg (reduceVector I) (LeftModule.add_smul a b x)
  balance r x q := fromRepresentatives I (P:=fun q=> quotientPairing I (r • x) q=quotientPairing I x (classOf I r*q)) q fun a=>
    congrArg (reduceVector I) ((LeftModule.mul_smul a r x).symm.trans (congrArg (fun c=>c • x) (CommProduct.comm a r)))

theorem killsIdealProducts {R M A : Type} [RingLaws R] [RingWithOne R] [CommProduct R]
    [AdditiveGroup M] [LeftModule R M] [AdditiveGroup A] {I : Ideal R} (b : BalancedReduction M A I)
    {x} (h : IMem I x) : b.pair x 1=0 := by
  let f : AddMap M A := ⟨fun x=>b.pair x 1,fun x y=>b.left x y 1⟩
  induction h with
  | generator a m ha =>
    rw [b.balance,RingWithOne.mul_one,(projectionKernel I a).mpr ha]
    exact addMapZero (⟨b.pair m,b.right m⟩ : AddMap (FactorRing I) A)
  | zero => exact addMapZero f
  | sum h k ih jh => rw [b.left,ih,jh,AdditiveGroup.zero_add]
  | neg h ih =>
    rename_i w
    apply additiveCancel (a:=b.pair w 1)
    rw [additiveRightZero,←b.left,additiveRightNeg]
    exact (addMapZero f).trans ih.symm

def descendReduction {R M A : Type} [RingLaws R] [RingWithOne R] [CommProduct R]
    [AdditiveGroup M] [LeftModule R M] [AdditiveGroup A] {I : Ideal R} (b : BalancedReduction M A I) :
    AddMap (ReducedModule M I) A where
  run := Quotient.lift (fun x=>b.pair x 1) (by
    rintro a c ⟨j,hj,rfl⟩
    rw [b.left,killsIdealProducts b hj,additiveRightZero])
  add p q := Quotient.inductionOn₂ p q fun a c=>b.left a c 1

theorem descentPairs {R M A : Type} [RingLaws R] [RingWithOne R] [CommProduct R]
    [AdditiveGroup M] [LeftModule R M] [AdditiveGroup A] {I : Ideal R} (b : BalancedReduction M A I) (x : M) (q : FactorRing I) :
    (descendReduction b).run (quotientPairing I x q)=b.pair x q := by
  apply fromRepresentatives I q
  intro a
  change b.pair (a • x) 1=b.pair x (classOf I a)
  rw [b.balance,RingWithOne.mul_one]

theorem uniqueDescent {R M A : Type} [RingLaws R] [RingWithOne R] [CommProduct R]
    [AdditiveGroup M] [LeftModule R M] [AdditiveGroup A] {I : Ideal R} (b : BalancedReduction M A I)
    (g : AddMap (ReducedModule M I) A) (agrees : ∀ x q,g.run (quotientPairing I x q)=b.pair x q) (z : ReducedModule M I) :
    g.run z=(descendReduction b).run z := Quotient.inductionOn z fun x=>by
      have eq := agrees x 1
      rw [reduceOnePair] at eq
      exact eq`;

export const uniqueTensor = `def addIdentity (A : Type) [AdditiveGroup A] : AddMap A A := ⟨id,fun _ _=>rfl⟩
def addCompose {A B C : Type} [AdditiveGroup A] [AdditiveGroup B] [AdditiveGroup C]
    (g : AddMap B C) (f : AddMap A B) : AddMap A C := ⟨fun x=>g.run (f.run x),fun x y=>(congrArg g.run (f.add x y)).trans (g.add _ _)⟩

theorem equalOnTensors {X Y T M : Type} [AdditiveGroup X] [AdditiveGroup Y] [AdditiveGroup T] [AdditiveGroup M]
    (j : Biadditive X Y T) (universal : RepresentsTensor j) (b : Biadditive X Y M) (f g : AddMap T M)
    (first : ∀ x y,f.run (j.pair x y)=b.pair x y) (second : ∀ x y,g.run (j.pair x y)=b.pair x y) (z : T) :
    f.run z=g.run z := by
  obtain ⟨h,_,unique⟩ := universal M b
  exact (unique f first z).trans (unique g second z).symm

theorem tensorIsomorphism {X Y A B : Type} [AdditiveGroup X] [AdditiveGroup Y] [AdditiveGroup A] [AdditiveGroup B]
    (a : Biadditive X Y A) (b : Biadditive X Y B) (ua : RepresentsTensor a) (ub : RepresentsTensor b) :
    ∃ (f : AddMap A B) (g : AddMap B A), (∀ x y, f.run (a.pair x y)=b.pair x y) ∧
      (∀ x,g.run (f.run x)=x) ∧ (∀ y,f.run (g.run y)=y) := by
  obtain ⟨f,hf,_⟩ := ua B b
  obtain ⟨g,hg,_⟩ := ub A a
  refine ⟨f,g,hf,?_,?_⟩
  · exact equalOnTensors a ua a (addCompose g f) (addIdentity A)
      (fun x y=>(congrArg g.run (hf x y)).trans (hg x y)) (fun _ _=>rfl)
  · exact equalOnTensors b ub b (addCompose f g) (addIdentity B)
      (fun x y=>(congrArg f.run (hg x y)).trans (hf x y)) (fun _ _=>rfl)`;
