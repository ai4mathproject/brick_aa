export const integerAction = `instance (priority := low) coreAdditive (M : Type) [AdditiveGroup M] : Lean.Grind.AddCommGroup M where
  zero := 0
  add := (·+·)
  neg := Neg.neg
  sub x y := x + -y
  add_zero := additiveRightZero
  add_comm := AdditiveGroup.comm
  add_assoc := AdditiveGroup.assoc
  neg_add_cancel := AdditiveGroup.neg_add
  sub_eq_add_neg _ _ := rfl

def copies {M : Type} [AdditiveGroup M] : Nat → M → M
  | 0, _ => 0
  | n+1, x => copies n x + x

def signedCopies {M : Type} [AdditiveGroup M] : Int → M → M
  | .ofNat n, x => copies n x
  | .negSucc n, x => -(copies (n+1) x)

theorem oneMoreCopy {M : Type} [AdditiveGroup M] (z : Int) (x : M) :
    signedCopies (z+1) x=signedCopies z x+x := by
  cases z with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change 0 = -(0+x)+x
      rw [AdditiveGroup.zero_add,AdditiveGroup.neg_add]
    | succ n =>
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega]
      change -(copies (n+1) x)= -(copies (n+1) x + x)+x
      rw [Lean.Grind.AddCommGroup.neg_add,AdditiveGroup.assoc,AdditiveGroup.neg_add,additiveRightZero]

theorem signedInduction {P : Int → Prop} (zero : P 0) (forward : ∀ z, P z → P (z+1))
    (backward : ∀ z, P (z+1) → P z) : ∀ z, P z := by
  intro z
  cases z with
  | ofNat n => induction n with
    | zero => exact zero
    | succ n ih => exact forward _ ih
  | negSucc n => induction n with
    | zero => exact backward (-1) (by simpa only [show (-1:Int)+1=0 by decide] using zero)
    | succ n ih => apply backward; simpa only [show Int.negSucc (n+1)+1=Int.negSucc n by omega] using ih

theorem sameWalk {M : Type} [AdditiveGroup M] (F G : Int → M) (x : M)
    (start : F 0=G 0) (stepF : ∀ z,F (z+1)=F z+x) (stepG : ∀ z,G (z+1)=G z+x) :
    ∀ z,F z=G z := by
  refine signedInduction (P:=fun z => F z=G z) start ?_ ?_
  · intro z eq
    rw [stepF,stepG,eq]
  · intro z next
    apply additiveCancel (a:=x)
    rw [AdditiveGroup.comm x (F z),AdditiveGroup.comm x (G z),← stepF,← stepG]
    exact next

theorem sumCopies {M : Type} [AdditiveGroup M] (a b : Int) (x : M) :
    signedCopies (a+b) x = signedCopies a x + signedCopies b x := by
  apply sameWalk (fun n => signedCopies (a+n) x) (fun n => signedCopies a x + signedCopies n x) x _ _ _ b
  · simp only [Int.add_zero]; exact (additiveRightZero _).symm
  · intro z
    change signedCopies (a+(z+1)) x = signedCopies (a+z) x+x
    rw [← Int.add_assoc,oneMoreCopy]
  · intro z
    change signedCopies a x + signedCopies (z+1) x=(signedCopies a x+signedCopies z x)+x
    rw [oneMoreCopy,AdditiveGroup.assoc]

theorem copiesDistribute {M : Type} [AdditiveGroup M] (n : Int) (x y : M) :
    signedCopies n (x+y)=signedCopies n x+signedCopies n y := by
  apply sameWalk (fun z => signedCopies z (x+y)) (fun z => signedCopies z x+signedCopies z y)
    (x+y) _ _ _ n
  · exact (additiveRightZero (0:M)).symm
  · exact fun z => oneMoreCopy z (x+y)
  · intro z
    change signedCopies (z+1) x+signedCopies (z+1) y=(signedCopies z x+signedCopies z y)+(x+y)
    rw [oneMoreCopy,oneMoreCopy,AdditiveGroup.assoc,← AdditiveGroup.assoc x,
      AdditiveGroup.comm x (signedCopies z y),AdditiveGroup.assoc,← AdditiveGroup.assoc]

theorem timesCopies {M : Type} [AdditiveGroup M] (m n : Int) (x : M) :
    signedCopies (m*n) x = signedCopies m (signedCopies n x) := by
  apply sameWalk (fun z => signedCopies (z*n) x) (fun z => signedCopies z (signedCopies n x))
    (signedCopies n x) _ _ _ m
  · simp only [Int.zero_mul]; rfl
  · intro z
    change signedCopies ((z+1)*n) x=signedCopies (z*n) x+signedCopies n x
    rw [Int.add_mul,Int.one_mul,sumCopies]
  · exact fun z => oneMoreCopy z (signedCopies n x)

def integerScalars (M : Type) [AdditiveGroup M] : LeftModule Int M where
  smul := signedCopies
  one_smul x := AdditiveGroup.zero_add x
  mul_smul := timesCopies
  add_smul := sumCopies
  smul_add := copiesDistribute`;

export const submoduleRelation = `def ModSub {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (U : Submodule R M) (x y : M) : Prop := ∃ u, U.mem u ∧ x=y+u`;

export const quotientModule = `def subRelation {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (U : Submodule R M) : Setoid M where
  r := ModSub U
  iseqv := {
    refl := fun x => ⟨0,U.zero,(additiveRightZero x).symm⟩
    symm := by
      rintro x y ⟨u,hu,rfl⟩
      exact ⟨-u,U.neg hu,by rw [AdditiveGroup.assoc,additiveRightNeg,additiveRightZero]⟩
    trans := by
      rintro x y z ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      exact ⟨v+u,U.add hv hu,AdditiveGroup.assoc ..⟩ }

abbrev ModuleQuotient {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (U : Submodule R M) := Quotient (subRelation U)
def modClass {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (U : Submodule R M) (x : M) : ModuleQuotient U := Quotient.mk _ x

def modSum {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (U : Submodule R M) (x y : ModuleQuotient U) : ModuleQuotient U :=
  Quotient.liftOn₂ x y (fun a b => modClass U (a+b)) (by
    rintro a b c d ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
    apply Quotient.sound
    exact ⟨u+v,U.add hu hv,by rw [AdditiveGroup.assoc,← AdditiveGroup.assoc u,
      AdditiveGroup.comm u d,AdditiveGroup.assoc,← AdditiveGroup.assoc]⟩)

instance {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (U : Submodule R M) : AdditiveGroup (ModuleQuotient U) where
  add := modSum U
  neg := Quotient.lift (fun x => modClass U (-x)) (by
    rintro a b ⟨u,hu,rfl⟩
    exact Quotient.sound ⟨-u,U.neg hu,Lean.Grind.AddCommGroup.neg_add ..⟩)
  ofNat := modClass U 0
  assoc a b c := Quotient.inductionOn₃ a b c fun x y z => congrArg (modClass U) (AdditiveGroup.assoc x y z)
  comm a b := Quotient.inductionOn₂ a b fun x y => congrArg (modClass U) (AdditiveGroup.comm x y)
  zero_add a := Quotient.inductionOn a fun x => congrArg (modClass U) (AdditiveGroup.zero_add x)
  neg_add a := Quotient.inductionOn a fun x => congrArg (modClass U) (AdditiveGroup.neg_add x)

instance {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (U : Submodule R M) : LeftModule R (ModuleQuotient U) where
  smul r := Quotient.lift (fun a => modClass U (r • a)) (fun _ _ h => Quotient.sound (scalarRespectsSub U r h))
  one_smul a := Quotient.inductionOn a fun x => congrArg (modClass U) (LeftModule.one_smul (R:=R) x)
  mul_smul r s a := Quotient.inductionOn a fun x => congrArg (modClass U) (LeftModule.mul_smul r s x)
  add_smul r s a := Quotient.inductionOn a fun x => congrArg (modClass U) (LeftModule.add_smul r s x)
  smul_add r a b := Quotient.inductionOn₂ a b fun x y => congrArg (modClass U) (LeftModule.smul_add r x y)`;

export const scalarRestriction = `def restrictScalars {R S : Type} [RingLaws R] [RingWithOne R] [RingLaws S] [RingWithOne S]
    (f : RingMap R S) (one : f.toFun 1=1) : LeftModule R S where
  smul r x := f.toFun r*x
  one_smul x := by change f.toFun 1*x=x; rw [one,RingWithOne.one_mul]
  mul_smul r s x := by change f.toFun (r*s)*x=f.toFun r*(f.toFun s*x); rw [f.map_mul,RingLaws.mul_assoc]
  add_smul r s x := by change f.toFun (r+s)*x=f.toFun r*x+f.toFun s*x; rw [f.map_add,RingLaws.add_mul]
  smul_add r x y := RingLaws.mul_add (f.toFun r) x y`;

export const paritySequence = `${scalarRestriction}

def parityRing : RingMap Int (Fin 2) where
  toFun := residue 1
  map_add x y := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [Fin.val_add,Int.natCast_emod,Int.natCast_add,residueValue,residueValue,residueValue]
    exact Int.add_emod x y _
  map_mul x y := by
    apply Fin.ext
    apply Int.ofNat_inj.mp
    rw [Fin.val_mul,Int.natCast_emod,Int.natCast_mul,residueValue,residueValue,residueValue]
    exact Int.mul_emod x y _

instance parityScalars : LeftModule Int (Fin 2) := restrictScalars parityRing rfl

def doubleMap : LinearMap Int Int Int where
  run x := 2*x
  add := Int.mul_add 2
  scalar r x := by change 2*(r*x)=r*(2*x); rw [← Int.mul_assoc,Int.mul_comm 2 r,Int.mul_assoc]

def parityMap : LinearMap Int Int (Fin 2) where
  run := parityRing.toFun
  add := parityRing.map_add
  scalar := parityRing.map_mul

theorem parityZero (x : Int) : parityMap.run x=0 ↔ (2:Int) ∣ x := by
  constructor
  · intro eq
    have val := residueValue 1 x
    change residue 1 x=0 at eq
    rw [eq] at val
    exact Int.dvd_iff_emod_eq_zero.mpr val.symm
  · intro h
    apply Fin.ext
    change (x % 2).toNat=0
    rw [Int.dvd_iff_emod_eq_zero.mp h]
    rfl

theorem mapZeroToZero {N : Type} [AdditiveGroup N] [LeftModule Int N] (f : LinearMap Int (Fin 2) N) :
    f.run 0=0 := mapZeroLinear f

theorem twoEqualCopies (x : Int) (h : x+x=0) : x=0 := by omega

theorem zeroNotOneModTwo : (0:Fin 2)≠1 := by decide

theorem readNaturalTwo (x : Fin 2) : parityMap.run x.val=x := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  exact (residueValue 1 _).trans (standardReading 1 x)`;
