export const moduleProducts = `instance productAddition {M N : Type} [AdditiveGroup M] [AdditiveGroup N] : AdditiveGroup (M×N) where
  add a b := (a.1+b.1,a.2+b.2)
  neg a := (-a.1,-a.2)
  ofNat := (0,0)
  assoc _ _ _ := Prod.ext (AdditiveGroup.assoc ..) (AdditiveGroup.assoc ..)
  comm _ _ := Prod.ext (AdditiveGroup.comm ..) (AdditiveGroup.comm ..)
  zero_add _ := Prod.ext (AdditiveGroup.zero_add _) (AdditiveGroup.zero_add _)
  neg_add _ := Prod.ext (AdditiveGroup.neg_add _) (AdditiveGroup.neg_add _)
instance productModule {R M N : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [AdditiveGroup N]
    [LeftModule R M] [LeftModule R N] : LeftModule R (M×N) where
  smul r x := (r • x.1,r • x.2)
  one_smul _ := Prod.ext (LeftModule.one_smul _) (LeftModule.one_smul _)
  mul_smul _ _ _ := Prod.ext (LeftModule.mul_smul ..) (LeftModule.mul_smul ..)
  add_smul _ _ _ := Prod.ext (LeftModule.add_smul ..) (LeftModule.add_smul ..)
  smul_add _ _ _ := Prod.ext (LeftModule.smul_add ..) (LeftModule.smul_add ..)`;

export const smithRelation = `def oldRelation (x : Int×Int) := ∃ a b : Int,x.1=2*a+2*b ∧ x.2=6*b
def diagRelation (x : Int×Int) := (2:Int)∣x.1 ∧ (6:Int)∣x.2`;

export const smithQuotient = `def diagSub : Submodule Int (Int×Int) where
  mem := diagRelation
  zero := ⟨Int.dvd_zero _,Int.dvd_zero _⟩
  add h k := ⟨Int.dvd_add h.1 k.1,Int.dvd_add h.2 k.2⟩
  neg h := ⟨Int.dvd_neg.mpr h.1,Int.dvd_neg.mpr h.2⟩
  scalar r {x} h := ⟨Int.dvd_mul_of_dvd_right h.1,Int.dvd_mul_of_dvd_right h.2⟩

def presentedSub : Submodule Int (Int×Int) where
  mem := oldRelation
  zero := (diagonalSmith _).mpr diagSub.zero
  add {x y} hx hy := (diagonalSmith _).mpr (diagSub.add ((diagonalSmith x).mp hx) ((diagonalSmith y).mp hy))
  neg {x} hx := (diagonalSmith _).mpr (diagSub.neg ((diagonalSmith x).mp hx))
  scalar r {x} hx := (diagonalSmith _).mpr (diagSub.scalar r ((diagonalSmith x).mp hx))

def smithCoordinates (x : Int×Int) := (residue 1 x.1,residue 5 x.2)
theorem reductionDiff (n : Nat) (x y : Int) : residue n x=residue n y ↔ ((n+1:Nat):Int)∣x-y := by
  rw [Int.dvd_iff_emod_eq_zero,← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  constructor
  · intro eq
    exact (residueValue n x).symm.trans ((congrArg (fun a : Fin (n+1) => (a.val:Int)) eq).trans (residueValue n y))
  · intro eq
    apply Fin.ext
    exact congrArg Int.toNat eq
theorem sameSmith (x y : Int×Int) : ModSub presentedSub x y ↔ smithCoordinates x=smithCoordinates y := by
  constructor
  · rintro ⟨r,hr,eq⟩
    have div := (diagonalSmith r).mp hr
    have first := congrArg Prod.fst eq
    have second := congrArg Prod.snd eq
    change x.1=y.1+r.1 at first
    change x.2=y.2+r.2 at second
    exact Prod.ext ((reductionDiff 1 ..).mpr ((show x.1-y.1=r.1 by omega) ▸ div.1)) ((reductionDiff 5 ..).mpr ((show x.2-y.2=r.2 by omega) ▸ div.2))
  · intro eq
    have one := (reductionDiff 1 ..).mp (congrArg Prod.fst eq)
    have two := (reductionDiff 5 ..).mp (congrArg Prod.snd eq)
    exact ⟨(x.1-y.1,x.2-y.2),(diagonalSmith _).mpr ⟨one,two⟩,
      Prod.ext (by change x.1=y.1+(x.1-y.1); omega) (by change x.2=y.2+(x.2-y.2); omega)⟩

def readSmith : ModuleQuotient presentedSub → Fin 2×Fin 6 := Quotient.lift smithCoordinates (fun _ _ h=>(sameSmith _ _).mp h)
theorem liftSmithSurjective : Function.Surjective readSmith := by
  intro pair
  refine ⟨modClass presentedSub ((pair.1.val:Int),(pair.2.val:Int)),?_⟩
  apply Prod.ext
  · apply Fin.ext; apply Int.ofNat_inj.mp; exact (residueValue 1 _).trans (standardReading 1 _)
  · apply Fin.ext; apply Int.ofNat_inj.mp; exact (residueValue 5 _).trans (standardReading 5 _)
theorem quotientPairProof {P : ModuleQuotient presentedSub → ModuleQuotient presentedSub → Prop}
    (x y : ModuleQuotient presentedSub) (h : ∀ a b,P (modClass presentedSub a) (modClass presentedSub b)) : P x y :=
  Quotient.inductionOn₂ x y h
theorem clockSum (n : Nat) (x y : Int) : residue n (x+y)=residue n x+residue n y := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Fin.val_add,Int.natCast_emod,Int.natCast_add,residueValue,residueValue,residueValue]
  exact Int.add_emod x y _
theorem smithAdd (x y : ModuleQuotient presentedSub) :
    readSmith (x+y)=((readSmith x).1+(readSmith y).1,(readSmith x).2+(readSmith y).2) := by
  apply quotientPairProof x y
  intro a b
  exact Prod.ext (clockSum 1 a.1 b.1) (clockSum 5 a.2 b.2)`;
