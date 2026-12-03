export const derivativeRules = `open Lean.Grind PolyFactors
def evalListOver {K E : Type} [Field K] [Field E] (i : RingEmbedding K E) (f : List K) (x : E) :=
  listEval (f.map i.toFun) x

def slope {K : Type} [CommRing K] : List K → K → K
  | [], _ => 0
  | _::cs,x => listEval cs x + slope cs x*x

theorem slopePlus {K : Type} [CommRing K] (f g : List K) (x : K) :
    slope (plus f g) x=slope f x+slope g x := by
  induction f generalizing g with
  | nil => simp [plus,slope,AddCommMonoid.zero_add]
  | cons c cs ih =>
    cases g with
    | nil => simp [plus,slope,Semiring.add_zero]
    | cons b bs => simp only [plus,slope,evalPlus,ih]; grind

theorem slopeScale {K : Type} [CommRing K] (c : K) (f : List K) (x : K) :
    slope (scale c f) x=c*slope f x := by
  induction f with
  | nil => simp [scale,slope,Semiring.mul_zero]
  | cons a f ih => change listEval (scale c f) x+slope (scale c f) x*x=c*(listEval f x+slope f x*x); rw [evalScale,ih]; grind

theorem slopeTimes {K : Type} [CommRing K] (f g : List K) (x : K) :
    slope (times f g) x=slope f x*listEval g x+listEval f x*slope g x := by
  induction f with
  | nil => simp [times,slope,listEval,Semiring.zero_mul,Semiring.add_zero]
  | cons a f ih =>
    cases f with
    | nil => simp [times,slopeScale,slope,listEval,Semiring.zero_mul,AddCommMonoid.zero_add,Semiring.add_zero]
    | cons b f =>
      rw [times,slopePlus,slopeScale]
      change a*slope g x+(listEval (times (b::f) g) x+slope (times (b::f) g) x*x)=
        (listEval (b::f) x+slope (b::f) x*x)*listEval g x+(listEval (b::f) x*x+a)*slope g x
      rw [evalTimes,ih]
      grind

theorem evalLinear {K : Type} [CommRing K] (a x : K) : listEval [-a,1] x=x-a := by
  simp only [listEval,Semiring.zero_mul,AddCommMonoid.zero_add,Semiring.one_mul]
  grind

theorem doubleRootZero {K : Type} [Field K] (a : K) (q : List K) :
    slope (times [-a,1] (times [-a,1] q)) a=0 := by
  rw [slopeTimes,evalTimes,evalLinear]
  simp only [AddCommGroup.sub_self,Semiring.zero_mul,Semiring.mul_zero,Semiring.add_zero]

def SeparableCoeffs {K : Type} [Field K] (cs : List K) : Prop :=
  ∀ (E : FieldModel) (i : RingEmbedding K E.values) (x : E.values),
    evalListOver i cs x=0 → slope (cs.map i.toFun) x≠0

def NormalRootProperty {K E : FieldModel} (i : RingEmbedding K.values E.values) : Prop :=
  ∀ (f : DenseNonzero K.values), Irreducible f → (∃ a,evalListOver i (denseCoefficients f) a=0) →
    ∀ (F : FieldModel) (j : RingEmbedding E.values F.values) (y : F.values),
      evalListOver (chainEmbedding i j) (denseCoefficients f) y=0 → ∃ x,j.toFun x=y

theorem rationalNumerals {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) :
    i.toFun 2=(2:E.values) ∧ i.toFun 3=(3:E.values) := by
  have a := i.map_add 1 1
  have b := i.map_add 2 1
  have two : (1:rationalBase.values)+1=2 := by change (1:Rat)+1=2; grind
  have three : (2:rationalBase.values)+1=3 := by change (2:Rat)+1=3; grind
  rw [two,i.map_one] at a
  rw [three,i.map_one,a] at b
  constructor <;> grind

theorem rationalTwoNonzero {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) : (2:E.values)≠0 := by
  intro z
  have h := (rationalNumerals i).1.trans z
  have bad := i.injective (h.trans (ringMapZero i.toRingMap).symm)
  exact (by decide : (2:Rat)≠0) bad

theorem rationalThreeNonzero {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) : (3:E.values)≠0 := by
  intro z
  have h := (rationalNumerals i).2.trans z
  have bad := i.injective (h.trans (ringMapZero i.toRingMap).symm)
  exact (by decide : (3:Rat)≠0) bad

theorem cubicValue {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) (x : E.values) :
    evalListOver i (denseCoefficients cubicOverQ) x=x*x*x-2 := by
  change (((0*x+i.toFun 1)*x+i.toFun 0)*x+i.toFun 0)*x+i.toFun (-2)=_
  rw [i.map_one,ringMapZero i.toRingMap,ringMapNeg i.toRingMap,(rationalNumerals i).1]
  grind

theorem cubicSlope {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) (x : E.values) :
    slope ((denseCoefficients cubicOverQ).map i.toFun) x=3*(x*x) := by
  change slope [i.toFun (-2),i.toFun 0,i.toFun 0,i.toFun 1] x=_
  rw [i.map_one,ringMapZero i.toRingMap]
  simp only [slope,listEval]
  grind`;

export const conjugateTools = `theorem noCubeUnity {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K] :
    Quad.NoRoot (-1:K) (-1:K) := by
  intro x eq
  have sq := OrderedRing.sq_nonneg (a:=2*x+1)
  rw [Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] at sq
  have scaled := congrArg (fun z : K => 4*z) eq
  have h : (2*x+1)*(2*x+1)= -3 := by grind
  rw [h] at sq
  have positive : (0:K)<1 := OrderedRing.zero_lt_one
  grind

def cubeOverfield (E : FieldModel) (absent : Quad.NoRoot (-1:E.values) (-1:E.values)) : FieldModel :=
  ⟨Quad E.values (-1) (-1),Quad.asField (-1) (-1) absent⟩

theorem conjugateOutside {E : FieldModel} (a : E.values) (nz : a≠0) :
    ¬∃ v, (Quad.inclusion (-1:E.values) (-1)).toFun v=(⟨0,a⟩ : Quad E.values (-1) (-1)) := by
  rintro ⟨v,eq⟩
  exact nz (congrArg Quad.root eq).symm

theorem rotatedCube {E : FieldModel} (a : E.values) (cube : a*a*a=2) :
    let y : Quad E.values (-1) (-1) := ⟨0,a⟩
    Quad.times (Quad.times y y) y=Quad.scalar (2:E.values) := by
  dsimp only
  apply Quad.ext <;> simp only [Quad.times,Quad.scalar] <;> grind

theorem missingConjugate {E : FieldModel} (i : RingEmbedding rationalBase.values E.values) (a : E.values)
    (cube : a*a*a=2) (absent : Quad.NoRoot (-1:E.values) (-1)) :
    ∃ (F : FieldModel) (j : RingEmbedding E.values F.values) (y : F.values),
      evalListOver (chainEmbedding i j) (denseCoefficients cubicOverQ) y=0 ∧ ¬∃ x,j.toFun x=y := by
  let F := cubeOverfield E absent
  let j : RingEmbedding E.values F.values := Quad.inclusion (-1) (-1)
  let y : F.values := ⟨0,a⟩
  have castTwo : (2:F.values)=Quad.scalar (2:E.values) := ((rationalNumerals (chainEmbedding i j)).1).symm.trans (congrArg j.toFun (rationalNumerals i).1)
  have yz : y*y*y=2 := (rotatedCube a cube).trans castTwo.symm
  have nz : a≠0 := by intro z; rw [z,Semiring.zero_mul,Semiring.zero_mul] at cube; exact rationalTwoNonzero i cube.symm
  exact ⟨F,j,y,by rw [cubicValue,yz,AddCommGroup.sub_self],conjugateOutside a nz⟩`;

export const rootsOfCubic = `theorem cubeRootsAfterAdjunction {K : Type} [Field K] (a : K) (cube : a*a*a=2) :
    let z : Quad K (-1) (-1) := Quad.gen (-1) (-1)
    let u : Quad K (-1) (-1) := Quad.scalar a
    (u*u*u=Quad.scalar (2:K)) ∧ ((u*z)*(u*z)*(u*z)=Quad.scalar (2:K)) ∧
      ((u*(z*z))*(u*(z*z))*(u*(z*z))=Quad.scalar (2:K)) := by
  change let z := Quad.gen (-1:K) (-1:K); let u : Quad K (-1) (-1) := Quad.scalar a
         Quad.times (Quad.times u u) u=Quad.scalar (2:K) ∧
         Quad.times (Quad.times (Quad.times u z) (Quad.times u z)) (Quad.times u z)=Quad.scalar (2:K) ∧
         Quad.times (Quad.times (Quad.times u (Quad.times z z)) (Quad.times u (Quad.times z z))) (Quad.times u (Quad.times z z))=Quad.scalar (2:K)
  dsimp only
  constructor
  · apply Quad.ext <;> simp only [Quad.times,Quad.scalar,Quad.gen] <;> grind
  constructor <;> apply Quad.ext <;> simp only [Quad.times,Quad.scalar,Quad.gen] <;> grind`;

export const subfieldDefinitions = `structure SubfieldIn (K : Type) [Field K] where
  mem : K → Prop
  zero : mem 0
  one : mem 1
  plus {x y} : mem x → mem y → mem (x+y)
  negative {x} : mem x → mem (-x)
  times {x y} : mem x → mem y → mem (x*y)
  inverse {x} : mem x → x≠0 → mem x⁻¹

def GeneratedBy {K E : FieldModel} (i : RingEmbedding K.values E.values) (X : E.values → Prop) : Prop :=
  ∀ S : SubfieldIn E.values, (∀ a,S.mem (i.toFun a)) → (∀ x,X x → S.mem x) → ∀ x,S.mem x`;

export const splittingAndPowers = `theorem tripleFactorization {F : Type} [Field F] (a z : F) (primitive : z*z+z+1=0) :
    times [-a,1] (times [-(a*z),1] [-(a*(z*z)),1])=[-(a*a*a),0,0,1] := by
  simp [times,scale,plus]
  grind

theorem cubeUnityRelation {E : FieldModel} (irr : Quad.NoRoot (-1:E.values) (-1:E.values)) :
    let F := cubeOverfield E irr
    let z : F.values := Quad.gen (-1:E.values) (-1)
    z*z+z+1=0 := by
  change Quad.plus (Quad.plus (Quad.times (Quad.gen (-1:E.values) (-1)) (Quad.gen (-1:E.values) (-1))) _) (Quad.scalar 1)=Quad.scalar 0
  apply Quad.ext <;> simp only [Quad.gen,Quad.plus,Quad.times,Quad.scalar] <;> grind

theorem recoverUnity {K : Type} [Field K] (a : K) (nz : a≠0) :
    Quad.times (Quad.scalar a⁻¹) (Quad.times (Quad.scalar a) (Quad.gen (-1:K) (-1)))=Quad.gen (-1:K) (-1) := by
  have inv := Field.inv_mul_cancel nz
  apply Quad.ext <;> simp only [Quad.gen,Quad.times,Quad.scalar] <;> grind

theorem wholeAfterUnity {E : FieldModel} (irr : Quad.NoRoot (-1:E.values) (-1:E.values))
    (S : SubfieldIn (cubeOverfield E irr).values) (base : ∀ x:E.values,S.mem (Quad.scalar x))
    (unity : S.mem (Quad.gen (-1:E.values) (-1))) (p : (cubeOverfield E irr).values) : S.mem p := by
  rw [← Quad.coordinates p]
  exact S.plus (base _) (S.times (base _) unity)

def xPower {K : Type} [CommRing K] : Nat → List K
  | 0 => [1]
  | n+1 => 0::xPower n

theorem valuePower {K : Type} [CommRing K] (n : Nat) (x : K) : listEval (xPower n) x=x^n := by
  induction n with
  | zero => simp [xPower,listEval,Semiring.pow_zero,Semiring.zero_mul,AddCommMonoid.zero_add]
  | succ n ih => simp [xPower,listEval,ih,Semiring.pow_succ,Semiring.add_zero]

attribute [local instance] Semiring.natCast
theorem slopePower {K : Type} [CommRing K] (n : Nat) (x : K) :
    slope (xPower (n+1)) x = ((n+1:Nat):K)*x^n := by
  induction n with
  | zero => simp [xPower,listEval,slope,Semiring.pow_zero,Semiring.zero_mul,AddCommMonoid.zero_add,Semiring.add_zero,Semiring.natCast_one,Semiring.one_mul]
  | succ n ih =>
    change listEval (xPower (n+1)) x + slope (xPower (n+1)) x*x=_
    have next : ((n+1+1:Nat):K)=((n+1:Nat):K)+1 := by rw [Semiring.natCast_add,Semiring.natCast_one]
    rw [valuePower,ih,next,Semiring.pow_succ]
    grind`;

export const extensionByARoot = `open Lean.Grind
def descendRootMap {R S : Type} [RingLaws R] [RingLaws S] (I : Ideal R) (f : RingMap R S)
    (kills : ∀ i,I.mem i → f.toFun i=0) : RingMap (FactorRing I) S where
  toFun := Quotient.lift f.toFun (by
    rintro a b ⟨j,h,rfl⟩
    rw [f.map_add,kills j h,ringAddZero])
  map_add p q := Quotient.inductionOn₂ p q (fun a b=>f.map_add a b)
  map_mul p q := Quotient.inductionOn₂ p q (fun a b=>f.map_mul a b)`;
