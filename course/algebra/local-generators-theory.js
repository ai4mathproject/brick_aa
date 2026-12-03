export const generatorsModulo = `inductive ModuleSpan {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (xs : List M) : M → Prop where
  | member {x} : x∈xs → ModuleSpan xs x
  | zero : ModuleSpan xs 0
  | add {x y} : ModuleSpan xs x → ModuleSpan xs y → ModuleSpan xs (x+y)
  | neg {x} : ModuleSpan xs x → ModuleSpan xs (-x)
  | scalar (r : R) {x} : ModuleSpan xs x → ModuleSpan xs (r • x)
def FinitelyGenerated (R M : Type) [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M] :=
  ∃ xs : List M, ∀ x,ModuleSpan (R:=R) xs x
def IsLocalAt {R : Type} [RingLaws R] [RingWithOne R] (m : Ideal R) :=
  ProperIdeal m ∧ ∀ x,¬m.mem x → TwoSidedUnit x
def NakayamaAt {R : Type} [RingLaws R] [RingWithOne R] (m : Ideal R) :=
  IsLocalAt m → ∀ (M : Type) [AdditiveGroup M] [LeftModule R M], FinitelyGenerated R M →
  (∀ x : M, IMem m x) → ∀ x : M, x=0

theorem spanProjects {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (N : Submodule R M) {xs : List M} {x} (h : ModuleSpan (R:=R) xs x) :
    ModuleSpan (R:=R) (xs.map (modClass N)) (modClass N x) := by
  induction h with
  | member h => exact .member (List.mem_map.mpr ⟨_,h,rfl⟩)
  | zero => exact .zero
  | add _ _ h k=>exact .add h k
  | neg _ h=>exact .neg h
  | scalar r _ h=>exact .scalar r h

theorem finiteQuotient {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (N : Submodule R M) (fin : FinitelyGenerated R M) : FinitelyGenerated R (ModuleQuotient N) := by
  obtain ⟨xs,span⟩ := fin
  exact ⟨xs.map (modClass N),fun q=>Quotient.inductionOn q fun x=>spanProjects N (span x)⟩

theorem projectIdealProducts {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (N : Submodule R M) (m : Ideal R) {x : M} (h : IMem m x) : IMem m (modClass N x) := by
  induction h with
  | generator r a h => exact .generator r (modClass N a) h
  | zero => exact .zero
  | sum _ _ a b=>exact .sum a b
  | neg _ a=>exact .neg a

theorem quotientSurvives {R M : Type} [RingLaws R] [RingWithOne R] [AdditiveGroup M] [LeftModule R M]
    (N : Submodule R M) (m : Ideal R) (span : ∀ x,∃ a b,N.mem a ∧ IMem m b ∧ x=a+b) :
    ∀ z : ModuleQuotient N, IMem m z := by
  intro q
  refine Quotient.inductionOn q ?_
  intro x
  obtain ⟨a,b,ha,hb,rfl⟩ := span x
  have equal : modClass N (a+b) = modClass N b :=
    Quotient.sound ⟨a,ha,AdditiveGroup.comm a b⟩
  change IMem m (modClass N (a+b))
  rw [equal]
  exact projectIdealProducts N m hb`;

export const localizationRing = `open Lean.Grind
def negPair {R : Type} [CommRing R] {S : MultiplicativeSet R} (p : LocalPair S) : LocalPair S := ⟨-p.num,p.den,p.admissible⟩
theorem crossSuffices {R : Type} [CommRing R] {S : MultiplicativeSet R} {a b : LocalPair S}
    (h : a.num*b.den=b.num*a.den) : localClass S a=localClass S b :=
  Quotient.sound ⟨1,S.one,congrArg (fun u:R=>1*u) h⟩
instance localRingLaws {R : Type} [CommRing R] (S : MultiplicativeSet R) : RingLaws (Localization S) where
  add := localSum
  mul := localMultiply
  ofNat := localClass S (localBase S 0)
  neg := Quotient.lift (fun p=>localClass S (negPair p)) (by
    rintro a b ⟨u,hu,h⟩
    exact Quotient.sound ⟨u,hu,by change u*(-a.num*b.den)=u*(-b.num*a.den);grind⟩)
  add_assoc x y z := Quotient.inductionOn₃ x y z fun a b c=>crossSuffices (a:=sumPair (sumPair a b) c) (b:=sumPair a (sumPair b c)) (by simp only [sumPair];grind)
  add_comm x y := Quotient.inductionOn₂ x y fun a b=>crossSuffices (a:=sumPair a b) (b:=sumPair b a) (by simp only [sumPair];grind)
  zero_add x := Quotient.inductionOn x fun a=>crossSuffices (a:=sumPair (localBase S 0) a) (b:=a) (by simp only [sumPair,localBase];grind)
  neg_add x := Quotient.inductionOn x fun a=>crossSuffices (a:=sumPair (negPair a) a) (b:=localBase S 0) (by simp only [sumPair,negPair,localBase];grind)
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun a b c=>crossSuffices (a:=multiplyPair (multiplyPair a b) c) (b:=multiplyPair a (multiplyPair b c)) (by simp only [multiplyPair];grind)
  mul_add x y z := Quotient.inductionOn₃ x y z fun a b c=>crossSuffices (a:=multiplyPair a (sumPair b c)) (b:=sumPair (multiplyPair a b) (multiplyPair a c)) (by simp only [sumPair,multiplyPair];grind)
  add_mul x y z := Quotient.inductionOn₃ x y z fun a b c=>crossSuffices (a:=multiplyPair (sumPair a b) c) (b:=sumPair (multiplyPair a c) (multiplyPair b c)) (by simp only [sumPair,multiplyPair];grind)
instance localWithOne {R : Type} [CommRing R] (S : MultiplicativeSet R) : RingWithOne (Localization S) where
  ofNat := localClass S (localBase S 1)
  one_mul x := Quotient.inductionOn x fun p=>crossSuffices (a:=multiplyPair (localBase S 1) p) (b:=p) (by simp only [multiplyPair,localBase];grind)
  mul_one x := Quotient.inductionOn x fun p=>crossSuffices (a:=multiplyPair p (localBase S 1)) (b:=p) (by simp only [multiplyPair,localBase];grind)
theorem localizationComm {R : Type} [CommRing R] {S : MultiplicativeSet R} (x y : Localization S) : x*y=y*x :=
  Quotient.inductionOn₂ x y fun a b=>crossSuffices (a:=multiplyPair a b) (b:=multiplyPair b a) (by simp only [multiplyPair];grind)
instance localizedCore {R : Type} [CommRing R] (S : MultiplicativeSet R) : CommRing (Localization S) := equipCoreRing _ localizationComm
def localInjection {R : Type} [CommRing R] (S : MultiplicativeSet R) : RingMap R (Localization S) where
  toFun x:=localClass S (localBase S x)
  map_add a b := crossSuffices (a:=localBase S (a+b)) (b:=sumPair (localBase S a) (localBase S b)) (by simp only [localBase,sumPair];grind)
  map_mul a b := crossSuffices (a:=localBase S (a*b)) (b:=multiplyPair (localBase S a) (localBase S b)) (by simp only [localBase,multiplyPair];grind)`;

export const linearTerms = `open Lean.Grind
@[ext] structure Jet (K : Type) where
  val : K
  dx : K
  dy : K
namespace Jet
def sum {K : Type} [CommRing K] (a b : Jet K) : Jet K := ⟨a.val+b.val,a.dx+b.dx,a.dy+b.dy⟩
def neg {K : Type} [CommRing K] (a : Jet K) : Jet K := ⟨-a.val,-a.dx,-a.dy⟩
def product {K : Type} [CommRing K] (a b : Jet K) : Jet K := ⟨a.val*b.val,a.val*b.dx+a.dx*b.val,a.val*b.dy+a.dy*b.val⟩
def scalar {K : Type} [CommRing K] (c : K) : Jet K := ⟨c,0,0⟩
def axis {K : Type} [CommRing K] (b : Bool) : Jet K := if b then ⟨0,0,1⟩ else ⟨0,1,0⟩
instance laws (K : Type) [CommRing K] : RingLaws (Jet K) where
  add := sum
  neg := neg
  mul := product
  ofNat := scalar 0
  add_assoc a b c := by change sum (sum a b) c=sum a (sum b c); apply Jet.ext <;> simp only [sum] <;> grind
  add_comm a b := by change sum a b=sum b a; apply Jet.ext <;> simp only [sum] <;> grind
  zero_add a := by change sum (scalar 0) a=a; apply Jet.ext <;> simp only [sum,scalar] <;> grind
  neg_add a := by change sum (neg a) a=scalar 0; apply Jet.ext <;> simp only [sum,scalar,neg] <;> grind
  mul_assoc a b c := by change product (product a b) c=product a (product b c); apply Jet.ext <;> simp only [product] <;> grind
  mul_add a b c := by change product a (sum b c)=sum (product a b) (product a c); apply Jet.ext <;> simp only [product,sum] <;> grind
  add_mul a b c := by change product (sum a b) c=sum (product a c) (product b c); apply Jet.ext <;> simp only [product,sum] <;> grind
instance one (K : Type) [CommRing K] : RingWithOne (Jet K) where
  ofNat := scalar 1
  one_mul a := by change product (scalar 1) a=a; apply Jet.ext <;> simp only [scalar,product] <;> grind
  mul_one a := by change product a (scalar 1)=a; apply Jet.ext <;> simp only [scalar,product] <;> grind
instance core (K : Type) [CommRing K] : CommRing (Jet K) := equipCoreRing _ fun a b => by
  change product a b=product b a
  apply Jet.ext <;> simp only [product] <;> grind
def constants (K : Type) [CommRing K] : RingMap K (Jet K) where
  toFun := scalar
  map_add a b := by change scalar (a+b)=sum (scalar a) (scalar b); apply Jet.ext <;> simp only [sum,scalar] <;> grind
  map_mul a b := by change scalar (a*b)=product (scalar a) (scalar b); apply Jet.ext <;> simp only [product,scalar] <;> grind
def inverse {K : Type} [Field K] (a : Jet K) : Jet K := ⟨a.val⁻¹,-a.dx*(a.val⁻¹*a.val⁻¹),-a.dy*(a.val⁻¹*a.val⁻¹)⟩
theorem invert {K : Type} [Field K] (a : Jet K) (nz : a.val≠0) : product a (inverse a)=scalar 1 := by
  have h:=Field.mul_inv_cancel nz
  apply Jet.ext <;> simp only [product,inverse,scalar] <;> grind
end Jet
abbrev PlaneRing (K : Type) [Field K] := PolynomialAlgebra K Bool
def jetOf (K : Type) [Field K] : RingMap (PlaneRing K) (Jet K) := formalEvaluation (Jet.constants K) rfl Jet.axis
def originDenoms (K : Type) [Field K] : MultiplicativeSet (PlaneRing K) where
  mem p := ((jetOf K).toFun p).val≠0
  one := Field.zero_ne_one.symm
  mul {p q} hp hq := fun h=>(Field.of_mul_eq_zero ((congrArg Jet.val ((jetOf K).map_mul p q)).symm.trans h)).elim hp hq
abbrev PlaneLocal (K : Type) [Field K] := Localization (originDenoms K)
def invertJets (K : Type) [Field K] : InvertDenominators (originDenoms K) (jetOf K) where
  inv p h := Jet.inverse ((jetOf K).toFun p)
  undo p h := Jet.invert _ h
def firstOrder (K : Type) [Field K] : RingMap (PlaneLocal K) (Jet K) := ⟨extendToLocalization (invertJets K),extendAdds _,extendMultiplies _⟩
def maximalAt (K : Type) [Field K] : Ideal (PlaneLocal K) :=
  kernelIdeal (⟨fun z=>((firstOrder K).toFun z).val,
    fun x y=>congrArg Jet.val ((firstOrder K).map_add x y),
    fun x y=>congrArg Jet.val ((firstOrder K).map_mul x y)⟩ : RingMap (PlaneLocal K) K)
def localAxis (K : Type) [Field K] (b : Bool) : PlaneLocal K := (localInjection _).toFun (variablePoly K b)
def localScalar (K : Type) [Field K] (c : K) : PlaneLocal K := (localInjection _).toFun (formalBase Bool c)
theorem jetAxis {K : Type} [Field K] (b : Bool) : (firstOrder K).toFun (localAxis K b)=Jet.axis b := by
  change Jet.product (Jet.axis b) (Jet.inverse (Jet.scalar 1))=Jet.axis b
  cases b <;> apply Jet.ext <;> simp only [Jet.product,Jet.axis,Jet.inverse,Jet.scalar,Bool.false_eq_true,if_false,if_true,Field.inv_one] <;> grind
theorem jetScalar {K : Type} [Field K] (c : K) : (firstOrder K).toFun (localScalar K c)=Jet.scalar c := by
  change Jet.product (Jet.scalar c) (Jet.inverse (Jet.scalar 1))=Jet.scalar c
  apply Jet.ext <;> simp only [Jet.product,Jet.scalar,Jet.inverse,Field.inv_one] <;> grind
def idealSquared {R : Type} [RingLaws R] (I : Ideal R) : Ideal R := generatedIdeal (fun x=>∃ a b,I.mem a ∧ I.mem b ∧ x=a*b)
theorem squaredVanish {K : Type} [Field K] {z : PlaneLocal K} (hz : (idealSquared (maximalAt K)).mem z) :
    (firstOrder K).toFun z=0 := by
  apply extendGenerators (kernelIdeal (firstOrder K)) _ hz
  rintro w ⟨a,b,ha,hb,rfl⟩
  change ((firstOrder K).toFun a).val=0 at ha
  change ((firstOrder K).toFun b).val=0 at hb
  change (firstOrder K).toFun (a*b)=0
  rw [(firstOrder K).map_mul]
  change Jet.product _ _=Jet.scalar 0
  apply Jet.ext <;> simp only [Jet.product,Jet.scalar,ha,hb] <;> grind
open Lean.Grind
theorem firstOrderCombination {K : Type} [Field K] (c d : K) :
    (firstOrder K).toFun (localScalar K c * localAxis K false + localScalar K d * localAxis K true)=⟨0,c,d⟩ := by
  rw [(firstOrder K).map_add,(firstOrder K).map_mul,(firstOrder K).map_mul,jetScalar,jetScalar,jetAxis,jetAxis]
  change Jet.sum (Jet.product (Jet.scalar c) (Jet.axis false)) (Jet.product (Jet.scalar d) (Jet.axis true))=_
  apply Jet.ext <;> simp only [Jet.sum,Jet.product,Jet.scalar,Jet.axis,Bool.false_eq_true,if_false,if_true] <;> grind`;

export const tangentBasis = `open Lean.Grind
def coeffMap2 (K : Type) [Field K] : RingMap K (PlaneRing K) where
  toFun := formalBase Bool
  map_add a b := Quotient.sound (show samePolynomial (.constant (a+b)) (.add (.constant a) (.constant b)) from fun _ _ f _ _=>f.map_add a b)
  map_mul a b := Quotient.sound (show samePolynomial (.constant (a*b)) (.multiply (.constant a) (.constant b)) from fun _ _ f _ _=>f.map_mul a b)

def Decomposes {K R : Type} [CommRing K] [CommRing R] (C : RingMap K R) (X Y : R) (u : K) (f : R) :=
  ∃ a b : R,f=C.toFun u+a*X+b*Y

theorem decompositionLaws {K R : Type} [CommRing K] [CommRing R] (C : RingMap K R) (X Y : R) :
    (∀ u, Decomposes C X Y u (C.toFun u)) ∧ Decomposes C X Y 0 X ∧ Decomposes C X Y 0 Y ∧
    (∀ u v x y,Decomposes C X Y u x → Decomposes C X Y v y → Decomposes C X Y (u+v) (x+y)) ∧
    (∀ u x,Decomposes C X Y u x → Decomposes C X Y (-u) (-x)) ∧
    (∀ u v x y,Decomposes C X Y u x → Decomposes C X Y v y → Decomposes C X Y (u*v) (x*y)) := by
  refine ⟨fun u=>⟨0,0,by grind⟩,⟨1,0,by rw [ringMapZero C];grind⟩,⟨0,1,by rw [ringMapZero C];grind⟩,?_,?_,?_⟩
  · rintro u v x y ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨a+c,b+d,by rw [C.map_add];grind⟩
  · rintro u x ⟨a,b,rfl⟩
    exact ⟨-a,-b,by rw [ringMapNeg C];grind⟩
  · rintro u v x y ⟨a,b,eq⟩ ⟨c,d,eq'⟩
    exact ⟨a*y+C.toFun u*c,b*y+C.toFun u*d,by rw [C.map_mul,eq,eq'];grind⟩

theorem decomposePlane {K : Type} [Field K] (p : PlaneRing K) :
    Decomposes (coeffMap2 K) (variablePoly K false) (variablePoly K true) ((jetOf K).toFun p).val p := by
  obtain ⟨constant,hx,hy,add,neg,mul⟩ := decompositionLaws (coeffMap2 K) (variablePoly K false) (variablePoly K true)
  refine Quotient.inductionOn p (motive:=fun p=>Decomposes (coeffMap2 K) (variablePoly K false) (variablePoly K true) ((jetOf K).toFun p).val p) ?_
  intro expr
  induction expr with
  | constant c => exact constant c
  | variableAt v => cases v <;> first | exact hx | exact hy
  | add e f h k => exact add _ _ _ _ h k
  | negate e h => exact neg _ _ h
  | multiply e f h k => exact mul _ _ _ _ h k

theorem scaleAlg {R : Type} [CommRing R] (a b c d e : R) :
    (a*b+c*d)*((e*1)*(e*1))=(a*b*(e*1)+c*d*(e*1))*e := by grind
theorem regroupSquare {R : Type} [CommRing R] (a b c d x y : R) :
    (a*x+b*y) + -(c*x+d*y)=(a + -c)*x+(b + -d)*y := by grind

theorem axesGenerate {K : Type} [Field K] (z : PlaneLocal K) (inside : (maximalAt K).mem z) :
    ∃ a b : PlaneLocal K,z=a*localAxis K false+b*localAxis K true := by
  revert inside
  refine Quotient.inductionOn z (motive:=fun z=> (maximalAt K).mem z →
      ∃ a b : PlaneLocal K,z=a*localAxis K false+b*localAxis K true) ?_
  intro p atZero
  have den := p.admissible
  change ((jetOf K).toFun p.den).val≠0 at den
  change ((jetOf K).toFun p.num).val*((jetOf K).toFun p.den).val⁻¹=0 at atZero
  have inv := Field.inv_mul_cancel den
  have zero : ((jetOf K).toFun p.num).val=0 := by have h:=congrArg (fun z:K=>z*((jetOf K).toFun p.den).val) atZero; grind
  obtain ⟨A,B,num⟩ := decomposePlane p.num
  rw [zero,ringMapZero (coeffMap2 K)] at num
  have formula : p.num=A*variablePoly K false+B*variablePoly K true := num.trans (congrArg (fun z:PlaneRing K=>z+B*variablePoly K true) (RingLaws.zero_add (A*variablePoly K false)))
  let first : LocalPair (originDenoms K) := ⟨A,p.den,p.admissible⟩
  let second : LocalPair (originDenoms K) := ⟨B,p.den,p.admissible⟩
  refine ⟨localClass _ first,localClass _ second,?_⟩
  apply crossSuffices (a:=p) (b:=sumPair (multiplyPair first (localBase _ (variablePoly K false))) (multiplyPair second (localBase _ (variablePoly K true))))
  change p.num*((p.den*1)*(p.den*1))=((A*variablePoly K false)*(p.den*1)+(B*variablePoly K true)*(p.den*1))*p.den
  rw [formula]
  exact scaleAlg A (variablePoly K false) B (variablePoly K true) p.den

theorem axisMember {K : Type} [Field K] (b : Bool) : (maximalAt K).mem (localAxis K b) := by
  change ((firstOrder K).toFun (localAxis K b)).val=0
  rw [jetAxis]
  cases b <;> rfl

theorem subtractConstant {K : Type} [Field K] (a : PlaneLocal K) :
    (maximalAt K).mem (a + -localScalar K ((firstOrder K).toFun a).val) := by
  change ((firstOrder K).toFun (_+ -_)).val=0
  rw [(firstOrder K).map_add,ringMapNeg,jetScalar]
  exact ringAddNeg _

theorem replaceLocalCoefficients {K : Type} [Field K] (a b : PlaneLocal K) :
    (idealSquared (maximalAt K)).mem ((a*localAxis K false+b*localAxis K true) +
    -(localScalar K ((firstOrder K).toFun a).val*localAxis K false+localScalar K ((firstOrder K).toFun b).val*localAxis K true)) := by
  let c:=((firstOrder K).toFun a).val
  let d:=((firstOrder K).toFun b).val
  have x : (idealSquared (maximalAt K)).mem ((a + -localScalar K c)*localAxis K false) :=
    IdealSpan.generator ⟨_,_,subtractConstant a,axisMember false,rfl⟩
  have y : (idealSquared (maximalAt K)).mem ((b + -localScalar K d)*localAxis K true) :=
    IdealSpan.generator ⟨_,_,subtractConstant b,axisMember true,rfl⟩
  exact Eq.mpr (congrArg (idealSquared (maximalAt K)).mem
    (regroupSquare a b (localScalar K c) (localScalar K d) (localAxis K false) (localAxis K true))) (IdealSpan.add x y)`;

export const localPlaneUnits = `open Lean.Grind
theorem swapOnes {R : Type} [CommRing R] (x y : R) : (x*y)*1=1*(y*x) := by rw [Semiring.mul_one,Semiring.one_mul,CommSemiring.mul_comm]

theorem planeProper {K : Type} [Field K] : ProperIdeal (maximalAt K) := by
  intro h
  change ((firstOrder K).toFun (localScalar K 1)).val=0 at h
  rw [jetScalar] at h
  exact Field.zero_ne_one h.symm

theorem planeUnits {K : Type} [Field K] (z : PlaneLocal K) : ¬(maximalAt K).mem z → TwoSidedUnit z := by
  refine Quotient.inductionOn z (motive:=fun z=>¬(maximalAt K).mem z → TwoSidedUnit z) ?_
  intro p out
  have nn : (originDenoms K).mem p.num := by
    intro zero
    apply out
    change ((jetOf K).toFun p.num).val*((jetOf K).toFun p.den).val⁻¹=0
    rw [zero,Semiring.zero_mul]
  let q : LocalPair (originDenoms K) := ⟨p.den,p.num,nn⟩
  refine ⟨localClass _ q,?_,?_⟩
  · apply crossSuffices (a:=multiplyPair p q) (b:=localBase _ 1)
    change (p.num*p.den)*1=1*(p.den*p.num)
    exact swapOnes _ _
  · apply crossSuffices (a:=multiplyPair q p) (b:=localBase _ 1)
    change (p.den*p.num)*1=1*(p.num*p.den)
    exact swapOnes _ _

theorem planeIdealFinite (K : Type) [Field K] :
    ListGenerates [localAxis K false,localAxis K true] (maximalAt K) := by
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with eq|other
    · exact eq ▸ axisMember false
    · exact (List.mem_singleton.mp other) ▸ axisMember true
  · intro x hx
    obtain ⟨a,b,eq⟩ := axesGenerate x hx
    rw [eq]
    exact .add (.left a (.generator (List.mem_cons_self ..)))
      (.left b (.generator (List.mem_cons_of_mem _ (List.mem_singleton_self ..))))`;

export const rankObstruction = `theorem notOneGenerator {K : Type} [Field K] (t : PlaneLocal K) (inIdeal : (maximalAt K).mem t)
    (gen : ∀ z,(maximalAt K).mem z → ∃ r,z=r*t) : False := by
  obtain ⟨a,ha⟩ := gen _ (axisMember false)
  obtain ⟨b,hb⟩ := gen _ (axisMember true)
  have jx := congrArg (firstOrder K).toFun ha
  have jy := congrArg (firstOrder K).toFun hb
  rw [jetAxis,(firstOrder K).map_mul] at jx jy
  change ((firstOrder K).toFun t).val=0 at inIdeal
  have first := congrArg Jet.dx jx
  have second := congrArg Jet.dy jx
  have last := congrArg Jet.dy jy
  change 1=_*_ + _*_ at first last
  change 0=_*_ + _*_ at second
  rw [inIdeal,Semiring.mul_zero,Semiring.add_zero] at first second last
  rcases Field.of_mul_eq_zero second.symm with az | tz
  · rw [az,Semiring.zero_mul] at first; exact Field.zero_ne_one first.symm
  · rw [tz,Semiring.mul_zero] at last; exact Field.zero_ne_one last.symm`;
