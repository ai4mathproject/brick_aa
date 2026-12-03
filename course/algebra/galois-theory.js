export const biquadraticRoots = `open Lean.Grind
theorem primeThreeFactor {a b : Int} (h : (3:Int) ∣ a*b) : (3:Int)∣a ∨ (3:Int)∣b := by
  rw [Int.dvd_iff_emod_eq_zero,Int.mul_emod] at h
  rw [Int.dvd_iff_emod_eq_zero,Int.dvd_iff_emod_eq_zero]
  have cases (z : Int) : z%3=0 ∨ z%3=1 ∨ z%3=2 := by omega
  rcases cases a with aa|aa|aa <;> rcases cases b with bb|bb|bb <;> rw [aa,bb] at h ⊢ <;> omega

theorem rationalSquarePair {d : Int} (x : Rat) (eq : x*x=(d:Rat)) :
    x.num*x.num=d*(x.den:Int)*(x.den:Int) := by
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_mul,clearRationalDen]
  have h := congrArg (fun t : Rat => t*(((x.den:Int):Rat)*((x.den:Int):Rat))) eq
  grind

theorem noThreeSquare (k : Int) (cop : ¬(3:Int)∣k) (x : Rat) : x*x≠((3*k:Int):Rat) := by
  intro eq
  have num := rationalSquarePair x eq
  have mult : (3:Int)∣x.num*x.num := ⟨k*(x.den:Int)*(x.den:Int),by rw [num]; grind⟩
  have hnum := (primeThreeFactor mult).elim id id
  have numEven : (3:Nat)∣x.num.natAbs := Int.natAbs_dvd_natAbs.mpr hnum
  obtain ⟨u,hu⟩ := hnum
  have cancelled : 3*(k*((x.den:Int)*(x.den:Int)))=3*(3*(u*u)) := by rw [hu] at num; grind
  have denD : (3:Int)∣k*((x.den:Int)*(x.den:Int)) := ⟨u*u,Int.eq_of_mul_eq_mul_left (by decide : (3:Int)≠0) cancelled⟩
  have both : (3:Int)∣(x.den:Int)*(x.den:Int) := (primeThreeFactor denD).resolve_left cop
  have den := (primeThreeFactor both).elim id id
  have common := Nat.dvd_gcd numEven (Int.natCast_dvd_natCast.mp den)
  rw [x.reduced.gcd_eq_one] at common
  exact (by decide : ¬(3:Nat)∣1) common

abbrev RootTwo := Quad Rat 2 0
instance rootTwoLaws : Field RootTwo := Quad.asField _ _ rootTwoCondition
def threeInTwo : RootTwo := Quad.scalar 3`;

export const changeSigns = `abbrev Biquad := Quad RootTwo threeInTwo 0
instance biquadLaws : Field Biquad := Quad.asField _ _ threeOutside

def fourCoords (a b c d : Rat) : Biquad := ⟨⟨a,b⟩,⟨c,d⟩⟩
def signChange (s t : Bool) (x : Biquad) : Biquad :=
  fourCoords x.base.base (if s then -x.base.root else x.base.root)
    (if t then -x.root.base else x.root.base) (if s != t then -x.root.root else x.root.root)

theorem coordExt {x y : Biquad} (a : x.base.base=y.base.base) (b : x.base.root=y.base.root)
    (c : x.root.base=y.root.base) (d : x.root.root=y.root.root) : x=y :=
  Quad.ext (Quad.ext a b) (Quad.ext c d)

theorem signInvolution (s t : Bool) (x : Biquad) : signChange s t (signChange s t x)=x := by
  cases s <;> cases t <;> apply coordExt <;> simp [signChange,fourCoords,AddCommGroup.neg_neg]

def flatAdd (x y : Biquad) : Biquad :=
  ⟨Quad.plus x.base y.base,Quad.plus x.root y.root⟩
def flatMul (x y : Biquad) : Biquad :=
  ⟨Quad.plus (Quad.times x.base y.base) (Quad.times (Quad.times (Quad.scalar 3) x.root) y.root),
   Quad.plus (Quad.plus (Quad.times x.base y.root) (Quad.times x.root y.base))
     (Quad.times (Quad.times (Quad.scalar 0) x.root) y.root)⟩
theorem signAdd (s t : Bool) (x y : Biquad) : signChange s t (x+y)=signChange s t x+signChange s t y := by
  change signChange s t (flatAdd x y)=flatAdd (signChange s t x) (signChange s t y)
  cases s <;> cases t <;> apply coordExt <;> simp [signChange,flatAdd,Quad.plus,fourCoords,AddCommGroup.neg_add]

theorem signMul (s t : Bool) (x y : Biquad) : signChange s t (x*y)=signChange s t x*signChange s t y := by
  change signChange s t (flatMul x y)=flatMul (signChange s t x) (signChange s t y)
  cases s <;> cases t <;> apply coordExt <;>
    simp [signChange,flatMul,Quad.plus,Quad.times,Quad.scalar,fourCoords] <;> grind
def signIso (s t : Bool) : RingIso Biquad Biquad :=
  asRingIso ⟨signChange s t,signAdd s t,signMul s t⟩
    (fun {x y} eq => (signInvolution s t x).symm.trans ((congrArg (signChange s t) eq).trans (signInvolution s t y)))
    (fun x => ⟨signChange s t x,signInvolution s t x⟩)

theorem zeroOfNegFixed {x : Rat} (h : -x=x) : x=0 := by grind
theorem fixedFirst (x : Biquad) : signChange true false x=x ↔ x.base.root=0 ∧ x.root.root=0 := by
  constructor
  · intro eq
    exact ⟨zeroOfNegFixed (congrArg (fun y : Biquad => y.base.root) eq),zeroOfNegFixed (congrArg (fun y : Biquad => y.root.root) eq)⟩
  · rintro ⟨b,d⟩
    apply coordExt <;> simp [signChange,fourCoords,b,d,AddCommGroup.neg_zero]

theorem fixedSecond (x : Biquad) : signChange false true x=x ↔ x.root.base=0 ∧ x.root.root=0 := by
  constructor
  · intro eq
    exact ⟨zeroOfNegFixed (congrArg (fun y : Biquad => y.root.base) eq),zeroOfNegFixed (congrArg (fun y : Biquad => y.root.root) eq)⟩
  · rintro ⟨c,d⟩
    apply coordExt <;> simp [signChange,fourCoords,c,d,AddCommGroup.neg_zero]`;

export const signGenerators = `open Lean.Grind
abbrev Signs := Bool × Bool
def signSum (a b : Signs) : Signs := (a.1 != b.1,a.2 != b.2)
def signActs (g : Signs) (x : Biquad) := signChange g.1 g.2 x
def rationalConstant (q : Rat) : Biquad := fourCoords q 0 0 0
def twoRoot : Biquad := fourCoords 0 1 0 0
def threeRoot : Biquad := fourCoords 0 0 1 0

theorem signFixesBase (s t : Bool) (r : Rat) : signChange s t (rationalConstant r)=rationalConstant r := by
  cases s <;> cases t <;> apply coordExt <;> simp [rationalConstant,signChange,fourCoords,AddCommGroup.neg_zero]

def reconstruct (a b c d u v : Biquad) := (a+b*u)+(c*v+d*(u*v))
theorem reconstructCoordinates (x : Biquad) : reconstruct (rationalConstant x.base.base) (rationalConstant x.base.root)
    (rationalConstant x.root.base) (rationalConstant x.root.root) twoRoot threeRoot=x := by
  change flatAdd (flatAdd _ (flatMul _ _)) (flatAdd (flatMul _ _) (flatMul _ (flatMul _ _)))=x
  apply coordExt <;> simp only [flatAdd,flatMul,Quad.plus,Quad.times,rationalConstant,twoRoot,threeRoot,fourCoords,Quad.scalar] <;> grind

theorem mapReconstruction (f : RingMap Biquad Biquad) (a b c d u v : Biquad) :
    f.toFun (reconstruct a b c d u v)=reconstruct (f.toFun a) (f.toFun b) (f.toFun c) (f.toFun d)
      (f.toFun u) (f.toFun v) := by simp only [reconstruct,f.map_add,f.map_mul]

theorem determinedByRoots (f g : RingMap Biquad Biquad)
    (base : ∀ r,f.toFun (rationalConstant r)=g.toFun (rationalConstant r))
    (u : f.toFun twoRoot=g.toFun twoRoot) (v : f.toFun threeRoot=g.toFun threeRoot) (x : Biquad) :
    f.toFun x=g.toFun x := by
  conv => lhs; rw [← reconstructCoordinates x,mapReconstruction]
  conv => rhs; rw [← reconstructCoordinates x,mapReconstruction]
  rw [base,base,base,base,u,v]

theorem sameSquare {F : Type} [Field F] {a b : F} (equal : a*a=b*b) : a=b ∨ a= -b := by
  have zero : (a-b)*(a+b)=0 := by grind
  rcases Field.of_mul_eq_zero zero with diff | sum
  · exact Or.inl (AddCommGroup.sub_eq_zero_iff.mp diff)
  · right; grind

theorem generatorSquares : twoRoot*twoRoot=rationalConstant 2 ∧ threeRoot*threeRoot=rationalConstant 3 := by
  change flatMul twoRoot twoRoot=_ ∧ flatMul threeRoot threeRoot=_
  constructor <;> apply coordExt <;> simp only [flatMul,Quad.plus,Quad.times,Quad.scalar,rationalConstant,twoRoot,threeRoot,fourCoords] <;> grind

theorem rootSigns (f : RingMap Biquad Biquad) (base : ∀ r,f.toFun (rationalConstant r)=rationalConstant r)
    {u : Biquad} {q : Rat} (sq : u*u=rationalConstant q) : f.toFun u=u ∨ f.toFun u= -u := by
  apply @sameSquare Biquad biquadLaws
  exact (f.map_mul u u).symm.trans ((congrArg f.toFun sq).trans ((base q).trans sq.symm))

theorem changedRoots (s t : Bool) :
    signChange s t twoRoot=(if s then -twoRoot else twoRoot) ∧
    signChange s t threeRoot=(if t then -threeRoot else threeRoot) := by
  cases s <;> cases t <;> constructor <;> apply coordExt <;>
    simp [signChange,twoRoot,threeRoot,fourCoords,AddCommGroup.neg_zero] <;> rfl

theorem chooseSign {A : Type} [Neg A] {u v : A} (h : v=u ∨ v= -u) :
    ∃ s : Bool,v=(if s then -u else u) := h.elim (fun k=>⟨false,k⟩) (fun k=>⟨true,k⟩)`;

export const signComposition = `theorem composeSigns (a b : Signs) (x : Biquad) : signActs a (signActs b x)=signActs (signSum a b) x := by
  obtain ⟨s,t⟩:=a
  obtain ⟨u,v⟩:=b
  cases s <;> cases t <;> cases u <;> cases v <;> apply coordExt <;> simp [signActs,signSum,signChange,fourCoords,AddCommGroup.neg_neg]`;

export const signCorrespondence = `open Lean.Grind
def FixedUnder {G E : Type} (act : G → E → E) (H : G → Prop) (x : E) := ∀ g,H g → act g x=x
structure SignsSubgroup where
  mem : Signs → Prop
  identity : mem (false,false)
  closed {a b} : mem a → mem b → mem (signSum a b)
def OrderTwo (H : SignsSubgroup) := ∃ w : Signs,w≠(false,false) ∧
  ∀ g,H.mem g ↔ g=(false,false) ∨ g=w
def QuadraticIntermediate (S : SubfieldIn Biquad) := ∃ u : Biquad,
  (∀ x,S.mem x ↔ ∃ a b : Rat,x=rationalConstant a+rationalConstant b*u) ∧
  ∀ a b c d : Rat,rationalConstant a+rationalConstant b*u=rationalConstant c+rationalConstant d*u → a=c ∧ b=d
def DegreeTwoCorrespondence : Prop := ∀ S : SubfieldIn Biquad, QuadraticIntermediate S ↔
  ∃ H : SignsSubgroup, OrderTwo H ∧ ∀ x,S.mem x ↔ FixedUnder signActs H.mem x

theorem fixedSingle (H : SignsSubgroup) (w : Signs) (elements : ∀ g,H.mem g ↔ g=(false,false) ∨ g=w)
    (x : Biquad) : FixedUnder signActs H.mem x ↔ signActs w x=x := by
  constructor
  · intro fixed
    exact fixed w ((elements w).mpr (Or.inr rfl))
  · intro h g hg
    rcases (elements g).mp hg with zero | other
    · subst g; rfl
    · exact other ▸ h

def generatedSigns (w : Signs) : SignsSubgroup where
  mem g := g=(false,false) ∨ g=w
  identity := Or.inl rfl
  closed {a b} ha hb := by
    obtain ⟨s,t⟩ := w
    cases s <;> cases t <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide

def isOneOfThree (S : SubfieldIn Biquad) : Prop :=
  (∀ x,S.mem x ↔ x.base.root=0 ∧ x.root.root=0) ∨
  (∀ x,S.mem x ↔ x.root.base=0 ∧ x.root.root=0) ∨
  (∀ x,S.mem x ↔ x.base.root=0 ∧ x.root.base=0)

theorem classifyFixedSign (S : SubfieldIn Biquad) (w : Signs) (nz : w≠(false,false))
    (fixed : ∀ x,S.mem x ↔ signActs w x=x) : isOneOfThree S := by
  obtain ⟨s,t⟩ := w
  cases s <;> cases t
  · exact False.elim (nz rfl)
  · exact Or.inr (Or.inl (fun x => (fixed x).trans (fixedSecond x)))
  · exact Or.inl (fun x => (fixed x).trans (fixedFirst x))
  · exact Or.inr (Or.inr (fun x => (fixed x).trans (fixedBoth x)))

theorem fixedOfChosen (S : SubfieldIn Biquad) (w : Signs) (nz : w≠(false,false))
    (fixed : ∀ x,S.mem x ↔ signActs w x=x) (correspondence : DegreeTwoCorrespondence) : QuadraticIntermediate S := by
  apply (correspondence S).mpr
  refine ⟨generatedSigns w,⟨w,nz,fun g=>Iff.rfl⟩,?_⟩
  exact fun x => (fixed x).trans (fixedSingle _ w (fun g=>Iff.rfl) x).symm`;
