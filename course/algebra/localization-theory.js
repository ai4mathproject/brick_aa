export const localizationPairs = `open Lean.Grind
structure MultiplicativeSet (R : Type) [CommRing R] where
  mem : R → Prop
  one : mem 1
  mul {a b} : mem a → mem b → mem (a*b)
structure LocalPair {R : Type} [CommRing R] (S : MultiplicativeSet R) where
  num : R
  den : R
  admissible : S.mem den
def LocalEqual {R : Type} [CommRing R] (S : MultiplicativeSet R) (a b : LocalPair S) :=
  ∃ u,S.mem u ∧ u*(a.num*b.den)=u*(b.num*a.den)`;

export const localizationMaps = `def localizationRelation {R : Type} [CommRing R] (S : MultiplicativeSet R) : Setoid (LocalPair S) where
  r := LocalEqual S
  iseqv := ⟨fun _=>⟨1,S.one,rfl⟩,fun ⟨u,hu,h⟩=>⟨u,hu,h.symm⟩,localTransitivity S⟩
abbrev Localization {R : Type} [CommRing R] (S : MultiplicativeSet R) := Quotient (localizationRelation S)

structure InvertDenominators {R T : Type} [CommRing R] [CommRing T] (S : MultiplicativeSet R)
    (f : RingMap R T) where
  inv (s : R) : S.mem s → T
  undo (s : R) (hs : S.mem s) : f.toFun s * inv s hs=1

theorem canCancelUnit {T : Type} [CommRing T] {a b u v : T} (unit : u*v=1) (eq : a*u=b*u) : a=b := by
  have same := congrArg (fun x=>x*v) eq
  simpa only [Semiring.mul_assoc,unit,Semiring.mul_one] using same

def localValue {R T : Type} [CommRing R] [CommRing T] {S : MultiplicativeSet R}
    {f : RingMap R T} (inv : InvertDenominators S f) (p : LocalPair S) := f.toFun p.num*inv.inv p.den p.admissible

theorem localValueCompatible {R T : Type} [CommRing R] [CommRing T] {S : MultiplicativeSet R}
    {f : RingMap R T} (inv : InvertDenominators S f) {a b : LocalPair S} (same : LocalEqual S a b) :
    localValue inv a=localValue inv b := by
  obtain ⟨u,hu,cross⟩ := same
  have eq := congrArg f.toFun cross
  change f.toFun (u*(a.num*b.den))=f.toFun (u*(b.num*a.den)) at eq
  simp only [f.map_mul] at eq
  have cancel := canCancelUnit (inv.undo u hu) ((CommSemiring.mul_comm ..).trans (eq.trans (CommSemiring.mul_comm ..)))
  have ad := inv.undo a.den a.admissible
  have bd := inv.undo b.den b.admissible
  have cleared := congrArg (fun z=>z*(inv.inv a.den a.admissible*inv.inv b.den b.admissible)) cancel
  unfold localValue
  grind

def extendToLocalization {R T : Type} [CommRing R] [CommRing T] {S : MultiplicativeSet R}
    {f : RingMap R T} (inv : InvertDenominators S f) : Localization S → T :=
  Quotient.lift (localValue inv) (fun _ _ h=>localValueCompatible inv h)

open Lean.Grind
def localBase {R : Type} [CommRing R] (S : MultiplicativeSet R) (a : R) : LocalPair S := ⟨a,1,S.one⟩
def multiplyPair {R : Type} [CommRing R] {S : MultiplicativeSet R} (x y : LocalPair S) : LocalPair S :=
  ⟨x.num*y.num,x.den*y.den,S.mul x.admissible y.admissible⟩
def sumPair {R : Type} [CommRing R] {S : MultiplicativeSet R} (x y : LocalPair S) : LocalPair S :=
  ⟨x.num*y.den+y.num*x.den,x.den*y.den,S.mul x.admissible y.admissible⟩
def localClass {R : Type} [CommRing R] (S : MultiplicativeSet R) (p : LocalPair S) : Localization S := Quotient.mk _ p

theorem multiplyRespects {R : Type} [CommRing R] (S : MultiplicativeSet R) {a b c d : LocalPair S}
    (ab : LocalEqual S a b) (cd : LocalEqual S c d) : LocalEqual S (multiplyPair a c) (multiplyPair b d) := by
  obtain ⟨u,hu,h⟩ := ab
  obtain ⟨v,hv,k⟩ := cd
  refine ⟨u*v,S.mul hu hv,?_⟩
  simp only [multiplyPair]
  have eq : (u*(a.num*b.den))*(v*(c.num*d.den))=(u*(b.num*a.den))*(v*(d.num*c.den)) := by rw [h,k]
  grind

theorem sumRespects {R : Type} [CommRing R] (S : MultiplicativeSet R) {a b c d : LocalPair S}
    (ab : LocalEqual S a b) (cd : LocalEqual S c d) : LocalEqual S (sumPair a c) (sumPair b d) := by
  obtain ⟨u,hu,h⟩ := ab
  obtain ⟨v,hv,k⟩ := cd
  refine ⟨u*v,S.mul hu hv,?_⟩
  simp only [sumPair]
  have p := congrArg (fun z=>z*(v*(c.den*d.den))) h
  have q := congrArg (fun z=>z*(u*(a.den*b.den))) k
  grind

def localMultiply {R : Type} [CommRing R] {S : MultiplicativeSet R} (x y : Localization S) : Localization S :=
  Quotient.liftOn₂ x y (fun a b=>localClass S (multiplyPair a b)) (fun _ _ _ _ h k=>Quotient.sound (multiplyRespects S h k))
def localSum {R : Type} [CommRing R] {S : MultiplicativeSet R} (x y : Localization S) : Localization S :=
  Quotient.liftOn₂ x y (fun a b=>localClass S (sumPair a b)) (fun _ _ _ _ h k=>Quotient.sound (sumRespects S h k))

theorem invOfProduct {R T : Type} [CommRing R] [CommRing T] {S : MultiplicativeSet R} {f : RingMap R T}
    (I : InvertDenominators S f) {s t : R} (hs : S.mem s) (ht : S.mem t) :
    I.inv (s*t) (S.mul hs ht)=I.inv s hs*I.inv t ht := by
  apply canCancelUnit (I.undo (s*t) (S.mul hs ht))
  rw [CommSemiring.mul_comm (I.inv (s*t) _),I.undo,f.map_mul]
  have a := I.undo s hs
  have b := I.undo t ht
  grind

theorem extendMultiplies {R T : Type} [CommRing R] [CommRing T] {S : MultiplicativeSet R} {f : RingMap R T}
    (I : InvertDenominators S f) (x y : Localization S) :
    extendToLocalization I (localMultiply x y)=extendToLocalization I x*extendToLocalization I y := by
  refine Quotient.inductionOn₂ x y (motive:=fun x y=>extendToLocalization I (localMultiply x y)=extendToLocalization I x*extendToLocalization I y) ?_
  intro a b
  change f.toFun (a.num*b.num)*I.inv (a.den*b.den) _=_*_
  rw [f.map_mul,invOfProduct I a.admissible b.admissible]
  change _=(f.toFun a.num*I.inv a.den a.admissible)*(f.toFun b.num*I.inv b.den b.admissible)
  grind

theorem extendAdds {R T : Type} [CommRing R] [CommRing T] {S : MultiplicativeSet R} {f : RingMap R T}
    (I : InvertDenominators S f) (x y : Localization S) :
    extendToLocalization I (localSum x y)=extendToLocalization I x+extendToLocalization I y := by
  refine Quotient.inductionOn₂ x y (motive:=fun x y=>extendToLocalization I (localSum x y)=extendToLocalization I x+extendToLocalization I y) ?_
  intro a b
  change f.toFun (a.num*b.den+b.num*a.den)*I.inv (a.den*b.den) _=_+_
  rw [f.map_add,f.map_mul,f.map_mul,invOfProduct I a.admissible b.admissible]
  change _=f.toFun a.num*I.inv a.den a.admissible+f.toFun b.num*I.inv b.den b.admissible
  have ha := I.undo a.den a.admissible
  have hb := I.undo b.den b.admissible
  grind

theorem clearLocalDen {R : Type} [CommRing R] {S : MultiplicativeSet R} (p : LocalPair S) :
    localMultiply (localClass S p) (localClass S (localBase S p.den)) = localClass S (localBase S p.num) := by
  apply Quotient.sound
  exact ⟨1,S.one,by simp only [multiplyPair,localBase]; grind⟩`;

export const localIntegers = `def denominatorAt (p : Nat) (b : Int) := ¬(p:Int)∣b
def AtPrime (p : Nat) (x : Rat) := ∃ a b : Int,denominatorAt p b ∧ x*(b:Rat)=(a:Rat)

theorem primeBezout {p : Nat} (prime : PrimeSize p) (b : Int) (ok : denominatorAt p b) :
    ∃ u v : Int,b*u+(p:Int)*v=1 := by
  let r := (b%(p:Int)).toNat
  have pp : (0:Int)<(p:Int) := by have h:=prime.1; omega
  have nz : b%(p:Int)≠0 := fun zero=>ok (Int.dvd_iff_emod_eq_zero.mpr zero)
  have pos := Int.emod_nonneg b (Int.ne_of_gt pp)
  have lt := Int.emod_lt_of_pos b pp
  have cr : r.Coprime p := coprimeBelowPrime prime (by dsimp [r];omega) (by dsimp [r];omega)
  obtain ⟨u,v,h⟩ := bezoutIntegerCoefficients r p
  rw [cr.gcd_eq_one] at h
  have val : (r:Int)=b%(p:Int) := Int.toNat_of_nonneg pos
  rw [val] at h
  have rem := Int.emod_add_mul_ediv b (p:Int)
  use u
  use v-(b/(p:Int))*u
  have scaled := congrArg (fun z:Int=>z*u) rem
  grind

theorem admissibleProduct {p : Nat} (prime : PrimeSize p) {b d : Int} (hb : denominatorAt p b)
    (hd : denominatorAt p d) : denominatorAt p (b*d) := by
  intro divides
  obtain ⟨u,v,one⟩ := primeBezout prime b hb
  have left := Int.dvd_mul_of_dvd_left (c:=u) divides
  have right := Int.dvd_mul_right (p:Int) (v*d)
  apply hd
  have eq : d=(b*d)*u+(p:Int)*(v*d) := by have e:=congrArg (fun z:Int=>z*d) one; grind
  exact eq ▸ Int.dvd_add left right

theorem oneAdmissible {p : Nat} (prime : PrimeSize p) : denominatorAt p 1 := by
  intro h
  have n : p∣1 := Int.natCast_dvd_natCast.mp h
  have eq := Nat.eq_one_of_dvd_one n
  have := prime.1
  omega
theorem denominatorNonzeroAt {p : Nat} {b : Int} (ok : denominatorAt p b) : b≠0 :=
  fun eq=>ok (eq ▸ Int.dvd_zero _)
structure SubringOf (T : Type) [CommRing T] where
  mem : T → Prop
  zero : mem 0
  one : mem 1
  add {x y} : mem x → mem y → mem (x+y)
  neg {x} : mem x → mem (-x)
  mul {x y} : mem x → mem y → mem (x*y)

def primeSubring {p : Nat} (prime : PrimeSize p) : SubringOf Rat where
  mem := AtPrime p
  zero := ⟨0,1,oneAdmissible prime,by simp⟩
  one := ⟨1,1,oneAdmissible prime,by simp⟩
  add {x y} hx hy := by
    obtain ⟨a,b,bn,h⟩ := hx
    obtain ⟨c,d,dn,k⟩ := hy
    refine ⟨a*d+c*b,b*d,admissibleProduct prime bn dn,?_⟩
    simp only [Rat.intCast_mul,Rat.intCast_add]; grind
  neg {x} hx := by
    obtain ⟨a,b,bn,h⟩ := hx
    exact ⟨-a,b,bn,by rw [Rat.intCast_neg]; grind⟩
  mul {x y} hx hy := by
    obtain ⟨a,b,bn,h⟩ := hx
    obtain ⟨c,d,dn,k⟩ := hy
    refine ⟨a*c,b*d,admissibleProduct prime bn dn,?_⟩
    simp only [Rat.intCast_mul];grind

abbrev SubringCarrier {T : Type} [CommRing T] (S : SubringOf T) := {x : T // S.mem x}
instance inheritedRing {T : Type} [CommRing T] (S : SubringOf T) : RingLaws (SubringCarrier S) where
  add x y := ⟨x.val+y.val,S.add x.property y.property⟩
  neg x := ⟨-x.val,S.neg x.property⟩
  mul x y := ⟨x.val*y.val,S.mul x.property y.property⟩
  ofNat := ⟨0,S.zero⟩
  add_assoc a b c := Subtype.ext (Semiring.add_assoc a.val b.val c.val)
  add_comm a b := Subtype.ext (Semiring.add_comm a.val b.val)
  zero_add a := Subtype.ext (AddCommMonoid.zero_add a.val)
  neg_add a := Subtype.ext (AddCommGroup.neg_add_cancel a.val)
  mul_assoc a b c := Subtype.ext (Semiring.mul_assoc a.val b.val c.val)
  mul_add a b c := Subtype.ext (Semiring.left_distrib a.val b.val c.val)
  add_mul a b c := Subtype.ext (Semiring.right_distrib a.val b.val c.val)
instance inheritedOne {T : Type} [CommRing T] (S : SubringOf T) : RingWithOne (SubringCarrier S) where
  ofNat := ⟨1,S.one⟩
  mul_one x := Subtype.ext (Semiring.mul_one x.val)
  one_mul x := Subtype.ext (Semiring.one_mul x.val)
instance inheritedComm {T : Type} [CommRing T] (S : SubringOf T) : CommProduct (SubringCarrier S) where
  comm a b := Subtype.ext (CommSemiring.mul_comm a.val b.val)

abbrev LocalIntegers {p : Nat} (prime : PrimeSize p) := SubringCarrier (primeSubring prime)
def localInteger {p : Nat} (prime : PrimeSize p) (a : Int) : LocalIntegers prime :=
  ⟨a,a,1,oneAdmissible prime,by simp⟩

def divideRat (a b : Int) := (a:Rat)*(b:Rat)⁻¹
theorem asFraction {a b : Int} (nz : b≠0) (x : Rat) (eq : x*(b:Rat)=(a:Rat)) : x=divideRat a b := by
  have bq : (b:Rat)≠0 := fun z=>nz (Rat.intCast_eq_zero_iff.mp z)
  have h := congrArg (fun z:Rat=>z*(b:Rat)⁻¹) eq
  simpa only [Semiring.mul_assoc,Field.mul_inv_cancel bq,Semiring.mul_one,divideRat] using h
theorem fractionTimesDen (a b : Int) (nz : b≠0) : divideRat a b*(b:Rat)=(a:Rat) := by
  rw [divideRat,Semiring.mul_assoc,Field.inv_mul_cancel (fun z=>nz (Rat.intCast_eq_zero_iff.mp z)),Semiring.mul_one]

def validFraction {p : Nat} (prime : PrimeSize p) (a b : Int) (hb : denominatorAt p b) : LocalIntegers prime :=
  ⟨divideRat a b,a,b,hb,fractionTimesDen a b (denominatorNonzeroAt hb)⟩

theorem fractionUnitWhen {p : Nat} (prime : PrimeSize p) (x : LocalIntegers prime) (a b : Int)
    (hb : denominatorAt p b) (eq : x.val*(b:Rat)=(a:Rat)) (ha : denominatorAt p a) : TwoSidedUnit x := by
  use validFraction prime b a ha
  have na : (a:Rat)≠0 := fun z=>denominatorNonzeroAt ha (Rat.intCast_eq_zero_iff.mp z)
  have prod : x.val*divideRat b a=1 := by unfold divideRat; rw [←Semiring.mul_assoc,eq,Field.mul_inv_cancel na]
  exact ⟨Subtype.ext prod,Subtype.ext ((CommSemiring.mul_comm ..).trans prod)⟩

theorem primeMultipleWhen {p : Nat} (prime : PrimeSize p) (x : LocalIntegers prime) (a b : Int)
    (hb : denominatorAt p b) (eq : x.val*(b:Rat)=(a:Rat)) (ha : (p:Int)∣a) :
    (principalIdeal (localInteger prime (p:Int))).mem x := by
  obtain ⟨k,h⟩ := ha
  use validFraction prime k b hb
  apply Subtype.ext
  change x.val=divideRat k b*(p:Int)
  rw [asFraction (denominatorNonzeroAt hb) x.val eq,h,divideRat,divideRat,Rat.intCast_mul]
  grind

theorem properPrimeMultiples {p : Nat} (prime : PrimeSize p) :
    ProperIdeal (principalIdeal (localInteger prime (p:Int))) := by
  rintro ⟨y,eq⟩
  obtain ⟨a,b,hb,pres⟩ := y.property
  have one := congrArg Subtype.val eq
  change (1:Rat)=y.val*(p:Int) at one
  have divides : b=(p:Int)*a := by
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul]
    have h := congrArg (fun z:Rat=>z*(b:Rat)) one
    grind
  exact hb ⟨a,divides⟩`;

export const maximalLocal = `open Lean.Grind
theorem avoidsUnits {R : Type} [RingLaws R] [RingWithOne R] (J : Ideal R) (proper : ProperIdeal J)
    {x : R} (member : J.mem x) : ¬TwoSidedUnit x := by
  rintro ⟨v,uv,vu⟩
  exact proper (vu ▸ J.left v member)

theorem uniquePrimeMax {p : Nat} (prime : PrimeSize p) :
    MaximalIdeal (principalIdeal (localInteger prime (p:Int))) ∧
      ∀ J : Ideal (LocalIntegers prime), MaximalIdeal J → ∀ x,
        J.mem x ↔ (principalIdeal (localInteger prime (p:Int))).mem x := by
  let I:=principalIdeal (localInteger prime (p:Int))
  have contains (J : Ideal (LocalIntegers prime)) (proper : ProperIdeal J) : LiesIn J I :=
    fun x hx=>localNonunit prime x (avoidsUnits J proper hx)
  constructor
  · exact ⟨properPrimeMultiples prime,fun J incl proper=>contains J proper⟩
  · intro J maximal x
    exact ⟨contains J maximal.1 x,maximal.2 I (contains J maximal.1) (properPrimeMultiples prime) x⟩

theorem cancelPrimeDenominator {p : Nat} (prime : PrimeSize p) (a b : Int)
    (hb : denominatorAt p b) (product : (p:Int)∣a*b) : (p:Int)∣a := by
  obtain ⟨u,v,one⟩ := primeBezout prime b hb
  have l := Int.dvd_mul_of_dvd_left (c:=u) product
  have r := Int.dvd_mul_right (p:Int) (a*v)
  have eq : a=(a*b)*u+(p:Int)*(a*v) := by have h:=congrArg (fun z:Int=>a*z) one; grind
  exact eq ▸ Int.dvd_add l r`;

export const classDifference = `theorem classDiff {R : Type} [RingLaws R] (I : Ideal R) (a b : R) : classOf I a=classOf I b ↔ I.mem (a + -b) := by
  constructor
  · intro eq
    obtain ⟨j,hj,same⟩ := Quotient.exact eq
    rw [same,RingLaws.add_comm b j,RingLaws.add_assoc,ringAddNeg,ringAddZero]
    exact hj
  · intro h
    exact Quotient.sound ⟨a + -b,h,(diffUndo a b).symm⟩`;

export const localResidueField = `theorem integerMultiple {p : Nat} (prime : PrimeSize p) (a : Int) :
    (principalIdeal (localInteger prime (p:Int))).mem (localInteger prime a) ↔ (p:Int)∣a := by
  constructor
  · rintro ⟨r,eq⟩
    obtain ⟨c,b,hb,repr⟩ := r.property
    apply cancelPrimeDenominator prime a b hb
    use c
    apply Rat.intCast_inj.mp
    rw [Rat.intCast_mul,Rat.intCast_mul]
    have e := congrArg Subtype.val eq
    change (a:Rat)=r.val*(p:Int) at e
    grind
  · rintro ⟨k,eq⟩
    use localInteger prime k
    apply Subtype.ext
    change (a:Rat)=(k:Rat)*(p:Int)
    rw [eq,Rat.intCast_mul,Rat.mul_comm]

${classDifference}

def localResidue {p : Nat} (prime : PrimeSize p) (a : Int) :=
  classOf (principalIdeal (localInteger prime (p:Int))) (localInteger prime a)

theorem sameLocalResidue {p : Nat} (prime : PrimeSize p) (a b : Int) :
    localResidue prime a=localResidue prime b ↔ (p:Int)∣a-b := by
  unfold localResidue
  rw [classDiff]
  have eq : localInteger prime a + -(localInteger prime b)=localInteger prime (a-b) := by
    apply Subtype.ext
    change (a:Rat) + -(b:Rat)=((a-b:Int):Rat)
    rw [Rat.intCast_sub]; grind
  rw [eq,integerMultiple]

theorem reduceFractionClass {p : Nat} (prime : PrimeSize p) (x : LocalIntegers prime) :
    ∃ a : Int, localResidue prime a=classOf (principalIdeal (localInteger prime (p:Int))) x := by
  obtain ⟨a,b,hb,eq⟩ := x.property
  obtain ⟨u,v,one⟩ := primeBezout prime b hb
  use a*u
  symm
  apply Quotient.sound
  use (x*localInteger prime v)*localInteger prime (p:Int)
  constructor
  · exact ⟨x*localInteger prime v,rfl⟩
  · apply Subtype.ext
    change x.val=((a*u:Int):Rat)+(x.val*(v:Rat))*(p:Int)
    have scalar := congrArg (fun t:Int => (t:Rat)) one
    change ((b*u+(p:Int)*v:Int):Rat)=1 at scalar
    simp only [Rat.intCast_add,Rat.intCast_mul] at scalar
    rw [Rat.intCast_mul]
    have h := congrArg (fun t:Rat=>x.val*t) scalar
    grind

theorem localReduceReading (n : Nat) (prime : PrimeSize (n+1)) (a : Int) :
    localResidue prime (residue n a).val=localResidue prime a := by
  apply (sameLocalResidue prime _ _).mpr
  apply Int.dvd_iff_emod_eq_zero.mpr
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  exact (standardReading n _).trans (residueValue n a)

def residueFieldMap (n : Nat) (prime : PrimeSize (n+1)) :
    RingMap (Fin (n+1)) (FactorRing (principalIdeal (localInteger prime ((n+1:Nat):Int)))) where
  toFun x := localResidue prime x.val
  map_add a b := by
    have eq : residue n ((a.val:Int)+b.val)=a+b := by
      apply Fin.ext
      change (((a.val:Int)+b.val)%((n+1:Nat):Int)).toNat=_
      exact congrArg Int.toNat (Int.natCast_emod (a.val+b.val) (n+1)).symm
    rw [←eq,localReduceReading]
    apply congrArg (classOf _)
    apply Subtype.ext
    exact Rat.intCast_add ..
  map_mul a b := by
    have eq : residue n ((a.val:Int)*b.val)=a*b := by
      apply Fin.ext
      change (((a.val:Int)*b.val)%((n+1:Nat):Int)).toNat=_
      exact congrArg Int.toNat (Int.natCast_emod (a.val*b.val) (n+1)).symm
    rw [←eq,localReduceReading]
    apply congrArg (classOf _)
    apply Subtype.ext
    exact Rat.intCast_mul ..

theorem residueFieldInjective (n : Nat) (prime : PrimeSize (n+1)) : Function.Injective (residueFieldMap n prime).toFun := by
  intro a b eq
  have divides := (sameLocalResidue prime a.val b.val).mp eq
  have rem := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp divides)
  apply Fin.ext
  apply Int.ofNat_inj.mp
  exact (standardReading n a).symm.trans (rem.trans (standardReading n b))

theorem residueFieldSurjective (n : Nat) (prime : PrimeSize (n+1)) : Function.Surjective (residueFieldMap n prime).toFun := by
  intro q
  apply fromRepresentatives _ q
  intro x
  obtain ⟨a,eq⟩ := reduceFractionClass prime x
  use residue n a
  exact (localReduceReading n prime a).trans eq`;

export const crossForLocalization = `theorem crossForLocalization {R : Type} [CommRing R] {S : MultiplicativeSet R} (a b c : LocalPair S) (u v : R) (h : u*(a.num*b.den)=u*(b.num*a.den)) (k : v*(b.num*c.den)=v*(c.num*b.den)) : (u*v*b.den)*(a.num*c.den)=(u*v*b.den)*(c.num*a.den) := by
  have e := congrArg (fun z=>z*(v*c.den)) h
  have t := congrArg (fun z=>z*(u*a.den)) k
  grind`;

export const twoLocalizations = `open Lean.Grind
def invertTwoOnly (q : Rat) := ∃ (k : Nat) (a : Int), q*(2:Rat)^k=(a:Rat)
def thirdRat : Rat := Rat.divInt 1 3
theorem oneThirdTimesThree : thirdRat*3=1 := by
  change Rat.divInt 1 3*3=1
  rw [Rat.divInt_eq_div,Field.div_eq_mul_inv]
  have h := Field.inv_mul_cancel (by decide : (3:Rat)≠0)
  exact (congrArg (fun t:Rat=>t*3) (Semiring.one_mul _)).trans h
theorem noThreeInPowerTwo (n : Nat) : ¬ (3:Int)∣((2^n:Nat):Int) :=
  fun h=>(by decide : (3:Nat)≠1) (((by decide : Nat.Coprime 3 2).pow_right n).eq_one_of_dvd (Int.natCast_dvd_natCast.mp h))
theorem thirdCannotUseTwos (k : Nat) (a : Int) (pres : thirdRat*(2:Rat)^k=(a:Rat)) : False := by
  apply noThreeInPowerTwo k
  use a
  apply Rat.intCast_inj.mp
  rw [Int.natCast_pow,Rat.intCast_pow,Rat.intCast_mul]
  have eq := congrArg (fun z:Rat=>z*(2:Rat)^k) oneThirdTimesThree
  change (2:Rat)^k=3*(a:Rat)
  grind`;
