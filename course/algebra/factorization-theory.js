export const leastMeasure = `open Lean.Grind
theorem leastDegreeWitness (P : Nat → Prop) (w : ∃ n,P n) : ∃ d,P d ∧ ∀ e,P e → d≤e := by
  classical
  obtain ⟨n,h⟩ := w
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ e,e<n ∧ P e
    · obtain ⟨e,below,he⟩ := smaller
      exact ih e below he
    · exact ⟨n,h,fun e he => Nat.le_of_not_gt (fun lt => smaller ⟨e,lt,he⟩)⟩`;

export const quadraticNorms = `open Lean.Grind
abbrev ImaginaryIntegers (w : Nat) := Quad Int (-(w:Int)) 0
def normZ {w : Nat} (z : ImaginaryIntegers w) : Int := z.base*z.base+(w:Int)*(z.root*z.root)
theorem squarePositive {a : Int} (nz : a≠0) : 0<a*a := by
  by_cases pos : 0<a
  · exact Int.mul_pos pos pos
  · have neg : 0 < -a := by omega
    simpa only [Int.neg_mul_neg] using Int.mul_pos neg neg

theorem squareNonnegative (a : Int) : 0≤a*a := by
  by_cases h : a=0
  · simp [h]
  · exact Int.le_of_lt (squarePositive h)

theorem normNonnegative {w : Nat} (x : ImaginaryIntegers w) : 0≤normZ x :=
  Int.add_nonneg (squareNonnegative _) (Int.mul_nonneg (Int.ofNat_nonneg _) (squareNonnegative _))
theorem normPositive {w : Nat} (hw : 0<w) (x : ImaginaryIntegers w) (nz : x≠0) : 0<normZ x := by
  by_cases h : x.root=0
  · have n : x.base≠0 := fun a => nz (Quad.ext a h)
    simp [normZ,h,squarePositive n]
  · exact Int.add_pos_of_nonneg_of_pos (squareNonnegative _) (Int.mul_pos (by omega : (0:Int)<(w:Int)) (squarePositive h))

theorem normProduct {w : Nat} (a b : ImaginaryIntegers w) : normZ (a*b)=normZ a*normZ b := by
  change normZ (Quad.times a b)=_
  simp only [normZ,Quad.times]
  grind
theorem normOfOne (w : Nat) : normZ (1:ImaginaryIntegers w)=1 := by change 1*1+(w:Int)*(0*0)=1; simp
theorem unitNormOne {w : Nat} (a : ImaginaryIntegers w) (unit : TwoSidedUnit a) : normZ a=1 := by
  obtain ⟨b,h,k⟩ := unit
  apply Int.eq_one_of_mul_eq_one_right (normNonnegative a)
  exact (normProduct a b).symm.trans ((congrArg normZ h).trans (normOfOne w))

def QConj {w : Nat} (x : ImaginaryIntegers w) : ImaginaryIntegers w := ⟨x.base,-x.root⟩
theorem normOneUnit {w : Nat} (x : ImaginaryIntegers w) (h : normZ x=1) : TwoSidedUnit x := by
  use QConj x
  have eq : x*QConj x=1 := by
    change Quad.times x (QConj x)=Quad.scalar 1
    apply Quad.ext <;> simp only [Quad.times,QConj,Quad.scalar,normZ] at h ⊢ <;> grind
  exact ⟨eq,(Quad.comm _ _).trans eq⟩

abbrev Gaussian := ImaginaryIntegers 1
def quotientReal (z b : Gaussian) := z.base*b.base+z.root*b.root
def quotientImag (z b : Gaussian) := z.root*b.base-z.base*b.root
def nearestGaussian (z b : Gaussian) : Gaussian :=
  ⟨(quotientReal z b).bdiv (normZ b).toNat,(quotientImag z b).bdiv (normZ b).toNat⟩

theorem roundingBound (x : Int) (n : Nat) (pos : 0<n) :
    4*(x.bmod n*x.bmod n) ≤ (n:Int)*n := by
  have lo := Int.le_bmod (x:=x) pos
  have hi := Int.bmod_le (x:=x) pos
  have s : 0 ≤ (n:Int)-2*x.bmod n := by omega
  have t : 0 ≤ (n:Int)+2*x.bmod n := by omega
  have product := Int.mul_nonneg s t
  grind

theorem gaussianError (z b q : Gaussian) :
    normZ (z + -(q*b))*normZ b =
      (quotientReal z b-normZ b*q.base)*(quotientReal z b-normZ b*q.base)+
      (quotientImag z b-normZ b*q.root)*(quotientImag z b-normZ b*q.root) := by
  change normZ (Quad.plus z (Quad.negative (Quad.times q b)))*normZ b=_
  simp only [normZ,Quad.plus,Quad.negative,Quad.times,quotientReal,quotientImag]
  grind

theorem gaussianDrops (z b : Gaussian) (nz : b≠0) :
    normZ (z + -(nearestGaussian z b*b)) < normZ b := by
  let n := (normZ b).toNat
  have bn := normPositive (by decide : 0<1) b nz
  have pn : 0<n := by dsimp [n]; omega
  have castN : (n:Int)=normZ b := Int.toNat_of_nonneg (Int.le_of_lt bn)
  have revertR := Int.bmod_add_bdiv (quotientReal z b) n
  have revertI := Int.bmod_add_bdiv (quotientImag z b) n
  have rEq : quotientReal z b-normZ b*(nearestGaussian z b).base=(quotientReal z b).bmod n := by
    change quotientReal z b - normZ b * (quotientReal z b).bdiv n=_
    rw [←castN]; omega
  have iEq : quotientImag z b-normZ b*(nearestGaussian z b).root=(quotientImag z b).bmod n := by
    change quotientImag z b - normZ b * (quotientImag z b).bdiv n=_
    rw [←castN]; omega
  have sum := gaussianError z b (nearestGaussian z b)
  rw [rEq,iEq] at sum
  have r := roundingBound (quotientReal z b) n pn
  have i := roundingBound (quotientImag z b) n pn
  rw [castN] at r i
  apply Int.lt_of_mul_lt_mul_right (a:=normZ b) _ (Int.le_of_lt bn)
  have positive := Int.mul_pos bn bn
  omega

structure EuclideanDivision (R : Type) [RingLaws R] where
  measure : R → Nat
  divide (a b : R) : b≠0 → ∃ q r,a=q*b+r ∧ (r=0 ∨ measure r<measure b)
def Principal (R : Type) [RingLaws R] := ∀ I : Ideal R,∃ g, I.mem g ∧ ∀ x,I.mem x → ∃ q,x=q*g

theorem euclideanPrincipal {R : Type} [RingLaws R] (algorithm : EuclideanDivision R) : Principal R := by
  classical
  intro I
  by_cases nontrivial : ∃ a,I.mem a ∧ a≠0
  · obtain ⟨a,mem,nz⟩ := nontrivial
    let P (n : Nat) := ∃ b,I.mem b ∧ b≠0 ∧ algorithm.measure b=n
    obtain ⟨n,⟨b,hb,bnz,eq⟩,least⟩ := leastDegreeWitness P ⟨_,a,mem,nz,rfl⟩
    refine ⟨b,hb,?_⟩
    intro x inside
    obtain ⟨q,r,div,small⟩ := algorithm.divide x b bnz
    have undo : x + -(q*b)=r := by rw [div,RingLaws.add_comm (q*b) r,RingLaws.add_assoc,ringAddNeg,ringAddZero]
    have hr := I.add inside (I.neg (I.left q hb))
    rw [undo] at hr
    have zero : r=0 := by
      apply Classical.byContradiction
      intro rn
      have bound := least _ ⟨r,hr,rn,rfl⟩
      rcases small with z|lt
      · exact rn z
      · rw [eq] at lt; omega
    exact ⟨q,by rw [div,zero,ringAddZero]⟩
  · exact ⟨0,I.zero,fun x h=>⟨0,by rw [ringZeroMul]; exact Classical.byContradiction (fun ne=>nontrivial ⟨x,h,ne⟩)⟩⟩`;

export const gaussianMeasure = `def gaussianAlgorithm : EuclideanDivision Gaussian where
  measure a := (normZ a).toNat
  divide a b nz := by
    obtain ⟨q,r,h,small⟩ := gaussianDivision a b nz
    exact ⟨q,r,h,Or.inr ((Int.toNat_lt_toNat (normPositive (by decide) b nz)).mpr small)⟩`;

export const factorElements = `def DividesElement {R : Type} [RingLaws R] (p a : R) := ∃ q,a=p*q
def AssociatedElements {R : Type} [RingLaws R] [RingWithOne R] (p a : R) := ∃ u,TwoSidedUnit u ∧ a=u*p
def IrreducibleElement {R : Type} [RingLaws R] [RingWithOne R] (p : R) :=
  p≠0 ∧ ¬TwoSidedUnit p ∧ ∀ a b,p=a*b → TwoSidedUnit a ∨ TwoSidedUnit b
def PrimeElement {R : Type} [RingLaws R] [RingWithOne R] (p : R) :=
  p≠0 ∧ ¬TwoSidedUnit p ∧ ∀ a b,DividesElement p (a*b) → DividesElement p a ∨ DividesElement p b`;

export const factorizationLaws = `${factorElements}

def factorProduct {R : Type} [RingLaws R] [RingWithOne R] : List R → R
  | [] => 1
  | x::xs => x * factorProduct xs
def FactorizationOf {R : Type} [RingLaws R] [RingWithOne R] (a u : R) (ps : List R) :=
  TwoSidedUnit u ∧ (∀ p,p∈ps → IrreducibleElement p) ∧ a=u*factorProduct ps
def UniqueFactorization (R : Type) [RingLaws R] [RingWithOne R] := ∀ a : R, a≠0 →
  (∃ u ps,FactorizationOf a u ps) ∧ ∀ u ps v qs, FactorizationOf a u ps → FactorizationOf a v qs →
    ∃ rearranged, rearranged.Perm qs ∧ rearranged.length=ps.length ∧
      ∀ pair,pair∈ps.zip rearranged → AssociatedElements pair.1 pair.2
def PIDFactorizationTheorem := ∀ (R : Type) [RingLaws R] [RingWithOne R] [DomainLaws R], Principal R → UniqueFactorization R

theorem imaginaryDomain (w : Nat) (hw : 0<w) : DomainLaws (ImaginaryIntegers w) where
  distinct eq := (by decide : (1:Int)≠0) (congrArg Quad.base eq)
  mul_comm := Quad.comm
  product_zero {a b} prod := by
    by_cases az : a=0
    · exact Or.inl az
    right
    apply Classical.byContradiction
    intro bn
    have good := Int.mul_pos (normPositive hw a az) (normPositive hw b bn)
    have zero := normProduct a b
    rw [prod] at zero
    change (0*0+(w:Int)*(0*0))=normZ a*normZ b at zero
    simp only [Int.mul_zero,Int.add_zero] at zero
    omega

instance gaussianDomain : DomainLaws Gaussian := imaginaryDomain 1 (by decide)`;

export const factorMatching = `theorem irreducibleDivisor {R : Type} [RingLaws R] [RingWithOne R] [DomainLaws R] {p q : R}
    (hp : IrreducibleElement p) (hq : IrreducibleElement q) (dvd : DividesElement p q) :
    AssociatedElements p q := by
  obtain ⟨r,eq⟩ := dvd
  have unit := (hq.2.2 p r eq).resolve_left hp.2.1
  exact ⟨r,unit,eq.trans (DomainLaws.mul_comm p r)⟩

theorem divideNonemptyProduct {R : Type} [RingLaws R] [RingWithOne R] (p : R) (pr : PrimeElement p)
    (x : R) (xs : List R) (div : DividesElement p (factorProduct (x::xs))) :
    ∃ q,q∈x::xs ∧ DividesElement p q := by
  induction xs generalizing x with
  | nil =>
    change DividesElement p (x*1) at div
    exact ⟨x,List.mem_cons_self ..,(RingWithOne.mul_one x) ▸ div⟩
  | cons y ys ih =>
    rcases pr.2.2 x (factorProduct (y::ys)) div with left|right
    · exact ⟨x,List.mem_cons_self ..,left⟩
    · obtain ⟨q,mem,h⟩ := ih y right
      exact ⟨q,List.mem_cons_of_mem x mem,h⟩

abbrev MinusFive := ImaginaryIntegers 5

theorem smallImpossible (x : MinusFive) : normZ x≠2 ∧ normZ x≠3 := by
  by_cases im : x.root=0
  · have far (a : Int) : a*a≠2 ∧ a*a≠3 := by
      by_cases low : a≤ -2
      · have h := Int.mul_nonneg_of_nonpos_of_nonpos (a:=a+2) (b:=a-2) (by omega) (by omega); constructor <;> grind
      by_cases high : 2≤a
      · have h := Int.mul_nonneg (a:=a+2) (b:=a-2) (by omega) (by omega); constructor <;> grind
      have h : a= -1 ∨ a=0 ∨ a=1 := by omega
      rcases h with z|z|z <;> subst a <;> decide
    simpa [normZ,im] using far x.base
  · have b := squarePositive im
    have a := squareNonnegative x.base
    unfold normZ
    constructor <;> omega

theorem smallFactors {a b : Int} (pa : 2≤a) (pb : 2≤b)
    (product : a*b=4 ∨ a*b=6 ∨ a*b=9) : a=2 ∨ a=3 ∨ b=2 ∨ b=3 := by
  by_cases ha : a≤3
  · omega
  by_cases hb : b≤3
  · omega
  have big := Int.mul_le_mul_of_nonneg_left (a:=4) (b:=b) (c:=a) (by omega) (by omega)
  omega

theorem irreducibleSmallNorm (p : MinusFive) (small : normZ p=4 ∨ normZ p=6 ∨ normZ p=9) : IrreducibleElement p := by
  have pos : 1<normZ p := by omega
  have zeroNorm : normZ (0:MinusFive)=0 := rfl
  refine ⟨fun z=>by rw [z,zeroNorm] at pos; omega,fun unit=>by have h:=unitNormOne p unit; omega,?_⟩
  intro a b eq
  by_cases ua : normZ a=1
  · exact Or.inl (normOneUnit _ ua)
  right
  apply normOneUnit
  apply Classical.byContradiction
  intro ub
  rw [eq,normProduct] at small pos
  have boundA := normNonnegative a
  have boundB := normNonnegative b
  have qa : 2≤normZ a := by
    by_cases z : normZ a=0
    · rw [z,Int.zero_mul] at pos; omega
    · omega
  have qb : 2≤normZ b := by
    by_cases z : normZ b=0
    · rw [z,Int.mul_zero] at pos; omega
    · omega
  have noA := smallImpossible a
  have noB := smallImpossible b
  rcases smallFactors qa qb small with h|h|h|h <;> omega

theorem normsOfFactors : normZ (⟨2,0⟩:MinusFive)=4 ∧ normZ (⟨3,0⟩:MinusFive)=9 ∧
    normZ (⟨1,1⟩:MinusFive)=6 ∧ normZ (⟨1,-1⟩:MinusFive)=6 := by decide

theorem normsOfAssociates {w : Nat} {a b : ImaginaryIntegers w} (ass : AssociatedElements a b) : normZ a=normZ b := by
  obtain ⟨u,unit,eq⟩ := ass
  rw [eq,normProduct,unitNormOne _ unit,Int.one_mul]
open Lean.Grind
theorem oneUnit {R : Type} [RingLaws R] [RingWithOne R] : TwoSidedUnit (1:R) :=
  ⟨1,RingWithOne.one_mul 1,RingWithOne.one_mul 1⟩

theorem combineUnits {R : Type} [CommRing R] {a b : R} (ua : TwoSidedUnit a) (ub : TwoSidedUnit b) : TwoSidedUnit (a*b) := by
  obtain ⟨c,x,y⟩ := ua
  obtain ⟨d,z,t⟩ := ub
  exact ⟨c*d,by grind,by grind⟩

theorem appendProduct {R : Type} [CommRing R] (ps qs : List R) :
    factorProduct (ps++qs)=factorProduct ps*factorProduct qs := by
  induction ps with
  | nil => exact (Semiring.one_mul _).symm
  | cons p ps ih => simp only [List.cons_append,factorProduct,ih,Semiring.mul_assoc]

theorem concatenateFactors {R : Type} [CommRing R] {a b u v : R} {ps qs : List R}
    (h : FactorizationOf a u ps) (k : FactorizationOf b v qs) : FactorizationOf (a*b) (u*v) (ps++qs) := by
  refine ⟨combineUnits h.1 k.1,fun p hp=>(List.mem_append.mp hp).elim (h.2.1 p) (k.2.1 p),?_⟩
  rw [h.2.2,k.2.2,appendProduct]
  grind

theorem factorByDescent {R : Type} [CommRing R] [DomainLaws R] (size : R → Nat)
    (drop : ∀ a b : R, a*b≠0 → ¬TwoSidedUnit a → ¬TwoSidedUnit b → size a<size (a*b) ∧ size b<size (a*b))
    (x : R) (nz : x≠0) : ∃ u ps, FactorizationOf x u ps := by
  classical
  have build (n : Nat) (x : R) (measure : size x=n) (nz : x≠0) : ∃ u ps,FactorizationOf x u ps := by
    induction n using Nat.strongRecOn generalizing x with
    | ind n ih =>
      by_cases unit : TwoSidedUnit x
      · exact ⟨x,[],unit,fun p hp=>False.elim (List.not_mem_nil hp),(Semiring.mul_one _).symm⟩
      by_cases irr : IrreducibleElement x
      · refine ⟨1,[x],oneUnit,?_,?_⟩
        · intro p hp; exact (List.mem_singleton.mp hp) ▸ irr
        · change x=1*(x*1); rw [Semiring.one_mul,Semiring.mul_one]
      have pair : ∃ a b,x=a*b ∧ ¬TwoSidedUnit a ∧ ¬TwoSidedUnit b := by
        apply Classical.byContradiction
        intro missed
        apply irr
        refine ⟨nz,unit,fun a b eq => ?_⟩
        by_cases ua : TwoSidedUnit a
        · exact Or.inl ua
        · exact Or.inr (Classical.byContradiction (fun ub=>missed ⟨a,b,eq,ua,ub⟩))
      obtain ⟨a,b,rfl,ua,ub⟩ := pair
      obtain ⟨sa,sb⟩ := drop a b nz ua ub
      have an : a≠0 := fun h=>nz (by rw [h,Semiring.zero_mul])
      have bn : b≠0 := fun h=>nz (by rw [h,Semiring.mul_zero])
      obtain ⟨u,ps,h⟩ := ih _ (measure ▸ sa) a rfl an
      obtain ⟨v,qs,k⟩ := ih _ (measure ▸ sb) b rfl bn
      exact ⟨u*v,ps++qs,concatenateFactors h k⟩
  exact build _ x rfl nz`;

export const gaussianDecrease = `instance gaussianCoreDomain : @DomainLaws Gaussian (bridgeRing _) (bridgeOne _) where
  distinct := gaussianDomain.distinct
  mul_comm := Quad.comm
  product_zero := gaussianDomain.product_zero

open Lean.Grind
theorem gaussianDescent (a b : Gaussian) (nz : a*b≠0) (ua : ¬TwoSidedUnit a) (ub : ¬TwoSidedUnit b) :
    (normZ a).toNat<(normZ (a*b)).toNat ∧ (normZ b).toNat<(normZ (a*b)).toNat := by
  have an : a≠0 := fun eq=>nz (by rw [eq,ringZeroMul])
  have bn : b≠0 := fun eq=>nz (by rw [eq,ringMulZero])
  have pa := normPositive (by decide : 0<1) a an
  have pb := normPositive (by decide : 0<1) b bn
  have aa : 1<normZ a := by have h : normZ a≠1 := fun eq=>ua (normOneUnit a eq); omega
  have bb : 1<normZ b := by have h : normZ b≠1 := fun eq=>ub (normOneUnit b eq); omega
  have x := Int.mul_lt_mul_of_pos_left bb pa
  have y := Int.mul_lt_mul_of_pos_right aa pb
  rw [Int.mul_one] at x
  rw [Int.one_mul] at y
  rw [normProduct]
  omega`;
