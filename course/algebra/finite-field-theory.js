export const smallFieldModel = `open Lean.Grind
abbrev Four := Quad (Fin 2) 1 1
theorem noBitRoot : Quad.NoRoot (1:Fin 2) 1 := by
  change ∀ z : Fin 2,z*z≠1+1*z
  decide
instance fourField : Field Four := Quad.asField _ _ noBitRoot
def alpha4 : Four := Quad.gen _ _
theorem fourCases (P : Four → Prop) (table : ∀ u v : Fin 2,P ⟨u,v⟩) : ∀ a,P a := fun a => table a.base a.root
theorem noFourRoot : Quad.NoRoot alpha4 (1:Four) := by
  apply fourCases
  change ∀ u v : Fin 2, Quad.times (⟨u,v⟩:Four) ⟨u,v⟩≠Quad.plus alpha4 (Quad.times (Quad.scalar 1) ⟨u,v⟩)
  decide
abbrev Sixteen := Quad Four alpha4 1
instance sixteenField : Field Sixteen := Quad.asField _ _ noFourRoot
def beta16 : Sixteen := Quad.gen _ _
def quarticPower {K : Type} [Field K] (x : K) : x^(4:Nat)=x*x*(x*x) := by
  rw [Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul,Semiring.mul_assoc (x*x)]

def fourth16 (x : Sixteen) := Quad.times (Quad.times x x) (Quad.times x x)
def fourth4 (x : Four) := Quad.times (Quad.times x x) (Quad.times x x)
theorem fourthProduct {K : Type} [CommRing K] (a b : K) :
    (a*b)*(a*b)*((a*b)*(a*b)) = a*a*(a*a)*(b*b*(b*b)) := by grind
theorem frobenius16 (z : Sixteen) : fourth16 z=⟨z.base+z.root,z.root⟩ := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩⟩ := z
  exact (by decide : ∀ a b c d : Fin 2,
    let z : Sixteen := ⟨⟨a,b⟩,⟨c,d⟩⟩
    Quad.times (Quad.times z z) (Quad.times z z) = ⟨Quad.plus z.base z.root,z.root⟩) a b c d

theorem fourAtZero (x : Four) : fourth4 x=x := by
  exact (by decide : ∀ a b : Fin 2, let x : Four := ⟨a,b⟩; Quad.times (Quad.times x x) (Quad.times x x)=x) x.base x.root`;

export const finiteFixedSets = `def powFourEmbedding : RingEmbedding Sixteen Sixteen where
  toFun x := fourth16 x
  map_add x y := by
    rw [frobenius16,frobenius16,frobenius16]
    apply Quad.ext
    · change (x.base+y.base)+(x.root+y.root)=(x.base+x.root)+(y.base+y.root)
      exact shuffledSum ..
    · rfl
  map_mul x y := @fourthProduct Sixteen (Quad.quadCore _ _) x y
  map_one := rfl
  injective := by
    intro x y eq
    change fourth16 x=fourth16 y at eq
    rw [frobenius16,frobenius16] at eq
    have roots := congrArg Quad.root eq
    change x.root=y.root at roots
    have plain := congrArg Quad.base eq
    change x.base+x.root=y.base+y.root at plain
    rw [roots] at plain
    apply Quad.ext _ roots
    exact cancelSum ((RingLaws.add_comm _ _).trans (plain.trans (RingLaws.add_comm _ _)))

def fixedSubfield {K : Type} [Field K] (e : RingEmbedding K K) : SubfieldIn K where
  mem x := e.toFun x=x
  zero := ringMapZero e.toRingMap
  one := e.map_one
  plus {x y} hx hy := (e.map_add x y).trans (by rw [hx,hy])
  negative {x} hx := (ringMapNeg e.toRingMap x).trans (congrArg Neg.neg hx)
  times {x y} hx hy := (e.map_mul x y).trans (by rw [hx,hy])
  inverse {x} hx nz := by
    apply Field.eq_inv_of_mul_eq_one
    rw [← hx]
    have eq := e.map_mul x⁻¹ x
    rw [Field.inv_mul_cancel nz,e.map_one] at eq
    rw [hx] at eq ⊢
    exact eq.symm

def NumberOf {K : Type} (S : K → Prop) (k : Nat) : Prop :=
  ∃ xs : List K,xs.Nodup ∧ (∀ x,x∈xs ↔ S x) ∧ xs.length=k

theorem equalByCount {K : Type} {S T : K → Prop} {k : Nat}
    (hs : NumberOf S k) (ht : NumberOf T k) (incl : ∀ x,S x → T x) : ∀ x, T x → S x := by
  classical
  obtain ⟨as,da,ma,la⟩ := hs
  obtain ⟨bs,db,mb,lb⟩ := ht
  intro x hx
  apply Classical.byContradiction
  intro missing
  have fresh : (x::as).Nodup := List.nodup_cons.mpr ⟨fun h => missing ((ma x).mp h),da⟩
  have sub : x::as ⊆ bs := by
    intro z hz
    rcases List.mem_cons.mp hz with eq | old
    · exact eq ▸ (mb _).mpr hx
    · exact (mb _).mpr (incl _ ((ma _).mp old))
  have tooMany := fresh.length_le_of_subset sub
  rw [List.length_cons,la,lb] at tooMany
  exact Nat.not_succ_le_self _ tooMany

theorem fixedFourSize : NumberOf (fun x : Sixteen => fourth16 x=x) 4 := by
  let vals : List Four := [⟨0,0⟩,⟨1,0⟩,⟨0,1⟩,⟨1,1⟩]
  have fresh : vals.Nodup := by decide
  have all (a : Four) : a ∈ vals := by exact (by decide : ∀ i j : Fin 2, (⟨i,j⟩:Four) ∈ vals) a.base a.root
  let emb (x : Four) : Sixteen := Quad.scalar x
  refine ⟨vals.map emb,List.pairwise_map.mpr (fresh.imp (fun ne eq => ne (congrArg Quad.base eq))),?_,rfl⟩
  intro x
  change x∈vals.map emb ↔ fourth16 x=x
  rw [List.mem_map,fourFixedIff x]
  constructor
  · rintro ⟨u,hu,rfl⟩; rfl
  · intro h
    exact ⟨x.base,all _,Quad.ext rfl h.symm⟩`;

export const generalCounting = `open Lean.Grind
def FiniteSpaceCount (K : Type) [Field K] : Prop := ∀ (S : SubfieldIn K) (k N : Nat),
  NumberOf S.mem k → NumberOf (fun _ : K => True) N → ∃ r, N=k^r
def CyclicRootCount (K : Type) [Field K] (N : Nat) : Prop := ∀ n : Nat, 0<n →
  NumberOf (fun x : K => x≠0 ∧ x^n=1) (n.gcd (N-1))

structure FrobeniusPowers (K : Type) [Field K] (p : Nat) where
  power (d : Nat) : RingEmbedding K K
  formula (d : Nat) (x : K) : (power d).toFun x=x^(p^d)

theorem zeroAndUnits {K : Type} [Field K] (n : Nat) (x : K) :
    x^(n+1)=x ↔ x=0 ∨ (x≠0 ∧ x^n=1) := by
  rw [Semiring.pow_succ]
  constructor
  · intro h
    by_cases nz : x=0
    · exact Or.inl nz
    · right
      refine ⟨nz,?_⟩
      have cancelled := congrArg (fun z => z*x⁻¹) h
      simpa only [Semiring.mul_assoc,Field.mul_inv_cancel nz,Semiring.mul_one] using cancelled
  · rintro (z | ⟨nz,unit⟩)
    · rw [z,Semiring.mul_zero]
    · rw [unit,Semiring.one_mul]

theorem countFixedRoots {K : Type} [Field K] (n k : Nat) (units : NumberOf (fun x : K => x≠0 ∧ x^n=1) k) :
    NumberOf (fun x : K => x^(n+1)=x) (k+1) := by
  obtain ⟨xs,nd,mem,size⟩ := units
  refine ⟨0::xs,List.nodup_cons.mpr ⟨fun hz => ((mem 0).mp hz).1 rfl,nd⟩,?_,?_⟩
  · intro x
    change x∈0::xs ↔ x^(n+1)=x
    rw [List.mem_cons,mem,zeroAndUnits]
  · rw [List.length_cons,size]

theorem predDividesPower (a k : Nat) (pos : 0<a) : a-1 ∣ a^k-1 := by
  induction k with
  | zero => exact Nat.dvd_zero _
  | succ k ih =>
    have h := Nat.pow_pos (n:=k) pos
    have eq : a^(k+1)-1=(a^k-1)*a+(a-1) := by
      rw [Nat.pow_succ]
      have back : a^k=(a^k-1)+1 := by omega
      conv => lhs; rw [back,Nat.add_mul,Nat.one_mul]
      omega
    rw [eq]
    exact Nat.dvd_add (Nat.dvd_trans ih (Nat.dvd_mul_right _ a)) (Nat.dvd_refl _)

theorem nestedOrders {p d m : Nat} (pos : 0<p) (div : d∣m) : p^d-1 ∣ p^m-1 := by
  obtain ⟨k,rfl⟩ := div
  rw [Nat.pow_mul]
  exact predDividesPower _ _ (Nat.pow_pos pos)`;

export const sizeOfFixedSubfield = `theorem fixedSize {K : Type} [Field K] {p d m : Nat} (prime : 1<p) (positive : 0<d)
    (roots : CyclicRootCount K (p^m)) (F : FrobeniusPowers K p) (div : d∣m) :
    NumberOf (fixedSubfield (F.power d)).mem (p^d) := by
  have qpos : 1<p^d := (Nat.one_lt_pow_iff (by omega : d≠0)).mpr prime
  have order := nestedOrders (Nat.zero_lt_of_lt prime) div
  have counted := roots (p^d-1) (by omega)
  rw [Nat.gcd_eq_left order] at counted
  have eq : p^d-1+1=p^d := by omega
  have fixed := countFixedRoots (p^d-1) _ counted
  rw [eq] at fixed
  change NumberOf (fun x => (F.power d).toFun x=x) _
  simp only [F.formula]
  exact fixed`;

export const fieldPowerLaw = `def FiniteFieldPowerLaw (K : Type) [Field K] : Prop := ∀ (S : SubfieldIn K) (q : Nat),
  NumberOf S.mem q → ∀ x,S.mem x → x^q=x

open Lean.Grind
def allProduct {K : Type} [Field K] : List K → K
  | [] => 1
  | x::xs => x*allProduct xs

theorem rearrangeProduct {K : Type} [Field K] {xs ys : List K} (order : xs.Perm ys) : allProduct xs=allProduct ys := by
  induction order with
  | nil => rfl
  | cons _ _ ih => simp only [allProduct,ih]
  | swap a b xs => simp only [allProduct]; grind
  | trans _ _ h k => exact h.trans k

theorem factorListPower {K : Type} [Field K] (a : K) (xs : List K) :
    allProduct (xs.map (fun z => z*a))=a^xs.length*allProduct xs := by
  induction xs with
  | nil => simp only [List.map_nil,List.length_nil,allProduct,Semiring.pow_zero,Semiring.one_mul]
  | cons z zs ih => simp only [List.map_cons,List.length_cons,allProduct,ih,Semiring.pow_succ]; grind

theorem nonzeroListProduct {K : Type} [Field K] (xs : List K) (good : ∀ z,z∈xs → z≠0) : allProduct xs≠0 := by
  induction xs with
  | nil => exact Field.zero_ne_one.symm
  | cons a l ih =>
    intro eq
    exact (Field.of_mul_eq_zero eq).elim (good a (List.mem_cons_self ..)) (ih (fun z hz => good z (List.mem_cons_of_mem _ hz)))

theorem multCancel {K : Type} [Field K] {a x y : K} (nz : a≠0) (h : x*a=y*a) : x=y := by
  have eq := congrArg (fun z => z*a⁻¹) h
  simpa only [Semiring.mul_assoc,Field.mul_inv_cancel nz,Semiring.mul_one] using eq

theorem fieldCardExponent {K : Type} [Field K] : FiniteFieldPowerLaw K := by
  classical
  intro S q count x mem
  obtain ⟨xs,nd,members,size⟩ := count
  have zmem := (members 0).mpr S.zero
  let ys := xs.erase 0
  have yz (a : K) : a∈ys ↔ S.mem a ∧ a≠0 := by
    by_cases z : a=0
    · subst a
      exact ⟨fun h => False.elim (nd.not_mem_erase h),fun h=>False.elim (h.2 rfl)⟩
    · simp [ys,List.mem_erase_of_ne z,members,z]
  have ysize : ys.length+1=q := by
    have h := List.length_erase_of_mem zmem
    have nonempty := List.length_pos_of_mem zmem
    change (xs.erase 0).length+1=q
    omega
  rw [←ysize,Semiring.pow_succ]
  by_cases zero : x=0
  · rw [zero,Semiring.mul_zero]
  have ynd : ys.Nodup := nd.erase 0
  have perm : (ys.map (fun z => z*x)).Perm ys := by
    have fresh : (ys.map (fun z=>z*x)).Nodup :=
      List.pairwise_map.mpr (ynd.imp (fun ne eq=>ne (multCancel zero eq)))
    apply (List.perm_ext_iff_of_nodup fresh ynd).mpr
    intro a
    rw [List.mem_map,yz]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨bm,bn⟩ := (yz b).mp hb
      exact ⟨S.times bm mem,fun h => (Field.of_mul_eq_zero h).elim bn zero⟩
    · rintro ⟨am,ane⟩
      have inv := Field.inv_mul_cancel zero
      have ne : x⁻¹≠0 := fun h => Field.zero_ne_one (by simpa [h,Semiring.zero_mul] using inv)
      exact ⟨a*x⁻¹,(yz _).mpr ⟨S.times am (S.inverse mem zero),fun h => (Field.of_mul_eq_zero h).elim ane ne⟩,
        by rw [Semiring.mul_assoc,inv,Semiring.mul_one]⟩
  have eq := rearrangeProduct perm
  rw [factorListPower] at eq
  have nz := nonzeroListProduct ys (fun a ha=>(yz a).mp ha |>.2)
  have one := multCancel nz (eq.trans (Semiring.one_mul _).symm)
  rw [one,Semiring.one_mul]`;

export const finiteArithmetic = `open Lean.Grind
theorem alphaEquation : Quad.times alpha4 alpha4=Quad.plus alpha4 1 := by decide
theorem alphaInverse : Quad.times alpha4 (Quad.plus alpha4 1)=1 := by decide
theorem betaShift : fourth16 beta16=Quad.plus beta16 1 := by decide
theorem nonzeroFourCube (x : Four) (nz : x≠0) : Quad.times (Quad.times x x) x=1 :=
  (by decide : ∀ a b : Fin 2, let y : Four := ⟨a,b⟩; y≠0 → Quad.times (Quad.times y y) y=1) x.base x.root nz`;

export const splittingFieldSize = `theorem generateRoots {K E : FieldModel} (i : RingEmbedding K.values E.values) (F : RingEmbedding E.values E.values)
    (base : ∀ k,F.toFun (i.toFun k)=i.toFun k) (generated : GeneratedBy i (fun x=>F.toFun x=x)) :
    ∀ x,F.toFun x=x := generated (fixedSubfield F) base (fun _ hx=>hx)

theorem rootCountWhole {K : Type} {S : K → Prop} (q : Nat) (all : ∀ x, S x) (count : NumberOf S q) :
    NumberOf (fun _ : K => True) q := by
  obtain ⟨xs,nd,mem,size⟩ := count
  exact ⟨xs,nd,fun x=>⟨fun _=>True.intro,fun _=>(mem x).mpr (all x)⟩,size⟩`;

export const rootsOfPowers = `open Lean.Grind
def purePower (K : Type) [Field K] : Nat → DenseNonzero K
  | 0 => .constant 1 Field.zero_ne_one.symm
  | n+1 => .next 0 (purePower K n)
theorem pureDegree (K : Type) [Field K] (n : Nat) : (purePower K n).degree=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih
theorem pureValue {K : Type} [Field K] (n : Nat) (x : K) : (purePower K n).eval x=x^n := by
  induction n with
  | zero=>exact (Semiring.pow_zero _).symm
  | succ n ih=>simp only [purePower,DenseNonzero.eval,ih,Semiring.add_zero,Semiring.pow_succ]
def rootOfUnityPoly (K : Type) [Field K] (k : Nat) := DenseNonzero.next (-1:K) (purePower K k)
theorem rootOfUnityTest {K : Type} [Field K] (k : Nat) (x : K) (h : x^(k+1)=1) : (rootOfUnityPoly K k).eval x=0 := by
  change (purePower K k).eval x*x + -1=0
  rw [pureValue,←Semiring.pow_succ,h,AddCommGroup.add_neg_cancel]
theorem exponentListCovers {K : Type} [Field K] (k : Nat) (xs : List K) (nd : xs.Nodup)
    (size : xs.length=k+1) (listNonzero : ∀ x,x∈xs → x≠0) (returns : ∀ x : K,x≠0 → x^(k+1)=1)
    (x : K) (nz : x≠0) : x∈xs := by
  apply Classical.byContradiction
  intro absent
  have roots (y : K) (hy : y∈x::xs) : (rootOfUnityPoly K k).eval y=0 := by
    apply rootOfUnityTest
    apply returns
    rcases List.mem_cons.mp hy with eq|old
    · exact eq ▸ nz
    · exact listNonzero y old
  have bound := rootCount (x::xs) (rootOfUnityPoly K k) (List.nodup_cons.mpr ⟨absent,nd⟩) roots
  change xs.length+1≤(purePower K k).degree+1 at bound
  rw [pureDegree,size] at bound
  exact Nat.not_succ_le_self _ bound`;
