import { groupPrelude } from './theory.js';

export const dihedralPrelude = groupPrelude + `

abbrev Dih (n : Nat) := Fin n × Bool

def dSign {n : Nat} (e : Bool) (i : Fin n) := if e then -i else i
def dMul {n : Nat} (a b : Dih n) : Dih n := (a.1 + dSign a.2 b.1, xor a.2 b.2)
def dAct {n : Nat} (a : Dih n) (x : Fin n) := a.1 + dSign a.2 x
def dRot {n : Nat} (i : Fin n) : Dih n := (i, false)
def dRef (n : Nat) [NeZero n] : Dih n := (0, true)
def dGen (n : Nat) [NeZero n] : Dih n := dRot 1

theorem dAddAssoc {n : Nat} (a b c : Fin n) : (a+b)+c = a+(b+c) := by
  apply Fin.eq_of_val_eq
  simp only [Fin.val_add, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem dAddComm {n : Nat} (a b : Fin n) : a+b=b+a := by
  apply Fin.eq_of_val_eq
  rw [Fin.val_add, Fin.val_add, Nat.add_comm]

theorem dNegCancel {n : Nat} [NeZero n] (a : Fin n) : a + -a = 0 := by
  rw [← Fin.sub_eq_add_neg, Fin.sub_self]

theorem dNegCancelLeft {n : Nat} [NeZero n] (a : Fin n) : -a + a = 0 := by
  rw [dAddComm, dNegCancel]

theorem dAddCancel {n : Nat} [NeZero n] (a : Fin n) {b c : Fin n} (h : a+b=a+c) : b=c := by
  have e := congrArg (fun x => -a + x) h
  simpa only [← dAddAssoc, dNegCancelLeft, Fin.zero_add] using e

theorem dNegZero {n : Nat} [NeZero n] : -(0 : Fin n)=0 := by
  have h := dNegCancel (0 : Fin n)
  rwa [Fin.zero_add] at h

theorem dDoubleNeg {n : Nat} [NeZero n] (a : Fin n) : -(-a)=a := by
  apply dAddCancel (-a)
  rw [dNegCancel, dNegCancelLeft]

theorem dNegAdd {n : Nat} [NeZero n] (a b : Fin n) : -(a+b)= -a + -b := by
  apply dAddCancel (a+b)
  rw [dNegCancel, dAddAssoc, ← dAddAssoc b, dAddComm b (-a), dAddAssoc (-a), dNegCancel, Fin.add_zero, dNegCancel]

theorem dSignAdd {n : Nat} [NeZero n] (e : Bool) (i j : Fin n) :
    dSign e (i+j)=dSign e i + dSign e j := by
  cases e
  · rfl
  · exact dNegAdd i j

theorem dSignCompose {n : Nat} [NeZero n] (e f : Bool) (i : Fin n) :
    dSign e (dSign f i) = dSign (xor e f) i := by
  cases e <;> cases f <;> first | rfl | exact dDoubleNeg i

theorem dSignZero {n : Nat} [NeZero n] (e : Bool) : dSign e (0 : Fin n)=0 := by
  cases e
  · rfl
  · exact dNegZero

instance {n : Nat} [NeZero n] : Group (Dih n) where
  mul := dMul
  inv a := (dSign a.2 (-a.1), a.2)
  ofNat := (0, false)
  mul_assoc a b c := by
    apply Prod.ext
    · change (a.1 + dSign a.2 b.1) + dSign (xor a.2 b.2) c.1 =
        a.1 + dSign a.2 (b.1 + dSign b.2 c.1)
      rw [dSignAdd, dSignCompose, dAddAssoc]
    · exact Bool.xor_assoc _ _ _
  one_mul a := by
    apply Prod.ext
    · exact Fin.zero_add _
    · exact Bool.false_xor _
  mul_one a := by
    apply Prod.ext
    · change a.1 + dSign a.2 0 = a.1
      rw [dSignZero, Fin.add_zero]
    · exact Bool.xor_false _
  inv_mul a := by
    apply Prod.ext
    · change dSign a.2 (-a.1) + dSign a.2 a.1 = 0
      rw [← dSignAdd, dNegCancelLeft, dSignZero]
    · exact Bool.xor_self _
  mul_inv a := by
    apply Prod.ext
    · change a.1 + dSign a.2 (dSign a.2 (-a.1)) = 0
      rw [dSignCompose, Bool.xor_self]
      exact dNegCancel _
    · exact Bool.xor_self _`;

// Additional definitions only required by the polygon and center exercises.
export const dihedralWordPrelude = dihedralPrelude + `

def dPower {G : Type} [Group G] (g : G) : Nat → G
  | 0 => 1
  | k+1 => dPower g k * g

def dTail (n : Nat) [NeZero n] (e : Bool) : Dih n := if e then dRef n else 1
def dCentral {n : Nat} [NeZero n] (g : Dih n) := ∀ h : Dih n, g*h=h*g

theorem dIndexNext {n : Nat} [NeZero n] (k : Nat) :
    Fin.ofNat n (k+1) = Fin.ofNat n k + 1 := by
  apply Fin.eq_of_val_eq
  change (k + 1) % n = (k % n + 1 % n) % n
  exact Nat.add_mod _ _ _

theorem dRotAdd {n : Nat} [NeZero n] (i j : Fin n) :
    dRot i * dRot j = dRot (i+j) := rfl

theorem dCoordinate {n : Nat} [NeZero n] (i : Fin n) (e : Bool) :
    (i,e) = dRot i * dTail n e := by
  cases e
  · exact (mul_one (dRot i)).symm
  · apply Prod.ext
    · exact (Fin.add_zero i).symm
    · rfl

theorem dFlipRot {n : Nat} [NeZero n] (j : Fin n) :
    dRef n * dRot j = dRot (-j) * dRef n := by
  apply Prod.ext
  · exact (Fin.zero_add (-j)).trans (Fin.add_zero (-j)).symm
  · rfl

theorem dFlipSq {n : Nat} [NeZero n] : dRef n * dRef n = 1 := by
  apply Prod.ext
  · change (0 : Fin n) + -(0 : Fin n) = 0
    rw [dNegCancel]
  · rfl

theorem dGenInv {n : Nat} [NeZero n] : (dGen n)⁻¹ = dRot (-1 : Fin n) := rfl

theorem dCommPower {G : Type} [Group G] (g h : G) (he : g*h=h*g) :
    ∀ k, g*dPower h k=dPower h k*g := by
  intro k
  induction k with
  | zero => exact (mul_one g).trans (one_mul g).symm
  | succ k ih =>
    change g*(dPower h k*h)=(dPower h k*h)*g
    rw [← mul_assoc, ih, mul_assoc, he, mul_assoc]

theorem dCommProduct {G : Type} [Group G] (g a b : G) (ha : g*a = a*g)
    (hb : g*b=b*g) : g*(a*b)=(a*b)*g := by
  rw [← mul_assoc, ha, mul_assoc, hb, mul_assoc]

theorem dAddOneVal {n : Nat} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n).val=1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt (by omega)

`;

export const turnArithmetic = `theorem dAdvance {n : Nat} [NeZero n] (k : Nat) :
    dRot (Fin.ofNat n k) * dGen n = dRot (Fin.ofNat n (k+1)) :=
  (dRotAdd _ 1).trans (congrArg dRot (dIndexNext k).symm)

theorem dShortRotation {n : Nat} [NeZero n] (k : Nat) (pos : 0<k) (small : k<n) :
    dRot (Fin.ofNat n k) ≠ 1 := by
  intro same
  have val := congrArg (fun z : Dih n => z.1.val) same
  change k%n=0 at val
  rw [Nat.mod_eq_of_lt small] at val
  omega


`;

export const geometryPrelude = dihedralWordPrelude + '\n\n' + turnArithmetic + `

theorem dNondegenerate {n : Nat} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n) ≠ -1 := by
  intro eq
  have h := congrArg Fin.val eq
  have one_ne : (1 : Fin n) ≠ 0 := by intro e; have := congrArg Fin.val e; simp [dAddOneVal hn] at this
  rw [Fin.val_neg, if_neg one_ne, dAddOneVal hn] at h
  omega

theorem dFixedIff {n : Nat} [NeZero n] (i : Fin n) :
    i = -i ↔ i.val = 0 ∨ 2 * i.val = n := by
  by_cases z : i = 0
  · subst i
    simp [dNegZero]
  · have pos := Fin.val_ne_zero_iff.mpr z
    rw [← Fin.val_inj, Fin.val_neg, if_neg z]
    have small := i.isLt
    omega

theorem dActZero {n : Nat} [NeZero n] (g : Dih n) : dAct g 0 = g.1 := by
  change g.1 + dSign g.2 0 = g.1
  rw [dSignZero, Fin.add_zero]

theorem dActOne {n : Nat} [NeZero n] (g : Dih n) :
    dAct g 1 = g.1 + dSign g.2 1 := rfl

theorem dSignRead {n : Nat} [NeZero n] (hn : 3 ≤ n) (e f : Bool)
    (same : dSign e (1 : Fin n)=dSign f 1) : e=f := by
  cases e <;> cases f
  · rfl
  · exact False.elim (dNondegenerate hn same)
  · exact False.elim (dNondegenerate hn same.symm)
  · rfl

def dNeighbor {n : Nat} [NeZero n] (x y : Fin n) : Prop := y=x+1 ∨ y=x+(-1)

theorem dOther {α : Type} {a b x y z : α} (hx : x=a ∨ x=b) (hy : y=a ∨ y=b)
    (hz : z=a ∨ z=b) (xy : x≠z) (yy : y≠z) : x=y := by
  rcases hz with rfl | rfl <;> rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem dBack {n : Nat} [NeZero n] (x : Fin n) : x=(x+1)+(-1) := by
  rw [dAddAssoc, dNegCancel, Fin.add_zero]

theorem dNeighborsUnequal {n : Nat} [NeZero n] (hn : 3 ≤ n) (a : Fin n) :
    (a+1)+1≠a := by
  intro bad
  have e := bad.trans (dBack a)
  exact dNondegenerate hn (dAddCancel (a+1) e)

def dSym {n : Nat} [NeZero n] (f : Fin n → Fin n) :=
  Function.Injective f ∧ ∀ x y, dNeighbor x y → dNeighbor (f x) (f y)

theorem dActSym {n : Nat} [NeZero n] (g : Dih n) : dSym (dAct g) := by
  constructor
  · intro a b h
    have e := dAddCancel g.1 h
    have t := congrArg (dSign g.2) e
    rw [dSignCompose, dSignCompose, Bool.xor_self] at t
    exact t
  · intro x y adj
    have move (v : Fin n) : dAct g (x+v) = dAct g x + dSign g.2 v := by
      change g.1 + dSign g.2 (x+v) = (g.1 + dSign g.2 x) + dSign g.2 v
      rw [dSignAdd, dAddAssoc]
    rcases adj with h | h
    · rw [h]
      have mv := move 1
      cases eg : g.2
      · rw [eg] at mv
        exact Or.inl mv
      · rw [eg] at mv
        exact Or.inr mv
    · rw [h]
      have mv := move (-1)
      cases eg : g.2
      · rw [eg] at mv
        exact Or.inr mv
      · rw [eg] at mv
        change dAct g (x + -1) = dAct g x + -(-1) at mv
        rw [dDoubleNeg] at mv
        exact Or.inl mv

theorem dEdgeInduct {n : Nat} [NeZero n] (P : Fin n → Prop) (zero : P 0) (one : P 1)
    (next : ∀ a, P a → P (a+1) → P ((a+1)+1)) : ∀ x, P x := by
  have walk : ∀ k, P (Fin.ofNat n k) ∧ P (Fin.ofNat n k + 1) := by
    intro k
    induction k with
    | zero => exact ⟨zero, by simpa using one⟩
    | succ k ih =>
      rw [dIndexNext]
      exact ⟨ih.2, next _ ih.1 ih.2⟩
  intro x
  simpa only [Fin.ofNat_val_eq_self] using (walk x.val).1
theorem dDirection {n : Nat} [NeZero n] {a b : Fin n} (h : dNeighbor a b) :
    ∃ e : Bool, b = a + dSign e 1 := by
  rcases h with h | h
  · exact ⟨false,h⟩
  · exact ⟨true,h⟩

theorem dNeighborForward {n : Nat} [NeZero n] (x : Fin n) : dNeighbor x (x+1) := Or.inl rfl
theorem dNeighborBack {n : Nat} [NeZero n] (x : Fin n) : dNeighbor (x+1) x := Or.inr (dBack x)

theorem dFrameCandidate {n : Nat} [NeZero n] (a : Fin n) (e : Bool) :
    dAct (a,e) (0 : Fin n)=a := dActZero _

theorem dRotRefTest {n : Nat} [NeZero n] (i : Fin n) :
    dRot i * dRef n = dRef n * dRot i ↔ i = -i := by
  constructor
  · intro h
    have he := congrArg Prod.fst h
    change i+0=0+(-i) at he
    simpa only [Fin.add_zero, Fin.zero_add] using he
  · intro h
    rw [dFlipRot, ← h]

theorem dRotGenComm {n : Nat} [NeZero n] (i : Fin n) :
    dRot i * dGen n = dGen n * dRot i := congrArg dRot (dAddComm i 1)

theorem dRotationOfFlag {n : Nat} (z : Dih n) (flag : z.2=false) : z=dRot z.1 :=
  Prod.ext rfl flag

def dHalf (n : Nat) [NeZero n] : Fin n := ⟨n/2, by have := NeZero.ne n; omega⟩

theorem dIsIdentity {n : Nat} [NeZero n] (z : Dih n) :
    z=1 ↔ z.2=false ∧ z.1.val=0 := by
  constructor
  · intro h
    subst z
    exact ⟨rfl,rfl⟩
  · intro h
    exact Prod.ext (Fin.eq_of_val_eq h.2) h.1

theorem dIsHalf {n : Nat} [NeZero n] (z : Dih n) :
    z=dRot (dHalf n) ↔ z.2=false ∧ z.1.val=n/2 := by
  constructor
  · intro h
    subst z
    exact ⟨rfl,rfl⟩
  · intro h
    exact Prod.ext (Fin.eq_of_val_eq h.2) h.1`;
