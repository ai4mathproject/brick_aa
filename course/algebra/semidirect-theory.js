// Each h acts by a product-preserving map. The action by h⁻¹ supplies its inverse.
export const sdActionRules = `structure SdAction (N H : Type) [Group N] [Group H] where
  act : H → N → N
  act_one (a : N) : act 1 a = a
  act_mul (h k : H) (a : N) : act (h * k) a = act h (act k a)
  map_one (h : H) : act h 1 = 1
  map_mul (h : H) (a b : N) : act h (a * b) = act h a * act h b

def sdMul {N H : Type} [Group N] [Group H] (A : SdAction N H) (p q : N × H) : N × H :=
  (p.1 * A.act p.2 q.1, p.2 * q.2)

def sdTrivial (N H : Type) [Group N] [Group H] : SdAction N H where
  act _ a := a
  act_one _ := rfl
  act_mul _ _ _ := rfl
  map_one _ := rfl
  map_mul _ _ _ := rfl`;

const closedGroupLaws = `def sdInv {N H : Type} [Group N] [Group H] (A : SdAction N H) (p : N × H) : N × H :=
  (A.act p.2⁻¹ p.1⁻¹, p.2⁻¹)

@[reducible] def sdGroup {N H : Type} [Group N] [Group H] (A : SdAction N H) : Group (N × H) where
  mul := sdMul A
  inv := sdInv A
  ofNat := (1, 1)
  mul_assoc p q u := by
    apply Prod.ext
    · change (p.1 * A.act p.2 q.1) * A.act (p.2 * q.2) u.1 =
        p.1 * A.act p.2 (q.1 * A.act q.2 u.1)
      rw [A.map_mul, A.act_mul, mul_assoc]
    · exact mul_assoc _ _ _
  one_mul p := by
    apply Prod.ext
    · change 1 * A.act 1 p.1 = p.1
      rw [A.act_one, one_mul]
    · exact one_mul _
  mul_one p := by
    apply Prod.ext
    · change p.1 * A.act p.2 1 = p.1
      rw [A.map_one, mul_one]
    · exact mul_one _
  inv_mul p := by
    apply Prod.ext
    · change A.act p.2⁻¹ p.1⁻¹ * A.act p.2⁻¹ p.1 = 1
      rw [← A.map_mul, inv_mul, A.map_one]
    · exact inv_mul _
  mul_inv p := by
    apply Prod.ext
    · change p.1 * A.act p.2 (A.act p.2⁻¹ p.1⁻¹) = 1
      rw [← A.act_mul, mul_inv, A.act_one, mul_inv]
    · exact mul_inv _`;

export const sdTheory = sdActionRules + '\n\n' + closedGroupLaws;

export const sdClockSetup = `@[reducible] def clockGroup (n : Nat) [NeZero n] : Group (Fin n) where
  mul := (· + ·)
  inv := Neg.neg
  ofNat := 0
  mul_assoc := dAddAssoc
  one_mul := Fin.zero_add
  mul_one := Fin.add_zero
  inv_mul := dNegCancelLeft
  mul_inv := dNegCancel

@[reducible] def flagGroup : Group Bool where
  mul := xor
  inv := id
  ofNat := false
  mul_assoc := Bool.xor_assoc
  one_mul := Bool.false_xor
  mul_one := Bool.xor_false
  inv_mul := Bool.xor_self
  mul_inv := Bool.xor_self

local instance {n : Nat} [NeZero n] : Group (Fin n) := clockGroup n
local instance : Group Bool := flagGroup

abbrev ClockAction (n : Nat) [NeZero n] := @SdAction (Fin n) Bool (clockGroup n) flagGroup

theorem clockActionFrom {n : Nat} [NeZero n] (move : Bool → Fin n → Fin n)
    (identity : ∀ a, move false a = a)
    (compose : ∀ e f a, move (xor e f) a = move e (move f a))
    (zero : ∀ e, move e 0 = 0)
    (addition : ∀ e a b, move e (a+b) = move e a + move e b) :
    ∃ A : ClockAction n, ∀ e i, A.act e i = move e i :=
  ⟨⟨move, identity, compose, zero, addition⟩, fun _ _ => rfl⟩

def switchMul (p q : Bool × Bool) : Bool × Bool := (xor p.1 q.1, xor p.2 q.2)

def directClockMul {n : Nat} (p q : Dih n) : Dih n := (p.1 + q.1, xor p.2 q.2)`;

export const sdDihedralTheory = sdClockSetup + `

def sdInversion (n : Nat) [NeZero n] : ClockAction n where
  act := dSign
  act_one _ := rfl
  act_mul e f i := (dSignCompose e f i).symm
  map_one := dSignZero
  map_mul := dSignAdd

def sdClockMul {n : Nat} [NeZero n] := @sdMul (Fin n) Bool (clockGroup n) flagGroup (sdInversion n)

def clockParity (i : Fin 4) : Bool := decide (i.val % 2 = 1)

theorem clockParityOnto : Function.Surjective clockParity := by
  intro e
  cases e
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem clockParityHom : ∀ a b, clockParity (a + b) = xor (clockParity a) (clockParity b) := by decide

@[reducible] def sdIntGroup : Group Int where
  mul := (· + ·)
  inv := Neg.neg
  ofNat := 0
  mul_assoc := Int.add_assoc
  one_mul := Int.zero_add
  mul_one := Int.add_zero
  inv_mul := Int.add_left_neg
  mul_inv := Int.add_right_neg

local instance : Group Int := sdIntGroup

def sdIntAction : @SdAction Int Bool sdIntGroup flagGroup where
  act e z := if e then -z else z
  act_one _ := rfl
  act_mul e f z := by
    change (if xor e f then -z else z) = (if e then -(if f then -z else z) else (if f then -z else z))
    cases e <;> cases f <;> simp
  map_one e := by cases e <;> rfl
  map_mul e x y := by
    change (if e then -(x+y) else x+y) = (if e then -x else x) + (if e then -y else y)
    cases e <;> simp [Int.neg_add]

def lineMul := @sdMul Int Bool sdIntGroup flagGroup sdIntAction

def LinePow (g : Int × Bool) : Nat → Int × Bool
  | 0 => (0, false)
  | k + 1 => lineMul (LinePow g k) g

def lineMove (p : Int × Bool) (x : Int) := p.1 + (if p.2 then -x else x)

theorem lineFaithful (p q : Int × Bool) (h : ∀ x, lineMove p x = lineMove q x) : p = q := by
  have h0 := h 0
  have h1 := h 1
  rcases p with ⟨a,e⟩
  rcases q with ⟨b,f⟩
  change a + (if e then -(0:Int) else 0) = b + (if f then -(0:Int) else 0) at h0
  change a + (if e then -(1:Int) else 1) = b + (if f then -(1:Int) else 1) at h1
  cases e <;> cases f <;> simp at h0 h1 ⊢ <;> omega

theorem lineAction (p q : Int × Bool) (x : Int) :
    lineMove (lineMul p q) x = lineMove p (lineMove q x) := by
  rcases p with ⟨a,e⟩
  rcases q with ⟨b,f⟩
  change a + (if e then -b else b) + (if xor e f then -x else x) =
    a + (if e then -(b + (if f then -x else x)) else b + (if f then -x else x))
  cases e <;> cases f <;> simp <;> omega`;
