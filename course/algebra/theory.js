// Lean source shared by the browser exercises. Each section starts from the same
// group laws and uses only the definitions available in Lean's Init library.
// This is the whole group interface used by the game. The laws are fields of the
// student's arbitrary group, so the Lean kernel tracks them as hypotheses.
export const groupPrelude = `class Group (G : Type) extends Mul G, OfNat G 1 where
  inv : G → G
  mul_assoc (a b c : G) : (a * b) * c = a * (b * c)
  one_mul (a : G) : 1 * a = a
  mul_one (a : G) : a * 1 = a
  inv_mul (a : G) : inv a * a = 1
  mul_inv (a : G) : a * inv a = 1

local postfix:max "⁻¹" => Group.inv
export Group (mul_assoc one_mul mul_one inv_mul mul_inv)`;

export const cosetPrelude = groupPrelude + `

def DivClosed {G : Type} [Group G] (S : G → Prop) : Prop :=
  ∀ a b, S a → S b → S (a * b⁻¹)

def LeftCoset {G : Type} [Group G] (S : G → Prop) (g x : G) : Prop :=
  ∃ h, S h ∧ g * h = x

theorem doubleInv {G : Type} [Group G] (a : G) : (a⁻¹)⁻¹ = a := by
  calc
    (a⁻¹)⁻¹ = (a⁻¹)⁻¹ * (a⁻¹ * a) := by rw [inv_mul, mul_one]
    _ = a := by rw [← mul_assoc, inv_mul, one_mul]`;

export const homDefinitions = `

def PreservesMul {G K : Type} [Group G] [Group K] (f : G → K) : Prop :=
  ∀ a b, f (a * b) = f a * f b

def Kernel {G K : Type} [Group K] (f : G → K) (x : G) : Prop := f x = 1`;

export const homPrelude = groupPrelude + homDefinitions;

export const actionPrelude = groupPrelude + `

structure Action (G X : Type) [Group G] where
  act : G → X → X
  one_act (x : X) : act 1 x = x
  mul_act (g h : G) (x : X) : act (g * h) x = act g (act h x)

def InOrbit {G X : Type} [Group G] (A : Action G X) (x y : X) : Prop :=
  ∃ g : G, A.act g x = y

def Fixes {G X : Type} [Group G] (A : Action G X) (x : X) (g : G) : Prop :=
  A.act g x = x`;

export const subgroupSetDefinition = `def IsSubgroupSet {G : Type} [Group G] (S : G → Prop) : Prop :=
  S 1 ∧ (∀ x y, S x → S y → S (x * y)) ∧ (∀ x, S x → S x⁻¹)`;

export const primeSize = `def PrimeSize (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p`;
