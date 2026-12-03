export const idealGeneration = `open Lean.Grind
inductive IdealSpan {R : Type} [RingLaws R] (seed : R → Prop) : R → Prop where
  | generator {x} : seed x → IdealSpan seed x
  | zero : IdealSpan seed 0
  | add {x y} : IdealSpan seed x → IdealSpan seed y → IdealSpan seed (x+y)
  | neg {x} : IdealSpan seed x → IdealSpan seed (-x)
  | left (r : R) {x} : IdealSpan seed x → IdealSpan seed (r*x)
  | right (r : R) {x} : IdealSpan seed x → IdealSpan seed (x*r)

def generatedIdeal {R : Type} [RingLaws R] (seed : R → Prop) : Ideal R where
  mem := IdealSpan seed
  zero := .zero
  add := .add
  neg := .neg
  left := .left
  right := .right

theorem extendGenerators {R : Type} [RingLaws R] {seed : R → Prop} (I : Ideal R)
    (inside : ∀ x,seed x → I.mem x) {a} (h : IdealSpan seed a) : I.mem a := by
  induction h with
  | generator h => exact inside _ h
  | zero => exact I.zero
  | add _ _ x y => exact I.add x y
  | neg _ x => exact I.neg x
  | left r _ x => exact I.left r x
  | right r _ x => exact I.right r x`;
