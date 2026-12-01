import { quotientPrinciples } from './quotient-principles.js';
import { homPrelude } from './theory.js';
import { groupResults } from './foundations.js';

// A normal subgroup in the conjugation convention b⁻¹*k*b.
// The right-hand factor is the witness for membership in the same left coset.
export const subgroupData = `structure CourseSubgroup (G : Type) [Group G] where
  mem : G → Prop
  unit : mem 1
  product : ∀ {a b}, mem a → mem b → mem (a * b)
  inverse : ∀ {a}, mem a → mem a⁻¹

structure NormalSub (G : Type) [Group G] extends CourseSubgroup G where
  conjugate : ∀ (b k : G), mem k → mem ((b⁻¹ * k) * b)

abbrev Members {G : Type} [Group G] (H : CourseSubgroup G) := {x : G // H.mem x}

instance {G : Type} [Group G] (H : CourseSubgroup G) : Group (Members H) where
  mul x y := ⟨x.val * y.val, H.product x.property y.property⟩
  ofNat := ⟨1, H.unit⟩
  inv x := ⟨x.val⁻¹, H.inverse x.property⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.val y.val z.val)
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)
  inv_mul x := Subtype.ext (inv_mul x.val)
  mul_inv x := Subtype.ext (mul_inv x.val)

def SameCoset {G : Type} [Group G] (H : CourseSubgroup G) (a b : G) : Prop :=
  ∃ k, H.mem k ∧ a * k = b

def cosetSetoid {G : Type} [Group G] (H : CourseSubgroup G) : Setoid G where
  r := SameCoset H
  iseqv := {
    refl := fun a => ⟨1, H.unit, mul_one a⟩
    symm := by
      rintro a b ⟨k, hk, rfl⟩
      exact ⟨k⁻¹, H.inverse hk, by rw [mul_assoc, mul_inv, mul_one]⟩
    trans := by
      rintro a b c ⟨k, hk, rfl⟩ ⟨m, hm, rfl⟩
      exact ⟨k * m, H.product hk hm, (mul_assoc _ _ _).symm⟩
  }

abbrev Factor {G : Type} [Group G] (N : NormalSub G) := Quotient (cosetSetoid N.toCourseSubgroup)
def project {G : Type} [Group G] (N : NormalSub G) (x : G) : Factor N :=
  Quotient.mk (cosetSetoid N.toCourseSubgroup) x`;

export const sameProductGoal = 'SameCoset N.toCourseSubgroup (a * b) (c * d)';
export const sameProductBinders = '{G : Type} [Group G] (N : NormalSub G) (a b c d : G) (hac : SameCoset N.toCourseSubgroup a c) (hbd : SameCoset N.toCourseSubgroup b d)';
export const sameProductSteps = [
  'obtain ⟨k, hk, rfl⟩ := hac', 'obtain ⟨m, hm, rfl⟩ := hbd',
  'use ((b⁻¹ * k) * b) * m', 'constructor', 'apply N.product', 'exact N.conjugate b k hk', 'exact hm',
  'simp only [mul_assoc]', 'rw [← mul_assoc b]', 'rw [mul_inv]', 'rw [one_mul]',
];
export const quotientOperations = quotientPrinciples + `

def factorMul {G : Type} [Group G] (N : NormalSub G) (u v : Factor N) : Factor N :=
  Quotient.liftOn₂ u v (fun a b => project N (a * b)) (fun a b c d hac hbd =>
    Quotient.sound (cosetProductRespects N a b c d hac hbd))

theorem inverseRespects {G : Type} [Group G] (N : NormalSub G) (a c : G)
    (h : SameCoset N.toCourseSubgroup a c) : SameCoset N.toCourseSubgroup a⁻¹ c⁻¹ := by
  obtain ⟨k, hk, rfl⟩ := h
  have double : (a⁻¹)⁻¹ = a := (identifyInverse G a⁻¹ a (inv_mul a)).symm
  have inside := N.conjugate a⁻¹ k⁻¹ (N.inverse hk)
  rw [double] at inside
  refine ⟨(a * k⁻¹) * a⁻¹, inside, ?_⟩
  rw [reverseProduct G a k, mul_assoc a, undoLeft]

def factorInv {G : Type} [Group G] (N : NormalSub G) (u : Factor N) : Factor N :=
  Quotient.liftOn u (fun a => project N a⁻¹) (fun a c h => Quotient.sound (inverseRespects N a c h))

instance {G : Type} [Group G] (N : NormalSub G) : Group (Factor N) where
  mul := factorMul N
  ofNat := project N 1
  inv := factorInv N
  mul_assoc := by
    intro x y z
    induction x using Quotient.inductionOn with | _ a =>
      induction y using Quotient.inductionOn with | _ b =>
        induction z using Quotient.inductionOn with | _ c =>
          exact congrArg (project N) (mul_assoc a b c)
  one_mul x := Quotient.inductionOn x (fun a => congrArg (project N) (one_mul a))
  mul_one x := Quotient.inductionOn x (fun a => congrArg (project N) (mul_one a))
  inv_mul x := Quotient.inductionOn x (fun a => congrArg (project N) (inv_mul a))
  mul_inv x := Quotient.inductionOn x (fun a => congrArg (project N) (mul_inv a))

theorem project_mul {G : Type} [Group G] (N : NormalSub G) (a b : G) :
    project N (a * b) = project N a * project N b := rfl

theorem project_eq {G : Type} [Group G] (N : NormalSub G) (a b : G) :
    project N a = project N b ↔ SameCoset N.toCourseSubgroup a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := cosetSetoid N.toCourseSubgroup) h⟩`;

export const priorGroup = [homPrelude, ...groupResults.map(f => f.source), subgroupData].join('\n\n');
