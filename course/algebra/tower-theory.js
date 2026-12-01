// Inclusion of H into G pulls the normal subgroup N back to H ∩ N.
export const intersectionTheory = `def meetNormal {G : Type} [Group G] (H : CourseSubgroup G) (N : NormalSub G) :
    NormalSub (Members H) where
  mem x := N.mem x.val
  unit := N.unit
  product ha hb := N.product ha hb
  inverse ha := N.inverse ha
  conjugate b k hk := N.conjugate b.val k.val hk

def representedByH {G : Type} [Group G] (H : CourseSubgroup G) (N : NormalSub G) (q : Factor N) : Prop :=
  ∃ h : Members H, project N h.val = q

abbrev ProductModN {G : Type} [Group G] (H : CourseSubgroup G) (N : NormalSub G) :=
  {q : Factor N // representedByH H N q}

def prodMod {G : Type} [Group G] (H : CourseSubgroup G) (N : NormalSub G)
    (x y : ProductModN H N) : ProductModN H N := ⟨x.val * y.val, by
  obtain ⟨h, hh⟩ := x.property
  obtain ⟨k, hk⟩ := y.property
  exact ⟨h * k, (project_mul N h.val k.val).trans (by rw [hh, hk])⟩⟩

def held {G : Type} [Group G] (H : CourseSubgroup G) (N : NormalSub G) (x : Members H) :
    ProductModN H N := ⟨project N x.val, x, rfl⟩`;

export const restrictBinders='{G : Type} [Group G] (H : CourseSubgroup G) (N : NormalSub G) (a b : Members H)';
export const restrictGoal='SameCoset (meetNormal H N).toCourseSubgroup a b ↔ SameCoset N.toCourseSubgroup a.val b.val';
export const restrictSteps=['constructor','intro h','obtain ⟨k, hk, eq⟩ := h',
  'use k.val', 'constructor', 'exact hk', 'exact congrArg Subtype.val eq','intro h','obtain ⟨k, hk, eq⟩ := h',
  'have inside := H.product (H.inverse a.property) b.property',
  'rw [← eq, undoLeft] at inside','use ⟨k, inside⟩', 'constructor', 'exact hk','exact Subtype.ext eq'];

export const secondFactorDef = `def secondMap {G : Type} [Group G] (H : CourseSubgroup G) (N : NormalSub G) :
    Factor (meetNormal H N) → ProductModN H N :=
  Quotient.lift (held H N) (by
    intro a b h
    apply Subtype.ext
    exact (project_eq N a.val b.val).mpr ((restrictRelation H N a b).mp h))`;

export const towerData = `def Coarser {G : Type} [Group G] (N M : NormalSub G) : Prop :=
  ∀ x, N.mem x → M.mem x

def towerMap {G : Type} [Group G] (N M : NormalSub G) (le : Coarser N M) : Factor N → Factor M :=
  Quotient.lift (project M) (by
    rintro a b ⟨k, hk, eq⟩
    exact (project_eq M a b).mpr ⟨k, le k hk, eq⟩)

theorem tower_mul {G : Type} [Group G] (N M : NormalSub G) (le : Coarser N M)
    (x y : Factor N) : towerMap N M le (x*y) = towerMap N M le x * towerMap N M le y :=
  Quotient.inductionOn₂ x y (fun _ _ => rfl)

theorem tower_inv {G : Type} [Group G] (N M : NormalSub G) (le : Coarser N M)
    (x : Factor N) : towerMap N M le x⁻¹ = (towerMap N M le x)⁻¹ :=
  Quotient.inductionOn x (fun _ => rfl)

def middle {G : Type} [Group G] (N M : NormalSub G) (le : Coarser N M) : NormalSub (Factor N) where
  mem x := towerMap N M le x = 1
  unit := rfl
  product := by
    intro a b ha hb
    rw [tower_mul, ha, hb, mul_one]
  inverse := by
    intro a ha
    rw [tower_inv, ha]
    have e := inv_mul (1 : Factor M)
    rw [mul_one] at e
    exact e
  conjugate := by
    intro g k hk
    rw [tower_mul, tower_mul, tower_inv, hk, mul_one, inv_mul]

def thirdMap {G : Type} [Group G] (N M : NormalSub G) (le : Coarser N M) :
    Factor (middle N M le) → Factor M :=
  Quotient.lift (towerMap N M le) (by
    rintro a b ⟨k, hk, rfl⟩
    change towerMap N M le k = 1 at hk
    rw [tower_mul, hk, mul_one])
`;

export const inverseTower = `def thirdBack {G : Type} [Group G] (N M : NormalSub G) (le : Coarser N M) :
    Factor M → Factor (middle N M le) :=
  Quotient.lift (fun a => project (middle N M le) (project N a)) (by
    rintro a b ⟨k, hk, rfl⟩
    apply (project_eq (middle N M le) _ _).mpr
    refine ⟨project N k, ?_, rfl⟩
    exact (projectKernel M k).mpr hk)

def preSet {G : Type} [Group G] (N : NormalSub G) (T : Factor N → Prop) (x : G) : Prop :=
  T (project N x)

def postSet {G : Type} [Group G] (N : NormalSub G) (S : G → Prop) (q : Factor N) : Prop :=
  ∃ x, S x ∧ project N x = q`;
