import {idealGeneration} from './ideal-generation.js';

export const finiteGenerators = `${idealGeneration}

def ListGenerates {R : Type} [RingLaws R] (xs : List R) (I : Ideal R) :=
  (∀ x,x∈xs → I.mem x) ∧ ∀ x,I.mem x → IdealSpan (fun v=>v∈xs) x
def Noetherian (R : Type) [RingLaws R] := ∀ I : Ideal R,∃ xs,ListGenerates xs I
def Increasing {R : Type} [RingLaws R] (J : Nat → Ideal R) :=
  ∀ m n,m≤n → ∀ x,(J m).mem x → (J n).mem x
def AscendingChainCondition (R : Type) [RingLaws R] :=
  ∀ J : Nat → Ideal R, Increasing J → ∃ n,∀ m,n≤m → ∀ x,(J m).mem x → (J n).mem x

def unionChain {R : Type} [RingLaws R] (J : Nat → Ideal R) (chain : Increasing J) : Ideal R where
  mem x := ∃ n,(J n).mem x
  zero := ⟨0,(J 0).zero⟩
  add := fun ⟨i,h⟩ ⟨j,k⟩ => ⟨max i j,(J _).add (chain i _ (Nat.le_max_left ..) _ h) (chain j _ (Nat.le_max_right ..) _ k)⟩
  neg := fun ⟨n,h⟩=>⟨n,(J n).neg h⟩
  left r {_} := fun ⟨n,h⟩=>⟨n,(J n).left r h⟩
  right r {_} := fun ⟨n,h⟩=>⟨n,(J n).right r h⟩

theorem finiteStage {R : Type} [RingLaws R] (J : Nat → Ideal R) (chain : Increasing J) (xs : List R)
    (all : ∀ x,x∈xs → (unionChain J chain).mem x) : ∃ n,∀ x,x∈xs → (J n).mem x := by
  induction xs with
  | nil => exact ⟨0,fun _ h=>False.elim (List.not_mem_nil h)⟩
  | cons a xs ih =>
    obtain ⟨m,first⟩ := all a (List.mem_cons_self ..)
    obtain ⟨n,rest⟩ := ih (fun x hx=>all x (List.mem_cons_of_mem a hx))
    refine ⟨max m n,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|inTail
    · exact eq ▸ chain m _ (Nat.le_max_left ..) a first
    · exact chain n _ (Nat.le_max_right ..) x (rest x inTail)`;

export const missingGenerators = `theorem findMissingGenerator {R : Type} [RingLaws R] (I : Ideal R) (bad : ¬∃ xs,ListGenerates xs I)
    (xs : List R) (inside : ∀ x,x∈xs → I.mem x) :
    ∃ x,I.mem x ∧ ¬IdealSpan (fun v=>v∈xs) x := by
  classical
  apply Classical.byContradiction
  intro none
  exact bad ⟨xs,inside,fun x hx=>Classical.byContradiction fun h=>none ⟨x,hx,h⟩⟩

structure GrowingList {R : Type} [RingLaws R] (I : Ideal R) where
  terms : List R
  inside (x) : x∈terms → I.mem x
noncomputable def growth {R : Type} [RingLaws R] (I : Ideal R) (bad : ¬∃ xs,ListGenerates xs I) :
    Nat → GrowingList I
  | 0 => ⟨[],fun _ h=>False.elim (List.not_mem_nil h)⟩
  | n+1 =>
    let old := growth I bad n
    let missing := findMissingGenerator I bad old.terms old.inside
    let x := Classical.choose missing
    ⟨x::old.terms,fun a ha=>(List.mem_cons.mp ha).elim
      (fun eq=>eq ▸ (Classical.choose_spec missing).1) (old.inside a)⟩

def generatedChain {R : Type} [RingLaws R] (I : Ideal R) (bad : ¬∃ xs,ListGenerates xs I) (n : Nat) :=
  generatedIdeal (fun v=>v∈(growth I bad n).terms)
theorem generatedIncreasing {R : Type} [RingLaws R] (I : Ideal R) (bad : ¬∃ xs,ListGenerates xs I) :
    Increasing (generatedChain I bad) := by
  intro m n le
  induction le with
  | refl => exact fun _ h=>h
  | step _ ih =>
    intro x h
    exact extendGenerators _ (fun a ha=>IdealSpan.generator (List.mem_cons_of_mem _ ha)) (ih x h)

theorem freshAtNext {R : Type} [RingLaws R] (I : Ideal R) (bad : ¬∃ xs,ListGenerates xs I) (n : Nat) :
    ∃ x,(generatedChain I bad (n+1)).mem x ∧ ¬(generatedChain I bad n).mem x := by
  let old := growth I bad n
  let result := findMissingGenerator I bad old.terms old.inside
  exact ⟨Classical.choose result,IdealSpan.generator (List.mem_cons_self ..),(Classical.choose_spec result).2⟩`;

export const fieldNoetherian = `theorem fieldsAreNoetherian (K : Type) [Field K] : Noetherian K := by
  classical
  intro I
  by_cases nonzero : ∃ x,I.mem x ∧ x≠0
  · obtain ⟨a,inside,nz⟩ := nonzero
    have one := I.left a⁻¹ inside
    rw [Field.inv_mul_cancel nz] at one
    refine ⟨[1],fun x h=>(List.mem_singleton.mp h) ▸ one,?_⟩
    intro x _
    exact (Semiring.mul_one x) ▸ IdealSpan.left x (IdealSpan.generator (List.mem_singleton_self (1:K)))
  · refine ⟨[],fun _ h=>False.elim (List.not_mem_nil h),?_⟩
    intro x hx
    have eq : x=0 := Classical.byContradiction fun ne=>nonzero ⟨x,hx,ne⟩
    exact eq ▸ IdealSpan.zero`;

export const polynomialExpressions = `open Lean.Grind
inductive PolynomialExpr (K V : Type) where
  | constant (c : K)
  | variableAt (i : V)
  | add (a b : PolynomialExpr K V)
  | negate (a : PolynomialExpr K V)
  | multiply (a b : PolynomialExpr K V)

def valueExpr {K V T : Type} [CommRing K] [CommRing T] (f : RingMap K T) (v : V → T) :
    PolynomialExpr K V → T
  | .constant c => f.toFun c
  | .variableAt i => v i
  | .add a b => valueExpr f v a+valueExpr f v b
  | .negate a => -(valueExpr f v a)
  | .multiply a b => valueExpr f v a*valueExpr f v b

def samePolynomial {K V : Type} [CommRing K] (a b : PolynomialExpr K V) : Prop :=
  ∀ (T : Type) [CommRing T] (f : RingMap K T), f.toFun 1=1 → ∀ v : V → T,valueExpr f v a=valueExpr f v b

def polyRelation (K V : Type) [CommRing K] : Setoid (PolynomialExpr K V) where
  r := samePolynomial
  iseqv := ⟨fun _ _ _ _ _ _=>rfl,fun h _ _ f one v=>(h _ f one v).symm,
    fun h t _ _ f one v=>(h _ f one v).trans (t _ f one v)⟩

abbrev PolynomialAlgebra (K V : Type) [CommRing K] := Quotient (polyRelation K V)
def formal {K V : Type} [CommRing K] (p : PolynomialExpr K V) : PolynomialAlgebra K V := Quotient.mk _ p
def variablePoly (K : Type) [CommRing K] {V : Type} (i : V) : PolynomialAlgebra K V := formal (.variableAt i)
def formalBase (V : Type) {K : Type} [CommRing K] (c : K) : PolynomialAlgebra K V := formal (.constant c)
def binaryExpr {K V : Type} [CommRing K] (op : PolynomialExpr K V → PolynomialExpr K V → PolynomialExpr K V)
    (valid : ∀ {a b c d},samePolynomial a b → samePolynomial c d → samePolynomial (op a c) (op b d))
    (p q : PolynomialAlgebra K V) : PolynomialAlgebra K V :=
  Quotient.liftOn₂ p q (fun a b=>formal (op a b)) (fun _ _ _ _ h k=>Quotient.sound (valid h k))

instance multiRing (K V : Type) [CommRing K] : RingLaws (PolynomialAlgebra K V) where
  add := binaryExpr .add (by
    intro a b c d h k T inst f one v
    change valueExpr f v a + valueExpr f v c=valueExpr f v b + valueExpr f v d
    rw [h T f one v,k T f one v])
  mul := binaryExpr .multiply (by
    intro a b c d h k T inst f one v
    change valueExpr f v a * valueExpr f v c=valueExpr f v b * valueExpr f v d
    rw [h T f one v,k T f one v])
  neg := Quotient.lift (fun a=>formal (.negate a)) (fun _ _ h=>Quotient.sound (show samePolynomial _ _ from fun T _ f one v=>congrArg Neg.neg (h T f one v)))
  ofNat := formalBase V 0
  add_assoc p q r := Quotient.inductionOn₃ p q r fun a b c=>Quotient.sound
    (show samePolynomial (.add (.add a b) c) (.add a (.add b c)) from fun _ _ _ _ _=>Semiring.add_assoc ..)
  add_comm p q := Quotient.inductionOn₂ p q fun a b=>Quotient.sound
    (show samePolynomial (.add a b) (.add b a) from fun _ _ _ _ _=>Semiring.add_comm ..)
  zero_add p := Quotient.inductionOn p fun a=>Quotient.sound
    (show samePolynomial (.add (.constant 0) a) a from fun _ _ f one v=>by change f.toFun 0+_= _;rw [ringMapZero f,AddCommMonoid.zero_add])
  neg_add p := Quotient.inductionOn p fun a=>Quotient.sound
    (show samePolynomial (.add (.negate a) a) (.constant 0) from fun _ _ f one v=>(AddCommGroup.neg_add_cancel _).trans (ringMapZero f).symm)
  mul_assoc p q r := Quotient.inductionOn₃ p q r fun a b c=>Quotient.sound
    (show samePolynomial (.multiply (.multiply a b) c) (.multiply a (.multiply b c)) from fun _ _ _ _ _=>Semiring.mul_assoc ..)
  mul_add p q r := Quotient.inductionOn₃ p q r fun a b c=>Quotient.sound
    (show samePolynomial (.multiply a (.add b c)) (.add (.multiply a b) (.multiply a c)) from fun _ _ _ _ _=>Semiring.left_distrib ..)
  add_mul p q r := Quotient.inductionOn₃ p q r fun a b c=>Quotient.sound
    (show samePolynomial (.multiply (.add a b) c) (.add (.multiply a c) (.multiply b c)) from fun _ _ _ _ _=>Semiring.right_distrib ..)

theorem multiComm {K V : Type} [CommRing K] (p q : PolynomialAlgebra K V) : p*q=q*p :=
  Quotient.inductionOn₂ p q fun a b=>Quotient.sound
    (show samePolynomial (.multiply a b) (.multiply b a) from fun _ _ _ _ _=>CommSemiring.mul_comm ..)

instance multiOne (K V : Type) [CommRing K] : RingWithOne (PolynomialAlgebra K V) where
  ofNat := formalBase V 1
  one_mul p := Quotient.inductionOn p fun a=>Quotient.sound
    (show samePolynomial (.multiply (.constant 1) a) a from fun _ _ f one v=>by change f.toFun 1*_= _;rw [one,Semiring.one_mul])
  mul_one p := Quotient.inductionOn p fun a=>Quotient.sound
    (show samePolynomial (.multiply a (.constant 1)) a from fun _ _ f one v=>by change _*f.toFun 1= _;rw [one,Semiring.mul_one])

instance multiCore (K V : Type) [CommRing K] : CommRing (PolynomialAlgebra K V) := equipCoreRing _ multiComm

def evaluateFormal {K V T : Type} [CommRing K] [CommRing T] (f : RingMap K T) (one : f.toFun 1=1) (v : V → T) :
    PolynomialAlgebra K V → T := Quotient.lift (valueExpr f v) (fun _ _ h=>h T f one v)

def formalEvaluation {K V T : Type} [CommRing K] [CommRing T] (f : RingMap K T) (one : f.toFun 1=1) (v : V → T) :
    RingMap (PolynomialAlgebra K V) T where
  toFun := evaluateFormal f one v
  map_add x y := Quotient.inductionOn₂ x y fun _ _=>rfl
  map_mul x y := Quotient.inductionOn₂ x y fun _ _=>rfl

def identityPolynomialBase (K : Type) [CommRing K] : RingMap K K where
  toFun x:=x
  map_add _ _:=rfl
  map_mul _ _:=rfl`;

export const infiniteVariables = `def variableIdeal (K : Type) [Field K] (n : Nat) : Ideal (PolynomialAlgebra K Nat) :=
  generatedIdeal (fun x=>∃ j,j<n ∧ x=variablePoly K j)
theorem variablesIncrease (K : Type) [Field K] : Increasing (variableIdeal K) := by
  intro m n le x hx
  apply extendGenerators (variableIdeal K n) _ hx
  rintro y ⟨j,lt,eq⟩
  exact IdealSpan.generator ⟨j,Nat.lt_of_lt_of_le lt le,eq⟩

def isolateVariable (K : Type) [Field K] (n : Nat) :=
  formalEvaluation (identityPolynomialBase K) rfl (fun j : Nat=>if j=n then (1:K) else 0)

theorem earlierVanish (K : Type) [Field K] (n : Nat) (x : PolynomialAlgebra K Nat) (hx : (variableIdeal K n).mem x) :
    (isolateVariable K n).toFun x=0 := by
  apply extendGenerators (kernelIdeal (isolateVariable K n)) _ hx
  rintro p ⟨j,lt,rfl⟩
  change (if j=n then (1:K) else 0)=0
  exact if_neg (Nat.ne_of_lt lt)

theorem nextVariable {K : Type} [Field K] (n : Nat) : ¬(variableIdeal K n).mem (variablePoly K n) := by
  intro member
  have falseEq := earlierVanish K n (variablePoly K n) member
  change (if n=n then (1:K) else 0)=0 at falseEq
  rw [if_pos rfl] at falseEq
  exact Field.zero_ne_one falseEq.symm`;

export const leadingRow = `def leadRow {K : Type} [OfNat K 0] (inIdeal : List K → Prop) (d : Nat) (a : K) :=
  ∃ p : List K,inIdeal p ∧ p.length≤d+1 ∧ p[d]?.getD 0=a`;
