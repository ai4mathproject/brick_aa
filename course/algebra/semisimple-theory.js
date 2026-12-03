export const jacobsonLaws = `open Lean.Grind
structure LeftIdealOf (R : Type) [RingLaws R] where
  mem : R → Prop
  zero : mem 0
  add {a b} : mem a → mem b → mem (a+b)
  neg {a} : mem a → mem (-a)
  absorb (r : R) {a} : mem a → mem (r*a)
def MaximalLeft {R : Type} [RingLaws R] [RingWithOne R] (L : LeftIdealOf R) :=
  (¬L.mem 1) ∧ ∀ J : LeftIdealOf R, (∀ x,L.mem x → J.mem x) → (¬J.mem 1) → ∀ x,J.mem x → L.mem x
def Jacobson {R : Type} [RingLaws R] [RingWithOne R] (x : R) := ∀ L : LeftIdealOf R,MaximalLeft L → L.mem x

theorem leftNegProduct {R : Type} [RingLaws R] (r x : R) : (-r)*x= -(r*x) := by
  apply cancelSum (a:=r*x)
  rw [←RingLaws.add_mul,ringAddNeg,ringZeroMul,ringAddNeg]
def adjoinLeft {R : Type} [RingLaws R] (L : LeftIdealOf R) (x : R) : LeftIdealOf R where
  mem y := ∃ l r,L.mem l ∧ y=l+r*x
  zero := ⟨0,0,L.zero,by rw [ringZeroMul,ringAddZero]⟩
  add {u v} a b := by
    obtain ⟨l,r,h,rfl⟩ := a
    obtain ⟨k,s,g,rfl⟩ := b
    exact ⟨l+k,r+s,L.add h g,by rw [RingLaws.add_mul,shuffledSum l (r*x)]⟩
  neg {u} a := by obtain ⟨l,r,h,rfl⟩:=a;exact ⟨-l,-r,L.neg h,by rw [negativeSum,leftNegProduct]⟩
  absorb a {u} h := by obtain ⟨l,r,g,rfl⟩:=h;exact ⟨a*l,a*r,L.absorb a g,by rw [RingLaws.mul_add,RingLaws.mul_assoc]⟩
theorem maximalMakesOne {R : Type} [RingLaws R] [RingWithOne R] (L : LeftIdealOf R) (h : MaximalLeft L)
    (x : R) (outside : ¬L.mem x) : (adjoinLeft L x).mem 1 := by
  apply Classical.byContradiction
  intro proper
  have contains (a : R) (ha : L.mem a) : (adjoinLeft L x).mem a := ⟨a,0,ha,by rw [ringZeroMul,ringAddZero]⟩
  exact outside (h.2 _ contains proper x ⟨0,1,L.zero,by rw [RingWithOne.one_mul,RingLaws.zero_add]⟩)

theorem oneMinusSquareZero {R : Type} [RingLaws R] [RingWithOne R] {l v : R} (eq : 1=l+v) (sq : v*v=0) :
    (1+v)*l=1 := by
  have times := congrArg (fun z=>v*z) eq
  change v*1=v*(l+v) at times
  rw [RingWithOne.mul_one,RingLaws.mul_add,sq,ringAddZero] at times
  rw [RingLaws.add_mul,RingWithOne.one_mul,←times,←eq]`;

export const triangularRing = `@[ext] structure Upper (K : Type) where
  a : K
  b : K
  d : K
namespace Upper
def plus {K} [Field K] (x y : Upper K) : Upper K := ⟨x.a+y.a,x.b+y.b,x.d+y.d⟩
def neg {K} [Field K] (x : Upper K) : Upper K := ⟨-x.a,-x.b,-x.d⟩
def mul {K} [Field K] (x y : Upper K) : Upper K := ⟨x.a*y.a,x.a*y.b+x.b*y.d,x.d*y.d⟩
def diag {K} [Field K] (a d : K) : Upper K := ⟨a,0,d⟩
instance ring (K : Type) [Field K] : RingLaws (Upper K) where
  add := plus
  neg := neg
  ofNat := diag 0 0
  mul := mul
  add_assoc x y z := by change plus (plus x y) z=plus x (plus y z);apply Upper.ext <;> simp only [plus] <;> grind
  add_comm x y := by change plus x y=plus y x;apply Upper.ext <;> simp only [plus] <;> grind
  zero_add x := by change plus (diag 0 0) x=x;apply Upper.ext <;> simp only [plus,diag] <;> grind
  neg_add x := by change plus (neg x) x=diag 0 0;apply Upper.ext <;> simp only [plus,neg,diag] <;> grind
  mul_assoc x y z := by change mul (mul x y) z=mul x (mul y z);apply Upper.ext <;> simp only [mul] <;> grind
  mul_add x y z := by change mul x (plus y z)=plus (mul x y) (mul x z);apply Upper.ext <;> simp only [mul,plus] <;> grind
  add_mul x y z := by change mul (plus x y) z=plus (mul x z) (mul y z);apply Upper.ext <;> simp only [mul,plus] <;> grind
instance one (K : Type) [Field K] : RingWithOne (Upper K) where
  ofNat := diag 1 1
  one_mul x := by change mul (diag 1 1) x=x;apply Upper.ext <;> simp only [mul,diag] <;> grind
  mul_one x := by change mul x (diag 1 1)=x;apply Upper.ext <;> simp only [mul,diag] <;> grind
def diagonalMap (K : Type) [Field K] : RingMap (Upper K) (K×K) where
  toFun x:=(x.a,x.d)
  map_add _ _:=rfl
  map_mul _ _:=rfl

def strict {K : Type} [Field K] (x : Upper K) := x.a=0 ∧ x.d=0
theorem strictLeftSquare {K : Type} [Field K] (x : Upper K) (h : strict x) (r : Upper K) :
    (r*x)*(r*x)=0 := by
  obtain ⟨a,d⟩ := h
  change mul (mul r x) (mul r x)=diag 0 0
  apply Upper.ext <;> simp only [mul,diag,a,d] <;> grind

def firstDiag (K : Type) [Field K] : RingMap (Upper K) K := ⟨Upper.a,fun _ _=>rfl,fun _ _=>rfl⟩
def lastDiag (K : Type) [Field K] : RingMap (Upper K) K := ⟨Upper.d,fun _ _=>rfl,fun _ _=>rfl⟩
end Upper

def leftKernel {R K : Type} [RingLaws R] [Field K] (f : RingMap R K) : LeftIdealOf R where
  mem := (kernelIdeal f).mem
  zero := (kernelIdeal f).zero
  add := (kernelIdeal f).add
  neg := (kernelIdeal f).neg
  absorb := (kernelIdeal f).left

theorem leftKernelMaximal {R K : Type} [RingLaws R] [RingWithOne R] [Field K] (f : RingMap R K)
    (one : f.toFun 1=1) (onto : Function.Surjective f.toFun) : MaximalLeft (leftKernel f) := by
  constructor
  · exact fun h=>Field.zero_ne_one (one.symm.trans h).symm
  · intro J inc proper a member
    change f.toFun a=0
    apply Classical.byContradiction
    intro active
    obtain ⟨r,inv⟩ := onto (f.toFun a)⁻¹
    have kill : (leftKernel f).mem (1 + -(r*a)) := by
      change f.toFun (1 + -(r*a))=0
      rw [f.map_add,ringMapNeg,f.map_mul,inv,Field.inv_mul_cancel active,one,ringAddNeg]
    have rebuild : (1 + -(r*a))+(r*a)=1 := by rw [RingLaws.add_assoc,RingLaws.neg_add,ringAddZero]
    exact proper (rebuild ▸ J.add (inc _ kill) (J.absorb r member))`;

export const blockSizes = `theorem noPositiveSquareTwo {n : Nat} (p : 0<n) (size : n*n≤2) : n=1 := by
  by_cases h:n≤1
  · omega
  · have s:=Nat.mul_le_mul (show 2≤n by omega) (show 2≤n by omega)
    omega

def blockDimension : List Nat → Nat
  | [] => 0
  | n::ns => n*n+blockDimension ns
theorem blockDimAtLeast (xs : List Nat) {n : Nat} (mem : n∈xs) : n*n≤blockDimension xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons a l ih =>
    rcases List.mem_cons.mp mem with eq|rest
    · subst n; exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih rest) (Nat.le_add_left _ _)
theorem smallBlockCount (xs : List Nat) (positive : ∀ n,n∈xs → 0<n) (size : blockDimension xs=2) :
    xs=[1,1] := by
  have each (n : Nat) (h : n∈xs) : n=1 :=
    noPositiveSquareTwo (positive n h) (size ▸ blockDimAtLeast xs h)
  match xs with
  | [] => contradiction
  | [a] => have h:=each a (by simp);subst a;contradiction
  | a::b::l =>
    have x:=each a (by simp)
    have y:=each b (by simp)
    subst a;subst b
    cases l with
    | nil=>rfl
    | cons c l =>
      have z:=each c (by simp)
      subst c
      simp only [blockDimension] at size
      omega`;
