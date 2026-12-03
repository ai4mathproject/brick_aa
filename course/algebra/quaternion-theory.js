export const hamiltonTheory = `open Lean.Grind
@[ext] structure Hamilton (K : Type) where
  re : K
  i : K
  j : K
  k : K
namespace Hamilton
def plus {K} [Field K] (p q : Hamilton K) : Hamilton K := ⟨p.re+q.re,p.i+q.i,p.j+q.j,p.k+q.k⟩
def negative {K} [Field K] (q : Hamilton K) : Hamilton K := ⟨-q.re,-q.i,-q.j,-q.k⟩
def scalar {K} [Field K] (a : K) : Hamilton K := ⟨a,0,0,0⟩
def scale {K} [Field K] (a : K) (q : Hamilton K) : Hamilton K := ⟨a*q.re,a*q.i,a*q.j,a*q.k⟩
def times {K} [Field K] (p q : Hamilton K) : Hamilton K :=
  ⟨p.re*q.re-p.i*q.i-p.j*q.j-p.k*q.k,p.re*q.i+p.i*q.re+p.j*q.k-p.k*q.j,
   p.re*q.j-p.i*q.k+p.j*q.re+p.k*q.i,p.re*q.k+p.i*q.j-p.j*q.i+p.k*q.re⟩
def I (K) [Field K] : Hamilton K := ⟨0,1,0,0⟩
def J (K) [Field K] : Hamilton K := ⟨0,0,1,0⟩
def Kunit (K) [Field K] : Hamilton K := ⟨0,0,0,1⟩
instance algebra (K) [Field K] : RingLaws (Hamilton K) where
  add := plus
  neg := negative
  ofNat := scalar 0
  mul := times
  add_assoc a b c := by change plus (plus a b) c=plus a (plus b c);apply Hamilton.ext <;> simp only [plus] <;> grind
  add_comm a b := by change plus a b=plus b a; apply Hamilton.ext <;> simp only [plus] <;> grind
  zero_add a := by change plus (scalar 0) a=a; apply Hamilton.ext <;> simp only [plus,scalar] <;> grind
  neg_add a := by change plus (negative a) a=scalar 0; apply Hamilton.ext <;> simp only [plus,negative,scalar] <;> grind
  mul_assoc a b c := by change times (times a b) c=times a (times b c); apply Hamilton.ext <;> simp only [times] <;> grind
  mul_add a b c := by change times a (plus b c)=plus (times a b) (times a c);apply Hamilton.ext <;> simp only [times,plus] <;> grind
  add_mul a b c := by change times (plus a b) c=plus (times a c) (times b c);apply Hamilton.ext <;> simp only [times,plus] <;> grind
instance one (K) [Field K] : RingWithOne (Hamilton K) where
  ofNat := scalar 1
  one_mul a := by change times (scalar 1) a=a; apply Hamilton.ext <;> simp only [times,scalar] <;> grind
  mul_one a := by change times a (scalar 1)=a; apply Hamilton.ext <;> simp only [times,scalar] <;> grind

def conjugate {K} [Field K] (q : Hamilton K) : Hamilton K := ⟨q.re,-q.i,-q.j,-q.k⟩
def N {K} [Field K] (q : Hamilton K) := q.re*q.re+q.i*q.i+q.j*q.j+q.k*q.k
theorem conjugateReverses {K} [Field K] (a b : Hamilton K) : conjugate (a*b)=conjugate b*conjugate a := by
  change conjugate (times a b)=times (conjugate b) (conjugate a)
  apply Hamilton.ext <;> simp only [times,conjugate] <;> grind
theorem timesBar {K} [Field K] (a : Hamilton K) : a*conjugate a=scalar (N a) := by
  change times a (conjugate a)=scalar (N a)
  apply Hamilton.ext <;> simp only [times,conjugate,scalar,N] <;> grind
theorem N_product {K} [Field K] (a b : Hamilton K) : N (a*b)=N a*N b := by
  change N (times a b)=_; simp only [N,times]; grind
theorem ij {K} [Field K] : (I K)*(J K)=Kunit K := by change times _ _=_;apply Hamilton.ext <;> simp only [times,I,J,Kunit] <;> grind
theorem ji {K} [Field K] : (J K)*(I K)= -(Kunit K) := by change times _ _=negative _;apply Hamilton.ext <;> simp only [times,I,J,Kunit,negative] <;> grind

theorem soundNorm {K : Type} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]
    (q : Hamilton K) (nz : q≠0) : N q≠0 := by
  have sq (x : K) : 0≤x*x := by
    have h := OrderedRing.sq_nonneg (a:=x)
    simpa only [Semiring.pow_succ,Semiring.pow_zero,Semiring.one_mul] using h
  intro bad
  have isolate (a b c d : K) (sum : a*a+b*b+c*c+d*d=0) : a=0 := by
    have e:=sq a; have f:=sq b; have g:=sq c;have h:=sq d
    have z : a*a=0 := by grind
    exact (Field.of_mul_eq_zero z).elim id id
  change q.re*q.re+q.i*q.i+q.j*q.j+q.k*q.k=0 at bad
  apply nz
  apply Hamilton.ext
  · exact isolate _ _ _ _ bad
  · exact isolate q.i q.re q.j q.k (by grind)
  · exact isolate q.j q.i q.re q.k (by grind)
  · exact isolate q.k q.i q.j q.re (by grind)

theorem inverseProduct {K} [Field K] (q : Hamilton K) (nz : N q≠0) :
    q*scale (N q)⁻¹ (conjugate q)=1 ∧ scale (N q)⁻¹ (conjugate q)*q=1 := by
  have inv:=Field.mul_inv_cancel nz
  unfold N at inv
  change times q (scale (N q)⁻¹ (conjugate q))=scalar 1 ∧ times (scale (N q)⁻¹ (conjugate q)) q=scalar 1
  constructor <;> apply Hamilton.ext <;> simp only [times,scale,conjugate,scalar,N] <;> grind

def center {K} [Field K] (z : Hamilton K) := ∀ x : Hamilton K,z*x=x*z
theorem scalarInCenter {K} [Field K] (a : K) : center (scalar a) := by
  intro x; change times (scalar a) x=times x (scalar a); apply Hamilton.ext <;> simp only [times,scalar] <;> grind

theorem signZero {K} [Field K] (two : (2:K)≠0) {a : K} (sign : -a=a) : a=0 := by
  have eq : (2:K)*a=0 := by grind
  exact (Field.of_mul_eq_zero eq).resolve_left two
theorem entriesFromIJ {K} [Field K] (two : (2:K)≠0) (z : Hamilton K)
    (ci : z*I K=I K*z) (cj : z*J K=J K*z) : z.i=0 ∧ z.j=0 ∧ z.k=0 := by
  change times z (I K)=times (I K) z at ci
  change times z (J K)=times (J K) z at cj
  have h1:=congrArg Hamilton.k ci
  have h2:=congrArg Hamilton.j ci
  have h3:=congrArg Hamilton.k cj
  simp only [times,I,J] at h1 h2 h3
  exact ⟨signZero two (by grind),signZero two (by grind),signZero two (by grind)⟩

abbrev ComplexPair (K : Type) [Field K] := Quad K (-1) 0
def complexMatrix {K} [Field K] (q : Hamilton K) : Mat (ComplexPair K) 2 := ⟨fun r c=>match r,c with
  | ⟨0,_⟩,⟨0,_⟩ => ⟨q.re,q.i⟩
  | ⟨0,_⟩,⟨1,_⟩ => ⟨q.j,q.k⟩
  | ⟨1,_⟩,⟨0,_⟩ => ⟨-q.j,q.k⟩
  | ⟨1,_⟩,⟨1,_⟩ => ⟨q.re,-q.i⟩⟩

theorem twoTerms {K : Type} [CommRing K] (f : Fin 2 → K) : totalFin f=f 0+f 1 := by
  change f 0+(f 1+0)=_; rw [Semiring.add_zero]
theorem matrixProduct {K} [Field K] (p q : Hamilton K) : complexMatrix (p*q)=complexMatrix p*complexMatrix q := by
  apply matrixExt
  intro r c
  change (complexMatrix (times p q)).entry r c=totalFin _
  rw [twoTerms]
  change (complexMatrix (times p q)).entry r c=Quad.plus (Quad.times ((complexMatrix p).entry r 0) ((complexMatrix q).entry 0 c)) (Quad.times ((complexMatrix p).entry r 1) ((complexMatrix q).entry 1 c))
  match r,c with
  | ⟨0,_⟩,⟨0,_⟩ | ⟨0,_⟩,⟨1,_⟩ | ⟨1,_⟩,⟨0,_⟩ | ⟨1,_⟩,⟨1,_⟩ =>
    apply Quad.ext <;> simp only [complexMatrix,times,Quad.plus,Quad.times] <;> grind

theorem matrixFaithful {K} [Field K] : Function.Injective (complexMatrix (K:=K)) := by
  intro a b eq
  have l:=congrArg (fun m:Mat (ComplexPair K) 2 => m.entry 0 0) eq
  have r:=congrArg (fun m:Mat (ComplexPair K) 2 => m.entry 0 1) eq
  exact Hamilton.ext (congrArg Quad.base l) (congrArg Quad.root l) (congrArg Quad.base r) (congrArg Quad.root r)
end Hamilton`;
