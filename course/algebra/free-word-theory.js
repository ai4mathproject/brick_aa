// Reduced words are the carrier. Multiplication cancels adjacent inverse letters.
export const letterTheory = `inductive Letter (A : Type) where
  | pos (a : A)
  | neg (a : A)
  deriving DecidableEq

inductive Symbol2 where | a | b deriving DecidableEq
def aPos := Letter.pos Symbol2.a
def aInv := Letter.neg Symbol2.a
def bPos := Letter.pos Symbol2.b
def bInv := Letter.neg Symbol2.b

def flipLetter {A : Type} : Letter A → Letter A
  | .pos a => .neg a
  | .neg a => .pos a

theorem flipTwice {A : Type} (x : Letter A) : flipLetter (flipLetter x) = x := by
  cases x <;> rfl

def Reduced {A : Type} : List (Letter A) → Prop
  | [] => True
  | x :: xs => xs.head? ≠ some (flipLetter x) ∧ Reduced xs

def pushLetter {A : Type} [DecidableEq A] (x : Letter A) (s : List (Letter A)) :=
  if s.head? = some (flipLetter x) then s.tail else x :: s

def readWord {A : Type} [DecidableEq A] (w s : List (Letter A)) := w.foldr pushLetter s

def inverseWord {A : Type} (w : List (Letter A)) := w.reverse.map flipLetter`;

export const cancellationTheory = letterTheory + `

theorem pushReduced {A : Type} [DecidableEq A] (x : Letter A) {s : List (Letter A)}
    (h : Reduced s) : Reduced (pushLetter x s) := by
  unfold pushLetter
  split
  · cases s with
    | nil => trivial
    | cons a t => exact h.2
  · exact ⟨by assumption, h⟩

theorem pushUndo {A : Type} [DecidableEq A] (x : Letter A) {s : List (Letter A)} (h : Reduced s) :
    pushLetter (flipLetter x) (pushLetter x s) = s := by
  cases s with
  | nil => simp [pushLetter, flipTwice]
  | cons a s =>
    by_cases eq : a = flipLetter x
    · subst a
      have ok := h.1
      simp only [flipTwice] at ok
      simp [pushLetter, flipTwice, ok]
    · simp [pushLetter, eq, flipTwice]

theorem pushCancel {A : Type} [DecidableEq A] (x : Letter A) {s : List (Letter A)} (h : Reduced s) :
    pushLetter x (pushLetter (flipLetter x) s) = s := by
  have e := pushUndo (flipLetter x) h
  rw [flipTwice] at e
  exact e`;

export const reducedGroupTheory = cancellationTheory + `

theorem readReduced {A : Type} [DecidableEq A] (w : List (Letter A)) {s : List (Letter A)} (hs : Reduced s) :
    Reduced (readWord w s) := by
  induction w with
  | nil => exact hs
  | cons l w ih => exact pushReduced l ih

theorem readEmpty {A : Type} [DecidableEq A] (w : List (Letter A)) (h : Reduced w) : readWord w [] = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change pushLetter x (readWord xs []) = x :: xs
    rw [ih h.2]
    exact if_neg h.1

theorem pushAction {A : Type} [DecidableEq A] (x : Letter A) (u v : List (Letter A)) (hv : Reduced v) :
    readWord (pushLetter x u) v = pushLetter x (readWord u v) := by
  cases u with
  | nil => rfl
  | cons a u =>
    by_cases eq : a = flipLetter x
    · subst a
      simp only [pushLetter, List.head?_cons, List.tail_cons]
      change readWord u v = pushLetter x (pushLetter (flipLetter x) (readWord u v))
      have h := pushUndo (flipLetter x) (readReduced u hv)
      rw [flipTwice] at h
      exact h.symm
    · have ne : (a::u).head? ≠ some (flipLetter x) := by simpa using eq
      rw [show pushLetter x (a::u) = x::a::u from if_neg ne]
      rfl

theorem readAssoc {A : Type} [DecidableEq A] (u v t : List (Letter A)) (ht : Reduced t) :
    readWord (readWord u v) t = readWord u (readWord v t) := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    change readWord (pushLetter x (readWord u v)) t = pushLetter x (readWord u (readWord v t))
    rw [pushAction x _ _ ht, ih]

theorem undoWord {A : Type} [DecidableEq A] (w : List (Letter A)) {s : List (Letter A)} (hs : Reduced s) :
    readWord (inverseWord w) (readWord w s) = s := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    simp only [inverseWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    change (w.reverse.map flipLetter ++ [flipLetter x]).foldr pushLetter (pushLetter x (readWord w s)) = s
    rw [List.foldr_append]
    change readWord (inverseWord w) (pushLetter (flipLetter x) (pushLetter x (readWord w s))) = s
    rw [pushUndo x (readReduced w hs)]
    exact ih

theorem inverseWordTwice {A : Type} (w : List (Letter A)) : inverseWord (inverseWord w) = w := by
  simp [inverseWord, List.map_reverse, List.map_map, Function.comp_def, flipTwice]

abbrev FreeWords (A : Type) := {w : List (Letter A) // Reduced w}

def normalizeWord {A : Type} [DecidableEq A] (w : List (Letter A)) : FreeWords A :=
  ⟨readWord w [], readReduced w (by trivial)⟩

instance {A : Type} [DecidableEq A] : Group (FreeWords A) where
  mul u v := ⟨readWord u.val v.val, readReduced u.val v.property⟩
  ofNat := ⟨[], by trivial⟩
  inv u := normalizeWord (inverseWord u.val)
  mul_assoc u v t := Subtype.ext (readAssoc u.val v.val t.val t.property)
  one_mul _ := rfl
  mul_one u := Subtype.ext (readEmpty u.val u.property)
  inv_mul u := by
    apply Subtype.ext
    change readWord (readWord (inverseWord u.val) []) u.val = []
    rw [readAssoc _ _ _ u.property]
    change readWord (inverseWord u.val) u.val = []
    have h := undoWord u.val (s := []) (by trivial)
    rw [readEmpty _ u.property] at h
    exact h
  mul_inv u := by
    apply Subtype.ext
    change readWord u.val (readWord (inverseWord u.val) []) = []
    have h := undoWord (inverseWord u.val) (s := []) (by trivial)
    rw [inverseWordTwice] at h
    exact h

def freeGen {A : Type} [DecidableEq A] (a : A) := normalizeWord [Letter.pos a]

def letterValue {A K : Type} [Group K] (f : A → K) : Letter A → K
  | .pos a => f a
  | .neg a => (f a)⁻¹

def wordValue {A K : Type} [Group K] (f : A → K) : List (Letter A) → K
  | [] => 1
  | x::t => letterValue f x * wordValue f t

theorem flipValue {A K : Type} [Group K] (f : A → K) (x : Letter A) :
    letterValue f (flipLetter x) = (letterValue f x)⁻¹ := by
  cases x with
  | pos a => rfl
  | neg a => exact identifyInverse K (f a)⁻¹ (f a) (inv_mul (f a))

theorem valuePush {A K : Type} [DecidableEq A] [Group K] (f : A → K) (x : Letter A) (s : List (Letter A)) :
    wordValue f (pushLetter x s) = letterValue f x * wordValue f s := by
  cases s with
  | nil => rfl
  | cons y t =>
    by_cases eq : y = flipLetter x
    · subst y
      have drop : pushLetter x (flipLetter x :: t) = t := if_pos rfl
      rw [drop]
      change wordValue f t = letterValue f x * (letterValue f (flipLetter x) * wordValue f t)
      rw [flipValue, ← mul_assoc, mul_inv, one_mul]
    · have ne : (y::t).head? ≠ some (flipLetter x) := by simpa using eq
      rw [show pushLetter x (y::t) = x::y::t from if_neg ne]
      rfl

theorem wordActionValue {A K : Type} [DecidableEq A] [Group K] (f : A → K) (u v : List (Letter A)) :
    wordValue f (readWord u v) = wordValue f u * wordValue f v := by
  induction u with
  | nil => exact (one_mul _).symm
  | cons x t ih =>
    change wordValue f (pushLetter x (readWord t v)) = (letterValue f x * wordValue f t) * wordValue f v
    rw [valuePush, ih, mul_assoc]

def evaluate {A K : Type} [DecidableEq A] [Group K] (f : A → K) (x : FreeWords A) := wordValue f x.val

theorem generatorCons {A : Type} [DecidableEq A] (x : Letter A) (t : List (Letter A)) :
    normalizeWord (x::t) = normalizeWord [x] * normalizeWord t := by
  cases x <;> rfl

theorem negativeGen {A : Type} [DecidableEq A] (a : A) :
    normalizeWord [Letter.neg a] = (freeGen a)⁻¹ := rfl

def commutatorLetters := [aPos,bPos,aInv,bInv]`;
