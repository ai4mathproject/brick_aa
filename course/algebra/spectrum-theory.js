export const primeSpectrum = `def Radical {R : Type} [RingLaws R] [RingWithOne R] (I : Ideal R) (x : R) :=
  ∃ n : Nat, 0<n ∧ I.mem (ringPower x n)
def Nilpotent {R : Type} [RingLaws R] [RingWithOne R] (x : R) := ∃ n : Nat,0<n ∧ ringPower x n=0

theorem primePowerMember {R : Type} [RingLaws R] [RingWithOne R] (P : Ideal R) (prime : PrimeIdeal P) (x : R) (n : Nat) :
    P.mem (ringPower x n) → P.mem x := by
  induction n with
  | zero => intro h; exact False.elim (prime.1 h)
  | succ n ih => intro h; exact (prime.2 _ _ h).elim ih id

theorem nilInPrimes {R : Type} [RingLaws R] [RingWithOne R] (P : Ideal R) (prime : PrimeIdeal P) (x : R)
    (h : Nilpotent x) : P.mem x := by
  obtain ⟨n,positive,zero⟩ := h
  exact primePowerMember P prime x n (zero ▸ P.zero)

theorem idealExt {R : Type} [RingLaws R] {I J : Ideal R} (eq : ∀ x,I.mem x ↔ J.mem x) : I=J := by
  cases I; cases J
  congr
  exact funext (fun x=>propext (eq x))

def VanishingPoint {R : Type} [RingLaws R] (I P : Ideal R) := ∀ x,I.mem x → P.mem x
def StrictIdeals {R : Type} [RingLaws R] (I J : Ideal R) := LiesIn I J ∧ ∃ x,J.mem x ∧ ¬I.mem x
structure PrimeChain (R : Type) [RingLaws R] [RingWithOne R] (n : Nat) where
  point : Fin (n+1) → Ideal R
  prime (x) : PrimeIdeal (point x)
  grows (k : Fin n) : StrictIdeals (point k.castSucc) (point k.succ)

theorem twoAndThreePrimes : PrimeIdeal (principalIdeal (2:Fin 12)) ∧ PrimeIdeal (principalIdeal (3:Fin 12)) :=
  ⟨⟨twoProper,twoSplits⟩,⟨threeProper,threeSplits⟩⟩

theorem commonMultiples12 (x : Fin 12) : (principalIdeal (2:Fin 12)).mem x →
    (principalIdeal (3:Fin 12)).mem x → x=0 ∨ x=6 :=
  (by decide : ∀ x : Fin 12,(∃ r : Fin 12,x=r*2) → (∃ s : Fin 12,x=s*3) → x=0 ∨ x=6) x`;

export const spectrumStructure = `theorem allPrimesMaximal12 (P : Ideal (Fin 12)) (prime : PrimeIdeal P) : MaximalIdeal P := by
  rcases primesOfTwelve P prime with two|three
  · rw [idealExt two]
    exact maximalFromBezoutTable 2 twoProper clockTwoTest
  · rw [idealExt three]
    exact maximalFromBezoutTable 3 threeProper clockThreeTest`;
