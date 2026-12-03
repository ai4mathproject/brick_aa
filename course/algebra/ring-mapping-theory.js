export const clockRingInstances = `instance (n : Nat) : RingLaws (Fin (n+1)) where
  add := (·+·)
  neg := Neg.neg
  mul := (·*·)
  ofNat := 0
  add_assoc := clockAssoc
  add_comm := clockComm
  zero_add := Fin.zero_add
  neg_add a := (clockComm (-a) a).trans (clockInverse a)
  mul_assoc := Fin.mul_assoc
  mul_add a b c := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_mul, Nat.mul_mod_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]
  add_mul a b c := by
    apply Fin.ext
    simp only [Fin.val_add, Fin.val_mul, Nat.mod_mul_mod, Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_mul]

instance (n : Nat) : RingWithOne (Fin (n+1)) where
  ofNat := 1
  one_mul := Fin.one_mul
  mul_one := Fin.mul_one`;

export const ringMapping = `structure RingMap (R S : Type) [RingLaws R] [RingLaws S] where
  toFun : R → S
  map_add (a b : R) : toFun (a+b) = toFun a + toFun b
  map_mul (a b : R) : toFun (a*b) = toFun a * toFun b

structure Ideal (R : Type) [RingLaws R] where
  mem : R → Prop
  zero : mem 0
  add {a b} : mem a → mem b → mem (a+b)
  neg {a} : mem a → mem (-a)
  left (r : R) {a} : mem a → mem (r*a)
  right (r : R) {a} : mem a → mem (a*r)

def ringImage {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) (y : S) :=
  ∃ x, f.toFun x=y

def ringKernel {R S : Type} [RingLaws R] [RingLaws S] (f : RingMap R S) (x : R) :=
  f.toFun x=0`;

export const clockProjection = `def reduce12 (x : Fin 12) : Fin 4 := ⟨x.val%4, Nat.mod_lt _ (by decide)⟩

def project12 : RingMap (Fin 12) (Fin 4) where
  toFun := reduce12
  map_add := by decide
  map_mul := by decide`;
