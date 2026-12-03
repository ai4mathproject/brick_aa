export const unitPermutation = `open Lean.Grind
abbrev FinUnit {n : Nat} (a : Fin (n+1)) := ∃ b : Fin (n+1), a*b=1

def unitReadings (n : Nat) : List (Fin (n+1)) := (List.finRange (n+1)).filter (fun a => decide (FinUnit a))
def unitCount (n : Nat) : Nat := (unitReadings n).length

theorem inUnitList {n : Nat} (x : Fin (n+1)) : x∈unitReadings n ↔ FinUnit x := by
  simp only [unitReadings,List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]

theorem unitListDistinct (n : Nat) : (unitReadings n).Nodup := (List.nodup_finRange _).filter _

theorem multiplyUnits {n : Nat} {a b : Fin (n+1)} (u : FinUnit a) (v : FinUnit b) : FinUnit (a*b) := by
  obtain ⟨i,hi⟩ := u
  obtain ⟨j,hj⟩ := v
  exact ⟨i*j,by grind⟩

theorem cancelClockUnit {n : Nat} {u x y : Fin (n+1)} (unit : FinUnit u) (eq : x*u=y*u) : x=y := by
  obtain ⟨v,hv⟩ := unit
  have same := congrArg (fun z => z*v) eq
  simpa only [Fin.mul_assoc,hv,Fin.mul_one] using same

theorem permutedUnits {n : Nat} (a : Fin (n+1)) (unit : FinUnit a) :
    ((unitReadings n).map (fun x => x*a)).Perm (unitReadings n) := by
  have fresh : ((unitReadings n).map (fun x => x*a)).Nodup :=
    List.pairwise_map.mpr ((unitListDistinct n).imp (fun ne eq => ne (cancelClockUnit unit eq)))
  apply (List.perm_ext_iff_of_nodup fresh (unitListDistinct n)).mpr
  intro x
  rw [List.mem_map,inUnitList]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact multiplyUnits ((inUnitList b).mp hb) unit
  · intro hx
    obtain ⟨v, hv⟩ := unit
    have partner : FinUnit v := ⟨a,(Fin.mul_comm v a).trans hv⟩
    exact ⟨x*v,(inUnitList _).mpr (multiplyUnits hx partner),by grind⟩

def clockProduct {n : Nat} : List (Fin (n+1)) → Fin (n+1)
  | [] => 1
  | a::xs => a*clockProduct xs

theorem permProduct {n : Nat} {xs ys : List (Fin (n+1))} (perm : xs.Perm ys) :
    clockProduct xs=clockProduct ys := by
  induction perm with
  | nil => rfl
  | cons a h ih => simp only [clockProduct,ih]
  | swap a b xs => simp only [clockProduct]; grind
  | trans h k ih jh => exact ih.trans jh

theorem scaledProduct {n : Nat} (a : Fin (n+1)) (xs : List (Fin (n+1))) :
    clockProduct (xs.map (fun x => x*a)) = (a^xs.length)*clockProduct xs := by
  induction xs with
  | nil => simp only [List.map_nil,List.length_nil,clockProduct,Semiring.pow_zero,Fin.one_mul]
  | cons b xs ih => simp only [List.map_cons,List.length_cons,clockProduct,Semiring.pow_succ,ih]; grind

theorem productUnit {n : Nat} (xs : List (Fin (n+1))) (all : ∀ x, x∈xs → FinUnit x) :
    FinUnit (clockProduct xs) := by
  induction xs with
  | nil => exact ⟨1,Fin.one_mul _⟩
  | cons a xs ih => exact multiplyUnits (all a (List.mem_cons_self ..)) (ih (fun x hx => all x (List.mem_cons_of_mem _ hx)))`;

export const primeUnits = `theorem readProduct (n : Nat) (b c : Int) :
    residue n (b*c) = residue n b * residue n c := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [Fin.val_mul,Int.natCast_emod,Int.natCast_mul,residueValue,residueValue,residueValue]
  exact Int.mul_emod b c _

theorem readNatural (n : Nat) (a : Fin (n+1)) : residue n a.val=a := by
  apply Fin.ext
  apply Int.ofNat_inj.mp
  rw [residueValue]
  exact standardReading n a

theorem readOne (n : Nat) : residue n 1=1 := by
  apply Fin.ext
  change (1 % ((n+1:Nat):Int)).toNat = 1 % (n+1)
  exact congrArg Int.toNat (Int.natCast_emod 1 (n+1)).symm

theorem signedUnit {n : Nat} (a : Fin (n+1)) (h : ClockUnit (n+1) a.val) : FinUnit a := by
  obtain ⟨b,hb⟩ := h
  use residue n b
  rw [← readNatural n a,← readProduct,← readOne n]
  apply Fin.ext
  exact congrArg Int.toNat hb

theorem primeUnitIff {n : Nat} (prime : PrimeSize (n+1)) (a : Fin (n+1)) : FinUnit a ↔ a≠0 := by
  constructor
  · rintro ⟨v,inv⟩ rfl
    have eq : (0:Fin (n+1))=1 := (Fin.zero_mul v).symm.trans inv
    have val := congrArg Fin.val eq
    have pos := prime.1
    change 0 = 1%(n+1) at val
    rw [Nat.mod_eq_of_lt (by omega)] at val
    contradiction
  · intro nz
    have positive : 0<a.val := Nat.pos_of_ne_zero fun eq => nz (Fin.ext eq)
    exact signedUnit a ((clockFieldIffPrime _).mpr prime |>.2 a.val positive a.isLt)

theorem primeUnitCount {n : Nat} (prime : PrimeSize (n+1)) : unitCount n=n := by
  let all:=List.finRange (n+1)
  have dist : all.Nodup := List.nodup_finRange _
  have noZero : (0:Fin (n+1)) ∉ all.erase 0 := dist.not_mem_erase
  have perm : (unitReadings n).Perm (all.erase 0) := by
    apply (List.perm_ext_iff_of_nodup (unitListDistinct n) (dist.erase _)).mpr
    intro x
    rw [inUnitList,primeUnitIff prime]
    by_cases eq : x=0
    · subst x
      exact ⟨fun h => False.elim (h rfl),fun h => False.elim (noZero h)⟩
    · exact ⟨fun _ => List.mem_erase_of_ne eq |>.mpr (List.mem_finRange x),fun _ => eq⟩
  have zero : (0 : Fin (n+1))∈all := List.mem_finRange _
  have size := perm.length_eq
  rw [List.length_erase_of_mem zero,List.length_finRange] at size
  exact size`;
