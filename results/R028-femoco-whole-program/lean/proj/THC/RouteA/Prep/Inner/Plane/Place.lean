/-
QC14 route A, unit U6 phase 4: placement of the Li row and column banks on address and scratch.
-/
module

public import THC.RouteA.Prep.Inner.Bank.Row
public import THC.RouteA.Prep.Inner.Bank.Col

/-!
# Li inner PREP, phase 4: bank placement

The flat address `idx = b + 64 x` sits little endian on `rIdx`; the row bank reads bits `14..6`
and the column bank bits `5..0`, MSB first. Bank slot `k` is scratch wire `k mod s`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution

/-- Scratch slot `k` (taken mod the register size). -/
def liSlot {N s : ℕ} (rScr : QRegister s N) (hs : 0 < s) (k : ℕ) : Wire N :=
  rScr ⟨k % s, Nat.mod_lt _ hs⟩

/-- Row address bits, MSB first: flat address bits `14, ..., 6`. -/
def liRowA {N : ℕ} (rIdx : QRegister 15 N) : Fin 9 → Wire N :=
  fun i ↦ rIdx ⟨14 - i.val, by omega⟩

/-- Column address bits, MSB first: flat address bits `5, ..., 0`. -/
def liColA {N : ℕ} (rIdx : QRegister 15 N) : Fin 6 → Wire N :=
  fun i ↦ rIdx ⟨5 - i.val, by omega⟩

/-- Row class rail `r`. -/
def liRowRail {N : ℕ} (S : ℕ → Wire N) (r : ℕ) : Wire N := S (liRowBank.rail r)

/-- Column class rail `c`. -/
def liColRail {N : ℕ} (S : ℕ → Wire N) (c : ℕ) : Wire N := S (liColBank.rail c + 593)

theorem idx_bit {N : ℕ} (rIdx : QRegister 15 N) (β : BitAssignment N) (i : Fin 15) :
    (β (rIdx i)).val = ((basisBits 15).symm fun i ↦ β (rIdx i)).val / 2 ^ i.val % 2 := by
  have h := basisBits_eq_div_mod 15 ((basisBits 15).symm fun i ↦ β (rIdx i)) i
  rw [Equiv.apply_symm_apply] at h
  rw [h, ZMod.val_natCast, Nat.mod_mod]

theorem topVal_liRowA {N : ℕ} (rIdx : QRegister 15 N) (β : BitAssignment N) (j : ℕ)
    (hj : j < 2 ^ 15) (hb : ∀ i : Fin 15, (β (rIdx i)).val = j / 2 ^ i.val % 2) :
    ∀ d, d ≤ 9 → topVal (liRowA rIdx) β d = j / 2 ^ (15 - d)
  | 0, _ => by rw [topVal, Nat.sub_zero, Nat.div_eq_of_lt hj]
  | d + 1, hd => by
    rw [ClassBank.topVal_succ_of_lt _ _ d (by omega), topVal_liRowA rIdx β j hj hb d (by omega)]
    show 2 * (j / 2 ^ (15 - d)) + (β (rIdx ⟨14 - d, by omega⟩)).val = _
    rw [hb]
    dsimp only
    have h1 : 15 - d = (14 - d) + 1 := by omega
    have h2 : 15 - (d + 1) = 14 - d := by omega
    rw [h1, h2, pow_succ, ← Nat.div_div_eq_div_mul]
    generalize j / 2 ^ (14 - d) = x
    omega

theorem topVal_liColA {N : ℕ} (rIdx : QRegister 15 N) (β : BitAssignment N) (j : ℕ)
    (hb : ∀ i : Fin 15, (β (rIdx i)).val = j / 2 ^ i.val % 2) :
    ∀ d, d ≤ 6 → topVal (liColA rIdx) β d = j % 64 / 2 ^ (6 - d)
  | 0, _ => by
    rw [topVal, Nat.sub_zero, Nat.div_eq_of_lt (by omega)]
  | d + 1, hd => by
    rw [ClassBank.topVal_succ_of_lt _ _ d (by omega), topVal_liColA rIdx β j hb d (by omega)]
    show 2 * (j % 64 / 2 ^ (6 - d)) + (β (rIdx ⟨5 - d, by omega⟩)).val = _
    rw [hb]
    dsimp only
    have : d < 6 := by omega
    interval_cases d <;> norm_num <;> omega

theorem liRowA_addrNum {N : ℕ} (rIdx : QRegister 15 N) (β : BitAssignment N) :
    addrNum (liRowA rIdx) β = ((basisBits 15).symm fun i ↦ β (rIdx i)).val / 64 % 512 := by
  have hj := ((basisBits 15).symm fun i ↦ β (rIdx i)).isLt
  unfold addrNum
  rw [topVal_liRowA rIdx β _ hj (idx_bit rIdx β) 9 le_rfl]
  norm_num at hj ⊢
  omega

theorem liColA_addrNum {N : ℕ} (rIdx : QRegister 15 N) (β : BitAssignment N) :
    addrNum (liColA rIdx) β = ((basisBits 15).symm fun i ↦ β (rIdx i)).val % 64 := by
  unfold addrNum
  rw [topVal_liColA rIdx β _ (idx_bit rIdx β) 6 le_rfl]
  simp

theorem liRow_placed {N s : ℕ} (rIdx : QRegister 15 N) (rScr : QRegister s N) (hs : 712 ≤ s)
    (hdisj : rIdx.DisjointWires rScr) :
    liRowBank.Placed (liRowA rIdx) (liSlot rScr (by omega)) := by
  have hn := liRowBank_shape.2.2.1
  refine ⟨fun a b ha hb h ↦ ?_, fun i k _ ↦ QRegister.disjoint_iff.1 hdisj _ _⟩
  rw [hn] at ha hb
  have h' := Fin.val_eq_of_eq (rScr.wires.injective h)
  dsimp only at h'
  rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'

theorem liCol_placed {N s : ℕ} (rIdx : QRegister 15 N) (rScr : QRegister s N) (hs : 712 ≤ s)
    (hdisj : rIdx.DisjointWires rScr) :
    liColBank.Placed (liColA rIdx) (liColS (liSlot rScr (by omega))) := by
  have hn := liColBank_shape.2.2.1
  refine ⟨fun a b ha hb h ↦ ?_, fun i k _ ↦ QRegister.disjoint_iff.1 hdisj _ _⟩
  rw [hn] at ha hb
  have h' := Fin.val_eq_of_eq (rScr.wires.injective h)
  dsimp only at h'
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h'
  omega

/-- Distinct slots below `s` are distinct wires. -/
theorem liSlot_ne {N s : ℕ} (rScr : QRegister s N) (hs : 0 < s) {a b : ℕ} (ha : a < s)
    (hb : b < s) (hab : a ≠ b) : liSlot rScr hs a ≠ liSlot rScr hs b := by
  intro h
  have h' := Fin.val_eq_of_eq (rScr.wires.injective h)
  dsimp only at h'
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h'
  exact hab h'

theorem liSlot_mem {N s : ℕ} (rScr : QRegister s N) (hs : 0 < s) (k : ℕ) :
    liSlot rScr hs k ∈ rScr.image :=
  (QRegister.mem_image _ _).2 ⟨_, rfl⟩

end QC14.RouteA.Prep.Inner
