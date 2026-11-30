/-
QC14 route A, unit U6 phase 4: flat Li inner table and measurement characters.
-/
module

public import THC.RouteA.Prep.Inner.Alias.Table
public import THC.RouteA.Engine.SelectSwapQROM

/-!
# Li inner PREP, phase 4: flat table and characters

`liInnerFlatP` has the body of `liInnerFlat` (UniformDefs, not imported here). The outcome
character `parityPhaseTable b T m idx` is the F2 sum of `m_j T_j(idx)`, so it is linear in `T`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit

/-- The Li inner payload table on the flat address `idx = b + 64 x` (body of `liInnerFlat`). -/
def liInnerFlatP (idx : ℕ) (k : Fin 14) : Bool :=
  liInnerPadded ⟨(idx / 64) % 512, by omega⟩ ⟨idx % 64, by omega⟩ k

/-- Entry of plane `k` at row class `r`, column class `c` (zero off `285 x 58`). -/
def liF (r c : ℕ) (k : Fin 14) : Bool :=
  liInnerPadded ⟨r % 512, by omega⟩ ⟨c % 64, by omega⟩ k

theorem ind_xor (a b : Bool) :
    (if xor a b then (1 : ZMod 2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

theorem ind_inj {a b : Bool} (h : (if a then (1 : ZMod 2) else 0) = if b then 1 else 0) :
    a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- XOR factorization of the outcome character: bit `j` of `m` pairs with bit `j` of the entry. -/
theorem parityPhaseTable_char (b : ℕ) (T : ℕ → Fin b → Bool) (m : Fin (2 ^ b)) (idx : ℕ) :
    (if parityPhaseTable b T m idx then (1 : ZMod 2) else 0) =
      ∑ j : Fin b, if m.val.testBit j.val ∧ T idx j = true then 1 else 0 := by
  induction b with
  | zero => simp [parityPhaseTable]
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ j : Fin b, Fin.castLE (Nat.le_succ b) j = Fin.castSucc j := fun j ↦ Fin.ext rfl
    by_cases hm : m.val < 2 ^ b
    · have hb : m.val.testBit b = false := Nat.testBit_lt_two_pow hm
      simp only [parityPhaseTable, dif_pos hm]
      rw [ih]
      simp [hcast, hb]
    · have hm2 : m.val < 2 * 2 ^ b := by simpa [pow_succ'] using m.isLt
      have hlt : m.val - 2 ^ b < 2 ^ b := by omega
      have hsplit : m.val = 2 ^ b + (m.val - 2 ^ b) := by omega
      have hb : m.val.testBit b = true := by
        rw [hsplit, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]; rfl
      have hlo : ∀ j : Fin b, m.val.testBit j.val = (m.val - 2 ^ b).testBit j.val := by
        intro j; rw [hsplit, Nat.testBit_two_pow_add_gt j.isLt]; simp
      simp only [parityPhaseTable, dif_neg hm]
      rw [ind_xor, ih, add_comm]
      simp only [hcast, Fin.val_castSucc, Fin.val_last, hb, true_and, ← hlo]
      rfl

theorem parityPhaseTable_xor (b : ℕ) (T₁ T₂ : ℕ → Fin b → Bool) (m : Fin (2 ^ b)) (idx : ℕ) :
    parityPhaseTable b (fun i j ↦ xor (T₁ i j) (T₂ i j)) m idx =
      xor (parityPhaseTable b T₁ m idx) (parityPhaseTable b T₂ m idx) := by
  apply ind_inj
  rw [ind_xor, parityPhaseTable_char, parityPhaseTable_char, parityPhaseTable_char,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  cases m.val.testBit j.val <;> cases T₁ idx j <;> cases T₂ idx j <;> decide

theorem parityPhaseTable_congr (b : ℕ) (T₁ T₂ : ℕ → Fin b → Bool) (m : Fin (2 ^ b))
    (i₁ i₂ : ℕ) (h : ∀ j, T₁ i₁ j = T₂ i₂ j) :
    parityPhaseTable b T₁ m i₁ = parityPhaseTable b T₂ m i₂ := by
  apply ind_inj
  rw [parityPhaseTable_char, parityPhaseTable_char]
  simp only [h]

theorem parityPhaseTable_of_false (b : ℕ) (T : ℕ → Fin b → Bool) (m : Fin (2 ^ b)) (idx : ℕ)
    (h : ∀ j, T idx j = false) : parityPhaseTable b T m idx = false := by
  apply ind_inj
  rw [parityPhaseTable_char]
  simp [h]

theorem liInnerFlatP_eq (x b : ℕ) (hx : x < 512) (hb : b < 64) (k : Fin 14) :
    liInnerFlatP (b + 64 * x) k = liF x b k := by
  unfold liInnerFlatP liF
  congr 1
  · exact Fin.ext (by dsimp only; omega)
  · exact Fin.ext (by dsimp only; omega)

theorem liF_zero (r c : ℕ) (k : Fin 14) (h : 285 ≤ r ∨ 58 ≤ c) (hr : r < 512) (hc : c < 64) :
    liF r c k = false := by
  unfold liF liInnerPadded
  rw [dif_neg (by dsimp only; omega)]

/-- `liInnerFlatP` read through row and column. -/
theorem liInnerFlatP_eq_liF (idx : ℕ) (k : Fin 14) :
    liInnerFlatP idx k = liF (idx / 64 % 512) (idx % 64) k := by
  unfold liInnerFlatP liF
  congr 1
  · exact Fin.ext (by dsimp only; omega)
  · exact Fin.ext (by dsimp only; omega)

end QC14.RouteA.Prep.Inner
