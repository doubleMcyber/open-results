/-
Copyright 2026 QC14 route A contributors.

New Li prefix decoder for QC14 route A (unit U7 phase C). Builds on the DeepMind lean-discoveries
framework (a88de8f) through the accepted `THC.RouteA.Engine` modules.
-/
module

public import THC.RouteA.Select.PrefixSpec

/-!
# Gate counts of the prefix encoder and decoder
-/

@[expose] public section

namespace QC14.RouteA.Select.Prefix
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

theorem count_splitNode {Var : Type} {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w)
    (j : ℕ) (hj : j < 2 ^ (d + 1)) :
    (splitNode (Var := Var) L d hd j hj).count .T = 4 ∧
      (splitNode (Var := Var) L d hd j hj).count .TOFF = 0 := by
  constructor <;> simp [splitNode]

theorem count_splitLevel {Var : Type} {n w : ℕ} (L : PrefixLayout n w) (d : ℕ) (hd : d + 1 < w) :
    ∀ (m : ℕ) (hm : m ≤ 2 ^ (d + 1)), (splitLevel (Var := Var) L d hd m hm).count .T = 4 * m ∧
      (splitLevel (Var := Var) L d hd m hm).count .TOFF = 0
  | 0, _ => by simp [splitLevel]
  | m + 1, hm => by
      have ih := count_splitLevel (Var := Var) L d hd m (by omega)
      have hn := count_splitNode (Var := Var) L d hd m (by omega)
      simp only [splitLevel, DynamicCircuit.count, ih.1, ih.2, hn.1, hn.2]
      constructor <;> first | trivial | omega

theorem count_rootCirc {n w : ℕ} (L : PrefixLayout n w) (hw : 0 < w) :
    (rootCirc L hw).count .T = 0 ∧ (rootCirc L hw).count .TOFF = 0 := by
  constructor <;> simp [rootCirc]

theorem count_rootUncirc {n w : ℕ} (L : PrefixLayout n w) (hw : 0 < w) :
    (rootUncirc L hw).count .T = 0 ∧ (rootUncirc L hw).count .TOFF = 0 := by
  constructor <;> simp [rootUncirc]

theorem count_encLevels {Var : Type} {n w : ℕ} (L : PrefixLayout n w) :
    ∀ (R : ℕ) (h : R + 1 ≤ w), (encLevels (Var := Var) L R h).count .T = 4 * (2 ^ (R + 1) - 2) ∧
      (encLevels (Var := Var) L R h).count .TOFF = 0
  | 0, h => by
      have hr := count_rootCirc L (show 0 < w by omega)
      simp only [encLevels, DynamicCircuit.count, hr.1, hr.2]
      norm_num
  | R + 1, h => by
      have ih := count_encLevels (Var := Var) L R (by omega)
      have hl := count_splitLevel (Var := Var) L R h (2 ^ (R + 1)) le_rfl
      simp only [encLevels, DynamicCircuit.count, ih.1, ih.2, hl.1, hl.2]
      have h2 : 2 ≤ 2 ^ (R + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (R + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (R + 1 + 1) = 2 * 2 ^ (R + 1) := by rw [pow_succ]; ring
      rw [h3]
      constructor <;> first | trivial | omega

theorem count_unsplitNode {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) (d : ℕ)
    (hd : d + 1 < w) (j : ℕ) (hj : j < 2 ^ (d + 1)) :
    (unsplitNode v L d hd j hj).count .T = 0 ∧ (unsplitNode v L d hd j hj).count .TOFF = 0 := by
  constructor <;> simp [unsplitNode]

theorem count_unsplitLevel {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) (d : ℕ)
    (hd : d + 1 < w) :
    ∀ (m : ℕ) (hm : m ≤ 2 ^ (d + 1)), (unsplitLevel v L d hd m hm).count .T = 0 ∧
      (unsplitLevel v L d hd m hm).count .TOFF = 0
  | 0, _ => by simp [unsplitLevel]
  | m + 1, hm => by
      have ih := count_unsplitLevel v L d hd m (by omega)
      have hn := count_unsplitNode v L d hd m (by omega)
      simp only [unsplitLevel, DynamicCircuit.count, ih.1, ih.2, hn.1, hn.2]
      constructor <;> first | trivial | omega

theorem count_decLevels {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    ∀ (R : ℕ) (h : R + 1 ≤ w), (decLevels v L R h).count .T = 0 ∧
      (decLevels v L R h).count .TOFF = 0
  | 0, h => by
      have hr := count_rootUncirc L (show 0 < w by omega)
      simp only [decLevels, DynamicCircuit.count, hr.1, hr.2]
      constructor <;> first | trivial | omega
  | R + 1, h => by
      have ih := count_decLevels v L R (by omega)
      have hl := count_unsplitLevel v L R h (2 ^ (R + 1)) le_rfl
      simp only [decLevels, DynamicCircuit.count, ih.1, ih.2, hl.1, hl.2]
      constructor <;> first | trivial | omega

@[simp] theorem count_prefixEncDyn_toff {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    (prefixEncDyn v L).count .TOFF = 0 := by
  rcases w with _ | R
  · simp [prefixEncDyn]
  · exact (count_encLevels L R le_rfl).2

@[simp] theorem count_prefixEncDyn_t {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    (prefixEncDyn v L).count .T = 4 * (2 ^ w - 2) := by
  rcases w with _ | R
  · simp [prefixEncDyn]
  · exact (count_encLevels L R le_rfl).1

@[simp] theorem count_prefixDecDyn_toff {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    (prefixDecDyn v L).count .TOFF = 0 := by
  rcases w with _ | R
  · simp [prefixDecDyn]
  · exact (count_decLevels v L R le_rfl).2

@[simp] theorem count_prefixDecDyn_t {Var : Type} {n w : ℕ} (v : Var) (L : PrefixLayout n w) :
    (prefixDecDyn v L).count .T = 0 := by
  rcases w with _ | R
  · simp [prefixDecDyn]
  · exact (count_decLevels v L R le_rfl).1

/-- Outer 9-bit tree: `2,040 T` (`510` ANDs). -/
theorem count_prefixEncDyn_t_nine {Var : Type} {n : ℕ} (v : Var) (L : PrefixLayout n 9) :
    (prefixEncDyn v L).count .T = 2040 := by
  simp

/-- Inner 5-bit column tree: `120 T` (`30` ANDs). -/
theorem count_prefixEncDyn_t_five {Var : Type} {n : ℕ} (v : Var) (L : PrefixLayout n 5) :
    (prefixEncDyn v L).count .T = 120 := by
  simp

end QC14.RouteA.Select.Prefix
