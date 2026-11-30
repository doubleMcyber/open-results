/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.EvalFinal
public import THC.E8.LiSpec
public import THC.E8.LiCert

/-!
# Route A step 8: the Li instance of the E8 evaluator (QC14 P8)

FROZEN DEFINITIONS AND STATEMENTS (QC14 P8, 2026-11-27). Definitions only; this file is not edited
(it is imported by the kernel modules `THC.E8.LiK*`). The hypothesis theorems are in `THC.E8.LiHyp`.

`liEvIn` is the evaluator input (`QC14.E8Eval.EvIn`) for the frozen rounded Li Hamiltonian `liDfthc`
(`THC.E8.LiSpec`, 15 blocks of 57 leaves, 19 fragments per block, 76 one-body leaves) and the determinant
certificate (`THC.E8.LiCert`: `liGivens`, `liOcc`, virtual orbitals alpha `74, 75` and beta `39..75`).
The kernel target `li_evalUp_le` (in `THC.E8.LiKernel`) is the integer inequality `liEvIn.evalUp ≤ liBoundZ`.
The hypotheses of `EvIn.rotDetEnergy_le_evalUp'` for this instance are in `THC.E8.LiHyp`.
-/

@[expose] public section

namespace QC14.E8.LiInst

open Finset Matrix QuantumComputation.Specs QC14.E8Generic QC14.E8Eval QC14.E8.LiSpec QC14.E8.LiCert
open scoped Matrix

/-! ## Evaluator input (frozen) -/

/-- Angle indices of the two-body leaf `μ` (`ℕ`-indexed; `0` outside `μ < 855`, `j < 75`). -/
def liKc (μ j : ℕ) : ℕ := if h : μ < 855 ∧ j < 75 then leafAngle ⟨μ, h.1⟩ ⟨j, h.2⟩ else 0

/-- Angle indices of the one-body leaf `k` (`ℕ`-indexed; `0` outside `k < 76`, `j < 75`). -/
def liVc (k j : ℕ) : ℕ := if h : k < 76 ∧ j < 75 then oneBodyAngle ⟨k, h.1⟩ ⟨j, h.2⟩ else 0

/-- One-body weights `z~_k`. -/
def liAQ (k : ℕ) : ℚ := if h : k < 76 then zTilde ⟨k, h⟩ else 0

/-- Outer fragment factors `f_rc`. -/
def liFQ (r c : ℕ) : ℚ := if h : r < 15 ∧ c < 19 then fOuter ⟨r, h.1⟩ ⟨c, h.2⟩ else 0

/-- Inner weights `w~_rbc` (`b < 57`). -/
def liWQ (r c b : ℕ) : ℚ :=
  if h : r < 15 ∧ c < 19 ∧ b < 57 then wTilde ⟨r, h.1⟩ ⟨c, h.2.1⟩ ⟨b, by omega⟩ else 0

/-- Leaf one-body weights `α_μ = Σ_c f_rc W~_rc w~_rbc` at `μ = 57 r + b`. -/
def liAlphaQ (μ : ℕ) : ℚ :=
  if h : μ < 855 then
    ∑ c : Fin 19, fOuter ⟨μ / 57, by omega⟩ c * WTilde ⟨μ / 57, by omega⟩ c *
      wTilde ⟨μ / 57, by omega⟩ c ⟨μ % 57, by omega⟩
  else 0

/-- Virtual orbitals per spin: alpha `74, 75`, beta `39..75`. -/
def liVl (σ : Fin 2) : List ℕ := if σ.val = 0 then List.range' 74 2 else List.range' 39 37

/-- The evaluator input for the Li instance. Columns are the virtual columns of `pyGivensProd 76 liGivens`
from `colsEval`; their radius is `2 · #rotations` (`colsOK_of_rot`). -/
def liEvIn : EvIn where
  N := 76
  R := 15
  B := 57
  C := 19
  J := 76
  kc := liKc
  vc := liVc
  aQ := liAQ
  αQ := liAlphaQ
  fQ := liFQ
  wQ := liWQ
  cols := fun σ ↦ EvIn.colsOfRot 76 (liVl σ) liGivens
  rQ := 2 * 1513

/-- Frozen upper bound (Hartree), from the E8 scope: ROHF walk energy `-22139.945329` plus 50 mHa. -/
def liEUpperQ : ℚ := -22139895 / 1000

/-- Frozen upper bound (Hartree) as a real number. -/
noncomputable def liEUpper : ℝ := (liEUpperQ : ℝ)

/-- Integer target of the kernel check (scale `eS = 2^60`, factor 2 of `rotDetEnergy_le_evalUp`). -/
def liBoundZ : ℤ := ⌊2 * (eS : ℚ) * (liEUpperQ - liEcoreQ)⌋

end QC14.E8.LiInst
