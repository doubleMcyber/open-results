/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.BlockCircuit
public import THC.M0Heff
public import THC.CatalystZero

/-!
# M = 0 assembly

Lane definitions for the nine holes of the THC spec at `M = 0`, and the two spec theorems stated
against them. The Comparator solution (`scripts/assemble.py`) fills each hole with a one-line
reference to the definitions and theorems here, which match the spec after unfolding the holes.

* block ancillas `b + g` with `b = bOf N` (index), `g = b + μ` (garbage), `μ = muOf N lamMax ε`;
* scratch `b + g + 1`; catalyst `0`;
* `α = R = capR N lamMax`, `c = offM0 D R h` with `D = 2^g`;
* `U = A† S A` (`blockU`) for the fibre function `pickF` of the integer weights `finWt D R h`
  and the SELECT table `tblM0 h`;
* `Heff = heffM0 D R h`.

The statements are generic in the program variable type `Var`, since the spec's
`THCFactorization.Var` is declared after the point where the assembled solution inlines this
module.
-/

@[expose] public section

namespace QC14
open QuantumComputation QuantumComputation.Specs Matrix Operator Circuit Finset

/-- Garbage width `g = b + μ`. -/
noncomputable def gOf (N : ℕ) (lamMax ε : ℝ) : ℕ := bOf N + muOf N lamMax ε
/-- Block-encoding ancillas `b + g`. -/
noncomputable def blockAncM0 (N : ℕ) (lamMax ε : ℝ) : ℕ := bOf N + gOf N lamMax ε
/-- Weight denominator `D = 2^g`. -/
noncomputable def dOf (N : ℕ) (lamMax ε : ℝ) : ℕ := 2 ^ gOf N lamMax ε

/-- Fibre function of the integer weights. -/
noncomputable def fM0 {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) (lamMax ε : ℝ) :
    Fin (2 ^ gOf N lamMax ε) → Fin (2 ^ bOf N) :=
  PrepareImpl.pickF (bOf N) (4 * N ^ 2 + 1) (muOf N lamMax ε)
    (natW (finWt (dOf N lamMax ε) (capR N lamMax) h))

/-- The block-encoding unitary. -/
noncomputable def uM0 {N : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) (lamMax ε : ℝ) :
    Unitary (2 ^ (2 * N + blockAncM0 N lamMax ε)) :=
  blockU (2 * N) (bOf N) (gOf N lamMax ε) (fM0 h lamMax ε) (tblM0 h)

/-- The program (the identity if the registers overlap, which the spec's hypotheses exclude). -/
noncomputable def progM0 {N n : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) (lamMax ε : ℝ)
    (rActive : QRegister (2 * N + blockAncM0 N lamMax ε) n)
    (rScratch : QRegister (blockAncM0 N lamMax ε + 1) n) : Circuit n :=
  if hd : ∀ i j, rActive i ≠ rScratch j then
    blockC (N := 2 * N) (b := bOf N) (g := gOf N lamMax ε) (fM0 h lamMax ε) (tblM0 h)
      rActive rScratch hd
  else .identity

/-- Per-step `T` count bound: two PREPAREs and one SELECT on `L = 4N² + 1` rows. -/
noncomputable def stepT (N : ℕ) (lamMax ε : ℝ) : ℕ :=
  2 * (8 * gOf N lamMax ε * 2 ^ gOf N lamMax ε) + 8 * bOf N * (4 * N ^ 2 + 1)

/-- Total `T` cost over the phase-estimation walk steps at `α = R`. -/
noncomputable def tCostM0 (N : ℕ) (lamMax ε εQPE : ℝ) : ℕ :=
  qpeWalkSteps (capR N lamMax : ℝ) εQPE * stepT N lamMax ε

/-! ## Ingredients -/

/-- At `M = 0` the THC Hamiltonian is the one-body term. -/
theorem thcHamiltonian_M0 {N : ℕ} (thc : THCFactorization N 0) :
    thcHamiltonian thc = oneBodyHamiltonian thc.h1eMod := by
  unfold thcHamiltonian
  simp

/-- Exact index probabilities: `finWt / D` on the `L` rows, `0` beyond. -/
theorem prob_fM0 {N : ℕ} {h : Matrix (Fin N) (Fin N) ℝ} {lamMax : ℝ}
    (hb : ∀ p q, |h p q| ≤ lamMax) (ε : ℝ) (j : Fin (2 ^ bOf N)) :
    prepareIndexProb (bOf N) (gOf N lamMax ε)
        (fun y ↦ (prepU (bOf N) (gOf N lamMax ε) (fM0 h lamMax ε)).1 y 0) j =
      if hj : j.val < 4 * N ^ 2 + 1 then
        (finWt (dOf N lamMax ε) (capR N lamMax) h ⟨j.val, hj⟩ : ℝ) / dOf N lamMax ε
      else 0 := by
  have hk : ∑ j, finWt (dOf N lamMax ε) (capR N lamMax) h j = 2 ^ (bOf N + muOf N lamMax ε) :=
    sum_finWt h hb (dOf N lamMax ε)
  have hDc : ((dOf N lamMax ε : ℕ) : ℝ) = 2 ^ gOf N lamMax ε := by simp [dOf]
  rw [prepU_prob]
  split_ifs with hj
  · have hc : (univ.filter fun σ : Fin (2 ^ gOf N lamMax ε) ↦ fM0 h lamMax ε σ = j).card =
        finWt (dOf N lamMax ε) (capR N lamMax) h ⟨j.val, hj⟩ :=
      fibre_card_natW (b := bOf N) (μ := muOf N lamMax ε) (rows_le_pow N) _ hk j hj
    rw [hc, hDc]
  · have hc : (univ.filter fun σ : Fin (2 ^ gOf N lamMax ε) ↦ fM0 h lamMax ε σ = j).card = 0 :=
      fibre_card_natW_ge (b := bOf N) (μ := muOf N lamMax ε) (rows_le_pow N) _ hk j
        (not_lt.mp hj)
    rw [hc]
    simp

/-- The block-encoding property of `uM0`. -/
theorem block_M0 {N : ℕ} {h : Matrix (Fin N) (Fin N) ℝ} {lamMax : ℝ}
    (hb : ∀ p q, |h p q| ≤ lamMax) (ε : ℝ) :
    IsQubitizedBlockEncodingUnitary (capR N lamMax : ℝ)
      (heffM0 (dOf N lamMax ε) (capR N lamMax) h -
        ((offM0 (dOf N lamMax ε) (capR N lamMax) h : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))))
      (uM0 h lamMax ε) := by
  have hD : 0 < dOf N lamMax ε := by unfold dOf; positivity
  have hR : (0 : ℝ) < (capR N lamMax : ℝ) := by unfold capR; positivity
  refine ⟨hR, blockU_herm (2 * N) (bOf N) (gOf N lamMax ε) (fM0 h lamMax ε) (tblM0 h), ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Fin (2 ^ bOf N) → ℝ, ∀ j,
      prepareIndexProb (bOf N) (gOf N lamMax ε)
        (fun y ↦ (prepU (bOf N) (gOf N lamMax ε) (fM0 h lamMax ε)).1 y 0) j = p j :=
    ⟨fun j ↦ _, fun _ ↦ rfl⟩
  have key := blockU_block (2 * N) (bOf N) (gOf N lamMax ε) (fM0 h lamMax ε) (tblM0 h)
    (rows_le_pow N)
  simp only [hp] at key
  rw [block_sum (rows_le_pow N) hb hD p ?_ ?_, QRegister.embedMatrix_smul, Matrix.mul_smul,
    Matrix.smul_mul] at key
  · exact key
  · intro j hj
    rw [← hp, prob_fM0 hb ε, dif_neg (not_lt.mpr hj)]
  · intro j hj
    rw [← hp, prob_fM0 hb ε, dif_pos hj]

/-- `Heff` agrees with the THC Hamiltonian on every electron sector. -/
theorem agrees_M0 {N : ℕ} (thc : THCFactorization N 0) {aleph beth : ℕ} {lamMax : ℝ}
    (hround : thc.IsRounded aleph beth lamMax) (η : ℕ) {ε : ℝ} (hε : 0 < ε) :
    AgreesOnElectronSector N η
      (heffM0 (dOf N lamMax ε) (capR N lamMax) thc.h1eMod) (thcHamiltonian thc) ε := by
  have hs := thc.h1eMod_symm
  have hD : 0 < dOf N lamMax ε := by unfold dOf; positivity
  have hR : 0 < capR N lamMax := by unfold capR; omega
  refine ⟨heff_comm_sector _ _ hs η, ?_⟩
  rw [thcHamiltonian_M0 thc]
  refine (norm_sector_le η _).trans ((heff_close hD hR hs).trans ?_)
  have hDc : ((dOf N lamMax ε : ℕ) : ℝ) = 2 ^ (bOf N + muOf N lamMax ε) := by
    simp [dOf, gOf]
  rw [hDc]
  exact total_err_le N lamMax hε (bOf N)

/-- The program realizes `uM0` with clean scratch and the zero-width catalyst. -/
theorem realizes_M0 {Var : Type} [DecidableEq Var] {N : ℕ} {h : Matrix (Fin N) (Fin N) ℝ}
    {lamMax : ℝ} (ε : ℝ) {n : ℕ}
    (rActive : QRegister (2 * N + blockAncM0 N lamMax ε) n)
    (rScratch : QRegister (blockAncM0 N lamMax ε + 1) n) (rCat : QRegister 0 n)
    (hsc : rScratch.DisjointWires rCat)
    (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (uM0 h lamMax ε)
      (DynamicCircuit.circuit (Var := Var) (progM0 h lamMax ε rActive rScratch)).compile := by
  have hd : ∀ i j, rActive i ≠ rScratch j := fun i j ↦ (disj_of_concat_left hdisj).ne i j
  unfold progM0
  rw [dif_pos hd]
  exact catalytic_zero_of_CE rActive rScratch rCat hsc hdisj _ _
    (blockC_CE (rows_le_pow N) (fM0 h lamMax ε) (tblM0 h) rActive rScratch hd)

/-- Gate counts of the program. -/
theorem count_M0 {N n : ℕ} (h : Matrix (Fin N) (Fin N) ℝ) (lamMax ε : ℝ)
    (rActive : QRegister (2 * N + blockAncM0 N lamMax ε) n)
    (rScratch : QRegister (blockAncM0 N lamMax ε + 1) n) :
    (progM0 h lamMax ε rActive rScratch).count PrimitiveGate.TOFF = 0 ∧
      (progM0 h lamMax ε rActive rScratch).count PrimitiveGate.T ≤ stepT N lamMax ε := by
  unfold progM0
  split_ifs with hd
  · exact blockC_count (N := 2 * N) (b := bOf N) (g := gOf N lamMax ε) (fM0 h lamMax ε)
      (tblM0 h) rActive rScratch hd
  · simp [Circuit.count_identity]

/-! ## The spec theorems at `M = 0`, against the lane definitions -/

theorem thc_correctness_M0 {Var : Type} [DecidableEq Var]
    {N : ℕ} (thc : THCFactorization N 0) (η aleph beth : ℕ) (lamMax εSynth : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) (hη : η ≤ 2 * N) (hεSynth : 0 < εSynth) :
    ∃ (U : Unitary (2 ^ (2 * N + blockAncM0 N lamMax εSynth)))
      (Heff : Operator (2 ^ (2 * N))),
      IsQubitizedBlockEncodingUnitary
        (capR N lamMax : ℝ)
        (Heff - ((offM0 (dOf N lamMax εSynth) (capR N lamMax) thc.h1eMod : ℝ) : ℂ) •
          (1 : Operator (2 ^ (2 * N)))) U ∧
      AgreesOnElectronSector N η Heff (thcHamiltonian thc) εSynth ∧
      ∀ {n : ℕ}
        (rActive : QRegister (2 * N + blockAncM0 N lamMax εSynth) n)
        (rScratch : QRegister (blockAncM0 N lamMax εSynth + 1) n)
        (rCat : QRegister 0 n)
        (hsc : rScratch.DisjointWires rCat)
        (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)),
        RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U
          (DynamicCircuit.circuit (Var := Var)
            (progM0 thc.h1eMod lamMax εSynth rActive rScratch)).compile := by
  exact ⟨uM0 thc.h1eMod lamMax εSynth, heffM0 (dOf N lamMax εSynth) (capR N lamMax) thc.h1eMod,
    block_M0 (abs_h1eMod_le thc hround) _, agrees_M0 thc hround η hεSynth,
    fun rActive rScratch rCat hsc hdisj ↦
      realizes_M0 (Var := Var) εSynth rActive rScratch rCat hsc hdisj⟩

theorem thc_t_cost_M0 {Var : Type}
    {N : ℕ} (thc : THCFactorization N 0) (η aleph beth : ℕ) (lamMax εSynth εQPE : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) {n : ℕ}
    (rActive : QRegister (2 * N + blockAncM0 N lamMax εSynth) n)
    (rScratch : QRegister (blockAncM0 N lamMax εSynth + 1) n)
    (rCat : QRegister 0 n) :
    let P := DynamicCircuit.circuit (Var := Var) (progM0 thc.h1eMod lamMax εSynth rActive rScratch)
    P.count PrimitiveGate.TOFF = 0 ∧
      qpeWalkSteps (capR N lamMax : ℝ) εQPE * P.count PrimitiveGate.T ≤
        tCostM0 N lamMax εSynth εQPE := by
  intro P
  have hc := count_M0 thc.h1eMod lamMax εSynth rActive rScratch
  have e1 : P.count PrimitiveGate.TOFF =
      (progM0 thc.h1eMod lamMax εSynth rActive rScratch).count PrimitiveGate.TOFF := rfl
  have e2 : P.count PrimitiveGate.T =
      (progM0 thc.h1eMod lamMax εSynth rActive rScratch).count PrimitiveGate.T := rfl
  rw [e1, e2]
  exact ⟨hc.1, Nat.mul_le_mul_left _ hc.2⟩

end QC14
