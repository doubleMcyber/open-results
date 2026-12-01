/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AssemblyC
public import THC.PairProgramS

/-! General-`M` assembly with the P4.4 spatial alias PREPARE (QC14, lead skeleton 2026-11-25).
Renamed copy of `THC/AssemblyF.lean` on `THC/PairProgramS.lean`; the block encoding for `N ≠ 0`,
`2 ≤ beth` is `uG` (spatial loader, `SpatialAlias.spatial_block`), otherwise AssemblyC's `uC`.

FROZEN: `scratchG`, `uG`, `progG` (signature), `stepTG`, `tCostG`, and the statements of `block_G`,
`realizes_G`, `count_G`, `thc_correctness_G`, `thc_t_cost_G`. Proofs of `block_G` and `realizes_G`
are worker work (copy `realizes_F`'s structure). -/

@[expose] public section

namespace QC14.AssemblyG

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows QC14.SelectL QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgram QC14.AliasProgram QC14.TwoBodyAlgebra
open QC14.PairProgramQ QC14.SelectQ QC14.PairProgramM QC14.PairProgramS QC14.SpatialAlias QC14.AssemblyC
open QC14.WeightsM0 (qpeWalkSteps_mono)
open scoped Matrix

variable {n : ℕ}

/-- Shared work, live spatial word and SELECT scratch. -/
abbrev scratchG (N M aleph beth : ℕ) : ℕ := scratchS N M aleph beth

theorem scratchG_anc (N M aleph beth : ℕ) : 0 + ancP N M aleph ≤ scratchG N M aleph beth := by
  have := ancP_le_M N M aleph
  have := scratchS_ge N M aleph beth
  unfold scratchG; unfold scratchM at *; omega

theorem scratchG_kick (N M aleph beth : ℕ) : ancP N M aleph + 2 * beth ≤ scratchG N M aleph beth := by
  have := ancP_le_M N M aleph
  have := scratchS_ge N M aleph beth
  unfold scratchG; unfold scratchM selQScr at *; omega

open Classical in
noncomputable def uG {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ) :
    Unitary (2 ^ (2 * N + blockAncC N M aleph)) :=
  if h : N ≠ 0 ∧ 2 ≤ beth then
    haveI : NeZero N := ⟨h.1⟩
    let D := cData thc aleph beth lam
    lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc D aleph)) (pairSelU D beth)
  else uC thc aleph beth lam

open Classical in
/-- The program (the identity if `N = 0` or the registers overlap). -/
noncomputable def progG {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchG N M aleph beth) n) (rCat : QRegister beth n) :
    DynamicCircuit Var n :=
  if h : N ≠ 0 ∧ ∃ hsc : rScratch.DisjointWires rCat,
      rActive.DisjointWires (rScratch.concat rCat hsc) then
    haveI : NeZero N := ⟨h.1⟩
    if 2 ≤ beth then
      pairProgramS v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos h.1) rActive rScratch
        rCat h.2.1 h.2.2
    else
      pairProgramA v beth thc (cData thc aleph beth lam) aleph rActive
        (rScratch.slice 0 (ancP N M aleph) (scratchG_anc N M aleph beth))
        (rScratch.slice (ancP N M aleph) (2 * beth) (scratchG_kick N M aleph beth)) rCat
        (fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rActive rScratch rCat h.2.1 h.2.2).2 i _)
        (QRegister.disjoint_comm.mp (disjoint_cat rActive rScratch rCat h.2.1 h.2.2).1)
  else .circuit .identity

/-- Per-step `T` count. -/
def stepTG (N M aleph beth : ℕ) : ℕ :=
  if 2 ≤ beth then pairTS N M aleph beth
  else 2 * (16 * 2 ^ sA N M + 32 * (gP N M aleph - sA N M + 1) + 16 * bP N M + 8 * bIC N M) +
    2 * (2 * (N + M) * (16 * (N - 1) * (beth - 1) + 8 * bIC N M))


/-- Total `T` cost: walk steps at the bound `max 1 (κ lamMax)` on `α`. -/
noncomputable def tCostG (N M aleph beth : ℕ) (lamMax εQPE : ℝ) : ℕ :=
  qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE * stepTG N M aleph beth

-- CHECK: spatial_block and spatial_herm apply only in the spatial branch.
theorem block_G {N M : ℕ} (thc : THCFactorization N M) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) :
    IsQubitizedBlockEncodingUnitary (alphaCS thc aleph beth lam)
      (thcHamiltonian thc - (offsetCS thc aleph beth lam : ℂ) • (1 : Operator (2 ^ (2 * N))))
      (uG thc aleph beth lam) := by
  by_cases h : N ≠ 0 ∧ 2 ≤ beth
  · haveI : NeZero N := ⟨h.1⟩
    have ha : alphaCS thc aleph beth lam = alphaC thc (cData thc aleph beth lam) aleph := by
      unfold alphaCS; exact if_neg h.1
    have ho : offsetCS thc aleph beth lam = offsetC thc (cData thc aleph beth lam) aleph := by
      unfold offsetCS; exact if_neg h.1
    have hu : uG thc aleph beth lam =
        lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc (cData thc aleph beth lam) aleph))
          (pairSelU (cData thc aleph beth lam) beth) := by
      unfold uG; exact dif_pos h
    have hD := cData_facts thc hround
    rw [ha, ho, hu]
    refine ⟨alphaC_pos _ _ _, spatial_herm thc _ aleph beth, ?_⟩
    have key := spatial_block hD
    rw [QRegister.embedMatrix_smul, Matrix.mul_smul, Matrix.smul_mul] at key
    exact key
  · have hu : uG thc aleph beth lam = uC thc aleph beth lam := by
      unfold uG; exact dif_neg h
    rw [hu]
    exact block_C thc hround

-- CHECK: use the same beth split for the program and its witness.
theorem realizes_G {Var : Type} [DecidableEq Var] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ)
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchG N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (uG thc aleph beth lam)
      (progG v thc aleph beth lam rActive rScratch rCat).compile := by
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  by_cases hN : N = 0
  · have hu : uG thc aleph beth lam = 1 := by
      unfold uG
      rw [dif_neg (fun h ↦ h.1 hN)]
      unfold uC
      exact dif_pos hN
    have hp : progG v thc aleph beth lam rActive rScratch rCat = .circuit .identity := by
      unfold progG
      exact dif_neg fun h' ↦ h'.1 hN
    rw [hu, hp]
    exact CatKet.catalytic (catKet_circuit_ket (Var := Var) rActive rScratch rCat hsc
      Circuit.identity 1 (fun β _ ↦ by simp)) hdisj
  haveI : NeZero N := ⟨hN⟩
  have hc : N ≠ 0 ∧ ∃ hsc : rScratch.DisjointWires rCat,
      rActive.DisjointWires (rScratch.concat rCat hsc) := ⟨hN, hsc, hdisj⟩
  unfold progG
  rw [dif_pos hc]
  by_cases hb : 2 ≤ beth
  · have hu : uG thc aleph beth lam =
        lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc (cData thc aleph beth lam) aleph))
          (pairSelU (cData thc aleph beth lam) beth) := by
      unfold uG; exact dif_pos ⟨hN, hb⟩
    rw [if_pos hb, hu]
    refine CatKet.catalytic ?_ hdisj
    obtain ⟨S, hS, hcat⟩ := pair_catKetS (Var := Var) v beth hb thc (cData thc aleph beth lam)
      aleph (pqBIC_pos hN) rActive rScratch rCat hsc hdisj
    obtain rfl : S = pairSelU (cData thc aleph beth lam) beth := Subtype.ext hS
    exact hcat
  · have hu : uG thc aleph beth lam =
        lcuQ N (bP N M) (gP N M aleph) (pairPrepU thc (cData thc aleph beth lam) aleph)
          (pairSelU (cData thc aleph beth lam) beth) := by
      unfold uG
      rw [dif_neg (fun h ↦ hb h.2)]
      unfold uC
      exact dif_neg hN
    rw [if_neg hb, hu]
    refine CatKet.catalytic ?_ hdisj
    have h1 := scratchG_anc N M aleph beth
    have h2 := scratchG_kick N M aleph beth
    have hAK : (rScratch.slice 0 (ancP N M aleph) h1).DisjointWires
        (rScratch.slice (ancP N M aleph) (2 * beth) h2) :=
      QRegister.slice_disjoint_of_le rScratch 0 (ancP N M aleph) (ancP N M aleph)
        (2 * beth) h1 h2 (by omega)
    have hw : ∀ i, ∃ j, ((rScratch.slice 0 (ancP N M aleph) h1).concat
        (rScratch.slice (ancP N M aleph) (2 * beth) h2) hAK) i = rScratch j :=
      pqConcat_wires (pqSlice_wires _ _ _ _) (pqSlice_wires _ _ _ _)
    have hsc' : ((rScratch.slice 0 (ancP N M aleph) h1).concat
        (rScratch.slice (ancP N M aleph) (2 * beth) h2) hAK).DisjointWires rCat :=
      pqDisj_sub hw hsc
    have hdisj' : rActive.DisjointWires (((rScratch.slice 0 (ancP N M aleph) h1).concat
        (rScratch.slice (ancP N M aleph) (2 * beth) h2) hAK).concat rCat hsc') := by
      have hw2 : ∀ i, ∃ j, (((rScratch.slice 0 (ancP N M aleph) h1).concat
          (rScratch.slice (ancP N M aleph) (2 * beth) h2) hAK).concat rCat hsc') i =
            (rScratch.concat rCat hsc) j :=
        pqConcat_wires (fun i ↦ by
            obtain ⟨j, hj⟩ := hw i
            exact ⟨Fin.castAdd beth j, by rw [QRegister.concat_apply_left]; exact hj⟩)
          (fun i ↦ ⟨Fin.natAdd (scratchG N M aleph beth) i, by
            rw [QRegister.concat_apply_right]⟩)
      exact QRegister.disjoint_comm.mp (pqDisj_sub hw2 (QRegister.disjoint_comm.mp hdisj))
    obtain ⟨S, hS, hcat⟩ := pair_catKetA (Var := Var) v beth thc (cData thc aleph beth lam)
      aleph rActive (rScratch.slice 0 (ancP N M aleph) h1)
      (rScratch.slice (ancP N M aleph) (2 * beth) h2) rCat
      (fun i j ↦ QRegister.disjoint_iff.1 (disjoint_cat rActive rScratch rCat hsc hdisj).2 i _)
      (QRegister.disjoint_comm.mp (disjoint_cat rActive rScratch rCat hsc hdisj).1) hAK hsc'
      hdisj'
    obtain rfl : S = pairSelU (cData thc aleph beth lam) beth := Subtype.ext hS
    exact pqCatKet_sub hw hcat

theorem count_G {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ)
    (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchG N M aleph beth) n) (rCat : QRegister beth n) :
    (progG v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.TOFF = 0 ∧
      (progG v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.T ≤
        stepTG N M aleph beth := by
  unfold progG
  split_ifs with h hb
  · haveI : NeZero N := ⟨h.1⟩
    have hc := pair_countS v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos h.1) rActive
      rScratch rCat h.2.1 h.2.2
    unfold stepTG
    rw [if_pos hb]
    exact hc
  · haveI : NeZero N := ⟨h.1⟩
    have hc := pair_countA v beth thc (cData thc aleph beth lam) aleph rActive
      (rScratch.slice 0 (ancP N M aleph) (scratchG_anc N M aleph beth))
      (rScratch.slice (ancP N M aleph) (2 * beth) (scratchG_kick N M aleph beth)) rCat
      (fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rActive rScratch rCat h.2.1 h.2.2).2 i _)
      (QRegister.disjoint_comm.mp (disjoint_cat rActive rScratch rCat h.2.1 h.2.2).1)
    unfold stepTG
    rw [if_neg hb]
    exact hc
  · exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
      by simp [DynamicCircuit.count, Circuit.count_identity]⟩

theorem thc_correctness_G {Var : Type} [DecidableEq Var] (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) (hη : η ≤ 2 * N) (hεSynth : 0 < εSynth) :
    ∃ (U : Unitary (2 ^ (2 * N + blockAncC N M aleph))) (Heff : Operator (2 ^ (2 * N))),
      IsQubitizedBlockEncodingUnitary (alphaCS thc aleph beth lamMax)
        (Heff - (offsetCS thc aleph beth lamMax : ℂ) • (1 : Operator (2 ^ (2 * N)))) U ∧
      AgreesOnElectronSector N η Heff (thcHamiltonian thc) εSynth ∧
      ∀ {n : ℕ}
        (rActive : QRegister (2 * N + blockAncC N M aleph) n)
        (rScratch : QRegister (scratchG N M aleph beth) n)
        (rCat : QRegister beth n)
        (hsc : rScratch.DisjointWires rCat)
        (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)),
        RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U
          (progG v thc aleph beth lamMax rActive rScratch rCat).compile :=
  ⟨uG thc aleph beth lamMax, thcHamiltonian thc, block_G thc hround,
    agrees_C thc η hεSynth.le,
    fun rActive rScratch rCat hsc hdisj ↦
      realizes_G v thc aleph beth lamMax rActive rScratch rCat hsc hdisj⟩

theorem thc_t_cost_G {Var : Type} (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth εQPE : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) {n : ℕ}
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchG N M aleph beth) n)
    (rCat : QRegister beth n) :
    let P := progG v thc aleph beth lamMax rActive rScratch rCat
    P.count PrimitiveGate.TOFF = 0 ∧
      qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE * P.count PrimitiveGate.T ≤
        tCostG N M aleph beth lamMax εQPE := by
  intro P
  have hc := count_G v thc aleph beth lamMax rActive rScratch rCat
  refine ⟨hc.1, ?_⟩
  have h1 : qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE ≤
      qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE :=
    qpeWalkSteps_mono εQPE (alphaCS_pos thc aleph beth lamMax).le (alphaCS_le thc hround)
  unfold tCostG
  exact Nat.mul_le_mul h1 hc.2

end QC14.AssemblyG
