/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AssemblyW
public import THC.PairProgramCG

/-! P4.9e. The compact pair circuit runs for positive N and at least two catalyst bits.
All other inputs follow the P assembly. The logical walk, normalization and QPE multiplier are Y's. -/

@[expose] public section

namespace QC14.AssemblyCG

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgramS QC14.SpatialAlias
open QC14.AssemblyC QC14.AssemblyG QC14.AssemblyP QC14.PairProgramQ QC14.PairProgramW
open QC14.AssemblyW QC14.PartsCG QC14.PairProgramCG
open scoped Matrix

variable {n : ℕ}

def scratchCG (N M aleph beth : ℕ) : ℕ :=
  if N ≠ 0 ∧ 2 ≤ beth then workWidthCG N M aleph beth else scratchG N M aleph beth

theorem cgFast_eq {N M aleph beth : ℕ} (hb : N ≠ 0 ∧ 2 ≤ beth) :
    scratchCG N M aleph beth = workWidthCG N M aleph beth := by
  unfold scratchCG; rw [if_pos hb]

theorem cgFallback_eq {N M aleph beth : ℕ} (hb : ¬ (N ≠ 0 ∧ 2 ≤ beth)) :
    scratchCG N M aleph beth = scratchG N M aleph beth := by
  unfold scratchCG; rw [if_neg hb]

def stepTCG (N M aleph beth : ℕ) : ℕ :=
  if N ≠ 0 ∧ 2 ≤ beth then pairTCG N M aleph beth else stepTP N M aleph beth

noncomputable def tCostCG (N M aleph beth : ℕ) (lamMax εQPE : ℝ) : ℕ :=
  qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE * stepTCG N M aleph beth

open Classical in
noncomputable def progCG {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchCG N M aleph beth) n) (rCat : QRegister beth n) :
    DynamicCircuit Var n :=
  if hb : N ≠ 0 ∧ 2 ≤ beth then
    haveI : NeZero N := ⟨hb.1⟩
    if hsc : (pwRe (cgFast_eq hb) rScratch).DisjointWires rCat then
      if hd : rActive.DisjointWires ((pwRe (cgFast_eq hb) rScratch).concat rCat hsc) then
        pairProgramCG v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos hb.1) rActive
          (pwRe (cgFast_eq hb) rScratch) rCat hsc hd
      else .circuit .identity
    else .circuit .identity
  else
    progP v thc aleph beth lam rActive (pwRe (cgFallback_eq hb) rScratch) rCat

theorem realizes_CG {Var : Type} [DecidableEq Var] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ)
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchCG N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (uG thc aleph beth lam)
      (progCG v thc aleph beth lam rActive rScratch rCat).compile := by
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  unfold progCG
  by_cases hb : N ≠ 0 ∧ 2 ≤ beth
  · haveI : NeZero N := ⟨hb.1⟩
    have hsc' := pwRe_disj (cgFast_eq hb) rScratch rCat hsc
    have hd' := pwRe_disj2 (cgFast_eq hb) rActive rScratch rCat hsc hdisj hsc'
    rw [dif_pos hb, dif_pos hsc', dif_pos hd']
    refine pwRe_realizes (cgFast_eq hb) rActive rScratch rCat hsc hdisj hsc' hd' _ _ ?_
    have hu : uG thc aleph beth lam =
        lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc (cData thc aleph beth lam) aleph))
          (pairSelU (cData thc aleph beth lam) beth) := by
      unfold uG; exact dif_pos hb
    rw [hu]
    refine CatKet.catalytic ?_ hd'
    obtain ⟨S, hS, hcat⟩ := pair_catKetCG (Var := Var) v beth hb.2 thc (cData thc aleph beth lam)
      aleph (pqBIC_pos hb.1) rActive (pwRe (cgFast_eq hb) rScratch) rCat hsc' hd'
    obtain rfl : S = pairSelU (cData thc aleph beth lam) beth := Subtype.ext hS
    exact hcat
  · rw [dif_neg hb]
    have hsc' := pwRe_disj (cgFallback_eq hb) rScratch rCat hsc
    have hd' := pwRe_disj2 (cgFallback_eq hb) rActive rScratch rCat hsc hdisj hsc'
    exact pwRe_realizes (cgFallback_eq hb) rActive rScratch rCat hsc hdisj hsc' hd' _ _
      (realizes_P v thc aleph beth lam rActive _ rCat hsc' hd')

theorem count_CG {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ)
    (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchCG N M aleph beth) n) (rCat : QRegister beth n) :
    (progCG v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.TOFF = 0 ∧
      (progCG v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.T ≤
        stepTCG N M aleph beth := by
  unfold progCG
  by_cases hb : N ≠ 0 ∧ 2 ≤ beth
  · haveI : NeZero N := ⟨hb.1⟩
    rw [dif_pos hb]
    unfold stepTCG
    rw [if_pos hb]
    split_ifs with hsc hd
    · exact pair_countCG v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos hb.1) rActive _
        rCat hsc hd
    · exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
        by simp [DynamicCircuit.count, Circuit.count_identity]⟩
    · exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
        by simp [DynamicCircuit.count, Circuit.count_identity]⟩
  · rw [dif_neg hb]
    unfold stepTCG
    rw [if_neg hb]
    exact count_P v thc aleph beth lam rActive _ rCat

theorem thc_correctness_CG {Var : Type} [DecidableEq Var] (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) (hη : η ≤ 2 * N) (hεSynth : 0 < εSynth) :
    ∃ (U : Unitary (2 ^ (2 * N + blockAncC N M aleph))) (Heff : Operator (2 ^ (2 * N))),
      IsQubitizedBlockEncodingUnitary (alphaCS thc aleph beth lamMax)
        (Heff - (offsetCS thc aleph beth lamMax : ℂ) • (1 : Operator (2 ^ (2 * N)))) U ∧
      AgreesOnElectronSector N η Heff (thcHamiltonian thc) εSynth ∧
      ∀ {n : ℕ}
        (rActive : QRegister (2 * N + blockAncC N M aleph) n)
        (rScratch : QRegister (scratchCG N M aleph beth) n)
        (rCat : QRegister beth n)
        (hsc : rScratch.DisjointWires rCat)
        (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)),
        RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U
          (progCG v thc aleph beth lamMax rActive rScratch rCat).compile :=
  ⟨uG thc aleph beth lamMax, thcHamiltonian thc, block_G thc hround,
    agrees_C thc η hεSynth.le,
    fun rActive rScratch rCat hsc hdisj ↦
      realizes_CG v thc aleph beth lamMax rActive rScratch rCat hsc hdisj⟩

theorem thc_t_cost_CG {Var : Type} (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth εQPE : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) {n : ℕ}
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchCG N M aleph beth) n)
    (rCat : QRegister beth n) :
    let P := progCG v thc aleph beth lamMax rActive rScratch rCat
    P.count PrimitiveGate.TOFF = 0 ∧
      qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE * P.count PrimitiveGate.T ≤
        tCostCG N M aleph beth lamMax εQPE := by
  intro P
  have hc := count_CG v thc aleph beth lamMax rActive rScratch rCat
  refine ⟨hc.1, ?_⟩
  have h1 : qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE ≤
      qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE :=
    QC14.WeightsM0.qpeWalkSteps_mono εQPE (alphaCS_pos thc aleph beth lamMax).le
      (alphaCS_le thc hround)
  unfold tCostCG
  exact Nat.mul_le_mul h1 hc.2

end QC14.AssemblyCG
