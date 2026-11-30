/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AssemblyH
public import THC.PairProgramP

/-! P4.7a assembly (2026-11-26): `AssemblyH` with `pairProgramP`. FROZEN: everything except proofs; `progP`
is part of the frozen skeleton. -/

@[expose] public section

namespace QC14.AssemblyP

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgramS QC14.SpatialAlias QC14.AssemblyC QC14.AssemblyG
open QC14.PairProgramP QC14.PairProgramQ
open scoped Matrix

variable {n : ℕ}

def stepTP (N M aleph beth : ℕ) : ℕ :=
  if 2 ≤ beth then pairTP N M aleph beth else stepTG N M aleph beth

noncomputable def tCostP (N M aleph beth : ℕ) (lamMax εQPE : ℝ) : ℕ :=
  qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE * stepTP N M aleph beth

open Classical in
noncomputable def progP {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchG N M aleph beth) n) (rCat : QRegister beth n) :
    DynamicCircuit Var n :=
  if h : N ≠ 0 ∧ ∃ hsc : rScratch.DisjointWires rCat,
      rActive.DisjointWires (rScratch.concat rCat hsc) then
    haveI : NeZero N := ⟨h.1⟩
    if 2 ≤ beth then
      pairProgramP v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos h.1) rActive rScratch
        rCat h.2.1 h.2.2
    else
      progG v thc aleph beth lam rActive rScratch rCat
  else .circuit .identity

theorem realizes_P {Var : Type} [DecidableEq Var] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ)
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchG N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (uG thc aleph beth lam)
      (progP v thc aleph beth lam rActive rScratch rCat).compile := by
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  by_cases hN : N = 0
  · have hp : progP v thc aleph beth lam rActive rScratch rCat =
        progG v thc aleph beth lam rActive rScratch rCat := by
      have hn : ¬ (N ≠ 0 ∧ ∃ hsc : rScratch.DisjointWires rCat,
          rActive.DisjointWires (rScratch.concat rCat hsc)) := fun h ↦ h.1 hN
      unfold progP progG
      simp only [dif_neg hn]
    rw [hp]
    exact realizes_G v thc aleph beth lam rActive rScratch rCat hsc hdisj
  haveI : NeZero N := ⟨hN⟩
  have hc : N ≠ 0 ∧ ∃ hsc : rScratch.DisjointWires rCat,
      rActive.DisjointWires (rScratch.concat rCat hsc) := ⟨hN, hsc, hdisj⟩
  unfold progP
  rw [dif_pos hc]
  by_cases hb : 2 ≤ beth
  · have hu : uG thc aleph beth lam =
        lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc (cData thc aleph beth lam) aleph))
          (pairSelU (cData thc aleph beth lam) beth) := by
      unfold uG; exact dif_pos ⟨hN, hb⟩
    rw [if_pos hb, hu]
    refine CatKet.catalytic ?_ hdisj
    obtain ⟨S, hS, hcat⟩ := pair_catKetP (Var := Var) v beth hb thc (cData thc aleph beth lam)
      aleph (pqBIC_pos hN) rActive rScratch rCat hsc hdisj
    obtain rfl : S = pairSelU (cData thc aleph beth lam) beth := Subtype.ext hS
    exact hcat
  · rw [if_neg hb]
    exact realizes_G v thc aleph beth lam rActive rScratch rCat hsc hdisj

theorem count_P {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ)
    (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchG N M aleph beth) n) (rCat : QRegister beth n) :
    (progP v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.TOFF = 0 ∧
      (progP v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.T ≤
        stepTP N M aleph beth := by
  unfold progP
  split_ifs with h hb
  · haveI : NeZero N := ⟨h.1⟩
    have hc := pair_countP v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos h.1) rActive
      rScratch rCat h.2.1 h.2.2
    unfold stepTP
    rw [if_pos hb]
    exact hc
  · have hc := count_G v thc aleph beth lam rActive rScratch rCat
    unfold stepTP
    rw [if_neg hb]
    exact hc
  · exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
      by simp [DynamicCircuit.count, Circuit.count_identity]⟩

theorem thc_correctness_P {Var : Type} [DecidableEq Var] (v : Var)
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
          (progP v thc aleph beth lamMax rActive rScratch rCat).compile :=
  ⟨uG thc aleph beth lamMax, thcHamiltonian thc, block_G thc hround,
    agrees_C thc η hεSynth.le,
    fun rActive rScratch rCat hsc hdisj ↦
      realizes_P v thc aleph beth lamMax rActive rScratch rCat hsc hdisj⟩

theorem thc_t_cost_P {Var : Type} (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth εQPE : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) {n : ℕ}
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchG N M aleph beth) n)
    (rCat : QRegister beth n) :
    let P := progP v thc aleph beth lamMax rActive rScratch rCat
    P.count PrimitiveGate.TOFF = 0 ∧
      qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE * P.count PrimitiveGate.T ≤
        tCostP N M aleph beth lamMax εQPE := by
  intro P
  have hc := count_P v thc aleph beth lamMax rActive rScratch rCat
  refine ⟨hc.1, ?_⟩
  have h1 : qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE ≤
      qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE :=
    QC14.WeightsM0.qpeWalkSteps_mono εQPE (alphaCS_pos thc aleph beth lamMax).le
      (alphaCS_le thc hround)
  unfold tCostP
  exact Nat.mul_le_mul h1 hc.2

end QC14.AssemblyP
