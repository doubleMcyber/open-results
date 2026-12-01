/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AssemblyP
public import THC.PairProgramW

/-! P4.7 assembly proposal. FROZEN on lead approval: widths, costs, actual program
and the four theorem signatures. Worker-defined: retained-branch realization and
count proofs. The fallback has the original H register type on its whole parameter domain. -/

@[expose] public section

namespace QC14.AssemblyW

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgramS QC14.SpatialAlias
open QC14.AssemblyC QC14.AssemblyG QC14.AssemblyP QC14.PairProgramQ QC14.PairProgramW
open scoped Matrix

variable {n : ℕ}

def scratchW (N M aleph beth : ℕ) : ℕ :=
  if N ≠ 0 ∧ 2 ≤ beth then workWidthW N M aleph beth else scratchG N M aleph beth

def stepTW (N M aleph beth : ℕ) : ℕ :=
  if N ≠ 0 ∧ 2 ≤ beth then pairTW N M aleph beth else stepTP N M aleph beth

noncomputable def tCostW (N M aleph beth : ℕ) (lamMax εQPE : ℝ) : ℕ :=
  qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE * stepTW N M aleph beth

/-- Retype a register along a width equality. -/
def pwRe {k k' : ℕ} (h : k = k') (r : QRegister k n) : QRegister k' n := h ▸ r

theorem pwW_eq {N M aleph beth : ℕ} (hb : N ≠ 0 ∧ 2 ≤ beth) :
    scratchW N M aleph beth = workWidthW N M aleph beth := by
  unfold scratchW; rw [if_pos hb]

theorem pwG_eq {N M aleph beth : ℕ} (hb : ¬ (N ≠ 0 ∧ 2 ≤ beth)) :
    scratchW N M aleph beth = scratchG N M aleph beth := by
  unfold scratchW; rw [if_neg hb]

theorem pwRe_disj {k k' b : ℕ} (h : k = k') (rS : QRegister k n) (rC : QRegister b n)
    (hsc : rS.DisjointWires rC) : (pwRe h rS).DisjointWires rC := by
  subst h; exact hsc

theorem pwRe_disj2 {k k' b ka : ℕ} (h : k = k') (rA : QRegister ka n) (rS : QRegister k n)
    (rC : QRegister b n) (hsc : rS.DisjointWires rC) (hdisj : rA.DisjointWires (rS.concat rC hsc))
    (hsc' : (pwRe h rS).DisjointWires rC) : rA.DisjointWires ((pwRe h rS).concat rC hsc') := by
  subst h; exact hdisj

theorem pwRe_realizes {Var : Type} [DecidableEq Var] {k k' b ka : ℕ} (h : k = k') (rA : QRegister ka n)
    (rS : QRegister k n) (rC : QRegister b n) (hsc : rS.DisjointWires rC)
    (hdisj : rA.DisjointWires (rS.concat rC hsc)) (hsc' : (pwRe h rS).DisjointWires rC)
    (hdisj' : rA.DisjointWires ((pwRe h rS).concat rC hsc')) (U : Unitary (2 ^ ka))
    (P : QProg Var (2 ^ n))
    (hR : RealizesCatalyticSubroutine rA (pwRe h rS) rC hsc' hdisj' U P) :
    RealizesCatalyticSubroutine rA rS rC hsc hdisj U P := by
  subst h; exact hR

open Classical in
noncomputable def progW {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchW N M aleph beth) n) (rCat : QRegister beth n) :
    DynamicCircuit Var n :=
  if hb : N ≠ 0 ∧ 2 ≤ beth then
    haveI : NeZero N := ⟨hb.1⟩
    if hsc : (pwRe (pwW_eq hb) rScratch).DisjointWires rCat then
      if hd : rActive.DisjointWires ((pwRe (pwW_eq hb) rScratch).concat rCat hsc) then
        pairProgramW v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos hb.1) rActive
          (pwRe (pwW_eq hb) rScratch) rCat hsc hd
      else .circuit .identity
    else .circuit .identity
  else
    progP v thc aleph beth lam rActive (pwRe (pwG_eq hb) rScratch) rCat

theorem realizes_W {Var : Type} [DecidableEq Var] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ)
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchW N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (uG thc aleph beth lam)
      (progW v thc aleph beth lam rActive rScratch rCat).compile := by
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  unfold progW
  by_cases hb : N ≠ 0 ∧ 2 ≤ beth
  · haveI : NeZero N := ⟨hb.1⟩
    have hsc' := pwRe_disj (pwW_eq hb) rScratch rCat hsc
    have hd' := pwRe_disj2 (pwW_eq hb) rActive rScratch rCat hsc hdisj hsc'
    rw [dif_pos hb, dif_pos hsc', dif_pos hd']
    refine pwRe_realizes (pwW_eq hb) rActive rScratch rCat hsc hdisj hsc' hd' _ _ ?_
    have hu : uG thc aleph beth lam =
        lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc (cData thc aleph beth lam) aleph))
          (pairSelU (cData thc aleph beth lam) beth) := by
      unfold uG; exact dif_pos hb
    rw [hu]
    refine CatKet.catalytic ?_ hd'
    obtain ⟨S, hS, hcat⟩ := pair_catKetW (Var := Var) v beth hb.2 thc (cData thc aleph beth lam)
      aleph (pqBIC_pos hb.1) rActive (pwRe (pwW_eq hb) rScratch) rCat hsc' hd'
    obtain rfl : S = pairSelU (cData thc aleph beth lam) beth := Subtype.ext hS
    exact hcat
  · rw [dif_neg hb]
    have hsc' := pwRe_disj (pwG_eq hb) rScratch rCat hsc
    have hd' := pwRe_disj2 (pwG_eq hb) rActive rScratch rCat hsc hdisj hsc'
    exact pwRe_realizes (pwG_eq hb) rActive rScratch rCat hsc hdisj hsc' hd' _ _
      (realizes_P v thc aleph beth lam rActive _ rCat hsc' hd')

theorem count_W {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ)
    (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchW N M aleph beth) n) (rCat : QRegister beth n) :
    (progW v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.TOFF = 0 ∧
      (progW v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.T ≤
        stepTW N M aleph beth := by
  unfold progW
  by_cases hb : N ≠ 0 ∧ 2 ≤ beth
  · haveI : NeZero N := ⟨hb.1⟩
    rw [dif_pos hb]
    unfold stepTW
    rw [if_pos hb]
    split_ifs with hsc hd
    · exact pair_countW v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos hb.1) rActive _
        rCat hsc hd
    · exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
        by simp [DynamicCircuit.count, Circuit.count_identity]⟩
    · exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
        by simp [DynamicCircuit.count, Circuit.count_identity]⟩
  · rw [dif_neg hb]
    unfold stepTW
    rw [if_neg hb]
    exact count_P v thc aleph beth lam rActive _ rCat

theorem thc_correctness_W {Var : Type} [DecidableEq Var] (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) (hη : η ≤ 2 * N) (hεSynth : 0 < εSynth) :
    ∃ (U : Unitary (2 ^ (2 * N + blockAncC N M aleph))) (Heff : Operator (2 ^ (2 * N))),
      IsQubitizedBlockEncodingUnitary (alphaCS thc aleph beth lamMax)
        (Heff - (offsetCS thc aleph beth lamMax : ℂ) • (1 : Operator (2 ^ (2 * N)))) U ∧
      AgreesOnElectronSector N η Heff (thcHamiltonian thc) εSynth ∧
      ∀ {n : ℕ}
        (rActive : QRegister (2 * N + blockAncC N M aleph) n)
        (rScratch : QRegister (scratchW N M aleph beth) n)
        (rCat : QRegister beth n)
        (hsc : rScratch.DisjointWires rCat)
        (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)),
        RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U
          (progW v thc aleph beth lamMax rActive rScratch rCat).compile :=
  ⟨uG thc aleph beth lamMax, thcHamiltonian thc, block_G thc hround,
    agrees_C thc η hεSynth.le,
    fun rActive rScratch rCat hsc hdisj ↦
      realizes_W v thc aleph beth lamMax rActive rScratch rCat hsc hdisj⟩

theorem thc_t_cost_W {Var : Type} (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth εQPE : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) {n : ℕ}
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchW N M aleph beth) n)
    (rCat : QRegister beth n) :
    let P := progW v thc aleph beth lamMax rActive rScratch rCat
    P.count PrimitiveGate.TOFF = 0 ∧
      qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE * P.count PrimitiveGate.T ≤
        tCostW N M aleph beth lamMax εQPE := by
  intro P
  have hc := count_W v thc aleph beth lamMax rActive rScratch rCat
  refine ⟨hc.1, ?_⟩
  have h1 : qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE ≤
      qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE :=
    QC14.WeightsM0.qpeWalkSteps_mono εQPE (alphaCS_pos thc aleph beth lamMax).le
      (alphaCS_le thc hround)
  unfold tCostW
  exact Nat.mul_le_mul h1 hc.2

end QC14.AssemblyW
