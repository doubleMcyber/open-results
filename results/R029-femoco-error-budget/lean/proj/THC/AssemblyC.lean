/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AliasProgram
public import THC.PairProgramQ
public import THC.AssemblyB
public import THC.TwoBodyAlgebra

/-!
# General-`M` assembly (QC14 milestone C, C7)

Lane definitions for the THC spec holes for every `M`:

* index width `bP = 2 bIC + 2` (`A ++ B ++ z ++ o`), garbage width `gP = bP + muC` (`= gC`);
* block ancillas `bP + gP`; scratch `ancP + selQScr N bIC beth` (the PREPARE chain, then the
  scratch of the lookup SELECT `SelectQ.selectQ`); catalyst `beth`;
* `α = alphaC`, offset `offsetC` (C3), `U = Q† S Q` (C4 `lcuQ`) for C5's pair PREPARE `Q` and
  C4's pair SELECT `S`; the program is `PairProgramQ.pairProgramQ` (E1.3d) for `2 ≤ beth`, else
  `AliasProgram.pairProgramA` (the SELECT of C1, on part of the same scratch);
* `Heff = thcHamiltonian thc` exactly (error 0).

`N = 0`: `chi_norm` forces `M = 0`, `thcHamiltonian thc = 0`, and `U = 1` with `α = 1`,
offset `-1` and the empty program.

The `T` count per walk step is `2 prepTA + 2 (16 (N − 1)(beth − 1) + 16 N + 8 · 2^bIC)` for
`2 ≤ beth` (else `2 prepTA + 2 · 2(N+M)(16(N-1)(beth-1) + 8 bIC)`),
and `α ≤ max 1 (κ lamMax)` with the data-independent `κ = 2^gC / (4 d 2^aleph)` bounds the walk
steps.
-/

@[expose] public section

namespace QC14.AssemblyC

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows QC14.SelectL QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgram QC14.AliasProgram QC14.TwoBodyAlgebra
open QC14.PairProgramQ QC14.SelectQ
open QC14.WeightsM0 (qpeWalkSteps_mono)
open scoped Matrix

variable {n : ℕ}

/-! ## Sizes -/

/-- Block-encoding ancillas `bP + gP`. -/
abbrev blockAncC (N M aleph : ℕ) : ℕ := bP N M + gP N M aleph
/-- Scratch: the chain register (`ancP = max (bP + gP + 1) (aliasAnc bP gP sA)`) then the
SELECT scratch (`selQScr N bIC beth`). -/
abbrev scratchC (N M aleph beth : ℕ) : ℕ := scratchQ N M aleph beth

theorem scratchC_kick (N M aleph beth : ℕ) : ancP N M aleph + 2 * beth ≤ scratchC N M aleph beth := by
  unfold scratchC scratchQ selQScr; omega

/-! ## Data -/

/-- The block-encoding unitary (`1` when `N = 0`). -/
noncomputable def uC {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ) :
    Unitary (2 ^ (2 * N + blockAncC N M aleph)) :=
  if h : N = 0 then 1 else
    haveI : NeZero N := ⟨h⟩
    lcuQ N (bP N M) (gP N M aleph) (pairPrepU thc (cData thc aleph beth lam) aleph)
      (pairSelU (cData thc aleph beth lam) beth)

/-- Normalization. -/
noncomputable def alphaCS {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ) :
    ℝ :=
  if N = 0 then 1 else alphaC thc (cData thc aleph beth lam) aleph

/-- Identity offset. -/
noncomputable def offsetCS {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ) :
    ℝ :=
  if N = 0 then -1 else offsetC thc (cData thc aleph beth lam) aleph

open Classical in
/-- The program (the identity if `N = 0` or the registers overlap; the spec's hypotheses exclude
the overlap). -/
noncomputable def progC {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchC N M aleph beth) n) (rCat : QRegister beth n) :
    DynamicCircuit Var n :=
  if h : N ≠ 0 ∧ ∃ hsc : rScratch.DisjointWires rCat,
      rActive.DisjointWires (rScratch.concat rCat hsc) then
    if 2 ≤ beth then
      pairProgramQ v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos h.1) rActive rScratch
        rCat h.2.1 h.2.2
    else
      pairProgramA v beth thc (cData thc aleph beth lam) aleph rActive
        (rScratch.slice 0 (ancP N M aleph) (pqAnc_le N M aleph beth))
        (rScratch.slice (ancP N M aleph) (2 * beth) (scratchC_kick N M aleph beth)) rCat
        (fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rActive rScratch rCat h.2.1 h.2.2).2 i _)
        (QRegister.disjoint_comm.mp (disjoint_cat rActive rScratch rCat h.2.1 h.2.2).1)
  else .circuit .identity

/-- Per-step `T` count. -/
def stepTC (N M aleph beth : ℕ) : ℕ :=
  2 * (16 * 2 ^ sA N M + 32 * (gP N M aleph - sA N M + 1) + 16 * bP N M + 8 * bIC N M) +
    if 2 ≤ beth then 2 * (16 * (N - 1) * (beth - 1) + 16 * N + 8 * 2 ^ bIC N M)
    else 2 * (2 * (N + M) * (16 * (N - 1) * (beth - 1) + 8 * bIC N M))

/-- Data-independent factor in `α ≤ max 1 (κ lam)`. -/
noncomputable def kappaC (N M aleph : ℕ) : ℝ :=
  (2 : ℝ) ^ gC N M aleph / (4 * (dC N M : ℝ) * 2 ^ aleph)

/-- Total `T` cost: walk steps at the bound `max 1 (κ lamMax)` on `α`. -/
noncomputable def tCostC (N M aleph beth : ℕ) (lamMax εQPE : ℝ) : ℕ :=
  qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE * stepTC N M aleph beth

/-! ## `N = 0` -/

/-- With no orbitals there are no leaves (`chi_norm`). -/
theorem M_eq_zero_of_N0 {M : ℕ} (thc : THCFactorization 0 M) : M = 0 := by
  by_contra h
  have := thc.chi_norm ⟨0, Nat.pos_of_ne_zero h⟩
  simp at this

theorem thcHamiltonian_N0 {M : ℕ} (thc : THCFactorization 0 M) : thcHamiltonian thc = 0 := by
  obtain rfl := M_eq_zero_of_N0 thc
  unfold thcHamiltonian oneBodyHamiltonian
  simp

/-! ## Ingredients -/

theorem alphaCS_pos {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ) :
    0 < alphaCS thc aleph beth lam := by
  unfold alphaCS
  split_ifs
  · exact one_pos
  · exact alphaC_pos _ _ _

theorem alphaCS_le {N M : ℕ} (thc : THCFactorization N M) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) :
    alphaCS thc aleph beth lam ≤ max 1 (kappaC N M aleph * lam) := by
  unfold alphaCS
  split_ifs
  · exact le_max_left _ _
  · have h := alphaC_le (cData_facts thc hround)
    unfold kappaC
    exact h

theorem block_C {N M : ℕ} (thc : THCFactorization N M) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) :
    IsQubitizedBlockEncodingUnitary (alphaCS thc aleph beth lam)
      (thcHamiltonian thc - (offsetCS thc aleph beth lam : ℂ) • (1 : Operator (2 ^ (2 * N))))
      (uC thc aleph beth lam) := by
  by_cases hN : N = 0
  · have key : ∀ (m : ℕ) (A : Operator (2 ^ (2 * N))), A = 1 →
        IsQubitizedBlockEncodingUnitary (m := m) 1 A (1 : Unitary (2 ^ (2 * N + m))) := by
      intro m A hA
      subst hA
      refine ⟨one_pos, ?_, ?_⟩
      · simp
      · simp [QRegister.embedMatrix_one]
    have ha : alphaCS thc aleph beth lam = 1 := by unfold alphaCS; exact if_pos hN
    have ho : offsetCS thc aleph beth lam = -1 := by unfold offsetCS; exact if_pos hN
    have hu : uC thc aleph beth lam = 1 := by unfold uC; exact dif_pos hN
    have hH : thcHamiltonian thc - ((offsetCS thc aleph beth lam : ℝ) : ℂ) •
        (1 : Operator (2 ^ (2 * N))) = 1 := by
      subst hN
      rw [thcHamiltonian_N0 thc, ho]
      simp
    rw [ha, hu]
    exact key _ _ hH
  · haveI : NeZero N := ⟨hN⟩
    have ha : alphaCS thc aleph beth lam = alphaC thc (cData thc aleph beth lam) aleph := by
      unfold alphaCS; exact if_neg hN
    have ho : offsetCS thc aleph beth lam = offsetC thc (cData thc aleph beth lam) aleph := by
      unfold offsetCS; exact if_neg hN
    have hu : uC thc aleph beth lam =
        lcuQ N (bP N M) (gP N M aleph) (pairPrepU thc (cData thc aleph beth lam) aleph)
          (pairSelU (cData thc aleph beth lam) beth) := by
      unfold uC; exact dif_neg hN
    have hD := cData_facts thc hround
    rw [ha, ho, hu]
    refine ⟨alphaC_pos _ _ _, pair_herm thc _ aleph beth, ?_⟩
    have key := pair_block hD
    rw [QRegister.embedMatrix_smul, Matrix.mul_smul, Matrix.smul_mul] at key
    exact key

open scoped Matrix.Norms.L2Operator in
theorem agrees_C {N M : ℕ} (thc : THCFactorization N M) (η : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    AgreesOnElectronSector N η (thcHamiltonian thc) (thcHamiltonian thc) ε := by
  refine ⟨thcHamiltonian_comm_sector thc η, ?_⟩
  first
    | (simp only [sub_self, mul_zero, zero_mul, norm_zero]; exact hε)
    | simpa using hε

theorem realizes_C {Var : Type} [DecidableEq Var] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (aleph beth : ℕ) (lam : ℝ)
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchC N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (uC thc aleph beth lam)
      (progC v thc aleph beth lam rActive rScratch rCat).compile := by
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  have hd : ∀ i j, rActive i ≠ rScratch j := fun i j ↦ (disj_of_concat_left hdisj).ne i j
  have hcD : rCat.DisjointWires rActive :=
    QRegister.disjoint_comm.mp (disjoint_cat rActive rScratch rCat hsc hdisj).1
  by_cases hN : N = 0
  · have hu : uC thc aleph beth lam = 1 := by unfold uC; exact dif_pos hN
    have hp : progC v thc aleph beth lam rActive rScratch rCat = .circuit .identity := by
      unfold progC
      exact dif_neg fun h' ↦ h'.1 hN
    rw [hu, hp]
    exact CatKet.catalytic (catKet_circuit_ket (Var := Var) rActive rScratch rCat hsc
      Circuit.identity 1 (fun β _ ↦ by simp)) hdisj
  haveI : NeZero N := ⟨hN⟩
  have hc : N ≠ 0 ∧ ∃ hsc : rScratch.DisjointWires rCat,
      rActive.DisjointWires (rScratch.concat rCat hsc) := ⟨hN, hsc, hdisj⟩
  have hu : uC thc aleph beth lam =
      lcuQ N (bP N M) (gP N M aleph) (pairPrepU thc (cData thc aleph beth lam) aleph)
        (pairSelU (cData thc aleph beth lam) beth) := by
    unfold uC; exact dif_neg hN
  unfold progC
  rw [dif_pos hc, hu]
  refine CatKet.catalytic ?_ hdisj
  by_cases hb : 2 ≤ beth
  · rw [if_pos hb]
    obtain ⟨S, hS, hcat⟩ := pair_catKetQ (Var := Var) v beth hb thc (cData thc aleph beth lam)
      aleph (pqBIC_pos hN) rActive rScratch rCat hsc hdisj
    obtain rfl : S = pairSelU (cData thc aleph beth lam) beth := Subtype.ext hS
    exact hcat
  · rw [if_neg hb]
    have h1 := pqAnc_le N M aleph beth
    have h2 := scratchC_kick N M aleph beth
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
          (fun i ↦ ⟨Fin.natAdd (scratchC N M aleph beth) i, by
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

theorem count_C {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M) (aleph beth : ℕ)
    (lam : ℝ) (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchC N M aleph beth) n) (rCat : QRegister beth n) :
    (progC v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.TOFF = 0 ∧
      (progC v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.T ≤
        stepTC N M aleph beth := by
  unfold progC
  split_ifs with h hb
  · haveI : NeZero N := ⟨h.1⟩
    have hc := pair_countQ v beth thc (cData thc aleph beth lam) aleph (pqBIC_pos h.1) rActive
      rScratch rCat h.2.1 h.2.2
    unfold stepTC
    rw [if_pos hb]
    exact hc
  · haveI : NeZero N := ⟨h.1⟩
    have hc := pair_countA v beth thc (cData thc aleph beth lam) aleph rActive
      (rScratch.slice 0 (ancP N M aleph) (pqAnc_le N M aleph beth))
      (rScratch.slice (ancP N M aleph) (2 * beth) (scratchC_kick N M aleph beth)) rCat
      (fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rActive rScratch rCat h.2.1 h.2.2).2 i _)
      (QRegister.disjoint_comm.mp (disjoint_cat rActive rScratch rCat h.2.1 h.2.2).1)
    unfold stepTC
    rw [if_neg hb]
    exact hc
  · exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
      by simp [DynamicCircuit.count, Circuit.count_identity]⟩

/-! ## The spec theorems for every `M`, against the lane definitions -/

theorem thc_correctness_C {Var : Type} [DecidableEq Var] (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) (hη : η ≤ 2 * N) (hεSynth : 0 < εSynth) :
    ∃ (U : Unitary (2 ^ (2 * N + blockAncC N M aleph))) (Heff : Operator (2 ^ (2 * N))),
      IsQubitizedBlockEncodingUnitary (alphaCS thc aleph beth lamMax)
        (Heff - (offsetCS thc aleph beth lamMax : ℂ) • (1 : Operator (2 ^ (2 * N)))) U ∧
      AgreesOnElectronSector N η Heff (thcHamiltonian thc) εSynth ∧
      ∀ {n : ℕ}
        (rActive : QRegister (2 * N + blockAncC N M aleph) n)
        (rScratch : QRegister (scratchC N M aleph beth) n)
        (rCat : QRegister beth n)
        (hsc : rScratch.DisjointWires rCat)
        (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)),
        RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U
          (progC v thc aleph beth lamMax rActive rScratch rCat).compile :=
  ⟨uC thc aleph beth lamMax, thcHamiltonian thc, block_C thc hround,
    agrees_C thc η hεSynth.le,
    fun rActive rScratch rCat hsc hdisj ↦
      realizes_C v thc aleph beth lamMax rActive rScratch rCat hsc hdisj⟩

theorem thc_t_cost_C {Var : Type} (v : Var)
    {N M : ℕ} (thc : THCFactorization N M) (η aleph beth : ℕ) (lamMax εSynth εQPE : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) {n : ℕ}
    (rActive : QRegister (2 * N + blockAncC N M aleph) n)
    (rScratch : QRegister (scratchC N M aleph beth) n)
    (rCat : QRegister beth n) :
    let P := progC v thc aleph beth lamMax rActive rScratch rCat
    P.count PrimitiveGate.TOFF = 0 ∧
      qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE * P.count PrimitiveGate.T ≤
        tCostC N M aleph beth lamMax εQPE := by
  intro P
  have hc := count_C v thc aleph beth lamMax rActive rScratch rCat
  refine ⟨hc.1, ?_⟩
  have h1 : qpeWalkSteps (alphaCS thc aleph beth lamMax) εQPE ≤
      qpeWalkSteps (max 1 (kappaC N M aleph * lamMax)) εQPE :=
    qpeWalkSteps_mono εQPE (alphaCS_pos thc aleph beth lamMax).le (alphaCS_le thc hround)
  unfold tCostC
  exact Nat.mul_le_mul h1 hc.2

end QC14.AssemblyC
