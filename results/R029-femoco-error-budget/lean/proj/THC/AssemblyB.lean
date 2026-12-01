/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.BlockLCU
public import THC.WeightsM0
public import THC.M0Assembly

/-!
# Exact `M = 0` assembly from orbital reflections (QC14 milestone B, B6)

Lane definitions for the THC spec holes at `M = 0`, built from the rounded factorization
(`IsRounded`) instead of phase one's Pauli rows:

* index width `b = idxW N`, garbage width `g = idxW N + muW N aleph` (`= gW N aleph`);
* block ancillas `b + g`; scratch `(b + g + 1) + 2 beth` (PREPARE/SELECT chain, then the
  Givens kick scratch); catalyst `beth` (phase-gradient state);
* `α = alphaD`, offset `offsetD` (B1), `U = A† S A` (B5) for the fibre function `pickF` of the
  integer row weights (B1) and SELECT over the `2N` orbital-reflection rows (B4);
* `Heff = thcHamiltonian thc` exactly (error 0).

The `T` count per walk step is `2 (8 g 2^g) + 2N (16 (N-1)(beth-1) + 8 b)`, and
`α ≤ max 1 (2 lamMax)` gives a data-independent bound on the walk steps.
-/

@[expose] public section

namespace QC14.AssemblyB

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows QC14.BlockLCU
open QC14.WeightsM0
open scoped Matrix

variable {n : ℕ}

/-! ## Sizes -/

/-- Garbage width `g = idxW + muW`. -/
abbrev garbB (N aleph : ℕ) : ℕ := idxW N + muW N aleph
/-- Block-encoding ancillas `b + g`. -/
abbrev blockAncB (N aleph : ℕ) : ℕ := idxW N + garbB N aleph
/-- Scratch: the chain register (`b + g + 1`) then the kick scratch (`2 beth`). -/
abbrev scratchB (N aleph beth : ℕ) : ℕ := (blockAncB N aleph + 1) + 2 * beth

theorem rows_le_idx (N : ℕ) : 2 * N ≤ 2 ^ idxW N := by
  have := rows_le_pow_idx N
  first
    | omega
    | exact le_trans (Nat.le_succ _) this

/-! ## Data -/

/-- Sign bits: `s ℓ = true` iff `t ℓ ≥ 0`, so `(-1)^{s ℓ} = -rowSign ℓ`. -/
noncomputable def signB {N : ℕ} (D : M0Data N) : Fin N → Bool := fun ℓ ↦ decide (0 ≤ D.t ℓ)

/-- Fibre function of the integer row weights. -/
noncomputable def fB {N : ℕ} (D : M0Data N) (aleph : ℕ) : Fin (2 ^ garbB N aleph) → Fin (2 ^ idxW N) :=
  PrepareImpl.pickF (idxW N) (2 * N + 1) (muW N aleph) (natW (rowWeight D aleph))

/-- The SELECT unitary. -/
noncomputable def selB {N : ℕ} (D : M0Data N) (aleph beth : ℕ) : Unitary (2 ^ (2 * N + idxW N)) :=
  ⟨selectOp N (idxW N) beth D.k (signB D) (rows_le_idx N),
    selectOp_mem N (idxW N) beth D.k (signB D) (rows_le_idx N)⟩

/-- The block-encoding unitary. -/
noncomputable def uB {N : ℕ} (thc : THCFactorization N 0) (aleph beth : ℕ) (lam : ℝ) :
    Unitary (2 ^ (2 * N + blockAncB N aleph)) :=
  lcuU N (idxW N) (garbB N aleph) (fB (m0Data thc aleph beth lam) aleph)
    (selB (m0Data thc aleph beth lam) aleph beth)

/-- Normalization. -/
noncomputable def alphaB {N : ℕ} (thc : THCFactorization N 0) (aleph beth : ℕ) (lam : ℝ) : ℝ :=
  alphaD (m0Data thc aleph beth lam) aleph

/-- Identity offset. -/
noncomputable def offsetB {N : ℕ} (thc : THCFactorization N 0) (aleph beth : ℕ) (lam : ℝ) : ℝ :=
  offsetD (m0Data thc aleph beth lam) aleph

open Classical in
/-- The program (the identity if the registers overlap, which the spec's hypotheses exclude). -/
noncomputable def progB {Var : Type} (v : Var) {N : ℕ} (thc : THCFactorization N 0)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncB N aleph) n)
    (rScratch : QRegister (scratchB N aleph beth) n) (rCat : QRegister beth n) :
    DynamicCircuit Var n :=
  if h : (∀ i j, rActive i ≠ rScratch j) ∧ rCat.DisjointWires rActive then
    lcuProgram v beth (fB (m0Data thc aleph beth lam) aleph) (m0Data thc aleph beth lam).k
      (signB (m0Data thc aleph beth lam)) rActive
      (rScratch.slice 0 (blockAncB N aleph + 1) (by unfold scratchB; omega))
      (rScratch.slice (blockAncB N aleph + 1) (2 * beth) le_rfl) rCat
      (fun i j ↦ h.1 _ _) h.2
  else .circuit .identity

/-- Per-step `T` count. -/
def stepTB (N aleph beth : ℕ) : ℕ :=
  2 * (8 * garbB N aleph * 2 ^ garbB N aleph) + 2 * N * (16 * (N - 1) * (beth - 1) + 8 * idxW N)

/-- Total `T` cost: walk steps at the data-independent bound `max 1 (2 lamMax)` on `α`. -/
noncomputable def tCostB (N aleph beth : ℕ) (lamMax εQPE : ℝ) : ℕ :=
  qpeWalkSteps (max 1 (2 * lamMax)) εQPE * stepTB N aleph beth

/-! ## Ingredients -/

/-- Sum over a prefix of a `Fin` index set (copy of the private helper in `SelectRows`). -/
private theorem sum_fin_extend' {M : Type*} [AddCommMonoid M] {a b : ℕ} (h : a ≤ b)
    (f : Fin a → M) (g : Fin b → M) (hg : ∀ j : Fin b, a ≤ j.val → g j = 0)
    (hfg : ∀ i : Fin a, f i = g (Fin.castLE h i)) : ∑ i, f i = ∑ j, g j := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE h)))
    (fun j _ hj ↦ hg j (by
      by_contra hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.val, by omega⟩, Finset.mem_univ _,
        Fin.ext (by first | rfl | simp)⟩))),
    Finset.sum_image (fun x _ y _ hxy ↦ Fin.castLE_injective h hxy)]
  exact Finset.sum_congr rfl fun i _ ↦ hfg i

private theorem sign_eq {N : ℕ} (D : M0Data N) (ℓ : Fin N) :
    (if signB D ℓ then (-1 : ℂ) else 1) = ((-rowSign D ℓ : ℝ) : ℂ) := by
  unfold signB rowSign
  by_cases h : D.t ℓ < 0
  · have h' : ¬ (0 ≤ D.t ℓ) := not_le.mpr h
    first
      | (simp [h, h']; done)
      | (split_ifs <;> simp_all)
  · have h' : 0 ≤ D.t ℓ := not_lt.mp h
    first
      | (simp [h, h']; done)
      | (split_ifs <;> simp_all)

private theorem rowOp_eq_selW {N : ℕ} (D : M0Data N) (beth : ℕ) (r : Fin (2 * N + 1)) :
    rowOp D beth r =
      selW beth (idxW N) D.k (signB D) (Fin.castLE (rows_le_pow_idx N) r) := by
  unfold rowOp selW
  by_cases h : r.val < 2 * N
  · have h' : (Fin.castLE (rows_le_pow_idx N) r).val < 2 * N := h
    rw [dif_pos h, dif_pos h']
    rw [← sign_eq D ⟨r.val / 2, by omega⟩] <;> rfl
  · have h' : ¬ (Fin.castLE (rows_le_pow_idx N) r).val < 2 * N := h
    rw [dif_neg h, dif_neg h']

private theorem concat_slices_ex {n a k : ℕ} (r : QRegister (a + k) n)
    (hAK : (r.slice 0 a (by omega)).DisjointWires (r.slice a k le_rfl)) (i : Fin (a + k)) :
    ∃ i' : Fin (a + k),
      ((r.slice 0 a (by omega)).concat (r.slice a k le_rfl) hAK) i = r i' := by
  induction i using Fin.addCases with
  | left x =>
    refine ⟨⟨0 + x.val, by omega⟩, ?_⟩
    rw [QRegister.concat_apply_left] <;> rfl
  | right x =>
    refine ⟨⟨a + x.val, by omega⟩, ?_⟩
    rw [QRegister.concat_apply_right] <;> rfl

/-- Exact index probabilities: `rowWeight / 2^gW` on the `2N + 1` rows, `0` beyond. -/
theorem fibre_fB {N : ℕ} {thc : THCFactorization N 0} {aleph beth : ℕ} {lam : ℝ}
    {D : M0Data N} (hD : M0Facts thc aleph beth lam D.t D.k D.j) (j : Fin (2 ^ idxW N)) :
    (((univ.filter fun σ ↦ fB D aleph σ = j).card : ℝ) / 2 ^ garbB N aleph) =
      if hj : j.val < 2 * N + 1 then (rowWeight D aleph ⟨j.val, hj⟩ : ℝ) / 2 ^ gW N aleph
      else 0 := by
  have hk : ∑ r, rowWeight D aleph r = 2 ^ (idxW N + muW N aleph) := sum_rowWeight hD
  have hg : (2 : ℝ) ^ garbB N aleph = 2 ^ gW N aleph := by
    show (2 : ℝ) ^ (idxW N + muW N aleph) = 2 ^ gW N aleph
    rw [idxW_add_muW]
  split_ifs with hj
  · have hc : (univ.filter fun σ : Fin (2 ^ garbB N aleph) ↦ fB D aleph σ = j).card =
        rowWeight D aleph ⟨j.val, hj⟩ :=
      fibre_card_natW (b := idxW N) (μ := muW N aleph) (rows_le_pow_idx N) (rowWeight D aleph)
        hk j hj
    rw [hc, hg]
  · have hc : (univ.filter fun σ : Fin (2 ^ garbB N aleph) ↦ fB D aleph σ = j).card = 0 :=
      fibre_card_natW_ge (b := idxW N) (μ := muW N aleph) (rows_le_pow_idx N)
        (rowWeight D aleph) hk j (not_lt.mp hj)
    rw [hc]
    simp

/-- The B5 block sum is the B1 row sum. -/
theorem blockSum_selW {N : ℕ} {thc : THCFactorization N 0} {aleph beth : ℕ} {lam : ℝ}
    {D : M0Data N} (hD : M0Facts thc aleph beth lam D.t D.k D.j) :
    ∑ j : Fin (2 ^ idxW N), ((((univ.filter fun σ ↦ fB D aleph σ = j).card : ℝ) /
        2 ^ garbB N aleph : ℝ) : ℂ) • selW beth (idxW N) D.k (signB D) j =
      ((alphaD D aleph)⁻¹ : ℂ) • (oneBodyHamiltonian thc.h1eMod - (offsetD D aleph : ℂ) • 1) := by
  refine Eq.trans ?_ (blockSum_eq hD)
  have hle : 2 * N + 1 ≤ 2 ^ idxW N := rows_le_pow_idx N
  calc _ = ∑ j : Fin (2 ^ idxW N),
        ((if hj : j.val < 2 * N + 1 then
            (rowWeight D aleph ⟨j.val, hj⟩ : ℝ) / 2 ^ gW N aleph else 0 : ℝ) : ℂ) •
          selW beth (idxW N) D.k (signB D) j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [fibre_fB hD j]
    _ = ∑ r : Fin (2 * N + 1), (((rowWeight D aleph r : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) •
          rowOp D beth r := by
        refine (sum_fin_extend' hle _ _ ?_ ?_).symm
        · intro j hj
          rw [dif_neg (not_lt.mpr hj)]
          simp
        · intro r
          have hr : (Fin.castLE hle r).val < 2 * N + 1 := r.isLt
          have e : rowOp D beth r =
              selW beth (idxW N) D.k (signB D) (Fin.castLE hle r) := rowOp_eq_selW D beth r
          rw [dif_pos hr, e] <;> rfl

private theorem block_aux {N : ℕ} {thc : THCFactorization N 0} {aleph beth : ℕ} {lam : ℝ}
    {D : M0Data N} (hD : M0Facts thc aleph beth lam D.t D.k D.j) :
    IsQubitizedBlockEncodingUnitary (alphaD D aleph)
      (thcHamiltonian thc - (offsetD D aleph : ℂ) • (1 : Operator (2 ^ (2 * N))))
      (lcuU N (idxW N) (garbB N aleph) (fB D aleph) (selB D aleph beth)) := by
  have hS := selectOp_eq_sum N (idxW N) beth D.k (signB D) (rows_le_idx N)
  have hW : ∀ j, (selW beth (idxW N) D.k (signB D) j)ᴴ = selW beth (idxW N) D.k (signB D) j :=
    fun j ↦ selW_conjTranspose beth (idxW N) D.k (signB D) j
  refine ⟨alphaD_pos D aleph, lcuU_herm N (idxW N) (garbB N aleph) (fB D aleph)
    (selB D aleph beth) (selW beth (idxW N) D.k (signB D)) hS hW, ?_⟩
  have key := lcuU_block N (idxW N) (garbB N aleph) (fB D aleph) (selB D aleph beth)
    (selW beth (idxW N) D.k (signB D)) hS
  first
    | rw [blockSum_selW hD] at key
    | erw [blockSum_selW hD] at key
  rw [QRegister.embedMatrix_smul, Matrix.mul_smul, Matrix.smul_mul] at key
  rw [thcHamiltonian_M0 thc]
  exact key

theorem block_B {N : ℕ} (thc : THCFactorization N 0) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) :
    IsQubitizedBlockEncodingUnitary (alphaB thc aleph beth lam)
      (thcHamiltonian thc - (offsetB thc aleph beth lam : ℂ) • (1 : Operator (2 ^ (2 * N))))
      (uB thc aleph beth lam) :=
  block_aux (D := m0Data thc aleph beth lam) (m0Data_facts thc hround)

open scoped Matrix.Norms.L2Operator in
theorem agrees_B {N : ℕ} (thc : THCFactorization N 0) (η : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    AgreesOnElectronSector N η (thcHamiltonian thc) (thcHamiltonian thc) ε := by
  refine ⟨?_, ?_⟩
  · rw [thcHamiltonian_M0 thc]
    exact oneBody_comm_sector thc.h1eMod η
  · first
      | (simp only [sub_self, mul_zero, zero_mul, norm_zero]; exact hε)
      | simpa using hε

theorem realizes_B {Var : Type} [DecidableEq Var] (v : Var) {N : ℕ} (thc : THCFactorization N 0)
    (aleph beth : ℕ) (lam : ℝ) (rActive : QRegister (2 * N + blockAncB N aleph) n)
    (rScratch : QRegister (scratchB N aleph beth) n) (rCat : QRegister beth n)
    (hsc : rScratch.DisjointWires rCat) (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)) :
    RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj (uB thc aleph beth lam)
      (progB v thc aleph beth lam rActive rScratch rCat).compile := by
  haveI : NeZero (2 ^ n) := ⟨by positivity⟩
  have hd : ∀ i j, rActive i ≠ rScratch j := fun i j ↦ (disj_of_concat_left hdisj).ne i j
  have hcD : rCat.DisjointWires rActive :=
    QRegister.disjoint_comm.mp (disjoint_cat rActive rScratch rCat hsc hdisj).1
  have hc : (∀ i j, rActive i ≠ rScratch j) ∧ rCat.DisjointWires rActive := ⟨hd, hcD⟩
  have h1 : 0 + (blockAncB N aleph + 1) ≤ scratchB N aleph beth := by unfold scratchB; omega
  have h2 : blockAncB N aleph + 1 + 2 * beth ≤ scratchB N aleph beth := le_rfl
  have hAK : (rScratch.slice 0 (blockAncB N aleph + 1) h1).DisjointWires
      (rScratch.slice (blockAncB N aleph + 1) (2 * beth) h2) :=
    QRegister.slice_disjoint_of_le rScratch 0 (blockAncB N aleph + 1) (blockAncB N aleph + 1)
      (2 * beth) h1 h2 (by omega)
  have hex := concat_slices_ex (a := blockAncB N aleph + 1) (k := 2 * beth) rScratch hAK
  have hsc' : ((rScratch.slice 0 (blockAncB N aleph + 1) h1).concat
      (rScratch.slice (blockAncB N aleph + 1) (2 * beth) h2) hAK).DisjointWires rCat := by
    rw [QRegister.disjoint_iff]
    intro i j
    obtain ⟨i', hi'⟩ := hex i
    rw [hi']
    exact hsc.ne i' j
  have hdisj' : rActive.DisjointWires (((rScratch.slice 0 (blockAncB N aleph + 1) h1).concat
      (rScratch.slice (blockAncB N aleph + 1) (2 * beth) h2) hAK).concat rCat hsc') := by
    rw [QRegister.disjoint_iff]
    intro i j
    induction j using Fin.addCases with
    | left a =>
        rw [QRegister.concat_apply_left]
        obtain ⟨a', ha'⟩ := hex a
        rw [ha']
        exact hd i a'
    | right c =>
        rw [QRegister.concat_apply_right]
        have := QRegister.disjoint_iff.1 hdisj i (Fin.natAdd (scratchB N aleph beth) c)
        rwa [QRegister.concat_apply_right] at this
  have hsub : ∀ β, localIdx (rScratch.concat rCat hsc) β = 0 →
      localIdx (((rScratch.slice 0 (blockAncB N aleph + 1) h1).concat
        (rScratch.slice (blockAncB N aleph + 1) (2 * beth) h2) hAK).concat rCat hsc') β = 0 := by
    intro β h0
    have hz := eq_zero_of_localIdx_eq_zero _ β h0
    apply localIdx_eq_zero_of_forall
    intro i
    induction i using Fin.addCases with
    | left a =>
        rw [QRegister.concat_apply_left]
        obtain ⟨a', ha'⟩ := hex a
        rw [ha']
        have := hz (Fin.castAdd beth a')
        rwa [QRegister.concat_apply_left] at this
    | right c =>
        rw [QRegister.concat_apply_right]
        have := hz (Fin.natAdd (scratchB N aleph beth) c)
        rwa [QRegister.concat_apply_right] at this
  obtain ⟨S, hS, hcat⟩ := lcu_catKet (Var := Var) v beth (N := N) (b := idxW N)
    (g := garbB N aleph) (fB (m0Data thc aleph beth lam) aleph) (m0Data thc aleph beth lam).k
    (signB (m0Data thc aleph beth lam)) (rows_le_idx N) rActive
    (rScratch.slice 0 (blockAncB N aleph + 1) h1)
    (rScratch.slice (blockAncB N aleph + 1) (2 * beth) h2) rCat (fun i j ↦ hd i _) hcD hAK hsc'
    hdisj'
  obtain rfl : S = selB (m0Data thc aleph beth lam) aleph beth := Subtype.ext hS
  unfold progB
  rw [dif_pos hc]
  refine CatKet.catalytic ?_ hdisj
  exact catKet_mono_scratch hsub hcat

theorem count_B {Var : Type} (v : Var) {N : ℕ} (thc : THCFactorization N 0) (aleph beth : ℕ)
    (lam : ℝ) (rActive : QRegister (2 * N + blockAncB N aleph) n)
    (rScratch : QRegister (scratchB N aleph beth) n) (rCat : QRegister beth n) :
    (progB v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.TOFF = 0 ∧
      (progB v thc aleph beth lam rActive rScratch rCat).count PrimitiveGate.T ≤
        stepTB N aleph beth := by
  unfold progB
  split_ifs with hd
  · have h := lcu_count v beth (fB (m0Data thc aleph beth lam) aleph)
      (m0Data thc aleph beth lam).k (signB (m0Data thc aleph beth lam)) rActive
      (rScratch.slice 0 (blockAncB N aleph + 1) (by unfold scratchB; omega))
      (rScratch.slice (blockAncB N aleph + 1) (2 * beth) le_rfl) rCat (fun i j ↦ hd.1 _ _) hd.2
    unfold stepTB
    exact h
  · exact ⟨by simp [DynamicCircuit.count, Circuit.count_identity],
      by simp [DynamicCircuit.count, Circuit.count_identity]⟩

/-! ## The spec theorems at `M = 0`, against the lane definitions -/

theorem thc_correctness_B {Var : Type} [DecidableEq Var] (v : Var)
    {N : ℕ} (thc : THCFactorization N 0) (η aleph beth : ℕ) (lamMax εSynth : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) (hη : η ≤ 2 * N) (hεSynth : 0 < εSynth) :
    ∃ (U : Unitary (2 ^ (2 * N + blockAncB N aleph))) (Heff : Operator (2 ^ (2 * N))),
      IsQubitizedBlockEncodingUnitary (alphaB thc aleph beth lamMax)
        (Heff - (offsetB thc aleph beth lamMax : ℂ) • (1 : Operator (2 ^ (2 * N)))) U ∧
      AgreesOnElectronSector N η Heff (thcHamiltonian thc) εSynth ∧
      ∀ {n : ℕ}
        (rActive : QRegister (2 * N + blockAncB N aleph) n)
        (rScratch : QRegister (scratchB N aleph beth) n)
        (rCat : QRegister beth n)
        (hsc : rScratch.DisjointWires rCat)
        (hdisj : rActive.DisjointWires (rScratch.concat rCat hsc)),
        RealizesCatalyticSubroutine rActive rScratch rCat hsc hdisj U
          (progB v thc aleph beth lamMax rActive rScratch rCat).compile :=
  ⟨uB thc aleph beth lamMax, thcHamiltonian thc, block_B thc hround,
    agrees_B thc η hεSynth.le,
    fun rActive rScratch rCat hsc hdisj ↦
      realizes_B v thc aleph beth lamMax rActive rScratch rCat hsc hdisj⟩

theorem thc_t_cost_B {Var : Type} (v : Var)
    {N : ℕ} (thc : THCFactorization N 0) (η aleph beth : ℕ) (lamMax εSynth εQPE : ℝ)
    (hround : thc.IsRounded aleph beth lamMax) {n : ℕ}
    (rActive : QRegister (2 * N + blockAncB N aleph) n)
    (rScratch : QRegister (scratchB N aleph beth) n)
    (rCat : QRegister beth n) :
    let P := progB v thc aleph beth lamMax rActive rScratch rCat
    P.count PrimitiveGate.TOFF = 0 ∧
      qpeWalkSteps (alphaB thc aleph beth lamMax) εQPE * P.count PrimitiveGate.T ≤
        tCostB N aleph beth lamMax εQPE := by
  intro P
  have hc := count_B v thc aleph beth lamMax rActive rScratch rCat
  refine ⟨hc.1, ?_⟩
  have hD := m0Data_facts thc hround
  have h1 : qpeWalkSteps (alphaB thc aleph beth lamMax) εQPE ≤
      qpeWalkSteps (max 1 (2 * lamMax)) εQPE :=
    qpeWalkSteps_mono εQPE (alphaD_pos (m0Data thc aleph beth lamMax) aleph).le (alphaD_le hD)
  unfold tCostB
  exact Nat.mul_le_mul h1 hc.2

end QC14.AssemblyB

