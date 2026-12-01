/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.OneBodyRank

/-!
# Exact integer weights for the M = 0 THC block encoding (QC14 milestone B, item B1)

At `M = 0`, `IsRounded` gives `h1eMod = Σ_ℓ t_ℓ u_ℓ u_ℓᵀ` with `u_ℓ = givensLeaf beth (k ℓ)`,
`Σ |t_ℓ| ≤ lam` and `|t_ℓ| = j_ℓ q`, `q = Σ |t| / (N 2^aleph)`. So `Σ j_ℓ = N 2^aleph` when
`q > 0`. With B2 (`oneBodyHamiltonian_eq_reflections`) the Hamiltonian is
`(Σ t) 1 - Σ_{ℓσ} (t_ℓ/2) R_{ℓσ}`. Row `r = 2ℓ + σ < 2N` gets the integer weight `j_ℓ` and the
Hermitian unitary `-sgn(t_ℓ) R_{ℓσ}`; row `2N` is an identity filler with the remaining
`2^g - 2 Σ j` slots, `g = clog₂ (2N 2^aleph + 1)`. Then the weighted row sum is
`α⁻¹ (H - c 1)` exactly, with `α = (q/2) 2^g ≤ 2 Σ|t|` (or `α = 1` when all `t` vanish).
-/

@[expose] public section

namespace QC14.WeightsM0

open QuantumComputation QuantumComputation.Specs Finset Matrix
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.OrbitalBridge
  (orbitalReflection orbitalNumberOp_conjTranspose)
open scoped Matrix

/-! ## Extraction from `IsRounded` -/

/-- What `IsRounded` says at `M = 0`, with the integer weights chosen (zero when all `t`
vanish). -/
def M0Facts {N : ℕ} (thc : THCFactorization N 0) (aleph beth : ℕ) (lam : ℝ)
    (t : Fin N → ℝ) (k : Fin N → Fin N → ℤ) (j : Fin N → ℕ) : Prop :=
  thc.h1eMod = ∑ ℓ, t ℓ • vecMulVec (givensLeaf beth (k ℓ)) (givensLeaf beth (k ℓ)) ∧
    ∑ ℓ, |t ℓ| ≤ lam ∧
    (∀ ℓ, |t ℓ| = j ℓ * ((∑ ℓ', |t ℓ'|) / ((N : ℝ) * 2 ^ aleph))) ∧
    ((∑ ℓ, |t ℓ|) = 0 → ∀ ℓ, j ℓ = 0)

theorem exists_m0Facts {N : ℕ} (thc : THCFactorization N 0) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) :
    ∃ t k j, M0Facts thc aleph beth lam t k j := by
  obtain ⟨-, t, k, h⟩ := hround
  obtain ⟨h1, h2, h3, -, -⟩ := h
  have e : thcShiftedOneBody thc = thc.h1eMod := by
    funext p q
    simp [thcShiftedOneBody]
  have h1' : thc.h1eMod = ∑ ℓ, t ℓ • vecMulVec (givensLeaf beth (k ℓ)) (givensLeaf beth (k ℓ)) := by
    rw [← e]; exact h1
  have h2' : ∑ ℓ, |t ℓ| ≤ lam := by simpa using h2
  have h3' : ∀ ℓ, ∃ j : ℕ, |t ℓ| = j * ((∑ ℓ', |t ℓ'|) / ((N : ℝ) * 2 ^ aleph)) := by
    intro ℓ
    obtain ⟨j, hj⟩ := h3 ℓ
    exact ⟨j, by simpa using hj⟩
  by_cases hS : ∑ ℓ, |t ℓ| = 0
  · refine ⟨t, k, fun _ => 0, h1', h2', ?_, fun _ _ => rfl⟩
    intro ℓ
    have : |t ℓ| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (t i))).1 hS ℓ (Finset.mem_univ _)
    simp [this]
  · choose j hj using h3'
    exact ⟨t, k, j, h1', h2', hj, fun h => absurd h hS⟩

/-- The rounding data: coefficients, Givens angle indices, integer weights. -/
structure M0Data (N : ℕ) where
  t : Fin N → ℝ
  k : Fin N → Fin N → ℤ
  j : Fin N → ℕ

open scoped Classical in
/-- The rounding data chosen from `IsRounded` (all zero when it fails). -/
noncomputable def m0Data {N : ℕ} (thc : THCFactorization N 0) (aleph beth : ℕ) (lam : ℝ) :
    M0Data N :=
  if h : ∃ t k j, M0Facts thc aleph beth lam t k j then
    ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose⟩
  else ⟨0, 0, 0⟩

theorem m0Data_facts {N : ℕ} (thc : THCFactorization N 0) {aleph beth : ℕ} {lam : ℝ}
    (hround : thc.IsRounded aleph beth lam) :
    M0Facts thc aleph beth lam (m0Data thc aleph beth lam).t (m0Data thc aleph beth lam).k
      (m0Data thc aleph beth lam).j := by
  unfold m0Data
  rw [dif_pos (exists_m0Facts thc hround)]
  exact (exists_m0Facts thc hround).choose_spec.choose_spec.choose_spec

/-! ## Sizes and weights -/

/-- `Σ |t_ℓ|`. -/
noncomputable def lamRepD {N : ℕ} (D : M0Data N) : ℝ := ∑ ℓ, |D.t ℓ|

/-- The rounding unit `q = Σ |t| / (N 2^aleph)`. -/
noncomputable def qD {N : ℕ} (D : M0Data N) (aleph : ℕ) : ℝ :=
  lamRepD D / ((N : ℝ) * 2 ^ aleph)

/-- Width of the PREPARE garbage register: the weights sum to `2^gW`. -/
def gW (N aleph : ℕ) : ℕ := Nat.clog 2 (2 * N * 2 ^ aleph + 1)

/-- Width of the row index register (`2N + 1` rows). -/
def idxW (N : ℕ) : ℕ := Nat.clog 2 (2 * N + 1)

/-- Extra PREPARE bits, so that `idxW + muW = gW`. -/
def muW (N aleph : ℕ) : ℕ := gW N aleph - idxW N

/-- Row weights: row `2ℓ + σ` gets `j_ℓ`, row `2N` (the identity filler) the rest. -/
def rowWeight {N : ℕ} (D : M0Data N) (aleph : ℕ) (r : Fin (2 * N + 1)) : ℕ :=
  if h : r.val < 2 * N then D.j ⟨r.val / 2, by omega⟩ else 2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ

/-- Sign of `t_ℓ` (`+1` at zero). -/
noncomputable def rowSign {N : ℕ} (D : M0Data N) (ℓ : Fin N) : ℝ :=
  if D.t ℓ < 0 then -1 else 1

/-- Row operators: `-sgn(t_ℓ) R_{ℓσ}` on row `2ℓ + σ`, the identity on the filler. -/
noncomputable def rowOp {N : ℕ} (D : M0Data N) (beth : ℕ) (r : Fin (2 * N + 1)) :
    Operator (2 ^ (2 * N)) :=
  if h : r.val < 2 * N then
    ((-rowSign D ⟨r.val / 2, by omega⟩ : ℝ) : ℂ) •
      orbitalReflection N (givensLeaf beth (D.k ⟨r.val / 2, by omega⟩)) ⟨r.val % 2, by omega⟩
  else 1

/-- Block-encoding normalization. -/
noncomputable def alphaD {N : ℕ} (D : M0Data N) (aleph : ℕ) : ℝ :=
  if 0 < lamRepD D then qD D aleph / 2 * 2 ^ gW N aleph else 1

/-- Identity offset: `Σ t - f q / 2` with filler weight `f`, or `-1` when all `t` vanish. -/
noncomputable def offsetD {N : ℕ} (D : M0Data N) (aleph : ℕ) : ℝ :=
  if 0 < lamRepD D then
    ∑ ℓ, D.t ℓ - ((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) * qD D aleph / 2
  else -1

/-! ## Arithmetic facts -/

theorem lamRepD_nonneg {N : ℕ} (D : M0Data N) : 0 ≤ lamRepD D :=
  Finset.sum_nonneg (fun i _ => abs_nonneg (D.t i))

theorem N_pos_of_lamRepD_pos {N : ℕ} (D : M0Data N) (h : 0 < lamRepD D) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [lamRepD] at h
  · exact hN

private theorem sum_range_two_mul {V : Type*} [AddCommMonoid V] (G : ℕ → V) (n : ℕ) :
    ∑ i ∈ Finset.range (2 * n), G i = ∑ ℓ ∈ Finset.range n, (G (2 * ℓ) + G (2 * ℓ + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [Finset.sum_range_succ]
    rw [ih]
    abel

theorem sum_fin_two_mul {V : Type*} [AddCommMonoid V] (n : ℕ) (F : Fin (2 * n) → V) :
    ∑ i, F i = ∑ ℓ : Fin n, (F ⟨2 * ℓ.val, by have := ℓ.isLt; omega⟩ +
      F ⟨2 * ℓ.val + 1, by have := ℓ.isLt; omega⟩) := by
  classical
  let G : ℕ → V := fun i => if h : i < 2 * n then F ⟨i, h⟩ else 0
  have h1 : ∑ i, F i = ∑ i : Fin (2 * n), G i.val :=
    Finset.sum_congr rfl (fun i _ => by simp [G, i.isLt])
  have h2 : ∑ ℓ : Fin n, (F ⟨2 * ℓ.val, by have := ℓ.isLt; omega⟩ +
      F ⟨2 * ℓ.val + 1, by have := ℓ.isLt; omega⟩) =
      ∑ ℓ : Fin n, (G (2 * ℓ.val) + G (2 * ℓ.val + 1)) := by
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    have a1 : 2 * ℓ.val < 2 * n := by have := ℓ.isLt; omega
    have a2 : 2 * ℓ.val + 1 < 2 * n := by have := ℓ.isLt; omega
    simp [G, a1, a2]
  rw [h1, h2, Fin.sum_univ_eq_sum_range G (2 * n), sum_range_two_mul]
  exact (Fin.sum_univ_eq_sum_range (fun ℓ => G (2 * ℓ) + G (2 * ℓ + 1)) n).symm

theorem rowWeight_castSucc {N : ℕ} (D : M0Data N) (aleph : ℕ) (i : Fin (2 * N)) (ℓ : Fin N)
    (h : i.val / 2 = ℓ.val) : rowWeight D aleph i.castSucc = D.j ℓ := by
  have hi : (i.castSucc).val < 2 * N := i.isLt
  unfold rowWeight
  rw [dif_pos hi]
  congr 1
  exact Fin.ext h

theorem rowOp_castSucc {N : ℕ} (D : M0Data N) (beth : ℕ) (i : Fin (2 * N)) (ℓ : Fin N)
    (σ : Fin 2) (h1 : i.val / 2 = ℓ.val) (h2 : i.val % 2 = σ.val) :
    rowOp D beth i.castSucc = ((-rowSign D ℓ : ℝ) : ℂ) •
      orbitalReflection N (givensLeaf beth (D.k ℓ)) σ := by
  have hi : (i.castSucc).val < 2 * N := i.isLt
  have e1 : ℓ = ⟨(i.castSucc).val / 2, by omega⟩ := Fin.ext h1.symm
  have e2 : σ = ⟨(i.castSucc).val % 2, by omega⟩ := Fin.ext h2.symm
  unfold rowOp
  rw [dif_pos hi, e1, e2]

theorem rowWeight_last {N : ℕ} (D : M0Data N) (aleph : ℕ) :
    rowWeight D aleph (Fin.last (2 * N)) = 2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ := by
  unfold rowWeight
  rw [dif_neg (by simp)]

theorem rowOp_last {N : ℕ} (D : M0Data N) (beth : ℕ) :
    rowOp D beth (Fin.last (2 * N)) = 1 := by
  unfold rowOp
  rw [dif_neg (by simp)]

theorem sum_j_eq {N : ℕ} {thc : THCFactorization N 0} {aleph beth : ℕ} {lam : ℝ}
    {D : M0Data N} (hD : M0Facts thc aleph beth lam D.t D.k D.j) (hpos : 0 < lamRepD D) :
    ∑ ℓ, D.j ℓ = N * 2 ^ aleph := by
  obtain ⟨-, -, h3, -⟩ := hD
  have hN : 0 < N := N_pos_of_lamRepD_pos D hpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : (0 : ℝ) < (N : ℝ) * 2 ^ aleph := by positivity
  have hS : lamRepD D = ∑ ℓ, (D.j ℓ : ℝ) * qD D aleph :=
    Finset.sum_congr rfl (fun ℓ _ => h3 ℓ)
  rw [← Finset.sum_mul] at hS
  have hq : qD D aleph * ((N : ℝ) * 2 ^ aleph) = lamRepD D := by
    unfold qD
    field_simp
  have hqpos : 0 < qD D aleph := div_pos hpos hd
  have h5 : (∑ ℓ, (D.j ℓ : ℝ)) * qD D aleph = ((N : ℝ) * 2 ^ aleph) * qD D aleph := by
    rw [← hS]
    linarith [hq]
  have key : (∑ ℓ, (D.j ℓ : ℝ)) = (N : ℝ) * 2 ^ aleph := mul_right_cancel₀ hqpos.ne' h5
  have h6 : ((∑ ℓ, D.j ℓ : ℕ) : ℝ) = ((N * 2 ^ aleph : ℕ) : ℝ) := by
    push_cast
    exact key
  exact_mod_cast h6

theorem two_sum_j_le {N : ℕ} {thc : THCFactorization N 0} {aleph beth : ℕ} {lam : ℝ}
    {D : M0Data N} (hD : M0Facts thc aleph beth lam D.t D.k D.j) :
    2 * ∑ ℓ, D.j ℓ < 2 ^ gW N aleph := by
  have hge : 2 * N * 2 ^ aleph + 1 ≤ 2 ^ gW N aleph := Nat.le_pow_clog (by norm_num) _
  by_cases hpos : 0 < lamRepD D
  · have h := sum_j_eq hD hpos
    have e : 2 * N * 2 ^ aleph = 2 * (N * 2 ^ aleph) := by ring
    rw [h]
    omega
  · have hS0 : lamRepD D = 0 := le_antisymm (not_lt.mp hpos) (lamRepD_nonneg D)
    have h : ∑ ℓ, D.j ℓ = 0 := Finset.sum_eq_zero (fun ℓ _ => hD.2.2.2 hS0 ℓ)
    have hp : 0 < 2 ^ gW N aleph := pow_pos (by norm_num) _
    rw [h]
    omega

theorem rows_le_pow_idx (N : ℕ) : 2 * N + 1 ≤ 2 ^ idxW N := by
  unfold idxW
  exact Nat.le_pow_clog (by norm_num) _

theorem idxW_le_gW (N aleph : ℕ) : idxW N ≤ gW N aleph := by
  unfold idxW gW
  apply Nat.clog_mono_right
  have : 2 * N * 1 ≤ 2 * N * 2 ^ aleph := Nat.mul_le_mul_left _ Nat.one_le_two_pow
  omega

theorem idxW_add_muW (N aleph : ℕ) : idxW N + muW N aleph = gW N aleph := by
  unfold muW
  have := idxW_le_gW N aleph
  omega

theorem pow_gW_le {N : ℕ} (hN : 0 < N) (aleph : ℕ) : 2 ^ gW N aleph ≤ 4 * N * 2 ^ aleph := by
  have hpos : 0 < 2 * N * 2 ^ aleph := by positivity
  have hx : 1 < 2 * N * 2 ^ aleph + 1 := by omega
  have h1 : 2 ^ (gW N aleph - 1) < 2 * N * 2 ^ aleph + 1 :=
    Nat.pow_pred_clog_lt_self (by norm_num) hx
  have hg : 0 < gW N aleph := Nat.clog_pos (by norm_num) hx
  have h2 : 2 ^ gW N aleph = 2 * 2 ^ (gW N aleph - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have e : 4 * N * 2 ^ aleph = 2 * (2 * N * 2 ^ aleph) := by ring
  rw [h2, e]
  omega

theorem sum_rowWeight {N : ℕ} {thc : THCFactorization N 0} {aleph beth : ℕ} {lam : ℝ}
    {D : M0Data N} (hD : M0Facts thc aleph beth lam D.t D.k D.j) :
    ∑ r, rowWeight D aleph r = 2 ^ (idxW N + muW N aleph) := by
  rw [idxW_add_muW, Fin.sum_univ_castSucc]
  have hlast := rowWeight_last D aleph
  have hrows : ∑ i : Fin (2 * N), rowWeight D aleph i.castSucc = 2 * ∑ ℓ, D.j ℓ := by
    rw [sum_fin_two_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ℓ _ => ?_)
    rw [rowWeight_castSucc D aleph _ ℓ (by show 2 * ℓ.val / 2 = ℓ.val; omega),
      rowWeight_castSucc D aleph _ ℓ (by show (2 * ℓ.val + 1) / 2 = ℓ.val; omega)]
    ring
  rw [hrows, hlast]
  have := two_sum_j_le hD
  omega

theorem alphaD_pos {N : ℕ} (D : M0Data N) (aleph : ℕ) : 0 < alphaD D aleph := by
  unfold alphaD
  split_ifs with h
  · have hN : 0 < N := N_pos_of_lamRepD_pos D h
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hq : 0 < qD D aleph := div_pos h (by positivity)
    exact mul_pos (half_pos hq) (by positivity)
  · exact one_pos

theorem alphaD_le {N : ℕ} {thc : THCFactorization N 0} {aleph beth : ℕ} {lam : ℝ}
    {D : M0Data N} (hD : M0Facts thc aleph beth lam D.t D.k D.j) :
    alphaD D aleph ≤ max 1 (2 * lam) := by
  have hS_le : lamRepD D ≤ lam := hD.2.1
  unfold alphaD
  split_ifs with h
  · have hN : 0 < N := N_pos_of_lamRepD_pos D h
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hd : (0 : ℝ) < (N : ℝ) * 2 ^ aleph := by positivity
    have hq : 0 ≤ qD D aleph := div_nonneg h.le hd.le
    have hpow : ((2 : ℝ) ^ gW N aleph) ≤ 4 * N * 2 ^ aleph := by
      exact_mod_cast pow_gW_le hN aleph
    calc qD D aleph / 2 * 2 ^ gW N aleph ≤ qD D aleph / 2 * (4 * N * 2 ^ aleph) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = 2 * lamRepD D := by
          unfold qD
          field_simp
          ring
      _ ≤ max 1 (2 * lam) := le_trans (by linarith) (le_max_right _ _)
  · exact le_max_left _ _

theorem qpeWalkSteps_mono {α β : ℝ} (ε : ℝ) (hα : 0 ≤ α) (hαβ : α ≤ β) :
    qpeWalkSteps α ε ≤ qpeWalkSteps β ε := by
  unfold qpeWalkSteps
  by_cases hε : 0 < ε
  · apply Nat.ceil_mono
    have hπ : 0 ≤ Real.pi := Real.pi_pos.le
    have h2ε : 0 < 2 * ε := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hαβ hπ) h2ε.le
  · have hε' : ε ≤ 0 := not_lt.mp hε
    have h1 : (Real.pi * α) / (2 * ε) ≤ 0 :=
      div_nonpos_iff.mpr (Or.inl ⟨mul_nonneg Real.pi_pos.le hα, by linarith⟩)
    rw [Nat.ceil_eq_zero.mpr h1]
    exact Nat.zero_le _

/-! ## Operator facts -/

theorem rowOp_conjTranspose {N : ℕ} (D : M0Data N) (beth : ℕ) (r : Fin (2 * N + 1)) :
    (rowOp D beth r)ᴴ = rowOp D beth r := by
  have hR : ∀ (χ : Fin N → ℝ) (σ : Fin 2),
      (orbitalReflection N χ σ)ᴴ = orbitalReflection N χ σ := by
    intro χ σ
    unfold orbitalReflection
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
      orbitalNumberOp_conjTranspose]
    simp
  unfold rowOp
  split_ifs with h
  · rw [Matrix.conjTranspose_smul, hR]
    simp
  · exact Matrix.conjTranspose_one

/-- The exact LCU: the weighted row sum is `α⁻¹ (H - c 1)` with `H` the one-body Hamiltonian. -/
theorem blockSum_eq {N : ℕ} {thc : THCFactorization N 0} {aleph beth : ℕ} {lam : ℝ}
    {D : M0Data N} (hD : M0Facts thc aleph beth lam D.t D.k D.j) :
    ∑ r, (((rowWeight D aleph r : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) • rowOp D beth r =
      ((alphaD D aleph)⁻¹ : ℂ) •
        (oneBodyHamiltonian thc.h1eMod - (offsetD D aleph : ℂ) • 1) := by
  obtain ⟨h1, -, h3, h4⟩ := hD
  have hH : oneBodyHamiltonian thc.h1eMod =
      ((∑ ℓ, D.t ℓ : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) -
        ∑ ℓ, ∑ σ : Fin 2, ((D.t ℓ / 2 : ℝ) : ℂ) •
          orbitalReflection N (givensLeaf beth (D.k ℓ)) σ := by
    rw [h1]
    exact QC14.OneBodyRank.oneBodyHamiltonian_eq_reflections D.t
      (fun ℓ => givensLeaf beth (D.k ℓ))
  have hLHS : ∑ r, (((rowWeight D aleph r : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) • rowOp D beth r =
      (∑ ℓ, ∑ σ : Fin 2, (((D.j ℓ : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) •
          (((-rowSign D ℓ : ℝ) : ℂ) •
            orbitalReflection N (givensLeaf beth (D.k ℓ)) σ)) +
        ((((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) •
          (1 : Operator (2 ^ (2 * N))) := by
    rw [Fin.sum_univ_castSucc, sum_fin_two_mul]
    congr 1
    · refine Finset.sum_congr rfl (fun ℓ _ => ?_)
      rw [Fin.sum_univ_two]
      have hl := ℓ.isLt
      rw [rowWeight_castSucc D aleph ⟨2 * ℓ.val, by omega⟩ ℓ
          (by show 2 * ℓ.val / 2 = ℓ.val; omega),
        rowOp_castSucc D beth ⟨2 * ℓ.val, by omega⟩ ℓ 0
          (by show 2 * ℓ.val / 2 = ℓ.val; omega) (by show 2 * ℓ.val % 2 = 0; omega),
        rowWeight_castSucc D aleph ⟨2 * ℓ.val + 1, by omega⟩ ℓ
          (by show (2 * ℓ.val + 1) / 2 = ℓ.val; omega),
        rowOp_castSucc D beth ⟨2 * ℓ.val + 1, by omega⟩ ℓ 1
          (by show (2 * ℓ.val + 1) / 2 = ℓ.val; omega)
          (by show (2 * ℓ.val + 1) % 2 = 1; omega)]
    · rw [rowWeight_last, rowOp_last]
  by_cases hpos : 0 < lamRepD D
  · -- generic case
    have hN : 0 < N := N_pos_of_lamRepD_pos D hpos
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hd : (0 : ℝ) < (N : ℝ) * 2 ^ aleph := by positivity
    have hq : 0 < qD D aleph := div_pos hpos hd
    have h2g : (2 : ℝ) ^ gW N aleph ≠ 0 := by positivity
    have hqne : qD D aleph ≠ 0 := hq.ne'
    have hα : alphaD D aleph = qD D aleph / 2 * 2 ^ gW N aleph := by
      unfold alphaD
      rw [if_pos hpos]
    have hoff : offsetD D aleph = ∑ ℓ, D.t ℓ -
        ((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) * qD D aleph / 2 := by
      unfold offsetD
      rw [if_pos hpos]
    have ht : ∀ ℓ, D.t ℓ = rowSign D ℓ * D.j ℓ * qD D aleph := by
      intro ℓ
      have hj : |D.t ℓ| = D.j ℓ * qD D aleph := h3 ℓ
      unfold rowSign
      split_ifs with hneg
      · rw [abs_of_neg hneg] at hj
        linarith
      · rw [abs_of_nonneg (not_lt.mp hneg)] at hj
        linarith
    have hαpos := alphaD_pos D aleph
    have hreal : ∀ ℓ, ((D.j ℓ : ℝ) / 2 ^ gW N aleph) * (-rowSign D ℓ) =
        -((alphaD D aleph)⁻¹ * (D.t ℓ / 2)) := by
      intro ℓ
      rw [hα, ht ℓ]
      field_simp
    have hfill : (alphaD D aleph)⁻¹ *
        (((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) * qD D aleph / 2) =
        ((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) / 2 ^ gW N aleph := by
      rw [hα]
      field_simp
    have hαc : ((alphaD D aleph : ℝ) : ℂ)⁻¹ = (((alphaD D aleph)⁻¹ : ℝ) : ℂ) :=
      (Complex.ofReal_inv _).symm
    have hrowC : ∀ ℓ, (((D.j ℓ : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) * ((-rowSign D ℓ : ℝ) : ℂ) =
        -(((alphaD D aleph : ℝ) : ℂ)⁻¹ * ((D.t ℓ / 2 : ℝ) : ℂ)) := by
      intro ℓ
      rw [hαc]
      have := congrArg (fun x : ℝ => (x : ℂ)) (hreal ℓ)
      first
        | exact_mod_cast hreal ℓ
        | simpa only [Complex.ofReal_mul, Complex.ofReal_neg] using this
    have hfillC : ((alphaD D aleph : ℝ) : ℂ)⁻¹ *
        (((((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) * qD D aleph / 2 : ℝ)) : ℂ) =
        ((((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) := by
      rw [hαc, ← Complex.ofReal_mul, hfill]
    have hbody : ((∑ ℓ, D.t ℓ : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * N))) -
        (∑ ℓ, ∑ σ : Fin 2, ((D.t ℓ / 2 : ℝ) : ℂ) •
          orbitalReflection N (givensLeaf beth (D.k ℓ)) σ) -
        (offsetD D aleph : ℂ) • (1 : Operator (2 ^ (2 * N))) =
        (((((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) * qD D aleph / 2 : ℝ)) : ℂ) •
          (1 : Operator (2 ^ (2 * N))) -
        ∑ ℓ, ∑ σ : Fin 2, ((D.t ℓ / 2 : ℝ) : ℂ) •
          orbitalReflection N (givensLeaf beth (D.k ℓ)) σ := by
      rw [hoff]
      push_cast
      module
    have hterm : ∀ ℓ, ∑ σ : Fin 2, (((D.j ℓ : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) •
          (((-rowSign D ℓ : ℝ) : ℂ) • orbitalReflection N (givensLeaf beth (D.k ℓ)) σ) =
        -(∑ σ : Fin 2, ((alphaD D aleph : ℝ) : ℂ)⁻¹ • (((D.t ℓ / 2 : ℝ) : ℂ) •
          orbitalReflection N (givensLeaf beth (D.k ℓ)) σ)) := by
      intro ℓ
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun σ _ => ?_)
      simp only [smul_smul]
      rw [hrowC ℓ, neg_smul]
    have hsum : (∑ ℓ, ∑ σ : Fin 2, (((D.j ℓ : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) •
          (((-rowSign D ℓ : ℝ) : ℂ) • orbitalReflection N (givensLeaf beth (D.k ℓ)) σ)) =
        -(((alphaD D aleph : ℝ) : ℂ)⁻¹ • ∑ ℓ, ∑ σ : Fin 2, ((D.t ℓ / 2 : ℝ) : ℂ) •
          orbitalReflection N (givensLeaf beth (D.k ℓ)) σ) := by
      simp only [Finset.smul_sum]
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun ℓ _ => hterm ℓ)
    have hone : ((((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) / 2 ^ gW N aleph : ℝ) : ℂ) •
          (1 : Operator (2 ^ (2 * N))) =
        ((alphaD D aleph : ℝ) : ℂ)⁻¹ • ((((((2 ^ gW N aleph - 2 * ∑ ℓ, D.j ℓ : ℕ) : ℝ) *
          qD D aleph / 2 : ℝ)) : ℂ) • (1 : Operator (2 ^ (2 * N)))) := by
      rw [smul_smul, hfillC]
    rw [hLHS, hH, hbody, hsum, hone, smul_sub]
    abel
  · -- all coefficients vanish
    have hS0 : lamRepD D = 0 := le_antisymm (not_lt.mp hpos) (lamRepD_nonneg D)
    have ht0 : ∀ ℓ, D.t ℓ = 0 := fun ℓ =>
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => abs_nonneg (D.t i))).1 hS0 ℓ
        (Finset.mem_univ _))
    have hj0 : ∀ ℓ, D.j ℓ = 0 := h4 hS0
    have hH0 : oneBodyHamiltonian thc.h1eMod = 0 := by
      rw [hH]
      simp [ht0]
    have hrows0 : ∀ i : Fin (2 * N), rowWeight D aleph i.castSucc = 0 := by
      intro i
      unfold rowWeight
      rw [dif_pos (show (i.castSucc).val < 2 * N from i.isLt)]
      exact hj0 _
    have hlast : rowWeight D aleph (Fin.last (2 * N)) = 2 ^ gW N aleph := by
      rw [rowWeight_last]
      simp [hj0]
    have hα1 : alphaD D aleph = 1 := by
      unfold alphaD
      rw [if_neg hpos]
    have hoff1 : offsetD D aleph = -1 := by
      unfold offsetD
      rw [if_neg hpos]
    have hdiv : (((2 ^ gW N aleph : ℕ) : ℝ) / 2 ^ gW N aleph : ℝ) = 1 := by
      push_cast
      exact div_self (by positivity)
    rw [Fin.sum_univ_castSucc]
    simp only [hrows0, Nat.cast_zero, zero_div, Complex.ofReal_zero, zero_smul,
      Finset.sum_const_zero, zero_add]
    rw [hlast, rowOp_last, hα1, hoff1, hH0, hdiv]
    simp


end QC14.WeightsM0
