/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, SpectralUpperBound.lean, for liDfthc.
-/
module

public import THC.RouteA.LiUpperCore
public import THC.RouteA.LiSos

/-!
# Centered-shift shape lemma for the rounded Li DFTHC Hamiltonian (QC14 route A, unit U4)

Port of DeepMind's section 5 (`thcHamiltonian_dfthc_shape_quadForm_le`, `eigenvalue_le_of_quadForm_re_le`) to
`liDfthc`: 15 groups of 57 leaves, 19 fragments per group, and a nonnegative outer factor `fOuter r c` on each
fragment. Per fragment, with `M = Σ_b w_b n_b` and `s = Σ_b w_b`, the one-body term `f (w₅₇ - s) M` plus the
two-body term `½ f M²` equals `f w₅₇ M - f s²/2 + ½ f (s - M)²`, and `(s - M)² ≤ (Σ_b |w_b|)²` in quadratic form.
-/

@[expose] public section

namespace QC14.RouteA.LiUpper

open QuantumComputation.Specs QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.E8.LiSpec QC14.RouteA

open Real Operator Matrix
open scoped Matrix

/-! ### 5. Centered-Shift THC Algebraic Decomposition & Eigenvalue Bound -/

lemma complete_square_op_f {d : ℕ} (f w57 α : ℝ) (M : Operator d) :
    ((f * (w57 - α) : ℝ) : ℂ) • M + (2 : ℂ)⁻¹ • ((f : ℂ) • (M * M)) =
      ((f * w57 : ℝ) : ℂ) • M + (f : ℂ) • (-((α ^ 2 / 2 : ℝ) : ℂ) • (1 : Operator d) +
        (2 : ℂ)⁻¹ • (((α : ℂ) • (1 : Operator d) - M) * ((α : ℂ) • 1 - M))) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one]
  ring

lemma re_quadForm_frag_le {d : ℕ} {f α A : ℝ} (hf : 0 ≤ f) {Y : Operator d} {ψ : Fin d → ℂ}
    (hb : (star ψ ⬝ᵥ ((Y * Y) *ᵥ ψ)).re ≤ A ^ 2 * vecNormSq ψ) :
    (star ψ ⬝ᵥ (((f : ℂ) • (-((α ^ 2 / 2 : ℝ) : ℂ) • (1 : Operator d) +
        (2 : ℂ)⁻¹ • (Y * Y))) *ᵥ ψ)).re ≤
      f * ((1 / 2 : ℝ) * ((A ^ 2 - α ^ 2) * vecNormSq ψ)) := by
  have h2inv : ((2 : ℂ)⁻¹ : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
  have key : (star ψ ⬝ᵥ ((-((α ^ 2 / 2 : ℝ) : ℂ) • (1 : Operator d) +
      (2 : ℂ)⁻¹ • (Y * Y)) *ᵥ ψ)).re ≤ (1 / 2 : ℝ) * ((A ^ 2 - α ^ 2) * vecNormSq ψ) := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, h2inv,
      Complex.add_re, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero,
      re_star_dotProduct_self]
    linarith
  have hsplit : (star ψ ⬝ᵥ (((f : ℂ) • (-((α ^ 2 / 2 : ℝ) : ℂ) • (1 : Operator d) +
      (2 : ℂ)⁻¹ • (Y * Y))) *ᵥ ψ)).re =
      f * (star ψ ⬝ᵥ ((-((α ^ 2 / 2 : ℝ) : ℂ) • (1 : Operator d) +
        (2 : ℂ)⁻¹ • (Y * Y)) *ᵥ ψ)).re := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hsplit]
  exact mul_le_mul_of_nonneg_left key hf

/-- Generic shape lemma over a `THCFactorization N 855` with DeepMind-style hypotheses `hh1`, `hzeta`, plus a
nonnegative outer factor `f r c` on each fragment. -/
theorem thcHamiltonian_shape_quadForm_le_gen {N L : ℕ}
    (thc : THCFactorization N 855)
    (t : Fin L → ℝ) (uOne : Fin L → Fin N → ℝ)
    (f : Fin 15 → Fin 19 → ℝ) (hf : ∀ r c, 0 ≤ f r c)
    (w : Fin 15 → Fin 19 → Fin 58 → ℝ)
    (hh1 : thc.h1eMod =
      (∑ ℓ : Fin L, t ℓ • Matrix.vecMulVec (uOne ℓ) (uOne ℓ)) +
        ∑ μ : Fin 855,
          (∑ r : Fin 15, ∑ c : Fin 19,
            f r c * (w r c 57 - ∑ b : Fin 57, w r c b.castSucc) *
              (if μ.val / 57 = r.val then w r c ⟨μ.val % 57, by omega⟩ else 0)) •
            Matrix.vecMulVec (thc.chi μ) (thc.chi μ))
    (hzeta : thc.zeta =
      ∑ r : Fin 15, ∑ c : Fin 19, f r c •
        Matrix.vecMulVec
          (fun μ : Fin 855 ↦ if μ.val / 57 = r.val then w r c ⟨μ.val % 57, by omega⟩ else 0)
          (fun μ : Fin 855 ↦ if μ.val / 57 = r.val then w r c ⟨μ.val % 57, by omega⟩ else 0))
    (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    (star ψ ⬝ᵥ (thcHamiltonian thc *ᵥ ψ)).re ≤
      (star ψ ⬝ᵥ (oneBodyHamiltonian
        ((∑ ℓ : Fin L, t ℓ • Matrix.vecMulVec (uOne ℓ) (uOne ℓ)) +
          ∑ μ : Fin 855,
            (∑ c : Fin 19,
              f ⟨μ.val / 57, by omega⟩ c * w ⟨μ.val / 57, by omega⟩ c 57 *
                w ⟨μ.val / 57, by omega⟩ c ⟨μ.val % 57, by omega⟩) •
              Matrix.vecMulVec (thc.chi μ) (thc.chi μ)) *ᵥ ψ)).re +
      ((1 / 2 : ℝ) * ∑ r : Fin 15, ∑ c : Fin 19, f r c *
        ((∑ b : Fin 57, |w r c b.castSucc|) ^ 2 -
          (∑ b : Fin 57, w r c b.castSucc) ^ 2)) * vecNormSq ψ := by
  let nOp : Fin 855 → Operator (2 ^ (2 * N)) :=
    fun μ ↦ orbitalNumberOp N (thc.chi μ) 0 + orbitalNumberOp N (thc.chi μ) 1
  let fv : Fin 15 → Fin 19 → Fin 855 → ℝ :=
    fun r c μ ↦ if μ.val / 57 = r.val then w r c ⟨μ.val % 57, by omega⟩ else 0
  let Mop : Fin 15 → Fin 19 → Operator (2 ^ (2 * N)) :=
    fun r c ↦ ∑ μ : Fin 855, (fv r c μ : ℂ) • nOp μ
  have hnOp_eq : ∀ μ : Fin 855, oneBodyHamiltonian (Matrix.vecMulVec (thc.chi μ) (thc.chi μ)) =
      nOp μ := fun μ ↦ oneBodyHamiltonian_vecMulVec (thc.chi μ)
  have htwoBody_eq :
      (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin 855, ∑ ν : Fin 855,
        (thc.zeta μ ν : ℂ) •
          (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ)) =
      ∑ r : Fin 15, ∑ c : Fin 19, (f r c : ℂ) • (Mop r c * Mop r c) := by
    have hspin : (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin 855, ∑ ν : Fin 855,
        (thc.zeta μ ν : ℂ) •
          (orbitalNumberOp N (thc.chi μ) σ * orbitalNumberOp N (thc.chi ν) τ)) =
        ∑ μ : Fin 855, ∑ ν : Fin 855, (thc.zeta μ ν : ℂ) • (nOp μ * nOp ν) := by
      rw [Fin.sum_univ_two]
      simp_rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      dsimp only [nOp]
      simp only [add_mul, mul_add, smul_add, add_assoc, add_left_comm]
    rw [hspin]
    have hzeta_apply : ∀ μ ν : Fin 855, (thc.zeta μ ν : ℂ) =
        ∑ r : Fin 15, ∑ c : Fin 19, (f r c : ℂ) * ((fv r c μ : ℂ) * (fv r c ν : ℂ)) := by
      intro μ ν
      rw [hzeta]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
        Complex.ofReal_sum, Complex.ofReal_mul]
      rfl
    simp_rw [hzeta_apply, Finset.sum_smul]
    have hswap1 : ∀ (g : Fin 855 → Fin 855 → Fin 15 → Fin 19 → Operator (2 ^ (2 * N))),
        (∑ μ, ∑ ν, ∑ r, ∑ c, g μ ν r c) = ∑ r, ∑ c, ∑ μ, ∑ ν, g μ ν r c := by
      intro g
      conv_lhs =>
        arg 2; ext μ; rw [Finset.sum_comm]
        arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hswap1]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [Mop]
    rw [Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
    congr 1
    ring
  have hh1_split : oneBodyHamiltonian thc.h1eMod =
      oneBodyHamiltonian (∑ ℓ : Fin L, t ℓ • Matrix.vecMulVec (uOne ℓ) (uOne ℓ)) +
        ∑ r : Fin 15, ∑ c : Fin 19,
          ((f r c * (w r c 57 - ∑ b : Fin 57, w r c b.castSucc) : ℝ) : ℂ) • Mop r c := by
    rw [hh1, oneBodyHamiltonian_add]
    congr 1
    rw [oneBodyHamiltonian_sum]
    simp_rw [oneBodyHamiltonian_smul, hnOp_eq, Complex.ofReal_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    dsimp only [Mop, fv]
    simp_rw [Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  have hw57_sum : (∑ r : Fin 15, ∑ c : Fin 19, ((f r c * w r c 57 : ℝ) : ℂ) • Mop r c) =
      oneBodyHamiltonian (∑ μ : Fin 855,
        (∑ c : Fin 19,
          f ⟨μ.val / 57, by omega⟩ c * w ⟨μ.val / 57, by omega⟩ c 57 *
            w ⟨μ.val / 57, by omega⟩ c ⟨μ.val % 57, by omega⟩) •
          Matrix.vecMulVec (thc.chi μ) (thc.chi μ)) := by
    rw [oneBodyHamiltonian_sum]
    simp_rw [oneBodyHamiltonian_smul, hnOp_eq]
    dsimp only [Mop, fv]
    simp_rw [Finset.smul_sum]
    have hswap2 : ∀ (g : Fin 15 → Fin 19 → Fin 855 → Operator (2 ^ (2 * N))),
        (∑ r, ∑ c, ∑ μ, g r c μ) = ∑ μ, ∑ c, ∑ r, g r c μ := by
      intro g
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hswap2]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Complex.ofReal_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    let r₀ : Fin 15 := ⟨μ.val / 57, by omega⟩
    rw [Finset.sum_eq_single r₀]
    · have hr₀ : μ.val / 57 = r₀.val := rfl
      simp only [hr₀, ↓reduceIte, smul_smul, Complex.ofReal_mul]
    · intro r _ hne
      have hval : μ.val / 57 ≠ r.val := fun h ↦ hne (Fin.ext h.symm)
      simp only [hval, ↓reduceIte, Complex.ofReal_zero, zero_smul, smul_zero]
    · intro hr₀; exact (hr₀ (Finset.mem_univ r₀)).elim
  have hMop_b : ∀ (r : Fin 15) (c : Fin 19),
      Mop r c = ∑ b : Fin 57, (w r c b.castSucc : ℂ) • nOp (leafEquiv (r, b)) := by
    intro r c
    dsimp only [Mop]
    rw [← leafEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hdiv : (leafEquiv (r, b)).val / 57 = r.val := by
        rw [leafEquiv_apply]
        dsimp only [leafIndex]
        omega
      have hmod : (⟨(leafEquiv (r, b)).val % 57, by omega⟩ : Fin 58) = b.castSucc :=
        Fin.ext (by dsimp only [leafEquiv_apply, leafIndex, Fin.val_castSucc]; omega)
      simp only [fv, hdiv, hmod, ↓reduceIte]
    · intro r' _ hne
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hdiv : (leafEquiv (r', b)).val / 57 ≠ r.val := by
        have : r'.val ≠ r.val := fun h ↦ hne (Fin.ext h)
        rw [leafEquiv_apply]
        dsimp only [leafIndex]
        omega
      simp only [fv, hdiv, ↓reduceIte, Complex.ofReal_zero, zero_smul]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have hY_bound : ∀ (r : Fin 15) (c : Fin 19),
      let α := ∑ b : Fin 57, w r c b.castSucc
      let Y := (α : ℂ) • (1 : Operator (2 ^ (2 * N))) - Mop r c
      (star ψ ⬝ᵥ ((Y * Y) *ᵥ ψ)).re ≤
        (∑ b : Fin 57, |w r c b.castSucc|) ^ 2 * vecNormSq ψ := by
    intro r c α Y
    have hY_eq : Y = ∑ x : Fin 57 × Fin 2,
        (w r c x.1.castSucc / 2 : ℂ) •
          orbitalReflection N (thc.chi (leafEquiv (r, x.1))) x.2 := by
      have hα_cast : (α : ℂ) = ∑ b : Fin 57, (w r c b.castSucc : ℂ) :=
        Complex.ofReal_sum _ _
      change (α : ℂ) • (1 : Operator (2 ^ (2 * N))) - Mop r c = _
      rw [hα_cast, hMop_b, Finset.sum_smul, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fin.sum_univ_two]
      dsimp only [nOp, orbitalReflection]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hY_herm : Yᴴ = Y := by
      rw [hY_eq, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.conjTranspose_smul, orbitalReflection_conjTranspose]
      have hc : star (w r c x.1.castSucc / 2 : ℂ) = (w r c x.1.castSucc / 2 : ℂ) := by
        rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_div, RCLike.star_def, Complex.conj_ofReal]
      rw [hc]
    have hYY_mul : Y * Y = Yᴴ * Y := by rw [hY_herm]
    have hYY : (star ψ ⬝ᵥ ((Y * Y) *ᵥ ψ)).re = vecNormSq (Y *ᵥ ψ) := by
      rw [hYY_mul, re_quadForm_conjTranspose_mul_self]
    rw [hYY, hY_eq, Matrix.sum_mulVec]
    have hcast : ∀ x : Fin 57 × Fin 2,
        (w r c x.1.castSucc / 2 : ℂ) •
          (orbitalReflection N (thc.chi (leafEquiv (r, x.1))) x.2 *ᵥ ψ) =
        (((w r c x.1.castSucc / 2 : ℝ) : ℂ)) •
          (orbitalReflection N (thc.chi (leafEquiv (r, x.1))) x.2 *ᵥ ψ) := by
      intro x
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
    simp_rw [Matrix.smul_mulVec, hcast]
    have hunit : ∀ x ∈ (Finset.univ : Finset (Fin 57 × Fin 2)),
        vecNormSq (orbitalReflection N (thc.chi (leafEquiv (r, x.1))) x.2 *ᵥ ψ) ≤
          vecNormSq ψ := by
      intro x _
      let R := orbitalReflection N (thc.chi (leafEquiv (r, x.1))) x.2
      have hRR : Rᴴ * R = 1 := by
        rw [orbitalReflection_conjTranspose]
        exact orbitalReflection_mul_self N (thc.chi_norm _) x.2
      rw [← re_quadForm_conjTranspose_mul_self R ψ, hRR, Matrix.one_mulVec,
        re_star_dotProduct_self]
    have hbnd := vecNormSq_sum_smul_le Finset.univ
      (fun x : Fin 57 × Fin 2 ↦ w r c x.1.castSucc / 2)
      (fun x ↦ orbitalReflection N (thc.chi (leafEquiv (r, x.1))) x.2 *ᵥ ψ)
      (vecNormSq_nonneg ψ) hunit
    have hsum_abs :
        (∑ x : Fin 57 × Fin 2, |w r c x.1.castSucc / 2|) =
          ∑ b : Fin 57, |w r c b.castSucc| := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Fin.sum_univ_two, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rwa [hsum_abs] at hbnd
  have hfull : thcHamiltonian thc =
      oneBodyHamiltonian
        ((∑ ℓ : Fin L, t ℓ • Matrix.vecMulVec (uOne ℓ) (uOne ℓ)) +
          ∑ μ : Fin 855,
            (∑ c : Fin 19,
              f ⟨μ.val / 57, by omega⟩ c * w ⟨μ.val / 57, by omega⟩ c 57 *
                w ⟨μ.val / 57, by omega⟩ c ⟨μ.val % 57, by omega⟩) •
              Matrix.vecMulVec (thc.chi μ) (thc.chi μ)) +
      ∑ r : Fin 15, ∑ c : Fin 19, (f r c : ℂ) •
        (-(((∑ b : Fin 57, w r c b.castSucc) ^ 2 / 2 : ℝ) : ℂ) •
            (1 : Operator (2 ^ (2 * N))) +
          (2 : ℂ)⁻¹ •
            ((((∑ b : Fin 57, w r c b.castSucc : ℝ) : ℂ) • 1 - Mop r c) *
              (((∑ b : Fin 57, w r c b.castSucc : ℝ) : ℂ) • 1 - Mop r c))) := by
    rw [thcHamiltonian, hh1_split, htwoBody_eq, Finset.smul_sum]
    simp_rw [Finset.smul_sum]
    rw [add_assoc, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib, complete_square_op_f]
    simp_rw [Finset.sum_add_distrib]
    rw [← add_assoc, hw57_sum, ← oneBodyHamiltonian_add]
  rw [hfull, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  suffices hrem : (star ψ ⬝ᵥ ((∑ r : Fin 15, ∑ c : Fin 19, (f r c : ℂ) •
      (-(((∑ b : Fin 57, w r c b.castSucc) ^ 2 / 2 : ℝ) : ℂ) •
          (1 : Operator (2 ^ (2 * N))) +
        (2 : ℂ)⁻¹ •
          ((((∑ b : Fin 57, w r c b.castSucc : ℝ) : ℂ) • 1 - Mop r c) *
            (((∑ b : Fin 57, w r c b.castSucc : ℝ) : ℂ) • 1 - Mop r c)))) *ᵥ ψ)).re ≤
      ((1 / 2 : ℝ) * ∑ r : Fin 15, ∑ c : Fin 19, f r c *
        ((∑ b : Fin 57, |w r c b.castSucc|) ^ 2 -
          (∑ b : Fin 57, w r c b.castSucc) ^ 2)) * vecNormSq ψ by
    linarith
  have hrhs_sum : ((1 / 2 : ℝ) * ∑ r : Fin 15, ∑ c : Fin 19, f r c *
        ((∑ b : Fin 57, |w r c b.castSucc|) ^ 2 -
          (∑ b : Fin 57, w r c b.castSucc) ^ 2)) * vecNormSq ψ =
      ∑ r : Fin 15, ∑ c : Fin 19, f r c *
        ((1 / 2 : ℝ) *
          (((∑ b : Fin 57, |w r c b.castSucc|) ^ 2 -
            (∑ b : Fin 57, w r c b.castSucc) ^ 2) * vecNormSq ψ)) := by
    generalize vecNormSq ψ = Nψ
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hrhs_sum]
  simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦ ?_
  have hb := hY_bound r c
  dsimp only at hb
  exact re_quadForm_frag_le (hf r c) hb

theorem liDfthc_shape_quadForm_le (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re ≤
      (star ψ ⬝ᵥ (oneBodyHamiltonian
        ((∑ k : Fin 76, (zTilde k : ℝ) • vecMulVec (oneBodyVec k) (oneBodyVec k)) +
          ∑ μ : Fin 855,
            (∑ c : Fin 19, (fOuter ⟨μ.val / 57, by omega⟩ c : ℝ) *
                (wTilde ⟨μ.val / 57, by omega⟩ c 57 : ℝ) *
                (wTilde ⟨μ.val / 57, by omega⟩ c ⟨μ.val % 57, by omega⟩ : ℝ)) •
              vecMulVec (leafVec μ) (leafVec μ)) *ᵥ ψ)).re +
      ((1 / 2 : ℝ) * ∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) *
        ((∑ b : Fin 57, |(wTilde r c b.castSucc : ℝ)|) ^ 2 -
          (∑ b : Fin 57, (wTilde r c b.castSucc : ℝ)) ^ 2)) * vecNormSq ψ := by
  have hchi : liDfthc.chi = leafVec := rfl
  have hh1 : liDfthc.h1eMod =
      (∑ k : Fin 76, (zTilde k : ℝ) • vecMulVec (oneBodyVec k) (oneBodyVec k)) +
        ∑ μ : Fin 855,
          (∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) *
            ((wTilde r c 57 : ℝ) - ∑ b : Fin 57, (wTilde r c b.castSucc : ℝ)) *
              (if μ.val / 57 = r.val then (wTilde r c ⟨μ.val % 57, by omega⟩ : ℝ) else 0)) •
            vecMulVec (liDfthc.chi μ) (liDfthc.chi μ) := by
    rw [hchi]
    change (∑ k : Fin 76, (zTilde k : ℝ) • vecMulVec (oneBodyVec k) (oneBodyVec k)) +
        ∑ μ : Fin 855, (∑ r : Fin 15, ∑ c : Fin 19,
          (fOuter r c : ℝ) * (WTilde r c : ℝ) * fragVec r c μ) •
          vecMulVec (leafVec μ) (leafVec μ) = _
    simp only [WTilde_real_eq, fragVec]
  have hzeta : liDfthc.zeta =
      ∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) •
        vecMulVec
          (fun μ : Fin 855 ↦
            if μ.val / 57 = r.val then (wTilde r c ⟨μ.val % 57, by omega⟩ : ℝ) else 0)
          (fun μ : Fin 855 ↦
            if μ.val / 57 = r.val then (wTilde r c ⟨μ.val % 57, by omega⟩ : ℝ) else 0) := rfl
  have h := thcHamiltonian_shape_quadForm_le_gen liDfthc (fun k ↦ (zTilde k : ℝ)) oneBodyVec
    (fun r c ↦ (fOuter r c : ℝ)) fOuter_nonneg (fun r c b ↦ (wTilde r c b : ℝ)) hh1 hzeta ψ
  rw [hchi] at h
  exact h

theorem eigenvalue_le_of_quadForm_re_le {d : ℕ} {H : Operator d} {B : ℝ}
    (hquad : ∀ ψ : Fin d → ℂ, (star ψ ⬝ᵥ (H *ᵥ ψ)).re ≤ B * vecNormSq ψ)
    {E : ℝ} {ψ : Fin d → ℂ} (heig : H *ᵥ ψ = (E : ℂ) • ψ) (hψ : ψ ≠ 0) : E ≤ B := by
  have hq := hquad ψ
  rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    re_star_dotProduct_self] at hq
  exact le_of_mul_le_mul_right hq (vecNormSq_pos_of_ne_zero hψ)

end QC14.RouteA.LiUpper
