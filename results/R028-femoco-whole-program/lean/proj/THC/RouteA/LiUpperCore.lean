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
This module holds sections 1 to 4 of that file (lines 66 to 1350, `private` dropped so later modules can use the
lemmas), plus a sign-extended Givens-leaf enclosure valid for angle indices `k < 2^14` (the original requires
`k < 8192`), using `sin (x + π) = -sin x` and `cos (x + π) = -cos x` and a sign carried along the prefix product.
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import THC.RouteA.Engine.FermionPerm

/-!
# Generic machinery for the Li non-aliasing upper bound

Vector norm and one-body quadratic-form inequalities, the SIMD `Nat` Gram evaluator `evalWeightedGram` with its
soundness proof, and certified interval enclosures of `givensLeaf 15` vectors at scale `2^20`.
-/

@[expose] public section

namespace QC14.RouteA.LiUpper
open QuantumComputation.Specs QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution

open Real Operator Matrix
open scoped Matrix

/-! ### 1. Vector Norm-Squared & Quadratic Form Inequalities -/

/-- Squared $\ell_2$ norm $\sum_i \|\psi_i\|^2$ of a complex state vector. -/
abbrev vecNormSq {d : ℕ} (ψ : Fin d → ℂ) : ℝ := ∑ i : Fin d, Complex.normSq (ψ i)

lemma vecNormSq_nonneg {d : ℕ} (ψ : Fin d → ℂ) : 0 ≤ vecNormSq ψ :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

lemma vecNormSq_pos_of_ne_zero {d : ℕ} {ψ : Fin d → ℂ} (hψ : ψ ≠ 0) : 0 < vecNormSq ψ := by
  obtain ⟨i, hi⟩ : ∃ i, ψ i ≠ 0 := Function.ne_iff.mp hψ
  exact Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩

lemma re_star_dotProduct_self {d : ℕ} (ψ : Fin d → ℂ) :
    (star ψ ⬝ᵥ ψ).re = vecNormSq ψ := by
  simp [dotProduct, vecNormSq, Complex.normSq_apply]

lemma star_dotProduct_conjTranspose_mul_mulVec {d : ℕ} (A B : Operator d) (x y : Fin d → ℂ) :
    star x ⬝ᵥ ((Aᴴ * B) *ᵥ y) = star (A *ᵥ x) ⬝ᵥ (B *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

lemma re_quadForm_conjTranspose_mul_self {d : ℕ} (A : Operator d) (ψ : Fin d → ℂ) :
    (star ψ ⬝ᵥ ((Aᴴ * A) *ᵥ ψ)).re = vecNormSq (A *ᵥ ψ) := by
  rw [star_dotProduct_conjTranspose_mul_mulVec, re_star_dotProduct_self]

lemma abs_re_star_dotProduct_le {d : ℕ} (x y : Fin d → ℂ) :
    |(star x ⬝ᵥ y).re| ≤ √(vecNormSq x) * √(vecNormSq y) := by
  simp only [dotProduct, Complex.re_sum]
  calc |∑ i : Fin d, (star (x i) * y i).re|
      ≤ ∑ i : Fin d, |(star (x i) * y i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, √(Complex.normSq (x i)) * √(Complex.normSq (y i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc |(star (x i) * y i).re|
            ≤ ‖star (x i) * y i‖ := Complex.abs_re_le_norm _
          _ = ‖x i‖ * ‖y i‖ := by rw [norm_mul, norm_star]
          _ = √(Complex.normSq (x i)) * √(Complex.normSq (y i)) := by
              rw [Complex.norm_def, Complex.norm_def]
    _ ≤ √(vecNormSq x) * √(vecNormSq y) :=
        Real.sum_sqrt_mul_sqrt_le Finset.univ
          (fun i ↦ Complex.normSq_nonneg (x i)) (fun i ↦ Complex.normSq_nonneg (y i))

lemma vecNormSq_sum_smul_le {ι : Type*} {d : ℕ} (s : Finset ι) (c : ι → ℝ)
    (φ : ι → Fin d → ℂ) {B : ℝ} (hB : 0 ≤ B) (hφ : ∀ m ∈ s, vecNormSq (φ m) ≤ B) :
    vecNormSq (∑ m ∈ s, (c m : ℂ) • φ m) ≤ (∑ m ∈ s, |c m|) ^ 2 * B := by
  rw [← re_star_dotProduct_self]
  have hexp : star (∑ m ∈ s, (c m : ℂ) • φ m) ⬝ᵥ (∑ m ∈ s, (c m : ℂ) • φ m) =
      ∑ m₁ ∈ s, ∑ m₂ ∈ s, ((c m₁ * c m₂ : ℝ) : ℂ) * (star (φ m₁) ⬝ᵥ φ m₂) := by
    rw [star_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
    simp only [star_smul, RCLike.star_def, Complex.conj_ofReal, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [hexp, Complex.re_sum]
  simp_rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  calc ∑ m₁ ∈ s, ∑ m₂ ∈ s, c m₁ * c m₂ * (star (φ m₁) ⬝ᵥ φ m₂).re
      ≤ ∑ m₁ ∈ s, ∑ m₂ ∈ s, |c m₁| * |c m₂| * B := by
        refine Finset.sum_le_sum fun m₁ hm₁ ↦ Finset.sum_le_sum fun m₂ hm₂ ↦ ?_
        have hcs : |(star (φ m₁) ⬝ᵥ φ m₂).re| ≤ B := by
          calc |(star (φ m₁) ⬝ᵥ φ m₂).re|
              ≤ √(vecNormSq (φ m₁)) * √(vecNormSq (φ m₂)) :=
                abs_re_star_dotProduct_le _ _
            _ ≤ √B * √B := by
                gcongr
                · exact hφ m₁ hm₁
                · exact hφ m₂ hm₂
            _ = B := Real.mul_self_sqrt hB
        calc c m₁ * c m₂ * (star (φ m₁) ⬝ᵥ φ m₂).re
            ≤ |c m₁ * c m₂ * (star (φ m₁) ⬝ᵥ φ m₂).re| := le_abs_self _
          _ = |c m₁| * |c m₂| * |(star (φ m₁) ⬝ᵥ φ m₂).re| := by rw [abs_mul, abs_mul]
          _ ≤ |c m₁| * |c m₂| * B := by gcongr
    _ = (∑ m ∈ s, |c m|) ^ 2 * B := by
        rw [sq, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-! ### 2. Quadratic Form Bounds on `oneBodyHamiltonian` -/

/-- Real-orbital fermionic annihilation mode $b_{v,\sigma} = \sum_p v_p a_{p,\sigma}$. -/
noncomputable abbrev jwMode {N : ℕ} (v : Fin N → ℝ) (σ : Fin 2) : Operator (2 ^ (2 * N)) :=
  jwLinearMode (fun p ↦ spinOrbital N p σ) v

lemma orbitalNumberOp_eq_jwMode {N : ℕ} (v : Fin N → ℝ) (σ : Fin 2) :
    orbitalNumberOp N v σ = (jwMode v σ)ᴴ * jwMode v σ := rfl

lemma jwMode_anti_conj {N : ℕ} (v : Fin N → ℝ) (σ : Fin 2) :
    (jwMode v σ)ᴴ * jwMode v σ + jwMode v σ * (jwMode v σ)ᴴ =
      ((∑ p : Fin N, v p ^ 2 : ℝ) : ℂ) • 1 := by
  simpa only [sq] using jwLinearMode_conjTranspose_anticomm (spinOrbital_injective N σ) v v

lemma jwMode_vecNormSq_le {N : ℕ} (v : Fin N → ℝ) (σ : Fin 2)
    (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    vecNormSq (jwMode v σ *ᵥ ψ) ≤ (∑ p : Fin N, v p ^ 2) * vecNormSq ψ := by
  have hid := congrArg (fun M : Operator (2 ^ (2 * N)) ↦ (star ψ ⬝ᵥ (M *ᵥ ψ)).re)
    (jwMode_anti_conj v σ)
  simp only [Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    re_star_dotProduct_self] at hid
  have h1 : (star ψ ⬝ᵥ (((jwMode v σ)ᴴ * jwMode v σ) *ᵥ ψ)).re = vecNormSq (jwMode v σ *ᵥ ψ) :=
    re_quadForm_conjTranspose_mul_self _ _
  have h2 : 0 ≤ (star ψ ⬝ᵥ ((jwMode v σ * (jwMode v σ)ᴴ) *ᵥ ψ)).re := by
    have hc : jwMode v σ * (jwMode v σ)ᴴ = ((jwMode v σ)ᴴ)ᴴ * (jwMode v σ)ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hc, re_quadForm_conjTranspose_mul_self]
    exact vecNormSq_nonneg _
  linarith

lemma jwAnnihilate_vecNormSq_le {k : ℕ} (j : Fin k) (ψ : Fin (2 ^ k) → ℂ) :
    vecNormSq (jwAnnihilate k j *ᵥ ψ) ≤ vecNormSq ψ := by
  have hid := congrArg (fun M : Operator (2 ^ k) ↦ (star ψ ⬝ᵥ (M *ᵥ ψ)).re)
    (jwAnnihilate_conjTranspose_anticomm k j j)
  simp only [↓reduceIte, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    Matrix.one_mulVec, re_star_dotProduct_self] at hid
  have h1 : (star ψ ⬝ᵥ (((jwAnnihilate k j)ᴴ * jwAnnihilate k j) *ᵥ ψ)).re =
      vecNormSq (jwAnnihilate k j *ᵥ ψ) := re_quadForm_conjTranspose_mul_self _ _
  have h2 : 0 ≤ (star ψ ⬝ᵥ ((jwAnnihilate k j * (jwAnnihilate k j)ᴴ) *ᵥ ψ)).re := by
    have hc : jwAnnihilate k j * (jwAnnihilate k j)ᴴ =
        ((jwAnnihilate k j)ᴴ)ᴴ * (jwAnnihilate k j)ᴴ := by
      rw [Matrix.conjTranspose_conjTranspose]
    rw [hc, re_quadForm_conjTranspose_mul_self]
    exact vecNormSq_nonneg _
  linarith

lemma oneBodyHamiltonian_vecMulVec_pair {N : ℕ} (x y : Fin N → ℝ) :
    oneBodyHamiltonian (Matrix.vecMulVec x y) =
      ∑ σ : Fin 2, (jwMode x σ)ᴴ * jwMode y σ := by
  simp only [oneBodyHamiltonian, Matrix.vecMulVec_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hconj : (jwMode x σ)ᴴ =
      ∑ p : Fin N, (x p : ℂ) • (jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ := by
    simp [jwMode, jwLinearMode, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul]
  rw [hconj, jwMode, jwLinearMode, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp [smul_smul, mul_comm, -Complex.ofReal_mul]

lemma re_oneBody_vecMulVec_self_nonneg {N : ℕ} (u : Fin N → ℝ) (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    0 ≤ (star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec u u) *ᵥ ψ)).re := by
  rw [oneBodyHamiltonian_vecMulVec, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    orbitalNumberOp_eq_jwMode, orbitalNumberOp_eq_jwMode,
    re_quadForm_conjTranspose_mul_self, re_quadForm_conjTranspose_mul_self]
  linarith [vecNormSq_nonneg (jwMode u 0 *ᵥ ψ), vecNormSq_nonneg (jwMode u 1 *ᵥ ψ)]

lemma re_oneBody_vecMulVec_self_le {N : ℕ} (u : Fin N → ℝ) (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    (star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec u u) *ᵥ ψ)).re ≤
      (2 * ∑ p : Fin N, u p ^ 2) * vecNormSq ψ := by
  rw [oneBodyHamiltonian_vecMulVec, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
    orbitalNumberOp_eq_jwMode, orbitalNumberOp_eq_jwMode,
    re_quadForm_conjTranspose_mul_self, re_quadForm_conjTranspose_mul_self]
  linarith [jwMode_vecNormSq_le u 0 ψ, jwMode_vecNormSq_le u 1 ψ]

lemma abs_re_oneBody_vecMulVec_le {N : ℕ} (x y : Fin N → ℝ) (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    |(star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec x y) *ᵥ ψ)).re| ≤
      (2 * √(∑ p : Fin N, x p ^ 2) * √(∑ p : Fin N, y p ^ 2)) * vecNormSq ψ := by
  rw [oneBodyHamiltonian_vecMulVec_pair, Fin.sum_univ_two, Matrix.add_mulVec, dotProduct_add,
    Complex.add_re, star_dotProduct_conjTranspose_mul_mulVec,
    star_dotProduct_conjTranspose_mul_mulVec]
  have hσ : ∀ σ : Fin 2, |(star (jwMode x σ *ᵥ ψ) ⬝ᵥ (jwMode y σ *ᵥ ψ)).re| ≤
      √(∑ p : Fin N, x p ^ 2) * √(∑ p : Fin N, y p ^ 2) * vecNormSq ψ := by
    intro σ
    calc |(star (jwMode x σ *ᵥ ψ) ⬝ᵥ (jwMode y σ *ᵥ ψ)).re|
        ≤ √(vecNormSq (jwMode x σ *ᵥ ψ)) * √(vecNormSq (jwMode y σ *ᵥ ψ)) :=
          abs_re_star_dotProduct_le _ _
      _ ≤ √((∑ p, x p ^ 2) * vecNormSq ψ) * √((∑ p, y p ^ 2) * vecNormSq ψ) := by
          gcongr
          · exact jwMode_vecNormSq_le x σ ψ
          · exact jwMode_vecNormSq_le y σ ψ
      _ = √(∑ p, x p ^ 2) * √(∑ p, y p ^ 2) * vecNormSq ψ := by
          rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
            Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          have hsq : √(vecNormSq ψ) * √(vecNormSq ψ) = vecNormSq ψ :=
            Real.mul_self_sqrt (vecNormSq_nonneg ψ)
          linear_combination √(∑ p, x p ^ 2) * √(∑ p, y p ^ 2) * hsq
  calc |(star (jwMode x 0 *ᵥ ψ) ⬝ᵥ (jwMode y 0 *ᵥ ψ)).re +
          (star (jwMode x 1 *ᵥ ψ) ⬝ᵥ (jwMode y 1 *ᵥ ψ)).re|
      ≤ |(star (jwMode x 0 *ᵥ ψ) ⬝ᵥ (jwMode y 0 *ᵥ ψ)).re| +
          |(star (jwMode x 1 *ᵥ ψ) ⬝ᵥ (jwMode y 1 *ᵥ ψ)).re| := abs_add_le _ _
    _ ≤ _ := by linarith [hσ 0, hσ 1]

lemma abs_re_oneBody_matrix_le {N : ℕ} (E : Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    |(star ψ ⬝ᵥ (oneBodyHamiltonian E *ᵥ ψ)).re| ≤
      (2 * ∑ p : Fin N, ∑ q : Fin N, |E p q|) * vecNormSq ψ := by
  simp only [oneBodyHamiltonian, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hterm : ∀ (σ : Fin 2) (p q : Fin N),
      |E p q * (star ψ ⬝ᵥ (((jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ *
        jwAnnihilate (2 * N) (spinOrbital N q σ)) *ᵥ ψ)).re| ≤
      |E p q| * vecNormSq ψ := by
    intro σ p q
    rw [abs_mul, star_dotProduct_conjTranspose_mul_mulVec]
    have hcs : |(star (jwAnnihilate (2 * N) (spinOrbital N p σ) *ᵥ ψ) ⬝ᵥ
        (jwAnnihilate (2 * N) (spinOrbital N q σ) *ᵥ ψ)).re| ≤ vecNormSq ψ := by
      calc |(star (jwAnnihilate (2 * N) (spinOrbital N p σ) *ᵥ ψ) ⬝ᵥ
              (jwAnnihilate (2 * N) (spinOrbital N q σ) *ᵥ ψ)).re|
          ≤ √(vecNormSq (jwAnnihilate (2 * N) (spinOrbital N p σ) *ᵥ ψ)) *
              √(vecNormSq (jwAnnihilate (2 * N) (spinOrbital N q σ) *ᵥ ψ)) :=
            abs_re_star_dotProduct_le _ _
        _ ≤ √(vecNormSq ψ) * √(vecNormSq ψ) := by
            gcongr <;> exact jwAnnihilate_vecNormSq_le _ ψ
        _ = vecNormSq ψ := Real.mul_self_sqrt (vecNormSq_nonneg ψ)
    gcongr
  calc |∑ σ : Fin 2, ∑ p : Fin N, ∑ q : Fin N, E p q *
          (star ψ ⬝ᵥ (((jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ *
            jwAnnihilate (2 * N) (spinOrbital N q σ)) *ᵥ ψ)).re|
      ≤ ∑ σ : Fin 2, ∑ p : Fin N, ∑ q : Fin N, |E p q *
          (star ψ ⬝ᵥ (((jwAnnihilate (2 * N) (spinOrbital N p σ))ᴴ *
            jwAnnihilate (2 * N) (spinOrbital N q σ)) *ᵥ ψ)).re| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun σ _ ↦ ?_)
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ ↦
          Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _σ : Fin 2, ∑ p : Fin N, ∑ q : Fin N, |E p q| * vecNormSq ψ :=
        Finset.sum_le_sum fun σ _ ↦ Finset.sum_le_sum fun p _ ↦
          Finset.sum_le_sum fun q _ ↦ hterm σ p q
    _ = (2 * ∑ p : Fin N, ∑ q : Fin N, |E p q|) * vecNormSq ψ := by
        rw [Fin.sum_univ_two]
        simp_rw [← Finset.sum_mul]
        ring

lemma re_oneBody_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    (star ψ ⬝ᵥ (oneBodyHamiltonian (A + B) *ᵥ ψ)).re =
      (star ψ ⬝ᵥ (oneBodyHamiltonian A *ᵥ ψ)).re +
        (star ψ ⬝ᵥ (oneBodyHamiltonian B *ᵥ ψ)).re := by
  rw [oneBodyHamiltonian_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma re_oneBody_sub {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    (star ψ ⬝ᵥ (oneBodyHamiltonian (A - B) *ᵥ ψ)).re =
      (star ψ ⬝ᵥ (oneBodyHamiltonian A *ᵥ ψ)).re -
        (star ψ ⬝ᵥ (oneBodyHamiltonian B *ᵥ ψ)).re := by
  rw [oneBodyHamiltonian_sub, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

lemma re_oneBody_sum {ι : Type*} [Fintype ι] {N : ℕ} (f : ι → Matrix (Fin N) (Fin N) ℝ)
    (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    (star ψ ⬝ᵥ (oneBodyHamiltonian (∑ i, f i) *ᵥ ψ)).re =
      ∑ i, (star ψ ⬝ᵥ (oneBodyHamiltonian (f i) *ᵥ ψ)).re := by
  rw [oneBodyHamiltonian_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]

/-! ### 3. 96-Bit `Nat` SIMD Packing Soundness -/

/-- Forces strict evaluation of a `Nat` argument before applying `f` during kernel reduction. -/
def forceNat {α : Type*} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn (Nat.add x 1) (f 0) f

@[simp]
lemma forceNat_eq {α : Type*} (x : ℕ) (f : ℕ → α) : forceNat x f = f x := rfl

/-- Forces strict evaluation of an `Int` argument before applying `f` during kernel reduction. -/
def forceInt {α : Type*} (z : ℤ) (f : ℤ → α) : α :=
  match z with
  | Int.ofNat n => forceNat n fun n' ↦ f (Int.ofNat n')
  | Int.negSucc n => forceNat n fun n' ↦ f (Int.negSucc n')

@[simp]
lemma forceInt_eq {α : Type*} (z : ℤ) (f : ℤ → α) : forceInt z f = f z := by
  cases z <;> rfl

/-- Forces strict evaluation of both endpoints of a `Nat × Nat`
interval during kernel reduction. -/
def forceNatIv {α : Type*} (iv : ℕ × ℕ) (f : ℕ → ℕ → α) : α :=
  match iv with
  | (lo0, hi0) => forceNat lo0 fun lo ↦ forceNat hi0 fun hi ↦ f lo hi

@[simp]
lemma forceNatIv_eq {α : Type*} (iv : ℕ × ℕ) (f : ℕ → ℕ → α) :
    forceNatIv iv f = f iv.1 iv.2 := by
  rcases iv with ⟨lo0, hi0⟩
  rfl

/-- Forces strict evaluation of a pair of `Nat × Nat` intervals
during kernel reduction. -/
def forcePairNatIv {α : Type*} (sc : (ℕ × ℕ) × (ℕ × ℕ))
    (f : (ℕ × ℕ) → (ℕ × ℕ) → α) : α :=
  match sc with
  | (s0, c0) =>
      forceNatIv s0 fun slo shi ↦
      forceNatIv c0 fun clo chi ↦ f (slo, shi) (clo, chi)

@[simp]
lemma forcePairNatIv_eq {α : Type*} (sc : (ℕ × ℕ) × (ℕ × ℕ))
    (f : (ℕ × ℕ) → (ℕ × ℕ) → α) : forcePairNatIv sc f = f sc.1 sc.2 := by
  rcases sc with ⟨⟨slo, shi⟩, ⟨clo, chi⟩⟩
  rfl

/-- Strictly evaluates all elements and spine cells of a `List ℕ` during kernel reduction. -/
def evalListNat : List ℕ → List ℕ
  | [] => []
  | x :: xs => forceNat x fun x' ↦
      match evalListNat xs with
      | [] => [x']
      | y :: ys => x' :: y :: ys

lemma evalListNat_eq (xs : List ℕ) : evalListNat xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [evalListNat, forceNat_eq, ih]
      cases xs <;> rfl

/-- Binds a strictly evaluated `List ℕ` before applying `f` during kernel reduction. -/
def withListNat {α : Type*} (xs : List ℕ) (f : List ℕ → α) : α :=
  match evalListNat xs with
  | [] => f []
  | y :: ys => f (y :: ys)

@[simp]
lemma withListNat_eq {α : Type*} (xs : List ℕ) (f : List ℕ → α) :
    withListNat xs f = f xs := by
  unfold withListNat
  rw [evalListNat_eq]
  cases xs <;> rfl

/-- Strictly evaluates all elements and spine cells of a `List ℤ` during kernel reduction. -/
def evalListInt : List ℤ → List ℤ
  | [] => []
  | x :: xs => forceInt x fun x' ↦
      match evalListInt xs with
      | [] => [x']
      | y :: ys => x' :: y :: ys

lemma evalListInt_eq (xs : List ℤ) : evalListInt xs = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [evalListInt, forceInt_eq, ih]
      cases xs <;> rfl

/-- Binds a strictly evaluated `List ℤ` before applying `f` during kernel reduction. -/
def withListInt {α : Type*} (xs : List ℤ) (f : List ℤ → α) : α :=
  match evalListInt xs with
  | [] => f []
  | y :: ys => f (y :: ys)

@[simp]
lemma withListInt_eq {α : Type*} (xs : List ℤ) (f : List ℤ → α) :
    withListInt xs f = f xs := by
  unfold withListInt
  rw [evalListInt_eq]
  cases xs <;> rfl

/-- Strictly evaluates all rows and entries of a `List (List ℤ)` during kernel reduction. -/
def evalMatInt : List (List ℤ) → List (List ℤ)
  | [] => []
  | r :: rs => withListInt r fun r' ↦
      match evalMatInt rs with
      | [] => [r']
      | s :: ss => r' :: s :: ss

lemma evalMatInt_eq (rs : List (List ℤ)) : evalMatInt rs = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [evalMatInt, withListInt_eq, ih]
      cases rs <;> rfl

/-- Binds a strictly evaluated `List (List ℤ)` before applying `f` during kernel reduction. -/
def withMatInt {α : Type*} (rs : List (List ℤ)) (f : List (List ℤ) → α) : α :=
  match evalMatInt rs with
  | [] => f []
  | s :: ss => f (s :: ss)

@[simp]
lemma withMatInt_eq {α : Type*} (rs : List (List ℤ)) (f : List (List ℤ) → α) :
    withMatInt rs f = f rs := by
  unfold withMatInt
  rw [evalMatInt_eq]
  cases rs <;> rfl

/-- Packs a list of `Nat` lanes `< B` into a single `Nat` in radix `B`. -/
def packBase (B : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => forceNat (packBase B xs) fun hi ↦ forceNat (x + hi * B) id

lemma packBase_cons (B x : ℕ) (xs : List ℕ) :
    packBase B (x :: xs) = x + packBase B xs * B := rfl

/-- Unpacks `k` `Nat` lanes from a radix-`B` packed `Nat` word. -/
def unpackBase (B : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, w =>
      forceNat (w % B) fun lane ↦
      forceNat (w / B) fun w' ↦
        lane :: unpackBase B k w'

lemma unpackBase_packBase (B : ℕ) (xs : List ℕ) (hxs : ∀ x ∈ xs, x < B) :
    unpackBase B xs.length (packBase B xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xt ih =>
      have hx : x < B := hxs x List.mem_cons_self
      have hB : 0 < B := Nat.zero_lt_of_lt hx
      have hm1 : (x + packBase B xt * B) % B = x := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
      have hm2 : (x + packBase B xt * B) / B = packBase B xt := by
        rw [Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hx, zero_add]
      simp only [List.length_cons, unpackBase, packBase_cons, forceNat_eq, hm1, hm2]
      congr 1
      exact ih fun a ha ↦ hxs a (List.mem_cons_of_mem x ha)

lemma packBase_replicate_zero (B n : ℕ) : packBase B (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, packBase_cons, ih]

lemma packBase_zipWith_add (B : ℕ) (xs : List ℕ) : ∀ (ys : List ℕ), xs.length = ys.length →
    packBase B (List.zipWith (· + ·) xs ys) = packBase B xs + packBase B ys := by
  induction xs with
  | nil =>
      intro ys hlen
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      intro ys hlen
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.zipWith_cons_cons, packBase_cons, ih ys hlen]
          ring

lemma packBase_map_mul (B c : ℕ) (xs : List ℕ) :
    packBase B (xs.map (c * ·)) = c * packBase B xs := by
  induction xs with
  | nil => simp [packBase]
  | cons x xs ih => simp only [List.map_cons, packBase_cons, ih]; ring

/-- Computes a weighted dot product over radix-packed `Nat` words. -/
def dotPacked : List ℕ → List ℕ → ℕ → ℕ
  | c :: cs, p :: ps, acc =>
      forceNat (acc + c * p) fun acc' ↦ dotPacked cs ps acc'
  | _, _, acc => acc

/-- Reference lane-wise linear combination $\text{acc} + \sum_j c_j v_j$ over `List ℕ`. -/
def vecLinearComb : List ℕ → List (List ℕ) → List ℕ → List ℕ
  | c :: cs, v :: vs, acc =>
      vecLinearComb cs vs (List.zipWith (fun a x ↦ a + c * x) acc v)
  | _, _, acc => acc

lemma dotPacked_eq_packBase_vecLinearComb {K : ℕ} (B : ℕ) (cs : List ℕ) :
    ∀ (vs : List (List ℕ)) (acc : List ℕ),
      (∀ v ∈ vs, v.length = K) → acc.length = K →
      dotPacked cs (vs.map (packBase B)) (packBase B acc) =
        packBase B (vecLinearComb cs vs acc) := by
  induction cs with
  | nil => intro _ _ _ _; rfl
  | cons c cs ih =>
      intro vs acc hvs hacc
      cases vs with
      | nil => rfl
      | cons v vs =>
          have hv : v.length = K := hvs v List.mem_cons_self
          have hcomb : List.zipWith (fun a x ↦ a + c * x) acc v =
              List.zipWith (· + ·) acc (v.map (c * ·)) := by
            clear hvs cs vs ih hacc hv
            induction acc generalizing v with
            | nil => simp
            | cons a as iha =>
                cases v with
                | nil => simp
                | cons x xs => simp [iha xs]
          have hpack : packBase B acc + c * packBase B v =
              packBase B (List.zipWith (fun a x ↦ a + c * x) acc v) := by
            rw [hcomb, packBase_zipWith_add B acc (v.map (c * ·)) (by simp [hacc, hv]),
              packBase_map_mul]
          simp only [List.map_cons, dotPacked, forceNat_eq, vecLinearComb, hpack]
          exact ih vs _ (fun u hu ↦ hvs u (List.mem_cons_of_mem v hu)) (by simp [hacc, hv])

/-! ### 5b. List Indexing & `evalWeightedGram` Soundness -/

lemma zipWith_getD {α β γ : Type*} (f : α → β → γ) (da : α) (db : β) (dc : γ) :
    ∀ (as : List α) (bs : List β) (q : ℕ), q < as.length → q < bs.length →
      (List.zipWith f as bs).getD q dc = f (as.getD q da) (bs.getD q db) := by
  intro as
  induction as with
  | nil => intro _ _ hq; simp at hq
  | cons a as ih =>
      intro bs q hqa hqb
      cases bs with
      | nil => simp at hqb
      | cons b bs =>
          cases q with
          | zero => rfl
          | succ q =>
              exact ih bs q (Nat.lt_of_succ_lt_succ hqa) (Nat.lt_of_succ_lt_succ hqb)

lemma map_getD {α β : Type*} (f : α → β) (da : α) (db : β) :
    ∀ (as : List α) (q : ℕ), q < as.length → (as.map f).getD q db = f (as.getD q da) := by
  intro as
  induction as with
  | nil => intro _ hq; simp at hq
  | cons a as ih =>
      intro q hq
      cases q with
      | zero => rfl
      | succ q => exact ih q (Nat.lt_of_succ_lt_succ hq)

lemma replicate_getD {α : Type*} (n : ℕ) (v d : α) :
    ∀ q < n, (List.replicate n v).getD q d = v := by
  induction n with
  | zero => intro _ hq; omega
  | succ n ih =>
      intro q hq
      cases q with
      | zero => rfl
      | succ q => exact ih q (Nat.lt_of_succ_lt_succ hq)

lemma getD_mem_of_lt {α : Type*} :
    ∀ (xs : List α) (d : α) {q : ℕ}, q < xs.length → xs.getD q d ∈ xs := by
  intro xs d
  induction xs with
  | nil => intro _ hq; simp at hq
  | cons x xt ih =>
      intro q hq
      cases q with
      | zero => exact List.mem_cons_self
      | succ q => exact List.mem_cons_of_mem x (ih (Nat.lt_of_succ_lt_succ hq))

lemma vecLinearComb_length {K : ℕ} (cs : List ℕ) :
    ∀ (vs : List (List ℕ)) (acc : List ℕ),
      (∀ v ∈ vs, v.length = K) → acc.length = K →
      (vecLinearComb cs vs acc).length = K := by
  induction cs with
  | nil => intro _ acc _ hacc; exact hacc
  | cons c cs ih =>
      intro vs acc hvs hacc
      cases vs with
      | nil => exact hacc
      | cons v vs =>
          have hv : v.length = K := hvs v List.mem_cons_self
          exact ih vs _ (fun u hu ↦ hvs u (List.mem_cons_of_mem v hu)) (by simp [hacc, hv])

lemma vecLinearComb_bound {K : ℕ} (Bw Bu : ℕ) (cs : List ℕ) :
    ∀ (vs : List (List ℕ)) (acc : List ℕ) (Bacc : ℕ),
      (∀ v ∈ vs, v.length = K ∧ ∀ x ∈ v, x ≤ Bu) →
      acc.length = K → (∀ a ∈ acc, a ≤ Bacc) →
      (∀ w ∈ cs, w ≤ Bw) →
      ∀ y ∈ vecLinearComb cs vs acc, y ≤ Bacc + cs.length * (Bw * Bu) := by
  induction cs with
  | nil =>
      intro _ acc Bacc _ _ hacc _ y hy
      simpa using hacc y hy
  | cons c cs ih =>
      intro vs acc Bacc hvs haccL haccB hcs y hy
      cases vs with
      | nil =>
          have := haccB y hy
          exact le_trans this (Nat.le_add_right _ _)
      | cons v vs =>
          have hv := hvs v List.mem_cons_self
          have hc : c ≤ Bw := hcs c List.mem_cons_self
          have hzB : ∀ z ∈ List.zipWith (fun a x ↦ a + c * x) acc v, z ≤ Bacc + Bw * Bu := by
            have hv2 : ∀ x ∈ v, x ≤ Bu := hv.2
            clear ih hy hvs vs cs hcs haccL hv
            revert hv2 haccB
            induction acc generalizing v with
            | nil => simp
            | cons a as iha =>
                intro haccB hv2
                cases v with
                | nil => simp
                | cons x xs =>
                    intro z hz
                    simp only [List.zipWith_cons_cons, List.mem_cons] at hz
                    rcases hz with rfl | hz
                    · have ha : a ≤ Bacc := haccB a List.mem_cons_self
                      have hx : x ≤ Bu := hv2 x List.mem_cons_self
                      exact Nat.add_le_add ha (Nat.mul_le_mul hc hx)
                    · exact iha (v := xs)
                        (fun t ht ↦ haccB t (List.mem_cons_of_mem a ht))
                        (fun t ht ↦ hv2 t (List.mem_cons_of_mem x ht)) z hz
          have hstep := ih vs (List.zipWith (fun a x ↦ a + c * x) acc v) (Bacc + Bw * Bu)
            (fun u hu ↦ hvs u (List.mem_cons_of_mem v hu))
            (by simp [haccL, hv.1]) hzB
            (fun w hw ↦ hcs w (List.mem_cons_of_mem c hw)) y hy
          simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (Bw * Bu)] using hstep

lemma vecLinearComb_getD {K : ℕ} (cs : List ℕ) :
    ∀ (vs : List (List ℕ)) (acc : List ℕ),
      cs.length = vs.length → (∀ v ∈ vs, v.length = K) → acc.length = K →
      ∀ q < K, (vecLinearComb cs vs acc).getD q 0 =
        acc.getD q 0 + (List.zipWith (fun w v ↦ w * v.getD q 0) cs vs).sum := by
  induction cs with
  | nil =>
      intro vs acc _ _ _ q _
      simp [vecLinearComb]
  | cons c cs ih =>
      intro vs acc hlen hvs hacc q hq
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hv : v.length = K := hvs v List.mem_cons_self
          have hstep := ih vs (List.zipWith (fun a x ↦ a + c * x) acc v) hlen
            (fun u hu ↦ hvs u (List.mem_cons_of_mem v hu)) (by simp [hacc, hv]) q hq
          rw [vecLinearComb, hstep, zipWith_getD _ 0 0 0 acc v q (hacc ▸ hq) (hv ▸ hq),
            List.zipWith_cons_cons, List.sum_cons, Nat.add_assoc]

/-- Strictly evaluates `packBase B` across each vector in a list. -/
def mapPackBase (B : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | u :: us => forceNat (packBase B u) fun p ↦ p :: mapPackBase B us

lemma mapPackBase_eq_map (B : ℕ) (us : List (List ℕ)) : mapPackBase B us = us.map (packBase B) := by
  induction us with
  | nil => rfl
  | cons u us ih => simp [mapPackBase, forceNat_eq, ih]

/-- Shifts a bounded signed integer `z` (`|z| ≤ m`) to a nonnegative `Nat`
`z + m` without typeclass overhead during kernel reduction. -/
def shiftToNat (m : ℕ) : ℤ → ℕ
  | Int.ofNat n => forceNat (m + n) fun k ↦ k
  | Int.negSucc n => forceNat (m - (n + 1)) fun k ↦ k

lemma shiftToNat_spec {m : ℕ} {z : ℤ} (h : z.natAbs ≤ m) :
    shiftToNat m z ≤ 2 * m ∧ ((shiftToNat m z : ℕ) : ℤ) = z + (m : ℤ) := by
  cases z <;> simp only [Int.natAbs, shiftToNat, forceNat_eq, Int.ofNat_eq_natCast] at h ⊢ <;>
    omega

/-- Tail-recursive integer list sum helper avoiding `HAdd` typeclass overhead. -/
def fastIntSumAux : List ℤ → ℤ → ℤ
  | [], acc => acc
  | x :: xs, acc => forceInt (Int.add acc x) fun acc' ↦ fastIntSumAux xs acc'

lemma fastIntSumAux_eq :
    ∀ (xs : List ℤ) (acc : ℤ), fastIntSumAux xs acc = acc + xs.sum
  | [], acc => by simp [fastIntSumAux]
  | x :: xs, acc => by
      simp only [fastIntSumAux, forceInt_eq]
      change fastIntSumAux xs (acc + x) = acc + (x :: xs).sum
      rw [fastIntSumAux_eq xs (acc + x), List.sum_cons, add_assoc]

/-- Fast integer list sum equivalent to `List.sum`. -/
def fastIntSum (xs : List ℤ) : ℤ :=
  fastIntSumAux xs 0

@[simp]
lemma fastIntSum_eq (xs : List ℤ) : fastIntSum xs = xs.sum := by
  rw [fastIntSum, fastIntSumAux_eq, zero_add]

/-- Extracts `K` coordinate slices `(vs.map fun v ↦ v.getD p 0)` in $O(K \cdot |vs|)$ time. -/
def transposeCols : ℕ → List (List ℤ) → List (List ℤ)
  | 0, _ => []
  | k + 1, vs =>
      withListInt (vs.map fun v ↦ v.headD 0) fun row ↦
        row :: transposeCols k (vs.map List.tail)

lemma headD_eq_getD_zero (v : List ℤ) : v.headD 0 = v.getD 0 0 := by
  cases v <;> rfl

lemma tail_getD_eq_getD_succ (v : List ℤ) (q : ℕ) :
    v.tail.getD q 0 = v.getD (q + 1) 0 := by
  cases v <;> rfl

lemma transposeCols_eq :
    ∀ (K : ℕ) (vs : List (List ℤ)),
      transposeCols K vs = (List.range K).map fun p ↦ vs.map fun v ↦ v.getD p 0
  | 0, _ => rfl
  | k + 1, vs => by
      rw [transposeCols, withListInt_eq, List.range_succ_eq_map, List.map_cons, List.map_map,
        transposeCols_eq k (vs.map List.tail)]
      congr 1
      · exact List.map_congr_left fun v _ ↦ headD_eq_getD_zero v
      · refine List.map_congr_left fun q _ ↦ ?_
        rw [Function.comp_apply, List.map_map]
        exact List.map_congr_left fun v _ ↦ tail_getD_eq_getD_succ v q

lemma zipWith_intMul_map_getD :
    ∀ (cs : List ℤ) (vs : List (List ℤ)) (p : ℕ),
      List.zipWith Int.mul cs (vs.map fun v ↦ v.getD p 0) =
        List.zipWith (fun c v ↦ c * v.getD p 0) cs vs
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | c :: cs, v :: vs, p => by
      simp only [List.map_cons, List.zipWith_cons_cons, zipWith_intMul_map_getD cs vs p]
      rfl

lemma map_zipWith_transposeCols (K : ℕ) (cs : List ℤ) (vs : List (List ℤ)) :
    (transposeCols K vs).map (fun colP ↦ List.zipWith Int.mul cs colP) =
      (List.range K).map fun p ↦ List.zipWith (fun c v ↦ c * v.getD p 0) cs vs := by
  rw [transposeCols_eq, List.map_map]
  refine List.map_congr_left fun p _ ↦ ?_
  exact zipWith_intMul_map_getD cs vs p

/-- Kernel boolean precondition checking lane bounds and non-overflow
for `evalWeightedGram`. -/
def checkGramPrecond (B K shiftU biasC : ℕ) (cs : List ℤ) (vs sRows : List (List ℤ)) : Bool :=
  Nat.ble 1 B && Nat.beq cs.length vs.length &&
    vs.all (fun v ↦ Nat.beq v.length K &&
      v.all fun x ↦ Nat.ble x.natAbs shiftU) &&
    sRows.all (fun r ↦ r.all fun z ↦ Nat.ble z.natAbs biasC) &&
    Nat.ble (cs.length * ((2 * biasC) * (2 * shiftU)) + 1) B &&
    Nat.ble (cs.length * (1 * (2 * shiftU)) + 1) B

/-- Evaluates the integer weighted Gram matrix $\sum_j c_j v_j v_j^T$
via radix-`B` SIMD packing. -/
def evalWeightedGram (B0 K shiftU0 biasC0 : ℕ) (cs0 : List ℤ) (vs0 : List (List ℤ)) :
    Option (List (List ℤ)) :=
  forceNat B0 fun B ↦
  forceNat shiftU0 fun shiftU ↦
  forceNat biasC0 fun biasC ↦
  withListInt cs0 fun cs ↦
  withMatInt vs0 fun vs ↦
  withMatInt ((transposeCols K vs).map fun colP ↦ List.zipWith Int.mul cs colP) fun sRows ↦
  if checkGramPrecond B K shiftU biasC cs vs sRows then
    let uVecs : List (List ℕ) := vs.map fun v ↦ v.map (shiftToNat shiftU)
    withListNat (mapPackBase B uVecs) fun packedU ↦
    withListNat (unpackBase B K (dotPacked (List.replicate cs.length 1) packedU 0))
      fun colSumU ↦
    withListInt (colSumU.map fun colSum ↦ Int.mul (Int.ofNat biasC) (Int.ofNat colSum))
      fun biasColTerms ↦
    withMatInt (sRows.map fun sRowList ↦
      withListNat (sRowList.map (shiftToNat biasC)) fun wRow ↦
      withListNat (unpackBase B K (dotPacked wRow packedU 0)) fun lanes ↦
      forceInt (Int.mul (Int.ofNat shiftU) (fastIntSum sRowList)) fun shiftTerm ↦
        List.zipWith
          (fun (lane : ℕ) (bTerm : ℤ) ↦ Int.sub (Int.sub (Int.ofNat lane) shiftTerm) bTerm)
          lanes biasColTerms)
      fun outRows ↦ some outRows
  else
    none

lemma gram_row_combine (shiftU biasC : ℕ) :
    ∀ (cs : List ℤ) (vs : List (List ℤ)) (p q : ℕ),
      cs.length = vs.length →
      (∀ v ∈ vs, q < v.length ∧ (v.getD q 0).natAbs ≤ shiftU) →
      (∀ z ∈ List.zipWith (fun c v ↦ c * v.getD p 0) cs vs, z.natAbs ≤ biasC) →
      (((List.zipWith (fun w (u : List ℕ) ↦ w * u.getD q 0)
          ((List.zipWith (fun c (v : List ℤ) ↦ c * v.getD p 0) cs vs).map
            (shiftToNat biasC))
          (vs.map fun v ↦ v.map (shiftToNat shiftU))).sum : ℕ) : ℤ) -
        (shiftU : ℤ) * (List.zipWith (fun c (v : List ℤ) ↦ c * v.getD p 0) cs vs).sum -
        (biasC : ℤ) * (((List.zipWith (fun w (u : List ℕ) ↦ w * u.getD q 0)
          (List.replicate cs.length 1)
          (vs.map fun v ↦ v.map (shiftToNat shiftU))).sum : ℕ) : ℤ) =
        (List.zipWith (fun c (v : List ℤ) ↦ c * v.getD p 0 * v.getD q 0) cs vs).sum := by
  intro cs
  induction cs with
  | nil =>
      intro vs _ _ hlen _ _
      cases vs with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons c cs ih =>
      intro vs p q hlen hvq hzp
      cases vs with
      | nil => simp at hlen
      | cons v vs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hv0 := hvq v List.mem_cons_self
          have hz0 := hzp (c * v.getD p 0) List.mem_cons_self
          have hstep := ih vs p q hlen
            (fun u hu ↦ hvq u (List.mem_cons_of_mem v hu))
            (fun z hz ↦ hzp z (List.mem_cons_of_mem _ hz))
          have hmap_v : (v.map (shiftToNat shiftU)).getD q 0 =
              shiftToNat shiftU (v.getD q 0) :=
            map_getD (shiftToNat shiftU) 0 0 v q hv0.1
          simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
            List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul, hmap_v] at hstep ⊢
          have hto1 : ((shiftToNat biasC (c * v.getD p 0) : ℕ) : ℤ) =
              c * v.getD p 0 + (biasC : ℤ) := (shiftToNat_spec hz0).2
          have hto2 : ((shiftToNat shiftU (v.getD q 0) : ℕ) : ℤ) =
              v.getD q 0 + (shiftU : ℤ) := (shiftToNat_spec hv0.2).2
          rw [hto1, hto2]
          linear_combination hstep

theorem evalWeightedGram_sound {B K shiftU biasC : ℕ} {cs : List ℤ} {vs : List (List ℤ)}
    {rows : List (List ℤ)}
    (heval : evalWeightedGram B K shiftU biasC cs vs = some rows)
    {p q : ℕ} (hp : p < K) (hq : q < K) :
    (rows.getD p []).getD q 0 =
      (List.zipWith (fun c v ↦ c * v.getD p 0 * v.getD q 0) cs vs).sum := by
  unfold evalWeightedGram at heval
  simp only [forceNat_eq, forceInt_eq, withListInt_eq, withMatInt_eq, withListNat_eq,
    map_zipWith_transposeCols, fastIntSum_eq] at heval
  split_ifs at heval with hcond
  simp only [checkGramPrecond, Bool.and_eq_true, List.all_eq_true, List.mem_map,
    Nat.ble_eq, Nat.beq_eq, and_assoc] at hcond
  rcases hcond with ⟨_hBpos, hlen, hvs, hbias0, hboundW, hbound1⟩
  have hbias : ∀ r ∈ List.range K,
      ∀ z ∈ List.zipWith (fun c (v : List ℤ) ↦ c * v.getD r 0) cs vs, z.natAbs ≤ biasC :=
    fun r hr z hz ↦ hbias0 _ ⟨r, hr, rfl⟩ z hz
  injection heval with hrows
  subst hrows
  let uVecs : List (List ℕ) := vs.map fun v ↦ v.map (shiftToNat shiftU)
  have huLen : uVecs.length = cs.length := by simp [uVecs, hlen]
  have huSpec : ∀ u ∈ uVecs, u.length = K ∧ ∀ y ∈ u, y ≤ 2 * shiftU := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    refine ⟨by simp [(hvs v hv).1], ?_⟩
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact (shiftToNat_spec ((hvs v hv).2 x hx)).1
  have hdot : ∀ (ws : List ℕ) (Bw : ℕ), ws.length = cs.length → (∀ w ∈ ws, w ≤ Bw) →
      cs.length * (Bw * (2 * shiftU)) + 1 ≤ B →
      (unpackBase B K (dotPacked ws (mapPackBase B uVecs) 0)).length = K ∧
      ∀ r < K, (unpackBase B K (dotPacked ws (mapPackBase B uVecs) 0)).getD r 0 =
        (List.zipWith (fun w u ↦ w * u.getD r 0) ws uVecs).sum := by
    intro ws Bw hwlen hwB hBwLt
    have hdot_eq : dotPacked ws (mapPackBase B uVecs) 0 =
        packBase B (vecLinearComb ws uVecs (List.replicate K 0)) := by
      conv_lhs => rw [mapPackBase_eq_map, ← packBase_replicate_zero B K]
      exact dotPacked_eq_packBase_vecLinearComb B ws uVecs (List.replicate K 0)
        (fun u hu ↦ (huSpec u hu).1) List.length_replicate
    rw [hdot_eq]
    have hvlen : (vecLinearComb ws uVecs (List.replicate K 0)).length = K :=
      vecLinearComb_length ws uVecs (List.replicate K 0)
        (fun u hu ↦ (huSpec u hu).1) List.length_replicate
    have hvlt : ∀ y ∈ vecLinearComb ws uVecs (List.replicate K 0), y < B := by
      intro y hy
      have hle := vecLinearComb_bound Bw (2 * shiftU) ws uVecs (List.replicate K 0) 0
        huSpec List.length_replicate (by simp) hwB y hy
      rw [hwlen] at hle
      omega
    have hunp : unpackBase B K (packBase B (vecLinearComb ws uVecs (List.replicate K 0))) =
        vecLinearComb ws uVecs (List.replicate K 0) := by
      have h := unpackBase_packBase B (vecLinearComb ws uVecs (List.replicate K 0)) hvlt
      rwa [hvlen] at h
    rw [hunp]
    refine ⟨hvlen, fun r hr ↦ ?_⟩
    rw [vecLinearComb_getD ws uVecs (List.replicate K 0) (by omega)
      (fun u hu ↦ (huSpec u hu).1) List.length_replicate r hr,
      replicate_getD K 0 0 r hr, zero_add]
  have hcol := hdot (List.replicate cs.length 1) 1 List.length_replicate
    (fun w hw ↦ by simp [List.mem_replicate] at hw; omega) hbound1
  let sRowList : List ℤ := List.zipWith (fun c v ↦ c * v.getD p 0) cs vs
  let wRow : List ℕ := sRowList.map (shiftToNat biasC)
  have hwRowLen : wRow.length = cs.length := by simp [wRow, sRowList, hlen]
  have hwRowB : ∀ w ∈ wRow, w ≤ 2 * biasC := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨z, hz, rfl⟩
    exact (shiftToNat_spec (hbias p (List.mem_range.mpr hp) z hz)).1
  have hlanes := hdot wRow (2 * biasC) hwRowLen hwRowB hboundW
  rw [List.map_map]
  have hpRange : p < (List.range K).length := by simpa using hp
  rw [map_getD _ 0 [] (List.range K) p hpRange]
  have hrp : (List.range K).getD p 0 = p := by
    simp [List.getD_eq_getElem?_getD, hp]
  rw [hrp]
  dsimp only [Function.comp_def]
  rw [List.zipWith_map_right]
  change (List.zipWith
      (fun (lane colSum : ℕ) ↦
        (lane : ℤ) - (shiftU : ℤ) * sRowList.sum - (biasC : ℤ) * (colSum : ℤ))
      (unpackBase B K (dotPacked wRow (mapPackBase B uVecs) 0))
      (unpackBase B K (dotPacked (List.replicate cs.length 1) (mapPackBase B uVecs) 0))).getD q 0 =
        _
  have hq1 : q < (unpackBase B K (dotPacked wRow (mapPackBase B uVecs) 0)).length := by
    rw [hlanes.1]; exact hq
  have hq2 : q <
      (unpackBase B K (dotPacked (List.replicate cs.length 1) (mapPackBase B uVecs) 0)).length := by
    rw [hcol.1]; exact hq
  rw [zipWith_getD _ 0 0 0 _ _ q hq1 hq2, hlanes.2 q hq, hcol.2 q hq]
  exact gram_row_combine shiftU biasC cs vs p q hlen
    (fun v hv ↦ by
      have hqv : q < v.length := (hvs v hv).1 ▸ hq
      exact ⟨hqv, (hvs v hv).2 _ (getD_mem_of_lt v 0 hqv)⟩)
    (hbias p (List.mem_range.mpr hp))

/-! ### 4. Rank-1 Difference Bound & Trig Interval Soundness -/

lemma abs_re_oneBody_vecMulVec_diff_le {N : ℕ} {v vHat : Fin N → ℝ} {ε : ℝ}
    (hv : ∑ p : Fin N, v p ^ 2 = 1) (hε : 0 ≤ ε)
    (hdiff : ∑ p : Fin N, (v p - vHat p) ^ 2 ≤ ε ^ 2)
    (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    |(star ψ ⬝ᵥ (oneBodyHamiltonian
        (Matrix.vecMulVec v v - Matrix.vecMulVec vHat vHat) *ᵥ ψ)).re| ≤
      (4 * ε + 2 * ε ^ 2) * vecNormSq ψ := by
  let δ : Fin N → ℝ := v - vHat
  have hdecomp : Matrix.vecMulVec v v - Matrix.vecMulVec vHat vHat =
      Matrix.vecMulVec δ v + Matrix.vecMulVec v δ - Matrix.vecMulVec δ δ := by
    ext p q
    simp [δ, Matrix.vecMulVec_apply]
    ring
  have hsqrt_v : √(∑ p : Fin N, v p ^ 2) = 1 := by rw [hv, Real.sqrt_one]
  have hsqrt_δ : √(∑ p : Fin N, δ p ^ 2) ≤ ε :=
    (Real.sqrt_le_sqrt hdiff).trans_eq (Real.sqrt_sq hε)
  rw [hdecomp, oneBodyHamiltonian_sub, oneBodyHamiltonian_add,
    Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add,
    Complex.sub_re, Complex.add_re]
  have b1 := abs_re_oneBody_vecMulVec_le δ v ψ
  have b2 := abs_re_oneBody_vecMulVec_le v δ ψ
  have b3 := abs_re_oneBody_vecMulVec_le δ δ ψ
  rw [hsqrt_v, mul_one] at b1
  rw [hsqrt_v, mul_one] at b2
  have b1' : |(star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec δ v) *ᵥ ψ)).re| ≤
      (2 * ε) * vecNormSq ψ :=
    b1.trans (mul_le_mul_of_nonneg_right (by linarith) (vecNormSq_nonneg ψ))
  have b2' : |(star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec v δ) *ᵥ ψ)).re| ≤
      (2 * ε) * vecNormSq ψ :=
    b2.trans (mul_le_mul_of_nonneg_right (by linarith) (vecNormSq_nonneg ψ))
  have hδsq : √(∑ p : Fin N, δ p ^ 2) * √(∑ p : Fin N, δ p ^ 2) ≤ ε * ε :=
    mul_le_mul hsqrt_δ hsqrt_δ (Real.sqrt_nonneg _) hε
  have b3' : |(star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec δ δ) *ᵥ ψ)).re| ≤
      (2 * ε ^ 2) * vecNormSq ψ :=
    b3.trans (mul_le_mul_of_nonneg_right (by nlinarith) (vecNormSq_nonneg ψ))
  have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_sub (a + b) c, abs_add_le a b]
  linarith [htri (star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec δ v) *ᵥ ψ)).re
    (star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec v δ) *ᵥ ψ)).re
    (star ψ ⬝ᵥ (oneBodyHamiltonian (Matrix.vecMulVec δ δ) *ᵥ ψ)).re]

lemma abs_re_oneBody_smul_vecMulVec_diff_le {N : ℕ} (c : ℝ) {v vHat : Fin N → ℝ} {ε : ℝ}
    (hv : ∑ p : Fin N, v p ^ 2 = 1) (hε : 0 ≤ ε)
    (hdiff : ∑ p : Fin N, (v p - vHat p) ^ 2 ≤ ε ^ 2)
    (ψ : Fin (2 ^ (2 * N)) → ℂ) :
    |(star ψ ⬝ᵥ (oneBodyHamiltonian
        (c • (Matrix.vecMulVec v v - Matrix.vecMulVec vHat vHat)) *ᵥ ψ)).re| ≤
      |c| * ((4 * ε + 2 * ε ^ 2) * vecNormSq ψ) := by
  have h1 := abs_re_oneBody_vecMulVec_diff_le hv hε hdiff ψ
  rw [oneBodyHamiltonian_smul, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

/-- Fixed-point denominator $S = 2^{20} = 1048576$ for interval trigonometric bounds. -/
def ivScale : ℤ := 1048576

lemma nat_div_le_div (a : ℕ) {d : ℕ} (hd : 0 < d) :
    ((a / d : ℕ) : ℝ) ≤ (a : ℝ) / (d : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast Nat.div_mul_le_self a d

lemma div_le_nat_ceilDiv (a : ℕ) {d : ℕ} (hd : 0 < d) :
    (a : ℝ) / (d : ℝ) ≤ ((((d - 1) + a) / d : ℕ) : ℝ) := by
  have hmod := Nat.div_add_mod ((d - 1) + a) d
  have hlt := Nat.mod_lt ((d - 1) + a) hd
  rw [Nat.mul_comm] at hmod
  have hle : a ≤ (((d - 1) + a) / d) * d := by omega
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  exact_mod_cast hle

lemma nat_sub_le_of_nonneg (a b : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : (a : ℝ) - (b : ℝ) ≤ z) : ((a - b : ℕ) : ℝ) ≤ z := by
  rcases le_or_gt b a with h | h
  · rwa [Nat.cast_sub h]
  · simp [Nat.sub_eq_zero_of_le h.le, hz0]

lemma sub_le_nat_sub (a b : ℕ) : (a : ℝ) - (b : ℝ) ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_or_gt b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h.le
    linarith

/-- Clamps a `Nat` upper endpoint to `1048576` (`= 2^{20}`). -/
def capScale (x : ℕ) : ℕ :=
  if Nat.ble x 1048576 then x else 1048576

lemma capScale_le (x : ℕ) : capScale x ≤ 1048576 := by
  unfold capScale
  split_ifs with h
  · exact Nat.ble_eq.mp h
  · exact le_rfl

lemma le_capScale_div {x : ℕ} {z : ℝ} (hz1 : z ≤ 1)
    (hzx : z ≤ (x : ℝ) / 1048576) : z ≤ (capScale x : ℝ) / 1048576 := by
  unfold capScale
  split_ifs with h
  · exact hzx
  · push_cast; linarith

lemma cos_le_deg4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hdf : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (2 * t ^ 1 / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 24) (4 * t ^ 3 / 24) t :=
      (hasDerivAt_pow 4 t).div_const 24
    convert ((h1.sub h2).add h4).sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun t _ ↦ (hdf t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hdf t).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      linarith [Real.sin_ge_sub_cube ht0]
  have h0 : f 0 ≤ f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [f] at h0
  linarith [Real.cos_zero]

lemma sin_le_deg5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hdg : ∀ t : ℝ, HasDerivAt g (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (3 * t ^ 2 / 6) t :=
      (hasDerivAt_pow 3 t).div_const 6
    have h5 : HasDerivAt (fun t : ℝ ↦ t ^ 5 / 120) (5 * t ^ 4 / 120) t :=
      (hasDerivAt_pow 5 t).div_const 120
    convert ((h1.sub h3).add h5).sub (Real.hasDerivAt_sin t) using 1
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    · exact fun t _ ↦ (hdg t).continuousAt.continuousWithinAt
    · exact fun t _ ↦ (hdg t).hasDerivWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      linarith [cos_le_deg4 ht0]
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx) hx
  dsimp [g] at h0
  linarith [Real.sin_zero]

/-- Membership of $x \in \mathbb{R}$ in the scaled integer interval
$[\text{iv}.1 / S, \text{iv}.2 / S]$. -/
def InIv (iv : ℤ × ℤ) (x : ℝ) : Prop :=
  (iv.1 : ℝ) / (ivScale : ℝ) ≤ x ∧ x ≤ (iv.2 : ℝ) / (ivScale : ℝ)

/-- Membership of $x \in [0, 1]$ in a `1048576`-bounded `Nat × Nat` interval. -/
def InNatUnitIv (iv : ℕ × ℕ) (x : ℝ) : Prop :=
  iv.2 ≤ 1048576 ∧ (iv.1 : ℝ) / 1048576 ≤ x ∧ x ≤ (iv.2 : ℝ) / 1048576

lemma InNatUnitIv.nonneg_x {iv : ℕ × ℕ} {x : ℝ} (h : InNatUnitIv iv x) : 0 ≤ x :=
  le_trans (by positivity) h.2.1

/-- Sound `Nat` interval propagation for $(\sin 2z, \cos 2z)$ from
$(\sin z, \cos z)$ on $[0, \pi/4]$. -/
def doubleAngleNat (sc : (ℕ × ℕ) × (ℕ × ℕ)) : (ℕ × ℕ) × (ℕ × ℕ) :=
  forcePairNatIv sc fun s c ↦
  forceNat ((2 * s.1 * c.1) / 1048576) fun s2_lo ↦
  forceNat (capScale ((1048575 + 2 * s.2 * c.2) / 1048576)) fun s2_hi ↦
  forceNat (1048576 - (1048575 + 2 * s.2 * s.2) / 1048576) fun c2_lo ↦
  forceNat (1048576 - (2 * s.1 * s.1) / 1048576) fun c2_hi ↦
    ((s2_lo, s2_hi), (c2_lo, c2_hi))

lemma doubleAngleNat_sound {z : ℝ} {sc : (ℕ × ℕ) × (ℕ × ℕ)}
    (hz0 : 0 ≤ z) (hz : 2 * z ≤ π / 2)
    (hs : InNatUnitIv sc.1 (Real.sin z)) (hc : InNatUnitIv sc.2 (Real.cos z)) :
    InNatUnitIv (doubleAngleNat sc).1 (Real.sin (2 * z)) ∧
      InNatUnitIv (doubleAngleNat sc).2 (Real.cos (2 * z)) := by
  rcases sc with ⟨⟨slo, shi⟩, ⟨clo, chi⟩⟩
  simp only [doubleAngleNat, forcePairNatIv_eq, forceNat_eq]
  have hS : 0 < (1048576 : ℕ) := by norm_num
  have hcos2 : Real.cos (2 * z) = 1 - 2 * Real.sin z ^ 2 := by
    linear_combination Real.cos_two_mul z + 2 * Real.sin_sq_add_cos_sq z
  have hsin_nn : 0 ≤ Real.sin z := hs.nonneg_x
  have hcos_nn : 0 ≤ Real.cos z := hc.nonneg_x
  refine ⟨⟨capScale_le _, ?_, ?_⟩, ⟨Nat.sub_le _ _, ?_, ?_⟩⟩
  · calc (((2 * slo * clo) / 1048576 : ℕ) : ℝ) / 1048576
        ≤ ((2 * slo * clo : ℕ) : ℝ) / 1048576 / 1048576 := by
          gcongr; exact nat_div_le_div _ hS
      _ = 2 * ((slo : ℝ) / 1048576) * ((clo : ℝ) / 1048576) := by push_cast; ring
      _ ≤ 2 * Real.sin z * Real.cos z := by
          have := mul_le_mul hs.2.1 hc.2.1 (by positivity) hsin_nn
          linarith
      _ = Real.sin (2 * z) := (Real.sin_two_mul z).symm
  · refine le_capScale_div (Real.sin_le_one _) ?_
    calc Real.sin (2 * z) = 2 * Real.sin z * Real.cos z := Real.sin_two_mul z
      _ ≤ 2 * ((shi : ℝ) / 1048576) * ((chi : ℝ) / 1048576) := by
          have := mul_le_mul hs.2.2 hc.2.2 hcos_nn (by positivity)
          linarith
      _ = ((2 * shi * chi : ℕ) : ℝ) / 1048576 / 1048576 := by push_cast; ring
      _ ≤ (((1048575 + 2 * shi * chi) / 1048576 : ℕ) : ℝ) / 1048576 := by
          gcongr; exact div_le_nat_ceilDiv (2 * shi * chi) hS
  · have hcos2_nn : 0 ≤ Real.cos (2 * z) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hz⟩
    have hsq : Real.sin z ^ 2 ≤ ((shi : ℝ) / 1048576) ^ 2 :=
      pow_le_pow_left₀ hsin_nn hs.2.2 2
    have hceil : 2 * ((shi : ℝ) / 1048576) ^ 2 ≤
        (((1048575 + 2 * shi * shi) / 1048576 : ℕ) : ℝ) / 1048576 := by
      calc 2 * ((shi : ℝ) / 1048576) ^ 2
          = ((2 * shi * shi : ℕ) : ℝ) / 1048576 / 1048576 := by push_cast; ring
        _ ≤ (((1048575 + 2 * shi * shi) / 1048576 : ℕ) : ℝ) / 1048576 := by
            gcongr; exact div_le_nat_ceilDiv (2 * shi * shi) hS
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1048576)]
    refine nat_sub_le_of_nonneg _ _ (by positivity) ?_
    linarith [hcos2]
  · have hsq : ((slo : ℝ) / 1048576) ^ 2 ≤ Real.sin z ^ 2 :=
      pow_le_pow_left₀ (by positivity) hs.2.1 2
    have hfl : (((2 * slo * slo) / 1048576 : ℕ) : ℝ) / 1048576 ≤
        2 * ((slo : ℝ) / 1048576) ^ 2 := by
      calc (((2 * slo * slo) / 1048576 : ℕ) : ℝ) / 1048576
          ≤ ((2 * slo * slo : ℕ) : ℝ) / 1048576 / 1048576 := by
            gcongr; exact nat_div_le_div _ hS
        _ = 2 * ((slo : ℝ) / 1048576) ^ 2 := by push_cast; ring
    have hsub := sub_le_nat_sub 1048576 ((2 * slo * slo) / 1048576)
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1048576)]
    linarith [hcos2]

/-- Certified `Nat` enclosure of $(\sin(\pi m / 8192), \cos(\pi m / 8192))$
via two halvings and Taylor bounds. -/
def baseSimpleNat (m : ℕ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  forceNat ((100530944 * m) / 1000000) fun ylo ↦
  forceNat ((999999 + 100530976 * m) / 1000000) fun yhi ↦
  forceNat ((ylo * ylo) / 1048576) fun y2lo ↦
  forceNat ((1048575 + yhi * yhi) / 1048576) fun y2hi ↦
  forceNat ((1048575 + y2hi * y2hi) / 1048576) fun y4hi ↦
  let slo := ylo - (5 + (1048575 + y2hi * yhi) / 1048576) / 6
  let shi := capScale (yhi + (119 + (1048575 + y4hi * yhi) / 1048576) / 120 -
    ((y2lo * ylo) / 1048576) / 6)
  let clo := 1048576 - (1 + y2hi) / 2
  let chi := capScale (1048576 + (23 + y4hi) / 24 - y2lo / 2)
  doubleAngleNat (doubleAngleNat ((slo, shi), (clo, chi)))

lemma baseSimpleNat_sound {m : ℕ} (hm : m ≤ 2048) :
    InNatUnitIv (baseSimpleNat m).1 (Real.sin (π * (m : ℝ) / 8192)) ∧
      InNatUnitIv (baseSimpleNat m).2 (Real.cos (π * (m : ℝ) / 8192)) := by
  let y : ℝ := π * (m : ℝ) / 32768
  have hy_eq : π * (m : ℝ) / 8192 = 2 * (2 * y) := by dsimp [y]; ring
  rw [hy_eq]
  have hpi_lo : (3141592 : ℝ) / 1000000 < π := by linarith [Real.pi_gt_d6]
  have hpi_hi : π < (3141593 : ℝ) / 1000000 := by linarith [Real.pi_lt_d6]
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hm_real : (m : ℝ) ≤ 2048 := by exact_mod_cast hm
  have hy2_pi : 2 * y ≤ π / 2 := by dsimp [y]; nlinarith [Real.pi_pos]
  have hy4_pi : 2 * (2 * y) ≤ π / 2 := by dsimp [y]; nlinarith [Real.pi_pos]
  have hS : 0 < (1048576 : ℕ) := by norm_num
  have hM : 0 < (1000000 : ℕ) := by norm_num
  let ylo := (100530944 * m) / 1000000
  let yhi := (999999 + 100530976 * m) / 1000000
  let y2lo := (ylo * ylo) / 1048576
  let y2hi := (1048575 + yhi * yhi) / 1048576
  let y3lo := (y2lo * ylo) / 1048576
  let y3hi := (1048575 + y2hi * yhi) / 1048576
  let y4hi := (1048575 + y2hi * y2hi) / 1048576
  let y5hi := (1048575 + y4hi * yhi) / 1048576
  have hylo : (ylo : ℝ) / 1048576 ≤ y := by
    have h1 : (ylo : ℝ) ≤ ((100530944 * m : ℕ) : ℝ) / 1000000 := by
      simpa [ylo] using nat_div_le_div (100530944 * m) hM
    have h2 : ((100530944 * m : ℕ) : ℝ) / 1000000 / 1048576 =
        ((3141592 : ℝ) / 1000000) * (m : ℝ) / 32768 := by push_cast; ring
    have h3 : (ylo : ℝ) / 1048576 ≤ ((100530944 * m : ℕ) : ℝ) / 1000000 / 1048576 := by gcongr
    dsimp [y]
    linarith [mul_le_mul_of_nonneg_right hpi_lo.le m.cast_nonneg]
  have hyhi : y ≤ (yhi : ℝ) / 1048576 := by
    have h1 : ((100530976 * m : ℕ) : ℝ) / 1000000 ≤ (yhi : ℝ) := by
      simpa [yhi] using div_le_nat_ceilDiv (100530976 * m) hM
    have h2 : ((100530976 * m : ℕ) : ℝ) / 1000000 / 1048576 =
        ((3141593 : ℝ) / 1000000) * (m : ℝ) / 32768 := by push_cast; ring
    have h3 : ((100530976 * m : ℕ) : ℝ) / 1000000 / 1048576 ≤ (yhi : ℝ) / 1048576 := by gcongr
    dsimp [y]
    linarith [mul_le_mul_of_nonneg_right hpi_hi.le m.cast_nonneg]
  have hy2lo : (y2lo : ℝ) / 1048576 ≤ y ^ 2 := by
    calc (y2lo : ℝ) / 1048576 ≤ ((ylo * ylo : ℕ) : ℝ) / 1048576 / 1048576 := by
          gcongr; exact nat_div_le_div _ hS
      _ = ((ylo : ℝ) / 1048576) ^ 2 := by push_cast; ring
      _ ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hylo 2
  have hy2hi : y ^ 2 ≤ (y2hi : ℝ) / 1048576 := by
    calc y ^ 2 ≤ ((yhi : ℝ) / 1048576) ^ 2 := pow_le_pow_left₀ hy0 hyhi 2
      _ = ((yhi * yhi : ℕ) : ℝ) / 1048576 / 1048576 := by push_cast; ring
      _ ≤ (y2hi : ℝ) / 1048576 := by gcongr; exact div_le_nat_ceilDiv (yhi * yhi) hS
  have hy3lo : (y3lo : ℝ) / 1048576 ≤ y ^ 3 := by
    calc (y3lo : ℝ) / 1048576 ≤ ((y2lo * ylo : ℕ) : ℝ) / 1048576 / 1048576 := by
          gcongr; exact nat_div_le_div _ hS
      _ = ((y2lo : ℝ) / 1048576) * ((ylo : ℝ) / 1048576) := by push_cast; ring
      _ ≤ y ^ 2 * y := mul_le_mul hy2lo hylo (by positivity) (sq_nonneg y)
      _ = y ^ 3 := by ring
  have hy3hi : y ^ 3 ≤ (y3hi : ℝ) / 1048576 := by
    calc y ^ 3 = y ^ 2 * y := by ring
      _ ≤ ((y2hi : ℝ) / 1048576) * ((yhi : ℝ) / 1048576) :=
          mul_le_mul hy2hi hyhi hy0 (le_trans (sq_nonneg y) hy2hi)
      _ = ((y2hi * yhi : ℕ) : ℝ) / 1048576 / 1048576 := by push_cast; ring
      _ ≤ (y3hi : ℝ) / 1048576 := by gcongr; exact div_le_nat_ceilDiv (y2hi * yhi) hS
  have hy4hi : y ^ 4 ≤ (y4hi : ℝ) / 1048576 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring
      _ ≤ ((y2hi : ℝ) / 1048576) ^ 2 := pow_le_pow_left₀ (sq_nonneg y) hy2hi 2
      _ = ((y2hi * y2hi : ℕ) : ℝ) / 1048576 / 1048576 := by push_cast; ring
      _ ≤ (y4hi : ℝ) / 1048576 := by gcongr; exact div_le_nat_ceilDiv (y2hi * y2hi) hS
  have hy5hi : y ^ 5 ≤ (y5hi : ℝ) / 1048576 := by
    have hy40 : 0 ≤ y ^ 4 := by positivity
    calc y ^ 5 = y ^ 4 * y := by ring
      _ ≤ ((y4hi : ℝ) / 1048576) * ((yhi : ℝ) / 1048576) :=
          mul_le_mul hy4hi hyhi hy0 (le_trans hy40 hy4hi)
      _ = ((y4hi * yhi : ℕ) : ℝ) / 1048576 / 1048576 := by push_cast; ring
      _ ≤ (y5hi : ℝ) / 1048576 := by gcongr; exact div_le_nat_ceilDiv (y4hi * yhi) hS
  have hs0 : InNatUnitIv
      (ylo - (5 + y3hi) / 6, capScale (yhi + (119 + y5hi) / 120 - y3lo / 6))
      (Real.sin y) := by
    refine ⟨capScale_le _, ?_, ?_⟩
    · have hsin0 : 0 ≤ Real.sin y :=
        Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith [Real.pi_pos])
      have hc6 : (y3hi : ℝ) / 6 ≤ (((5 + y3hi) / 6 : ℕ) : ℝ) :=
        div_le_nat_ceilDiv y3hi (by norm_num : 0 < 6)
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1048576)]
      refine nat_sub_le_of_nonneg _ _ (by positivity) ?_
      linarith [Real.sin_ge_sub_cube hy0]
    · refine le_capScale_div (Real.sin_le_one y) ?_
      have hc120 : (y5hi : ℝ) / 120 ≤ (((119 + y5hi) / 120 : ℕ) : ℝ) :=
        div_le_nat_ceilDiv y5hi (by norm_num : 0 < 120)
      have hf6 : ((y3lo / 6 : ℕ) : ℝ) ≤ (y3lo : ℝ) / 6 :=
        nat_div_le_div y3lo (by norm_num : 0 < 6)
      have hsub := sub_le_nat_sub (yhi + (119 + y5hi) / 120) (y3lo / 6)
      rw [Nat.cast_add] at hsub
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1048576)]
      linarith [sin_le_deg5 hy0]
  have hc0 : InNatUnitIv
      (1048576 - (1 + y2hi) / 2, capScale (1048576 + (23 + y4hi) / 24 - y2lo / 2))
      (Real.cos y) := by
    refine ⟨capScale_le _, ?_, ?_⟩
    · have hcos0 : 0 ≤ Real.cos y :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
      have hc2 : (y2hi : ℝ) / 2 ≤ (((1 + y2hi) / 2 : ℕ) : ℝ) :=
        div_le_nat_ceilDiv y2hi (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1048576)]
      refine nat_sub_le_of_nonneg _ _ (by positivity) ?_
      linarith [Real.one_sub_sq_div_two_le_cos (x := y)]
    · refine le_capScale_div (Real.cos_le_one y) ?_
      have hc24 : (y4hi : ℝ) / 24 ≤ (((23 + y4hi) / 24 : ℕ) : ℝ) :=
        div_le_nat_ceilDiv y4hi (by norm_num : 0 < 24)
      have hf2 : ((y2lo / 2 : ℕ) : ℝ) ≤ (y2lo : ℝ) / 2 :=
        nat_div_le_div y2lo (by norm_num : 0 < 2)
      have hsub := sub_le_nat_sub (1048576 + (23 + y4hi) / 24) (y2lo / 2)
      rw [Nat.cast_add] at hsub
      push_cast at hsub
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1048576)]
      linarith [cos_le_deg4 hy0]
  simp only [baseSimpleNat, forceNat_eq]
  let sc0 : (ℕ × ℕ) × (ℕ × ℕ) :=
    ((ylo - (5 + y3hi) / 6, capScale (yhi + (119 + y5hi) / 120 - y3lo / 6)),
      (1048576 - (1 + y2hi) / 2, capScale (1048576 + (23 + y4hi) / 24 - y2lo / 2)))
  change InNatUnitIv (doubleAngleNat (doubleAngleNat sc0)).1 _ ∧
    InNatUnitIv (doubleAngleNat (doubleAngleNat sc0)).2 _
  have hd1 := doubleAngleNat_sound (sc := sc0) hy0 hy2_pi hs0 hc0
  generalize doubleAngleNat sc0 = sc1 at hd1 ⊢
  exact doubleAngleNat_sound (sc := sc1) (by linarith) hy4_pi hd1.1 hd1.2

/-- Signed unit-interval enclosure (`pos = true` for $y \ge 0$,
`pos = false` for $-y \ge 0$). -/
def InSignedNatIv (pos : Bool) (cAbs : ℕ × ℕ) (y : ℝ) : Prop :=
  if pos then InNatUnitIv cAbs y else InNatUnitIv cAbs (-y)

/-- Quarter-wave symmetry reduction of $(\sin(\pi k / 8192), \cos(\pi k / 8192))$
for $k < 8192$. -/
def sincosSignIv (k : ℕ) : (ℕ × ℕ) × Bool × (ℕ × ℕ) :=
  if Nat.ble k 4096 then
    if Nat.ble k 2048 then
      forcePairNatIv (baseSimpleNat k) fun s c ↦ (s, true, c)
    else
      forcePairNatIv (baseSimpleNat (4096 - k)) fun s c ↦ (c, true, s)
  else
    let k1 := 8192 - k
    if Nat.ble k1 2048 then
      forcePairNatIv (baseSimpleNat k1) fun s c ↦ (s, false, c)
    else
      forcePairNatIv (baseSimpleNat (4096 - k1)) fun s c ↦ (c, false, s)

lemma sincosSignIv_sound {k : ℕ} (hk : k < 8192) :
    InNatUnitIv (sincosSignIv k).1 (Real.sin (π * (k : ℝ) / 8192)) ∧
      InSignedNatIv (sincosSignIv k).2.1 (sincosSignIv k).2.2
        (Real.cos (π * (k : ℝ) / 8192)) := by
  by_cases h1 : k ≤ 4096
  · have hb1 : Nat.ble k 4096 = true := Nat.ble_eq.mpr h1
    by_cases h2 : k ≤ 2048
    · have hb2 : Nat.ble k 2048 = true := Nat.ble_eq.mpr h2
      have hb := baseSimpleNat_sound h2
      unfold sincosSignIv
      rw [hb1, hb2]
      generalize baseSimpleNat k = b at hb ⊢
      rcases b with ⟨s, c⟩
      simpa [InSignedNatIv] using hb
    · have hb2 : Nat.ble k 2048 = false := Bool.eq_false_iff.mpr fun h ↦ h2 (Nat.ble_eq.mp h)
      have hm : 4096 - k ≤ 2048 := by omega
      have hb := baseSimpleNat_sound hm
      have hang : π * (k : ℝ) / 8192 = π / 2 - π * ((4096 - k : ℕ) : ℝ) / 8192 := by
        rw [Nat.cast_sub h1]; push_cast; ring
      rw [hang, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      unfold sincosSignIv
      rw [hb1, hb2]
      generalize baseSimpleNat (4096 - k) = b at hb ⊢
      rcases b with ⟨s, c⟩
      simpa [InSignedNatIv] using ⟨hb.2, hb.1⟩
  · have hb1 : Nat.ble k 4096 = false := Bool.eq_false_iff.mpr fun h ↦ h1 (Nat.ble_eq.mp h)
    by_cases h3 : 8192 - k ≤ 2048
    · have hb3 : Nat.ble (8192 - k) 2048 = true := Nat.ble_eq.mpr h3
      have hb := baseSimpleNat_sound h3
      have hang : π * (k : ℝ) / 8192 = π - π * ((8192 - k : ℕ) : ℝ) / 8192 := by
        rw [Nat.cast_sub hk.le]; push_cast; ring
      rw [hang, Real.sin_pi_sub, Real.cos_pi_sub]
      unfold sincosSignIv
      rw [hb1]
      dsimp only
      rw [hb3]
      generalize baseSimpleNat (8192 - k) = b at hb ⊢
      rcases b with ⟨s, c⟩
      simpa [InSignedNatIv] using hb
    · have hb3 : Nat.ble (8192 - k) 2048 = false :=
        Bool.eq_false_iff.mpr fun h ↦ h3 (Nat.ble_eq.mp h)
      have hk1le : 8192 - k ≤ 4096 := by omega
      have hm : 4096 - (8192 - k) ≤ 2048 := by omega
      have hb := baseSimpleNat_sound hm
      have hang : π * (k : ℝ) / 8192 =
          π - (π / 2 - π * ((4096 - (8192 - k) : ℕ) : ℝ) / 8192) := by
        rw [Nat.cast_sub hk1le, Nat.cast_sub hk.le]; push_cast; ring
      rw [hang, Real.sin_pi_sub, Real.cos_pi_sub,
        Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
      unfold sincosSignIv
      rw [hb1]
      dsimp only
      rw [hb3]
      generalize baseSimpleNat (4096 - (8192 - k)) = b at hb ⊢
      rcases b with ⟨s, c⟩
      simpa [InSignedNatIv] using ⟨hb.2, hb.1⟩

/-- Interval product enclosure for two `[0, 1]` `Nat × Nat` enclosures. -/
def mulUnitNat (a b : ℕ × ℕ) : ℕ × ℕ :=
  forceNat ((a.1 * b.1) / 1048576) fun nlo ↦
  forceNat ((1048575 + a.2 * b.2) / 1048576) fun nhi ↦
    (nlo, nhi)

lemma mulUnitNat_sound {a b : ℕ × ℕ} {x y : ℝ}
    (ha : InNatUnitIv a x) (hb : InNatUnitIv b y) : InNatUnitIv (mulUnitNat a b) (x * y) := by
  have hS : 0 < (1048576 : ℕ) := by norm_num
  simp only [mulUnitNat, forceNat_eq]
  refine ⟨?_, ?_, ?_⟩
  · have hprod : a.2 * b.2 ≤ 1048576 * 1048576 := Nat.mul_le_mul ha.1 hb.1
    omega
  · calc (((a.1 * b.1) / 1048576 : ℕ) : ℝ) / 1048576
        ≤ ((a.1 * b.1 : ℕ) : ℝ) / 1048576 / 1048576 := by
          gcongr; exact nat_div_le_div _ hS
      _ = ((a.1 : ℝ) / 1048576) * ((b.1 : ℝ) / 1048576) := by push_cast; ring
      _ ≤ x * y := mul_le_mul ha.2.1 hb.2.1 (by positivity) ha.nonneg_x
  · calc x * y ≤ ((a.2 : ℝ) / 1048576) * ((b.2 : ℝ) / 1048576) :=
          mul_le_mul ha.2.2 hb.2.2 hb.nonneg_x (by positivity)
      _ = ((a.2 * b.2 : ℕ) : ℝ) / 1048576 / 1048576 := by push_cast; ring
      _ ≤ (((1048575 + a.2 * b.2) / 1048576 : ℕ) : ℝ) / 1048576 := by
          gcongr; exact div_le_nat_ceilDiv (a.2 * b.2) hS

/-- Interval product enclosure for a `[0, 1]` `Nat × Nat` factor and a signed factor. -/
def mulUnitSignedNat (p : ℕ × ℕ) (pos : Bool) (cAbs : ℕ × ℕ) : ℤ × ℤ :=
  if pos then
    forceNat ((p.1 * cAbs.1) / 1048576) fun olo ↦
    forceNat ((1048575 + p.2 * cAbs.2) / 1048576) fun ohi ↦
      ((olo : ℤ), (ohi : ℤ))
  else
    forceNat ((1048575 + p.2 * cAbs.2) / 1048576) fun negLo ↦
    forceNat ((p.1 * cAbs.1) / 1048576) fun negHi ↦
      (-(negLo : ℤ), -(negHi : ℤ))

lemma mulUnitSignedNat_sound {p : ℕ × ℕ} {pos : Bool} {cAbs : ℕ × ℕ} {x y : ℝ}
    (hp : InNatUnitIv p x) (hc : InSignedNatIv pos cAbs y) :
    InIv (mulUnitSignedNat p pos cAbs) (x * y) := by
  cases pos
  · have hm := mulUnitNat_sound hp (by simpa [InSignedNatIv] using hc)
    simp only [mulUnitNat, forceNat_eq, InNatUnitIv] at hm
    simp only [mulUnitSignedNat, Bool.false_eq_true, ↓reduceIte, forceNat_eq, InIv, ivScale]
    rw [Int.cast_neg, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]
    exact ⟨by linarith [hm.2.2], by linarith [hm.2.1]⟩
  · have hm := mulUnitNat_sound hp (by simpa [InSignedNatIv] using hc)
    simp only [mulUnitNat, forceNat_eq, InNatUnitIv] at hm
    simp only [mulUnitSignedNat, ↓reduceIte, forceNat_eq, InIv, ivScale]
    rw [Int.cast_natCast, Int.cast_natCast]
    exact ⟨by linarith [hm.2.1], by linarith [hm.2.2]⟩


/-! ### 4b. Sign-extended enclosure for angle indices `k < 2^14` (QC14 addition) -/

/-- Enclosure `((sin sign, |sin|), cos sign, |cos|)` of $(\sin(\pi k / 8192), \cos(\pi k / 8192))$ for
`k < 16384`, reducing `k ≥ 8192` to `k - 8192` by a shift of `π`. -/
def sincosSignIv16 (k : ℕ) : (Bool × (ℕ × ℕ)) × Bool × (ℕ × ℕ) :=
  if Nat.ble 8192 k then
    match sincosSignIv (k - 8192) with
    | (sIv, pos, cAbs) => ((false, sIv), !pos, cAbs)
  else
    match sincosSignIv k with
    | (sIv, pos, cAbs) => ((true, sIv), pos, cAbs)

lemma InSignedNatIv.not_neg {pos : Bool} {c : ℕ × ℕ} {y : ℝ} (h : InSignedNatIv pos c y) :
    InSignedNatIv (!pos) c (-y) := by
  cases pos
  · show InNatUnitIv c (-y)
    exact h
  · show InNatUnitIv c (-(-y))
    rw [neg_neg]
    exact h

lemma sincosSignIv16_sound {k : ℕ} (hk : k < 16384) :
    InSignedNatIv (sincosSignIv16 k).1.1 (sincosSignIv16 k).1.2 (Real.sin (π * (k : ℝ) / 8192)) ∧
      InSignedNatIv (sincosSignIv16 k).2.1 (sincosSignIv16 k).2.2
        (Real.cos (π * (k : ℝ) / 8192)) := by
  by_cases h : 8192 ≤ k
  · have hb : Nat.ble 8192 k = true := Nat.ble_eq.mpr h
    have hk' : k - 8192 < 8192 := by omega
    have hsc := sincosSignIv_sound hk'
    have hang : π * (k : ℝ) / 8192 = π * ((k - 8192 : ℕ) : ℝ) / 8192 + π := by
      rw [Nat.cast_sub h]; push_cast; ring
    rw [hang, Real.sin_add_pi, Real.cos_add_pi]
    unfold sincosSignIv16
    rw [hb]
    generalize sincosSignIv (k - 8192) = sc at hsc ⊢
    rcases sc with ⟨sIv, pos, cAbs⟩
    refine ⟨?_, InSignedNatIv.not_neg hsc.2⟩
    show InNatUnitIv sIv (-(-Real.sin (π * ((k - 8192 : ℕ) : ℝ) / 8192)))
    rw [neg_neg]
    exact hsc.1
  · have hb : Nat.ble 8192 k = false := Bool.eq_false_iff.mpr fun h' ↦ h (Nat.ble_eq.mp h')
    have hsc := sincosSignIv_sound (by omega : k < 8192)
    unfold sincosSignIv16
    rw [hb]
    generalize sincosSignIv k = sc at hsc ⊢
    rcases sc with ⟨sIv, pos, cAbs⟩
    exact ⟨by simpa [InSignedNatIv] using hsc.1, hsc.2⟩

lemma mulUnitNat_signed_sound {a b : Bool} {p q : ℕ × ℕ} {x y : ℝ}
    (hx : InSignedNatIv a p x) (hy : InSignedNatIv b q y) :
    InSignedNatIv (a == b) (mulUnitNat p q) (x * y) := by
  cases a <;> cases b
  · have h := mulUnitNat_sound (x := -x) (y := -y) (by simpa [InSignedNatIv] using hx)
      (by simpa [InSignedNatIv] using hy)
    rw [neg_mul_neg] at h
    simpa [InSignedNatIv] using h
  · have h := mulUnitNat_sound (x := -x) (y := y) (by simpa [InSignedNatIv] using hx)
      (by simpa [InSignedNatIv] using hy)
    rw [neg_mul] at h
    simpa [InSignedNatIv] using h
  · have h := mulUnitNat_sound (x := x) (y := -y) (by simpa [InSignedNatIv] using hx)
      (by simpa [InSignedNatIv] using hy)
    rw [mul_neg] at h
    simpa [InSignedNatIv] using h
  · have h := mulUnitNat_sound (x := x) (y := y) (by simpa [InSignedNatIv] using hx)
      (by simpa [InSignedNatIv] using hy)
    simpa [InSignedNatIv] using h

lemma mulUnitSignedNat_signed_sound {a b : Bool} {p c : ℕ × ℕ} {x y : ℝ}
    (hx : InSignedNatIv a p x) (hy : InSignedNatIv b c y) :
    InIv (mulUnitSignedNat p (a == b) c) (x * y) := by
  cases a
  · have hx' : InNatUnitIv p (-x) := by simpa [InSignedNatIv] using hx
    have hy' : InSignedNatIv (!b) c (-y) := by cases b <;> simpa [InSignedNatIv] using hy
    have h := mulUnitSignedNat_sound hx' hy'
    rw [neg_mul_neg] at h
    cases b <;> simpa using h
  · have hx' : InNatUnitIv p x := by simpa [InSignedNatIv] using hx
    have h := mulUnitSignedNat_sound hx' hy
    cases b <;> simpa using h

/-- Recursive signed prefix-sine / cosine interval sweep for `givensLeaf 15`, indices `k < 2^14`. -/
def givensLeafIvAux16 : List ℕ → Bool → (ℕ × ℕ) → List (ℤ × ℤ)
  | [], sg, prod =>
      forceNatIv prod fun plo phi ↦ [mulUnitSignedNat (plo, phi) (sg == true) (1048576, 1048576)]
  | k :: ks, sg, prod =>
      forceNatIv prod fun plo phi ↦
      match sincosSignIv16 k with
      | ((ssg, sIv), cpos, cAbs) =>
          mulUnitSignedNat (plo, phi) (sg == cpos) cAbs ::
            givensLeafIvAux16 ks (sg == ssg) (mulUnitNat (plo, phi) sIv)

/-- Certified integer interval enclosure of `givensLeaf 15` entries from angle indices `k < 2^14`. -/
def givensLeafIv (ks : List ℕ) : List (ℤ × ℤ) :=
  givensLeafIvAux16 ks true (1048576, 1048576)

lemma one_inSignedNatIv : InSignedNatIv true (1048576, 1048576) (1 : ℝ) := by
  simp only [InSignedNatIv, ↓reduceIte]
  refine ⟨le_rfl, ?_, ?_⟩ <;> norm_num

lemma givensLeafIvAux16_sound (ks : List ℕ) :
    ∀ (sg : Bool) (prod : ℕ × ℕ) (P : ℝ),
      (∀ k ∈ ks, k < 16384) → InSignedNatIv sg prod P →
      (givensLeafIvAux16 ks sg prod).length = ks.length + 1 ∧
      ∀ i < ks.length + 1,
        InIv ((givensLeafIvAux16 ks sg prod).getD i (0, 0))
          (P * (∏ q ∈ Finset.range i, Real.sin (π * (ks.getD q 0 : ℝ) / 8192)) *
            if i = ks.length then 1 else Real.cos (π * (ks.getD i 0 : ℝ) / 8192)) := by
  induction ks with
  | nil =>
      intro sg prod P _ hP
      rcases prod with ⟨plo, phi⟩
      refine ⟨by simp [givensLeafIvAux16], fun i hi ↦ ?_⟩
      have hi0 : i = 0 := by simpa using hi
      subst hi0
      have h := mulUnitSignedNat_signed_sound hP one_inSignedNatIv
      simpa [givensLeafIvAux16, forceNatIv_eq] using h
  | cons k kt ih =>
      intro sg prod P hks hP
      rcases prod with ⟨plo, phi⟩
      have hk : k < 16384 := hks k List.mem_cons_self
      have hsc := sincosSignIv16_sound hk
      generalize hsk : sincosSignIv16 k = sc at hsc
      rcases sc with ⟨⟨ssg, sIv⟩, cpos, cAbs⟩
      have hprod' := mulUnitNat_signed_sound hP hsc.1
      have hstep := ih (sg == ssg) (mulUnitNat (plo, phi) sIv)
        (P * Real.sin (π * (k : ℝ) / 8192))
        (fun x hx ↦ hks x (List.mem_cons_of_mem k hx)) hprod'
      have hhead : givensLeafIvAux16 (k :: kt) sg (plo, phi) =
          mulUnitSignedNat (plo, phi) (sg == cpos) cAbs ::
            givensLeafIvAux16 kt (sg == ssg) (mulUnitNat (plo, phi) sIv) := by
        simp only [givensLeafIvAux16, forceNatIv_eq, hsk]
      refine ⟨by simp [hhead, hstep.1], fun i hi ↦ ?_⟩
      rw [hhead]
      cases i with
      | zero =>
          have h0 := mulUnitSignedNat_signed_sound hP hsc.2
          simpa using h0
      | succ j =>
          have hj : j < kt.length + 1 := Nat.lt_of_succ_lt_succ hi
          have hsub := hstep.2 j hj
          have hprod_eq : (∏ q ∈ Finset.range (j + 1),
              Real.sin (π * ((k :: kt).getD q 0 : ℝ) / 8192)) =
              Real.sin (π * (k : ℝ) / 8192) *
                ∏ q ∈ Finset.range j, Real.sin (π * (kt.getD q 0 : ℝ) / 8192) := by
            rw [Finset.prod_range_succ']
            simp [mul_comm]
          have hif_eq : (if j + 1 = (k :: kt).length then (1 : ℝ)
              else Real.cos (π * ((k :: kt).getD (j + 1) 0 : ℝ) / 8192)) =
              (if j = kt.length then 1 else Real.cos (π * (kt.getD j 0 : ℝ) / 8192)) := by
            simp [Nat.add_right_cancel_iff]
          rw [List.getD_cons_succ, hprod_eq, hif_eq, ← mul_assoc]
          exact hsub

theorem givensLeafIv_sound {N : ℕ} (row : Array ℕ)
    (hlen : row.size = N) (hrange : ∀ k ∈ row.toList, k < 16384) (p : Fin (N + 1)) :
    (givensLeafIv row.toList).length = N + 1 ∧
      InIv ((givensLeafIv row.toList).getD p.val (0, 0))
        (givensLeaf 15 (fun q : Fin (N + 1) ↦ (row.getD q.val 0 : ℤ)) p) := by
  have haux := givensLeafIvAux16_sound row.toList true (1048576, 1048576) 1 hrange
    one_inSignedNatIv
  have hrlen : row.toList.length = N := by simpa using hlen
  refine ⟨by simpa [givensLeafIv, hrlen] using haux.1, ?_⟩
  have hp : p.val < row.toList.length + 1 := by omega
  have hiv := haux.2 p.val hp
  rw [hrlen] at hiv
  have hangle : ∀ q : ℕ, 2 * (2 * π * ((row.getD q 0 : ℤ) : ℝ) / 2 ^ 15) =
      π * (row.toList.getD q 0 : ℝ) / 8192 := by
    intro q
    have hget : row.getD q 0 = row.toList.getD q 0 := by
      by_cases hq : q < row.size <;> simp [Array.getD, List.getD_eq_getElem?_getD, hq]
    rw [hget]
    push_cast
    ring
  have hmap : (Finset.univ.filter (· < p)).map Fin.valEmbedding = Finset.range p.val := by
    rw [Finset.filter_gt_eq_Iio, Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
  have hprod : (∏ q ∈ Finset.univ.filter (· < p),
      Real.sin (2 * (2 * π * ((row.getD q.val 0 : ℤ) : ℝ) / 2 ^ 15))) =
      ∏ q ∈ Finset.range p.val, Real.sin (π * (row.toList.getD q 0 : ℝ) / 8192) := by
    rw [← hmap, Finset.prod_map]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    exact congrArg Real.sin (hangle q.val)
  have hif : (if p.val + 1 = N + 1 then (1 : ℝ)
      else Real.cos (2 * (2 * π * ((row.getD p.val 0 : ℤ) : ℝ) / 2 ^ 15))) =
      (if p.val = N then 1
        else Real.cos (π * (row.toList.getD p.val 0 : ℝ) / 8192)) := by
    by_cases hpN : p.val = N
    · simp [hpN]
    · have hp1 : p.val + 1 ≠ N + 1 := by omega
      simp only [hp1, hpN, ↓reduceIte]
      exact congrArg Real.cos (hangle p.val)
  have hrhs : givensLeaf 15 (fun q : Fin (N + 1) ↦ (row.getD q.val 0 : ℤ)) p =
      1 * (∏ q ∈ Finset.range p.val, Real.sin (π * (row.toList.getD q 0 : ℝ) / 8192)) *
        if p.val = N then 1
        else Real.cos (π * (row.toList.getD p.val 0 : ℝ) / 8192) := by
    dsimp [givensLeaf]
    rw [one_mul, hprod, hif]
  rw [givensLeafIv, hrhs]
  exact hiv

end QC14.RouteA.LiUpper
