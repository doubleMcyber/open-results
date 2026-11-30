/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8Generic

/-!
# E8 Eval, reduction (QC14 P8)

For an orthogonal `Q` and occupations `occ σ`, `rotDetEnergy thc Q occ` depends on the leaves only through their
projections on the virtual columns `q ∉ occ σ` of `Q` and the unrotated dots `χ^μ · χ^ν`. With
`P_σ x = (Σ_p Q p q x_p)_{q ∉ occ σ}`:

* occupied norm `Σ_{p ∈ occ σ} (Qᵀ x)_p² = ‖x‖² - ‖P_σ x‖²` (Q orthogonal),
* occupied dot `Σ_{p ∈ occ σ} (Qᵀ x)_p (Qᵀ y)_p = x · y - ⟨P_σ x, P_σ y⟩`,
* one-body term for `h1eMod = Σ_j a_j v_j v_jᵀ + Σ_μ α_μ χ^μ χ^μᵀ`,
* Coulomb term for `ζ = Σ_rc f_rc g_rc g_rcᵀ`.

FROZEN STATEMENT (2026-11-27): `rotDetEnergy_eq_reduced`. Helper lemmas may be added above it.
-/

@[expose] public section

namespace QC14.E8Eval

open QuantumComputation.Specs Matrix QC14.E8Generic
open scoped Matrix

/-- Dot product of the projections of `x` and `y` on the columns `q ∈ V` of `Q`:
`Σ_{q ∈ V} (Σ_p Q p q x_p) (Σ_p Q p q y_p)`. -/
noncomputable def projDot {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (V : Finset (Fin N))
    (x y : Fin N → ℝ) : ℝ :=
  ∑ q ∈ V, (∑ p, Q p q * x p) * (∑ p, Q p q * y p)

/-- Total occupation of the orbital `x` in the determinant `occ` (both spins):
`Σ_σ Σ_{p ∈ occ σ} (Qᵀ x)_p² = 2 ‖x‖² - Σ_σ ‖P_σ x‖²` for orthogonal `Q`. -/
noncomputable def occNum {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (occ : Fin 2 → Finset (Fin N))
    (x : Fin N → ℝ) : ℝ :=
  2 * ∑ p, x p ^ 2 - ∑ σ : Fin 2, projDot Q (occ σ)ᶜ x x

lemma mulVecT_apply {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (x : Fin N → ℝ) (q : Fin N) :
    (Qᵀ *ᵥ x) q = ∑ p, Q p q * x p := by
  simp [Matrix.mulVec, dotProduct]

lemma sum_mulVecT_mul {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1)
    (x y : Fin N → ℝ) : ∑ p, (Qᵀ *ᵥ x) p * (Qᵀ *ᵥ y) p = x ⬝ᵥ y := by
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  show (Qᵀ *ᵥ x) ⬝ᵥ (Qᵀ *ᵥ y) = x ⬝ᵥ y
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQ',
    Matrix.one_mulVec]

lemma occ_dot {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1) (S : Finset (Fin N))
    (x y : Fin N → ℝ) :
    ∑ p ∈ S, (Qᵀ *ᵥ x) p * (Qᵀ *ᵥ y) p = x ⬝ᵥ y - projDot Q Sᶜ x y := by
  have h := Finset.sum_add_sum_compl S (fun p => (Qᵀ *ᵥ x) p * (Qᵀ *ᵥ y) p)
  rw [sum_mulVecT_mul Q hQ] at h
  have h2 : projDot Q Sᶜ x y = ∑ p ∈ Sᶜ, (Qᵀ *ᵥ x) p * (Qᵀ *ᵥ y) p := by
    simp only [projDot, mulVecT_apply]
  rw [h2]
  linarith

lemma virt_eq {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (S : Finset (Fin N)) (x y : Fin N → ℝ) :
    ∑ p ∈ S, (Qᵀ *ᵥ x) p * (Qᵀ *ᵥ y) p = projDot Q S x y := by
  simp only [projDot, mulVecT_apply]

lemma occ_sq {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1)
    (occ : Fin 2 → Finset (Fin N)) (x : Fin N → ℝ) :
    ∑ σ : Fin 2, ∑ p ∈ occ σ, ((Qᵀ *ᵥ x) p) ^ 2 = occNum Q occ x := by
  have h : ∀ σ : Fin 2, ∑ p ∈ occ σ, ((Qᵀ *ᵥ x) p) ^ 2 = x ⬝ᵥ x - projDot Q (occ σ)ᶜ x x := by
    intro σ
    rw [← occ_dot Q hQ]
    exact Finset.sum_congr rfl fun p _ => sq _
  simp only [h, Finset.sum_sub_distrib, occNum, Fin.sum_univ_two]
  have hx : x ⬝ᵥ x = ∑ p, x p ^ 2 := by simp [dotProduct, sq]
  rw [hx]
  ring

lemma conj_vecMulVec {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (c : ℝ) (v : Fin N → ℝ) :
    Qᵀ * (c • vecMulVec v v) * Q = c • vecMulVec (Qᵀ *ᵥ v) (Qᵀ *ᵥ v) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.mulVec_transpose]

lemma sumocc_comm {N K : ℕ} (S : Fin 2 → Finset (Fin N)) (a : Fin K → ℝ)
    (w : Fin K → Fin N → ℝ) :
    ∑ σ : Fin 2, ∑ p ∈ S σ, ∑ j, a j * w j p = ∑ j, a j * ∑ σ : Fin 2, ∑ p ∈ S σ, w j p := by
  simp only [Finset.mul_sum]
  calc ∑ σ : Fin 2, ∑ p ∈ S σ, ∑ j, a j * w j p = ∑ σ : Fin 2, ∑ j, ∑ p ∈ S σ, a j * w j p :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    _ = ∑ j, ∑ σ : Fin 2, ∑ p ∈ S σ, a j * w j p := Finset.sum_comm

lemma pair_split {M : ℕ} (ζ : Fin M → Fin M → ℝ) (n : Fin M → Fin 2 → ℝ)
    (X : Fin M → Fin M → Fin 2 → ℝ) :
    ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
        ζ μ ν * (n μ σ * n ν τ + if σ = τ then X μ ν σ else 0) =
      ∑ μ : Fin M, ∑ ν : Fin M, ζ μ ν * ((∑ σ, n μ σ) * (∑ σ, n ν σ)) +
        ∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M, ζ μ ν * X μ ν σ := by
  simp only [Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  first | (simp; ring) | simp | ring

lemma sum4_comm {M R C : ℕ} (F : Fin M → Fin M → Fin R → Fin C → ℝ) :
    ∑ μ, ∑ ν, ∑ r, ∑ c, F μ ν r c = ∑ r, ∑ c, ∑ μ, ∑ ν, F μ ν r c := by
  calc ∑ μ, ∑ ν, ∑ r, ∑ c, F μ ν r c = ∑ μ, ∑ r, ∑ ν, ∑ c, F μ ν r c :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ r, ∑ μ, ∑ ν, ∑ c, F μ ν r c := Finset.sum_comm
    _ = ∑ r, ∑ μ, ∑ c, ∑ ν, F μ ν r c :=
        Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ r, ∑ c, ∑ μ, ∑ ν, F μ ν r c :=
        Finset.sum_congr rfl fun r _ => Finset.sum_comm

lemma coul_reduce {M R C : ℕ} (ζ : Matrix (Fin M) (Fin M) ℝ) (f : Fin R → Fin C → ℝ)
    (g : Fin R → Fin C → Fin M → ℝ)
    (hz : ζ = ∑ r, ∑ c, f r c • vecMulVec (g r c) (g r c)) (N : Fin M → ℝ) :
    ∑ μ, ∑ ν, ζ μ ν * (N μ * N ν) = ∑ r, ∑ c, f r c * (∑ μ, g r c μ * N μ) ^ 2 := by
  have hζ : ∀ μ ν, ζ μ ν = ∑ r, ∑ c, f r c * (g r c μ * g r c ν) := by
    intro μ ν
    rw [hz]
    simp [Matrix.sum_apply, vecMulVec_apply]
  simp only [hζ, Finset.sum_mul]
  rw [sum4_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => ?_
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- Reduction of `rotDetEnergy` to virtual projections (generic in `N`, `M`, `J`, `R`, `C`). -/
theorem rotDetEnergy_eq_reduced {N M J R C : ℕ} (thc : THCFactorization N M)
    (Q : Matrix (Fin N) (Fin N) ℝ) (hQ : Qᵀ * Q = 1) (occ : Fin 2 → Finset (Fin N))
    (a : Fin J → ℝ) (v : Fin J → Fin N → ℝ) (α : Fin M → ℝ)
    (f : Fin R → Fin C → ℝ) (g : Fin R → Fin C → Fin M → ℝ)
    (hh : thc.h1eMod = ∑ j, a j • vecMulVec (v j) (v j) +
      ∑ μ, α μ • vecMulVec (thc.chi μ) (thc.chi μ))
    (hz : thc.zeta = ∑ r, ∑ c, f r c • vecMulVec (g r c) (g r c)) :
    rotDetEnergy thc Q occ =
      ∑ j, a j * occNum Q occ (v j) + ∑ μ, α μ * occNum Q occ (thc.chi μ) +
      (1 / 2 : ℝ) * ∑ r, ∑ c, f r c * (∑ μ, g r c μ * occNum Q occ (thc.chi μ)) ^ 2 +
      (1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ μ, ∑ ν, thc.zeta μ ν *
        ((thc.chi μ ⬝ᵥ thc.chi ν - projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) *
          projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) := by
  classical
  have diag : ∀ p : Fin N, (Qᵀ * thc.h1eMod * Q) p p =
      ∑ j, a j * ((Qᵀ *ᵥ v j) p) ^ 2 + ∑ μ, α μ * ((Qᵀ *ᵥ thc.chi μ) p) ^ 2 := by
    intro p
    rw [hh]
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
    simp only [conj_vecMulVec, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
      vecMulVec_apply, smul_eq_mul, sq]
  have hone : ∑ σ : Fin 2, ∑ p ∈ occ σ, (Qᵀ * thc.h1eMod * Q) p p =
      ∑ j, a j * occNum Q occ (v j) + ∑ μ, α μ * occNum Q occ (thc.chi μ) := by
    simp only [diag, Finset.sum_add_distrib]
    rw [sumocc_comm occ a (fun j p => ((Qᵀ *ᵥ v j) p) ^ 2),
      sumocc_comm occ α (fun j p => ((Qᵀ *ᵥ thc.chi j) p) ^ 2)]
    simp only [occ_sq Q hQ]
  have hX : ∀ (μ ν : Fin M) (σ : Fin 2),
      (∑ p ∈ occ σ, (Qᵀ *ᵥ thc.chi μ) p * (Qᵀ *ᵥ thc.chi ν) p) *
        (∑ q ∈ (occ σ)ᶜ, (Qᵀ *ᵥ thc.chi μ) q * (Qᵀ *ᵥ thc.chi ν) q) =
      (thc.chi μ ⬝ᵥ thc.chi ν - projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) *
        projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν) := by
    intro μ ν σ
    rw [occ_dot Q hQ (occ σ), virt_eq]
  have hexp : rotDetEnergy thc Q occ =
      (∑ σ : Fin 2, ∑ p ∈ occ σ, (Qᵀ * thc.h1eMod * Q) p p) +
        (1 / 2 : ℝ) * ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M,
          thc.zeta μ ν * ((∑ p ∈ occ σ, ((Qᵀ *ᵥ thc.chi μ) p) ^ 2) *
              (∑ p ∈ occ τ, ((Qᵀ *ᵥ thc.chi ν) p) ^ 2) +
            if σ = τ then (∑ p ∈ occ σ, (Qᵀ *ᵥ thc.chi μ) p * (Qᵀ *ᵥ thc.chi ν) p) *
              (∑ q ∈ (occ σ)ᶜ, (Qᵀ *ᵥ thc.chi μ) q * (Qᵀ *ᵥ thc.chi ν) q) else 0) := rfl
  rw [hexp]
  simp only [hX]
  have hp := pair_split thc.zeta (fun μ σ => ∑ p ∈ occ σ, ((Qᵀ *ᵥ thc.chi μ) p) ^ 2)
    (fun μ ν σ => (thc.chi μ ⬝ᵥ thc.chi ν - projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) *
      projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν))
  simp only [occ_sq Q hQ] at hp
  rw [hp, hone, coul_reduce thc.zeta f g hz]
  ring

end QC14.E8Eval
