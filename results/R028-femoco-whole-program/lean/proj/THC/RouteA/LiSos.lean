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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, SumOfSquares.lean, for liDfthc.
-/
module

public import THC.RouteA.LiSosAbstract

/-!
# Exact Sum-of-Squares Decomposition of the rounded Li DFTHC Hamiltonian (QC14 route A, unit U2)

`thcHamiltonian liDfthc - liLowerBound` is an explicit sum of squares with total outer weight
`2 * liLambda`, `liLambda = lamOuter`. Hence every Rayleigh quotient, and every eigenvalue, lies in
`[liLowerBound, liLowerBound + 2 * liLambda]`.
-/

@[expose] public section

namespace QC14.RouteA

open QuantumComputation.Specs QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays

open Operator Matrix QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open scoped Matrix

attribute [local irreducible] leafAngles1 leafAngles2 leafAngles3 oneBodyAngles outerZ outerF innerW
  sOuterMant sOuterExp sInnerMant sInnerExp leafAngleTableArr oneBodyAngleTableArr outerZArr
  outerFArr innerWArr sOuterMantArr sOuterExpArr sInnerMantArr sInnerExpArr
  oneBodyWeightInt fragmentWeightNat innerMantissa lamOuter zTilde fOuter wTilde sInner sOuter
  leafVec oneBodyVec

/-- Sign `±1` of `zTilde k` (`-1` when `< 0`, `+1` when `≥ 0`). -/
noncomputable def oneBodySign (k : Fin 76) : ℝ :=
  if (zTilde k : ℝ) < 0 then -1 else 1

/-- Projector `(I - sgn(t_k) R_{φ_k, σ}) / 2` onto the occupied (`t_k ≥ 0`) or empty (`t_k < 0`)
spin-orbital mode `(φ_k, σ)`. -/
noncomputable def oneBodyProjector (k : Fin 76) (σ : Fin 2) : Operator (2 ^ (2 * 76)) :=
  (2 : ℂ)⁻¹ • (1 - (oneBodySign k : ℂ) • orbitalReflection 76 (oneBodyVec k) σ)

/-- Normalized Hermitian LCU operator `A_{rc}` for DFTHC fragment `(r, c)`. -/
noncomputable def fragmentLCU (r : Fin 15) (c : Fin 19) : Operator (2 ^ (2 * 76)) :=
  ((14848 : ℂ)⁻¹) •
    ((innerMantissa r c 57 : ℂ) • (1 : Operator (2 ^ (2 * 76))) -
      ∑ b : Fin 57, ∑ σ : Fin 2,
        ((innerMantissa r c b.castSucc : ℂ) / 2) •
          orbitalReflection 76 (leafVec (leafIndex r b)) σ)

theorem oneBodyProjector_conjTranspose (k : Fin 76) (σ : Fin 2) :
    (oneBodyProjector k σ)ᴴ = oneBodyProjector k σ := by
  simp only [oneBodyProjector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, orbitalReflection_conjTranspose, Complex.star_def, map_inv₀,
    map_ofNat, Complex.conj_ofReal]

theorem fragmentLCU_conjTranspose (r : Fin 15) (c : Fin 19) :
    (fragmentLCU r c)ᴴ = fragmentLCU r c := by
  unfold fragmentLCU
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum, orbitalReflection_conjTranspose, Complex.star_def, map_inv₀,
    map_ofNat, map_div₀, map_intCast]

/-- Fragment scale factor `S_{rc} = sInner r c`. -/
noncomputable abbrev fragmentScale (r : Fin 15) (c : Fin 19) : ℝ := (sInner r c : ℝ)

theorem wTilde_real_eq (r : Fin 15) (c : Fin 19) (b : Fin 58) :
    (wTilde r c b : ℝ) = (innerMantissa r c b : ℝ) * fragmentScale r c / 14848 := by
  rw [wTilde_eq_innerMantissa]
  push_cast
  rfl

theorem WTilde_real_eq (r : Fin 15) (c : Fin 19) :
    (WTilde r c : ℝ) = (wTilde r c 57 : ℝ) - ∑ b : Fin 57, (wTilde r c b.castSucc : ℝ) := by
  unfold WTilde
  push_cast
  rfl

/-- Exact fragment LCU contraction: the shift `WTilde r c` cancels the `∑_{b<57} w_b I` terms
identically, leaving `(fragmentScale r c) • fragmentLCU r c`. -/
theorem fragmentShift_add_sum_eq_fragmentLCU (r : Fin 15) (c : Fin 19) :
    ((WTilde r c : ℝ) : ℂ) • (1 : Operator (2 ^ (2 * 76))) +
      ∑ b : Fin 57, ((wTilde r c b.castSucc : ℝ) : ℂ) •
        (orbitalNumberOp 76 (leafVec (leafIndex r b)) 0 +
          orbitalNumberOp 76 (leafVec (leafIndex r b)) 1) =
      (fragmentScale r c : ℂ) • fragmentLCU r c := by
  have h := abstract_lcu_contraction
    (fun b σ ↦ orbitalNumberOp 76 (leafVec (leafIndex r b)) σ)
    (fun b ↦ (innerMantissa r c b : ℝ))
    (fragmentScale r c)
  have hwb (b : Fin 57) : (wTilde r c b.castSucc : ℝ) =
      (innerMantissa r c b.castSucc : ℝ) * fragmentScale r c / 14848 :=
    wTilde_real_eq r c b.castSucc
  have hshift : (WTilde r c : ℝ) =
      (innerMantissa r c 57 : ℝ) * fragmentScale r c / 14848 -
        ∑ b : Fin 57, (innerMantissa r c b.castSucc : ℝ) * fragmentScale r c / 14848 := by
    rw [WTilde_real_eq, wTilde_real_eq r c 57]
    simp only [hwb]
  simpa only [hshift, hwb, Complex.ofReal_intCast, orbitalReflection, fragmentLCU] using h

/-- Equivalence `Fin 15 × Fin 57 ≃ Fin 855` induced by `leafIndex`. -/
def leafEquiv : Fin 15 × Fin 57 ≃ Fin 855 where
  toFun rb := leafIndex rb.1 rb.2
  invFun μ := (⟨μ.val / 57, by omega⟩, ⟨μ.val % 57, by omega⟩)
  left_inv rb := by
    ext
    · dsimp only [leafIndex]; omega
    · dsimp only [leafIndex]; omega
  right_inv μ := by
    ext
    dsimp only [leafIndex]
    omega

theorem leafEquiv_apply (rb : Fin 15 × Fin 57) :
    leafEquiv rb = leafIndex rb.1 rb.2 := rfl

theorem sum_fragVec_smul {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (r : Fin 15) (c : Fin 19) (X : Fin 855 → M) :
    (∑ μ : Fin 855, (fragVec r c μ : ℂ) • X μ) =
      ∑ b : Fin 57, ((wTilde r c b.castSucc : ℝ) : ℂ) • X (leafIndex r b) := by
  rw [← leafEquiv.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single r]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hdiv : (leafEquiv (r, b)).val / 57 = r.val := by
      rw [leafEquiv_apply]
      dsimp only [leafIndex]
      omega
    have hfin : (⟨(leafEquiv (r, b)).val % 57, by omega⟩ : Fin 58) = b.castSucc :=
      Fin.ext (by dsimp only [leafEquiv_apply, leafIndex, Fin.val_castSucc]; omega)
    simp only [fragVec, hdiv, ↓reduceIte, hfin]
    rfl
  · intro r' _ hr'
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hdiv : (leafEquiv (r', b)).val / 57 ≠ r.val := by
      have hne : r'.val ≠ r.val := Fin.val_ne_of_ne hr'
      rw [leafEquiv_apply]
      dsimp only [leafIndex]
      omega
    simp only [fragVec, hdiv, ↓reduceIte, Complex.ofReal_zero, zero_smul]
  · intro hr
    exact (hr (Finset.mem_univ r)).elim

theorem fOuter_nonneg (r : Fin 15) (c : Fin 19) : (0 : ℝ) ≤ (fOuter r c : ℝ) := by
  have hlam := lamOuter_pos
  rw [fOuter_eq_weightNat]
  push_cast
  positivity

/-- Outer SOS weight `f_{rc} S_{rc}² / 2` of fragment `(r, c)`. -/
noncomputable def fragmentOuterWeight (r : Fin 15) (c : Fin 19) : ℝ :=
  (fOuter r c : ℝ) * fragmentScale r c ^ 2 / 2

theorem fragmentOuterWeight_nonneg (r : Fin 15) (c : Fin 19) : 0 ≤ fragmentOuterWeight r c := by
  have := fOuter_nonneg r c
  unfold fragmentOuterWeight
  positivity

theorem fragmentOuterWeight_eq (r : Fin 15) (c : Fin 19) :
    fragmentOuterWeight r c = 2 * (fragmentWeightNat r c : ℝ) * ((lamOuter : ℝ) / 92416) := by
  have hs : (sOuter r c : ℝ) ≠ 0 := by
    exact_mod_cast (sOuter_pos r c).ne'
  unfold fragmentOuterWeight fragmentScale
  rw [fOuter_eq_weightNat, sInner_eq_sOuter]
  push_cast
  field_simp
  ring

set_option maxRecDepth 20000 in
/-- **Exact Global DFTHC Sum-of-Squares Decomposition.** -/
theorem thcHamiltonian_sub_lowerBound_eq_sos :
    thcHamiltonian liDfthc - (liLowerBound : ℂ) • 1 =
      (∑ k : Fin 76, ∑ σ : Fin 2,
        ((|(zTilde k : ℝ)| : ℝ) : ℂ) •
          ((oneBodyProjector k σ)ᴴ * oneBodyProjector k σ)) +
      (∑ r : Fin 15, ∑ c : Fin 19,
        (fragmentOuterWeight r c : ℂ) •
          ((fragmentLCU r c)ᴴ * fragmentLCU r c)) := by
  let nOp : (Fin 76 → ℝ) → Operator (2 ^ (2 * 76)) :=
    fun u ↦ orbitalNumberOp 76 u 0 + orbitalNumberOp 76 u 1
  let K : Fin 15 → Fin 19 → Operator (2 ^ (2 * 76)) :=
    fun r c ↦ ∑ b : Fin 57, ((wTilde r c b.castSucc : ℝ) : ℂ) •
      nOp (leafVec (leafIndex r b))
  have h1e : oneBodyHamiltonian liDfthc.h1eMod =
      (∑ k : Fin 76, ((zTilde k : ℝ) : ℂ) • nOp (oneBodyVec k)) +
        ∑ r : Fin 15, ∑ c : Fin 19,
          (((fOuter r c : ℝ) * (WTilde r c : ℝ) : ℝ) : ℂ) • K r c := by
    change oneBodyHamiltonian
      ((∑ k : Fin 76, (zTilde k : ℝ) •
          Matrix.vecMulVec (oneBodyVec k) (oneBodyVec k)) +
        ∑ μ : Fin 855, (∑ r : Fin 15, ∑ c : Fin 19,
            (fOuter r c : ℝ) * (WTilde r c : ℝ) * fragVec r c μ) •
          Matrix.vecMulVec (leafVec μ) (leafVec μ)) = _
    rw [oneBodyHamiltonian_add, oneBodyHamiltonian_sum, oneBodyHamiltonian_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [oneBodyHamiltonian_smul, oneBodyHamiltonian_vecMulVec]
    · have hmu (μ : Fin 855) :
          oneBodyHamiltonian ((∑ r : Fin 15, ∑ c : Fin 19,
              (fOuter r c : ℝ) * (WTilde r c : ℝ) * fragVec r c μ) •
            Matrix.vecMulVec (leafVec μ) (leafVec μ)) =
          ∑ r : Fin 15, ∑ c : Fin 19,
            (((fOuter r c : ℝ) * (WTilde r c : ℝ) : ℝ) : ℂ) •
              ((fragVec r c μ : ℂ) • nOp (leafVec μ)) := by
        rw [oneBodyHamiltonian_smul, oneBodyHamiltonian_vecMulVec]
        simp only [nOp, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul, mul_smul]
      simp only [hmu]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Finset.smul_sum, sum_fragVec_smul]
  have h2e :
      (2 : ℂ)⁻¹ • (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin 855, ∑ ν : Fin 855,
        (liDfthc.zeta μ ν : ℂ) •
          (orbitalNumberOp 76 (liDfthc.chi μ) σ *
            orbitalNumberOp 76 (liDfthc.chi ν) τ)) =
        ∑ r : Fin 15, ∑ c : Fin 19,
          (2 : ℂ)⁻¹ • (((fOuter r c : ℝ) : ℂ) • (K r c * K r c)) := by
    have hchi : liDfthc.chi = leafVec := rfl
    have hzeta (μ ν : Fin 855) : liDfthc.zeta μ ν =
        ∑ r : Fin 15, ∑ c : Fin 19,
          (fOuter r c : ℝ) * (fragVec r c μ * fragVec r c ν) := by
      change (∑ r : Fin 15, ∑ c : Fin 19,
        (fOuter r c : ℝ) • Matrix.vecMulVec (fragVec r c) (fragVec r c)) μ ν = _
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    simp only [hchi, hzeta]
    have hswap :
        (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin 855, ∑ ν : Fin 855,
          ((∑ r : Fin 15, ∑ c : Fin 19,
            (fOuter r c : ℝ) * (fragVec r c μ * fragVec r c ν) : ℝ) : ℂ) •
            (orbitalNumberOp 76 (leafVec μ) σ *
              orbitalNumberOp 76 (leafVec ν) τ)) =
        ∑ r : Fin 15, ∑ c : Fin 19, ((fOuter r c : ℝ) : ℂ) • (K r c * K r c) := by
      have hfactor (r : Fin 15) (c : Fin 19) :
          (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin 855, ∑ ν : Fin 855,
            (((fOuter r c : ℝ) * (fragVec r c μ * fragVec r c ν) : ℝ) : ℂ) •
              (orbitalNumberOp 76 (leafVec μ) σ *
                orbitalNumberOp 76 (leafVec ν) τ)) =
          ((fOuter r c : ℝ) : ℂ) • (K r c * K r c) := by
        have hK : (∑ μ : Fin 855, (fragVec r c μ : ℂ) • nOp (leafVec μ)) = K r c :=
          sum_fragVec_smul r c _
        have hpull : ∀ (σ τ : Fin 2) (μ ν : Fin 855),
            (((fOuter r c : ℝ) * (fragVec r c μ * fragVec r c ν) : ℝ) : ℂ) •
              (orbitalNumberOp 76 (leafVec μ) σ * orbitalNumberOp 76 (leafVec ν) τ) =
            ((fOuter r c : ℝ) : ℂ) • (((fragVec r c μ * fragVec r c ν : ℝ) : ℂ) •
              (orbitalNumberOp 76 (leafVec μ) σ * orbitalNumberOp 76 (leafVec ν) τ)) := by
          intro σ τ μ ν
          rw [smul_smul, ← Complex.ofReal_mul]
        have hfac :
            (∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin 855, ∑ ν : Fin 855,
              (((fOuter r c : ℝ) * (fragVec r c μ * fragVec r c ν) : ℝ) : ℂ) •
                (orbitalNumberOp 76 (leafVec μ) σ * orbitalNumberOp 76 (leafVec ν) τ)) =
            ((fOuter r c : ℝ) : ℂ) • ∑ σ : Fin 2, ∑ τ : Fin 2, ∑ μ : Fin 855, ∑ ν : Fin 855,
              (((fragVec r c μ * fragVec r c ν : ℝ) : ℂ) •
                (orbitalNumberOp 76 (leafVec μ) σ * orbitalNumberOp 76 (leafVec ν) τ)) := by
          simp only [Finset.smul_sum]
          exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦
            Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ hpull σ τ μ ν
        rw [hfac]
        refine congrArg (fun M : Operator (2 ^ (2 * 76)) ↦ ((fOuter r c : ℝ) : ℂ) • M) ?_
        rw [← hK, sum_smul_mul_sum_smul]
        have hspin (μ ν : Fin 855) :
            nOp (leafVec μ) * nOp (leafVec ν) =
              ∑ σ : Fin 2, ∑ τ : Fin 2,
                orbitalNumberOp 76 (leafVec μ) σ *
                  orbitalNumberOp 76 (leafVec ν) τ :=
          fin2_add_mul_add _ _
        simp only [hspin, Finset.smul_sum]
        exact (sum4_swap _).symm
      simp only [Complex.ofReal_sum, Finset.sum_smul]
      rw [sum6_swap]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ hfactor r c
    rw [hswap]
    simp only [Finset.smul_sum]
  have hob_sos :
      (∑ k : Fin 76, ((zTilde k : ℝ) : ℂ) • nOp (oneBodyVec k)) -
        ((∑ k : Fin 76, if (zTilde k : ℝ) < 0 then
            2 * (zTilde k : ℝ) else 0 : ℝ) : ℂ) • 1 =
      ∑ k : Fin 76, ∑ σ : Fin 2,
        ((|(zTilde k : ℝ)| : ℝ) : ℂ) •
          ((oneBodyProjector k σ)ᴴ * oneBodyProjector k σ) := by
    rw [Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hu : ∑ p, oneBodyVec k p ^ 2 = 1 := by
      unfold oneBodyVec
      exact liGivensLeaf_sum_sq _
    have h0 := abstract_oneBody_sos_term
      (orbitalNumberOp 76 (oneBodyVec k) 0)
      (orbitalNumberOp_conjTranspose 76 (oneBodyVec k) 0)
      (orbitalNumberOp_mul_self 76 hu 0)
      (zTilde k : ℝ)
    have h1 := abstract_oneBody_sos_term
      (orbitalNumberOp 76 (oneBodyVec k) 1)
      (orbitalNumberOp_conjTranspose 76 (oneBodyVec k) 1)
      (orbitalNumberOp_mul_self 76 hu 1)
      (zTilde k : ℝ)
    rw [Fin.sum_univ_two]
    have hp0 :
        ((|(zTilde k : ℝ)| : ℝ) : ℂ) •
            ((oneBodyProjector k 0)ᴴ * oneBodyProjector k 0) =
          ((zTilde k : ℝ) : ℂ) • orbitalNumberOp 76 (oneBodyVec k) 0 -
            ((if (zTilde k : ℝ) < 0 then (zTilde k : ℝ) else 0 : ℝ) : ℂ) • 1 :=
      h0
    have hp1 :
        ((|(zTilde k : ℝ)| : ℝ) : ℂ) •
            ((oneBodyProjector k 1)ᴴ * oneBodyProjector k 1) =
          ((zTilde k : ℝ) : ℂ) • orbitalNumberOp 76 (oneBodyVec k) 1 -
            ((if (zTilde k : ℝ) < 0 then (zTilde k : ℝ) else 0 : ℝ) : ℂ) • 1 :=
      h1
    rw [hp0, hp1]
    have hite :
        ((if (zTilde k : ℝ) < 0 then 2 * (zTilde k : ℝ) else 0 : ℝ) : ℂ) =
          (2 : ℂ) * ((if (zTilde k : ℝ) < 0 then (zTilde k : ℝ) else 0 : ℝ) : ℂ) := by
      split_ifs <;> push_cast <;> ring
    rw [hite]
    exact smul_add_sub_two_smul _ _ _ _ _
  have hfrag_sos :
      (∑ r : Fin 15, ∑ c : Fin 19,
          (((fOuter r c : ℝ) * (WTilde r c : ℝ) : ℝ) : ℂ) • K r c) +
        (∑ r : Fin 15, ∑ c : Fin 19,
          (2 : ℂ)⁻¹ • (((fOuter r c : ℝ) : ℂ) • (K r c * K r c))) +
        ((2⁻¹ * ∑ r : Fin 15, ∑ c : Fin 19,
          (fOuter r c : ℝ) * (WTilde r c : ℝ) ^ 2 : ℝ) : ℂ) • 1 =
      ∑ r : Fin 15, ∑ c : Fin 19,
        (fragmentOuterWeight r c : ℂ) •
          ((fragmentLCU r c)ᴴ * fragmentLCU r c) := by
    simp only [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    have hsq_id := abstract_fragment_square_identity
      (K r c) (fragmentLCU r c) (fragmentLCU_conjTranspose r c)
      (WTilde r c : ℝ) (fragmentScale r c)
      (fragmentShift_add_sum_eq_fragmentLCU r c)
    have hsplit := congrArg (fun M ↦ ((fOuter r c : ℝ) : ℂ) • M) hsq_id
    have hscalar : (fragmentOuterWeight r c : ℂ) =
        ((fOuter r c : ℝ) : ℂ) * ((2⁻¹ * fragmentScale r c ^ 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      unfold fragmentOuterWeight
      ring
    rw [hscalar, mul_smul, ← hsplit]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_pow]
    ring
  unfold thcHamiltonian liLowerBound
  rw [h1e, h2e, Complex.ofReal_sub, sub_smul, add_three_sub_sub, hob_sos, hfrag_sos]

/-- The outer nonnegative SOS weights sum to `2 * liLambda`, with zero wasted padding. -/
theorem outer_sos_weights_sum_eq_two_lambda :
    (∑ k : Fin 76, ∑ _σ : Fin 2, |(zTilde k : ℝ)|) +
      (∑ r : Fin 15, ∑ c : Fin 19, fragmentOuterWeight r c) =
      2 * liLambda := by
  have hq : 0 ≤ (lamOuter : ℝ) / 92416 := div_nonneg lamOuter_pos.le (by norm_num)
  have hz (k : Fin 76) : (zTilde k : ℝ) = (oneBodyWeightInt k : ℝ) * ((lamOuter : ℝ) / 92416) := by
    rw [zTilde_eq_weightInt]
    push_cast
    ring
  have hob (k : Fin 76) :
      (∑ _σ : Fin 2, |(zTilde k : ℝ)|) =
        2 * ((oneBodyWeightInt k).natAbs : ℝ) * ((lamOuter : ℝ) / 92416) := by
    rw [Fin.sum_univ_two, hz, abs_mul, abs_of_nonneg hq, ← natAbs_cast_real]
    ring
  simp only [hob, fragmentOuterWeight_eq]
  have hfactor :
      (∑ k : Fin 76, 2 * ((oneBodyWeightInt k).natAbs : ℝ) * ((lamOuter : ℝ) / 92416)) +
        (∑ r : Fin 15, ∑ c : Fin 19,
          2 * (fragmentWeightNat r c : ℝ) * ((lamOuter : ℝ) / 92416)) =
      2 * (((∑ k : Fin 76, (oneBodyWeightInt k).natAbs) +
          (∑ r : Fin 15, ∑ c : Fin 19, fragmentWeightNat r c) : ℕ) : ℝ) *
        ((lamOuter : ℝ) / 92416) := by
    have h1 :
        (∑ k : Fin 76, 2 * ((oneBodyWeightInt k).natAbs : ℝ) * ((lamOuter : ℝ) / 92416)) =
          (∑ k : Fin 76, ((oneBodyWeightInt k).natAbs : ℝ)) *
            (2 * ((lamOuter : ℝ) / 92416)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h2 :
        (∑ r : Fin 15, ∑ c : Fin 19,
            2 * (fragmentWeightNat r c : ℝ) * ((lamOuter : ℝ) / 92416)) =
          (∑ r : Fin 15, ∑ c : Fin 19, (fragmentWeightNat r c : ℝ)) *
            (2 * ((lamOuter : ℝ) / 92416)) := by
      simp only [Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    rw [h1, h2, Nat.cast_add]
    simp only [Nat.cast_sum]
    ring
  rw [hfactor, outerWeights_sum_eq]
  unfold liLambda
  push_cast
  ring

theorem sum_normSq_oneBodyProjector_mulVec_le (k : Fin 76) (σ : Fin 2)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    ∑ i, Complex.normSq ((oneBodyProjector k σ *ᵥ ψ) i) ≤ ∑ i, Complex.normSq (ψ i) := by
  have hs : oneBodySign k ^ 2 = 1 := by
    unfold oneBodySign
    split_ifs <;> norm_num
  have hu : ∑ p, oneBodyVec k p ^ 2 = 1 := by
    unfold oneBodyVec
    exact liGivensLeaf_sum_sq _
  exact abstract_oneBodyProjector_normSq_le _
    (orbitalReflection_conjTranspose 76 _ σ)
    (orbitalReflection_mul_self 76 hu σ) _ hs ψ

theorem sum_normSq_fragmentLCU_mulVec_le (r : Fin 15) (c : Fin 19)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    ∑ i, Complex.normSq ((fragmentLCU r c *ᵥ ψ) i) ≤ ∑ i, Complex.normSq (ψ i) :=
  abstract_fragmentLCU_normSq_le
    (fun b σ ↦ orbitalReflection 76 (leafVec (leafIndex r b)) σ)
    (fun _b σ ↦ orbitalReflection_conjTranspose 76 _ σ)
    (fun b σ ↦ orbitalReflection_mul_self 76 (liDfthc.chi_norm (leafIndex r b)) σ)
    (innerMantissa r c)
    (innerWeights_l1_eq r c)
    ψ

/-- `thcHamiltonian liDfthc` is Hermitian. -/
theorem thcHamiltonian_liDfthc_conjTranspose :
    (thcHamiltonian liDfthc)ᴴ = thcHamiltonian liDfthc :=
  abstract_sos_conjTranspose
    (thcHamiltonian liDfthc) liLowerBound
    (fun k _ ↦ |(zTilde k : ℝ)|) oneBodyProjector
    fragmentOuterWeight fragmentLCU
    thcHamiltonian_sub_lowerBound_eq_sos

/-- Homogeneous Rayleigh-quotient bounds on `thcHamiltonian liDfthc` for every state `ψ`. -/
theorem thcHamiltonian_liDfthc_quadratic_bounds (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    liLowerBound * (∑ i, Complex.normSq (ψ i)) ≤
        (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re ∧
      (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re ≤
        (liLowerBound + 2 * liLambda) * (∑ i, Complex.normSq (ψ i)) := by
  let S := ∑ i, Complex.normSq (ψ i)
  have hdiff :
      (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re - liLowerBound * S =
        (∑ k : Fin 76, ∑ σ : Fin 2,
          |(zTilde k : ℝ)| *
            (∑ i, Complex.normSq ((oneBodyProjector k σ *ᵥ ψ) i))) +
        (∑ r : Fin 15, ∑ c : Fin 19,
          fragmentOuterWeight r c *
            (∑ i, Complex.normSq ((fragmentLCU r c *ᵥ ψ) i))) :=
    abstract_sos_quadratic_diff
      (thcHamiltonian liDfthc) liLowerBound
      (fun k _ ↦ |(zTilde k : ℝ)|) oneBodyProjector
      fragmentOuterWeight fragmentLCU
      thcHamiltonian_sub_lowerBound_eq_sos ψ
  have hlow : 0 ≤ (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re - liLowerBound * S := by
    rw [hdiff]
    refine add_nonneg
      (Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun σ _ ↦
        mul_nonneg (abs_nonneg _) (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _))
      (Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun c _ ↦
        mul_nonneg (fragmentOuterWeight_nonneg r c) (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _))
  have hhigh :
      (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re - liLowerBound * S ≤
        (2 * liLambda) * S := by
    rw [hdiff]
    have h1 :
        (∑ k : Fin 76, ∑ σ : Fin 2,
          |(zTilde k : ℝ)| *
            (∑ i, Complex.normSq ((oneBodyProjector k σ *ᵥ ψ) i))) ≤
        (∑ k : Fin 76, ∑ _σ : Fin 2, |(zTilde k : ℝ)|) * S := by
      simp only [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun σ _ ↦
        mul_le_mul_of_nonneg_left (sum_normSq_oneBodyProjector_mulVec_le k σ ψ) (abs_nonneg _)
    have h2 :
        (∑ r : Fin 15, ∑ c : Fin 19,
          fragmentOuterWeight r c *
            (∑ i, Complex.normSq ((fragmentLCU r c *ᵥ ψ) i))) ≤
        (∑ r : Fin 15, ∑ c : Fin 19,
          fragmentOuterWeight r c) * S := by
      simp only [Finset.sum_mul]
      exact Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
        mul_le_mul_of_nonneg_left (sum_normSq_fragmentLCU_mulVec_le r c ψ)
          (fragmentOuterWeight_nonneg r c)
    calc _ ≤ (∑ k : Fin 76, ∑ _σ : Fin 2, |(zTilde k : ℝ)|) * S +
            (∑ r : Fin 15, ∑ c : Fin 19,
              fragmentOuterWeight r c) * S := add_le_add h1 h2
      _ = ((∑ k : Fin 76, ∑ _σ : Fin 2, |(zTilde k : ℝ)|) +
            (∑ r : Fin 15, ∑ c : Fin 19,
              fragmentOuterWeight r c)) * S := by ring
      _ = (2 * liLambda) * S := by rw [outer_sos_weights_sum_eq_two_lambda]
  constructor <;> linarith

/-- **Eigenvalue Bounds:** Every real eigenvalue `E` of `thcHamiltonian liDfthc` (with nonzero
eigenvector `ψ`) lies in `[liLowerBound, liLowerBound + 2 * liLambda]`. -/
theorem thcHamiltonian_liDfthc_eigenvalue_mem_Icc (E : ℝ) (ψ : Fin (2 ^ (2 * 76)) → ℂ)
    (heig : thcHamiltonian liDfthc *ᵥ ψ = (E : ℂ) • ψ) (hne : ψ ≠ 0) :
    E ∈ Set.Icc liLowerBound (liLowerBound + 2 * liLambda) := by
  have hpos : 0 < ∑ i, Complex.normSq (ψ i) := by
    by_contra hle
    have hzero : ∑ i, Complex.normSq (ψ i) = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (ψ i)).mp hzero
    apply hne
    ext i
    exact Complex.normSq_eq_zero.mp (hall i (Finset.mem_univ i))
  have hray : (star ψ ⬝ᵥ (thcHamiltonian liDfthc *ᵥ ψ)).re =
      E * ∑ i, Complex.normSq (ψ i) := by
    rw [heig, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, dotProduct_star_self_re]
  have ⟨hlo, hhi⟩ := thcHamiltonian_liDfthc_quadratic_bounds ψ
  rw [hray] at hlo hhi
  exact ⟨le_of_mul_le_mul_right hlo hpos, le_of_mul_le_mul_right hhi hpos⟩

end QC14.RouteA
