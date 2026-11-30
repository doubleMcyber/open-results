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

Modified 2026 (QC14 route A, unit U8a): adapted from DeepMind lean-discoveries a88de8f,
Outer8TwoRotWalk.lean (`norm_unitary_le_one` .. `agreesOnElectronSector_fullQuant_of_pulledSOS_and_l1`),
for the Li instance (`N = 76`, `η = 113`, `(liLowerBound, liLambda)`).
-/
module

public import THC.RouteA.Top.AgreeDefs

/-!
# Outer `L¹` step of the Li sector agreement (QC14 route A, unit U8a)

`QC14.RouteA.Prep.liAgreesOnElectronSector_fullQuant` is the Pending stand-in
`Prep.Pending.liAgreesOnElectronSector_fullQuant` (`Top/Pending.lean:275`, commit d675b77), token
for token with the `Pending` prefix dropped. Helpers live in `QC14.RouteA.Top.Agree`.
-/

@[expose] public section

namespace QC14.RouteA.Top.Agree

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Qpe.TopIntegrationBridge
  (PulledSOSBlockEncoding walkWidth rSysInWalk rOutInWalk rMidInWalk rAllInWalk)
open Operator Matrix Circuit QProg Solution.CleanDyn
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation Matrix.Norms.L2Operator

theorem liNorm_unitary_le_one {d : ℕ} [NeZero d] (U : Unitary d) : ‖U.1‖ ≤ 1 :=
  QubitisedWalk.opNorm_le_of_vecNormSq_mulVec U.1 zero_le_one fun v ↦ by
    rw [_root_.one_pow, one_mul]
    have hU : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    have h : ((QubitisedWalk.vecNormSq (U.1 *ᵥ v) : ℝ) : ℂ) = ((QubitisedWalk.vecNormSq v : ℝ) :
        ℂ) := by
      have hd (w : Fin d → ℂ) : ((QubitisedWalk.vecNormSq w : ℝ) : ℂ) = dotProduct (star w) w := by
        unfold QubitisedWalk.vecNormSq
        simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj]
      rw [hd, hd, dotProduct_star_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    exact (Complex.ofReal_injective h).le

theorem liSum_normSq_col0 {d : ℕ} [NeZero d] (U : Unitary d) :
    (∑ o : Fin d, Complex.normSq (U.1 o 0)) = 1 := by
  have h : (U.1ᴴ * U.1) 0 0 = 1 := by
    have h1 : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
    rw [h1, Matrix.one_apply_eq]
  have hre := congrArg Complex.re h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
    Complex.one_re] using hre

theorem liNorm_fullHalfSystemOp_le_one {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76)))
    (o' : Fin (2 ^ mOutUB wOuter)) :
    ‖fullHalfSystemOp prepMid B_sel o'‖ ≤ 1 := by
  unfold fullHalfSystemOp
  refine (norm_sum_le _ _).trans ?_
  have hle : (∑ m : Fin (2 ^ mMidUB wInner2),
        ‖(Complex.normSq ((prepMid ((rXo9Loc wOuter).extractIndex o')).1 m 0) : ℂ) •
          (B_sel o' m).1‖) ≤
      ∑ m : Fin (2 ^ mMidUB wInner2),
        Complex.normSq ((prepMid ((rXo9Loc wOuter).extractIndex o')).1 m 0) := by
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Complex.normSq_nonneg _)]
    exact mul_le_of_le_one_right (Complex.normSq_nonneg _) (liNorm_unitary_le_one (B_sel o' m))
  exact hle.trans_eq (liSum_normSq_col0 _)

theorem liOpNorm_mul_le {d : ℕ} [NeZero d] (A B : Operator d) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  QubitisedWalk.opNorm_le_of_vecNormSq_mulVec (A * B) (mul_nonneg (norm_nonneg A) (norm_nonneg B))
    fun v ↦ by
      rw [← Matrix.mulVec_mulVec, mul_pow, mul_assoc]
      exact (QubitisedWalk.vecNormSq_mulVec_le_opNorm_sq A (B *ᵥ v)).trans
        (mul_le_mul_of_nonneg_left (QubitisedWalk.vecNormSq_mulVec_le_opNorm_sq B v)
          (sq_nonneg ‖A‖))

theorem two_liLambda_nonneg : (0 : ℝ) ≤ 2 * liLambda :=
  (mul_pos two_pos liLambda_pos).le

theorem liNorm_fullQuant_sub_le_l1 {wOuter wInner2 : ℕ}
    (u₁ u₂ : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76))) :
    ‖liFullQuantHBlocked u₁ prepMid B_sel - liFullQuantHBlocked u₂ prepMid B_sel‖ ≤
      2 * liLambda *
        ∑ o' : Fin (2 ^ mOutUB wOuter),
            |Complex.normSq (u₁.1 o' 0) - Complex.normSq (u₂.1 o' 0)| := by
  have hdiff : liFullQuantHBlocked u₁ prepMid B_sel - liFullQuantHBlocked u₂ prepMid B_sel =
      ((2 * liLambda : ℝ) : ℂ) • ∑ o' : Fin (2 ^ mOutUB wOuter),
        ((Complex.normSq (u₁.1 o' 0) - Complex.normSq (u₂.1 o' 0) : ℝ) : ℂ) •
          ((fullHalfSystemOp prepMid B_sel o')ᴴ * fullHalfSystemOp prepMid B_sel o') := by
    unfold liFullQuantHBlocked
    rw [add_sub_add_left_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    refine congrArg (((2 * liLambda : ℝ) : ℂ) • ·) (Finset.sum_congr rfl fun o' _ ↦ ?_)
    rw [Complex.ofReal_sub, sub_smul]
  rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg two_liLambda_nonneg]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) two_liLambda_nonneg
  refine Finset.sum_le_sum fun o' _ ↦ ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  have hM := liNorm_fullHalfSystemOp_le_one prepMid B_sel o'
  have hMh : ‖(fullHalfSystemOp prepMid B_sel o')ᴴ‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  exact (liOpNorm_mul_le _ _).trans
    ((mul_le_mul hMh hM (norm_nonneg _) zero_le_one).trans (by norm_num))

theorem liDotProduct_star_single_one {d : ℕ} (i : Fin d) (w : Fin d → ℂ) :
    dotProduct (star (Pi.single i (1 : ℂ))) w = w i := by
  simp only [dotProduct, Pi.star_apply]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hk; simp [Pi.single_eq_of_ne hk]

theorem liHermitian_eq_of_eigenvector_quadForm {d : ℕ}
    {H₂ H₁ : Operator d} (hH₁ : H₁.IsHermitian)
    (hquad : ∀ (φ : Fin d → ℂ) (E : ℝ),
      H₁ *ᵥ φ = (E : ℂ) • φ → (∑ i : Fin d, Complex.normSq (φ i)) = 1 →
      ∀ χ : Fin d → ℂ,
        dotProduct (star χ) (((2 * (liLambda : ℂ))⁻¹ • (H₂ - (liLowerBound : ℂ) • 1)) *ᵥ φ) =
          dotProduct (star χ) ((((E - liLowerBound) / (2 * liLambda) : ℝ) : ℂ) • φ)) :
    H₂ = H₁ := by
  let V : Unitary d := hH₁.eigenvectorUnitary
  have hColZero (j : Fin d) : (H₂ - H₁) *ᵥ (V.1 *ᵥ Pi.single j 1) = 0 := by
    let φ : Fin d → ℂ := ⇑(hH₁.eigenvectorBasis j)
    let E : ℝ := hH₁.eigenvalues j
    have hVφ : V.1 *ᵥ Pi.single j 1 = φ := hH₁.eigenvectorUnitary_mulVec j
    rw [hVφ]
    have hNorm : (∑ i : Fin d, Complex.normSq (φ i)) = 1 := by
      have hcol : ∀ i, φ i = V.1 i j := fun i ↦ (hH₁.eigenvectorUnitary_apply i j).symm
      have h1 : (V.1ᴴ * V.1) j j = 1 := by
        have hv : V.1ᴴ * V.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.1
        rw [hv, Matrix.one_apply_eq]
      have hre := congrArg Complex.re h1
      simp_rw [hcol]
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
        mul_comm (starRingEnd ℂ _) _, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re,
        Complex.one_re] using hre
    have hEig : H₁ *ᵥ φ = (E : ℂ) • φ := by
      have h := hH₁.mulVec_eigenvectorBasis j
      dsimp only [φ, E]; rw [h]; ext i; simp [Complex.real_smul]
    have hsc1 : (((E - liLowerBound) / (2 * liLambda) : ℝ) : ℂ) • φ =
        (((2 * (liLambda : ℂ))⁻¹ • (H₁ - (liLowerBound : ℂ) • 1)) *ᵥ φ) := by
      rw [Matrix.smul_mulVec, Matrix.sub_mulVec, hEig, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← sub_smul, smul_smul]
      refine congrArg (· • φ) ?_; push_cast; ring
    funext i
    have h1 := hquad φ E hEig hNorm (Pi.single i 1)
    rw [hsc1, liDotProduct_star_single_one, liDotProduct_star_single_one,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul] at h1
    have hinv_ne : (2 * (liLambda : ℂ))⁻¹ ≠ 0 :=
      inv_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr liLambda_pos.ne'))
    have h2 := mul_left_cancel₀ hinv_ne h1
    simp only [Matrix.sub_mulVec, Pi.sub_apply] at h2 ⊢
    exact sub_eq_zero.mpr (sub_left_inj.mp h2)
  have hMatZero : (H₂ - H₁) * V.1 = 0 := by
    ext i j
    have h' : (((H₂ - H₁) * V.1) *ᵥ Pi.single j 1) i = 0 := by
      rw [← Matrix.mulVec_mulVec]
      simpa only [Pi.zero_apply] using congrFun (hColZero j) i
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Matrix.zero_apply] using h'
  have hVV : V.1 * V.1ᴴ = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact V.2.2
  have hSubZero : H₂ - H₁ = 0 := by
    calc H₂ - H₁ = (H₂ - H₁) * (V.1 * V.1ᴴ) := by rw [hVV, mul_one]
      _ = ((H₂ - H₁) * V.1) * V.1ᴴ := (Matrix.mul_assoc _ _ _).symm
      _ = 0 := by rw [hMatZero, zero_mul]
  exact sub_eq_zero.mp hSubZero

/-- Spectral uniqueness: any Hermitian `H₁` block-encoded by `liUbDirectXo9PureUnitary prepOut
prepMid selectPure` at `(liLowerBound, liLambda)` equals `liFullQuantHBlocked prepOut prepMid B_sel`. -/
theorem liFullQuant_eq_of_pulledSOS {wOuter wInner2 : ℕ}
    {H₁ : Operator (2 ^ (2 * 76))} (hH₁ : H₁.IsHermitian)
    (prepOut : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (selectPure : Unitary (2 ^ nUB wOuter wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76)))
    (hSelAll : ∀ (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter))
      (m : Fin (2 ^ mMidUB wInner2)),
      selectPure.1 *ᵥ embedKet ψ o' m = embedKet ((B_sel o' m).1 *ᵥ ψ) o' m)
    (hSOS₁ : PulledSOSBlockEncoding (mOutUB wOuter) (mMidUB wInner2) H₁ liLowerBound liLambda
      (liUbDirectXo9PureUnitary prepOut prepMid selectPure)) :
    liFullQuantHBlocked prepOut prepMid B_sel = H₁ := by
  let U_B := liUbDirectXo9PureUnitary prepOut prepMid selectPure
  let P_mid := (rMidUB wOuter wInner2).basisOutcomeProjector 0
  let P_in := (rAllUB wOuter wInner2).basisOutcomeProjector 0
  have hdot_mid := fullQuant_pulledMid_quadForm prepOut prepMid selectPure B_sel hSelAll
  refine liHermitian_eq_of_eigenvector_quadForm hH₁ fun φ E hEig hNorm χ ↦ ?_
  obtain ⟨_, _, _, _, hjord⟩ := hSOS₁.jordanRelation φ E hEig hNorm
  let e₁ := (rSysUB wOuter wInner2).tensorState φ (Pi.single 0 1)
  have he₁ : e₁ = embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0 :=
    (embedKet_zero_zero_eq_tensorState φ).symm
  have hPinχ : P_in *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0 =
      embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0 := by
    dsimp only [P_in]; rw [projAll_mulVec_embedKet, ite_eq_left ⟨rfl, rfl⟩]
  have hlhs :
      dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0))
          (P_in *ᵥ (U_B.1ᴴ *ᵥ (P_mid *ᵥ (U_B.1 *ᵥ e₁)))) =
        dotProduct (star χ)
          (((2 * (liLambda : ℂ))⁻¹ •
            (liFullQuantHBlocked prepOut prepMid B_sel - (liLowerBound : ℂ) • 1)) *ᵥ φ) := by
    calc dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0))
            (P_in *ᵥ (U_B.1ᴴ *ᵥ (P_mid *ᵥ (U_B.1 *ᵥ e₁))))
        = dotProduct (star (P_in *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0))
            (U_B.1ᴴ *ᵥ (P_mid *ᵥ (U_B.1 *ᵥ e₁))) := by
          dsimp only [P_in]
          rw [dotProduct_star_mulVec, (rAllUB wOuter wInner2).basisOutcomeProjector_conjTranspose]
      _ = dotProduct (star (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0))
            ((P_mid * P_mid) *ᵥ (U_B.1 *ᵥ e₁)) := by
          rw [hPinχ, ← dotProduct_star_mulVec U_B.1]
          dsimp only [P_mid]
          rw [(rMidUB wOuter wInner2).basisOutcomeProjector_mul_self]
      _ = dotProduct (star (P_mid *ᵥ (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0)))
            (P_mid *ᵥ (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0)) := by
          rw [← Matrix.mulVec_mulVec, ← he₁]; dsimp only [P_mid]
          conv_rhs => rw [dotProduct_star_mulVec ((rMidUB wOuter wInner2).basisOutcomeProjector 0),
            (rMidUB wOuter wInner2).basisOutcomeProjector_conjTranspose]
      _ = _ := hdot_mid χ φ
  have hrhs :
      dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0))
          ((((E - liLowerBound) / (2 * liLambda) : ℝ) : ℂ) • e₁) =
        dotProduct (star χ) ((((E - liLowerBound) / (2 * liLambda) : ℝ) : ℂ) • φ) := by
    rw [he₁, ← embedKet_smul, dotProduct_star_embedKet_ortho2, ite_eq_left rfl]
  have h1 := congrArg (dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0))) hjord
  change dotProduct (star (embedKet χ 0 0)) (P_in *ᵥ ((U_B.1ᴴ * P_mid * U_B.1) *ᵥ e₁)) =
    dotProduct (star (embedKet χ 0 0)) ((((E - liLowerBound) / (2 * liLambda) : ℝ) : ℂ) • e₁)
    at h1
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hlhs, hrhs] at h1
  exact h1

theorem liFullQuant_comm_electronSectorProjector {wOuter wInner2 : ℕ}
    (prepOut : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76)))
    (η : ℕ)
    (hB : ∀ o' m, (B_sel o' m).1 * electronSectorProjector (2 * 76) η =
      electronSectorProjector (2 * 76) η * (B_sel o' m).1) :
    liFullQuantHBlocked prepOut prepMid B_sel * electronSectorProjector (2 * 76) η =
      electronSectorProjector (2 * 76) η * liFullQuantHBlocked prepOut prepMid B_sel := by
  let P := electronSectorProjector (2 * 76) η
  have hPh : Pᴴ = P := PerturbedQPEClosure.electronSectorProjector_isHermitian (2 * 76) η
  have hM (o' : Fin (2 ^ mOutUB wOuter)) : fullHalfSystemOp prepMid B_sel o' * P =
      P * fullHalfSystemOp prepMid B_sel o' := by
    unfold fullHalfSystemOp; dsimp only [P]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hB]
  have hMh (o' : Fin (2 ^ mOutUB wOuter)) : (fullHalfSystemOp prepMid B_sel o')ᴴ * P =
      P * (fullHalfSystemOp prepMid B_sel o')ᴴ := by
    have hc := congrArg Matrix.conjTranspose (hM o')
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPh] at hc
    exact hc.symm
  have hsq (o' : Fin (2 ^ mOutUB wOuter)) :
      ((fullHalfSystemOp prepMid B_sel o')ᴴ * fullHalfSystemOp prepMid B_sel o') *
          electronSectorProjector (2 * 76) η =
        electronSectorProjector (2 * 76) η *
          ((fullHalfSystemOp prepMid B_sel o')ᴴ * fullHalfSystemOp prepMid B_sel o') := by
    change ((fullHalfSystemOp prepMid B_sel o')ᴴ * fullHalfSystemOp prepMid B_sel o') * P =
      P * ((fullHalfSystemOp prepMid B_sel o')ᴴ * fullHalfSystemOp prepMid B_sel o')
    rw [Matrix.mul_assoc, hM o', ← Matrix.mul_assoc, hMh o', Matrix.mul_assoc]
  unfold liFullQuantHBlocked
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    Finset.sum_mul, Finset.mul_sum]
  exact congrArg (_ + ((2 * liLambda : ℝ) : ℂ) • ·)
    (Finset.sum_congr rfl fun o' _ ↦ congrArg _ (hsq o'))

theorem liNorm_electronSectorProjector_le_one (k η : ℕ) :
    ‖electronSectorProjector k η‖ ≤ 1 :=
  QubitisedWalk.opNorm_le_of_vecNormSq_mulVec (electronSectorProjector k η) zero_le_one fun v ↦ by
    rw [_root_.one_pow, one_mul]; unfold QubitisedWalk.vecNormSq
    exact PerturbedQPEClosure.sum_normSq_electronSectorProjector_mulVec_le k η v

theorem liAgreesOnElectronSector_of_comm_opNorm_and_agrees {η : ℕ}
    {H₂ H₁ B : Operator (2 ^ (2 * 76))} {ε δ₁ δ : ℝ}
    (hcomm : H₂ * electronSectorProjector (2 * 76) η =
      electronSectorProjector (2 * 76) η * H₂)
    (hop : ‖H₂ - H₁‖ ≤ ε)
    (h₁ : AgreesOnElectronSector 76 η H₁ B δ₁)
    (hδ : ε + δ₁ ≤ δ) :
    AgreesOnElectronSector 76 η H₂ B δ := by
  let P := electronSectorProjector (2 * 76) η
  have hP : ‖P‖ ≤ 1 := liNorm_electronSectorProjector_le_one (2 * 76) η
  have hsplit : P * (H₂ - B) * P = P * (H₂ - H₁) * P + P * (H₁ - B) * P := by
    have hsub : H₂ - B = (H₂ - H₁) + (H₁ - B) := by abel
    rw [hsub, Matrix.mul_add, Matrix.add_mul]
  have hP21 : ‖P * (H₂ - H₁) * P‖ ≤ ε := by
    calc ‖P * (H₂ - H₁) * P‖
        ≤ ‖P * (H₂ - H₁)‖ * ‖P‖ := liOpNorm_mul_le _ _
      _ ≤ ‖P * (H₂ - H₁)‖ * 1 := mul_le_mul_of_nonneg_left hP (norm_nonneg _)
      _ = ‖P * (H₂ - H₁)‖ := mul_one _
      _ ≤ ‖P‖ * ‖H₂ - H₁‖ := liOpNorm_mul_le _ _
      _ ≤ 1 * ‖H₂ - H₁‖ := mul_le_mul_of_nonneg_right hP (norm_nonneg _)
      _ ≤ ε := by rw [one_mul]; exact hop
  refine ⟨hcomm, ?_⟩
  change ‖P * (H₂ - B) * P‖ ≤ δ
  rw [hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hP21 h₁.2).trans hδ)

end QC14.RouteA.Top.Agree

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Top (liHBlocked)
open QC14.RouteA.Qpe.TopIntegrationBridge (PulledSOSBlockEncoding)
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem liAgreesOnElectronSector_fullQuant {wOuter wInner2 : ℕ}
    {H₁ : Operator (2 ^ (2 * 76))} (hH₁ : H₁.IsHermitian)
    (prepOutIdeal prepOutImpl : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (hSOS₁ : PulledSOSBlockEncoding (mOutUB wOuter) (mMidUB wInner2) H₁ liLowerBound liLambda
      (liUbDirectXo9PureUnitary prepOutIdeal (fun rc ↦ prepMid (liFragEquiv rc))
        (liIdealSelect wOuter wInner2)))
    {εOut δIn δ_H : ℝ}
    (hL1 : (∑ o' : Fin (2 ^ mOutUB wOuter),
      |Complex.normSq (prepOutImpl.1 o' 0) - Complex.normSq (prepOutIdeal.1 o' 0)|) ≤ εOut)
    (hInner : AgreesOnElectronSector 76 113 H₁ liHBlocked δIn)
    (hδ : 2 * liLambda * εOut + δIn ≤ δ_H) :
    AgreesOnElectronSector 76 113
      (liFullQuantHBlocked prepOutImpl (fun rc ↦ prepMid (liFragEquiv rc))
        (liSelectBranch wOuter wInner2)) liHBlocked δ_H := by
  have hEq : liFullQuantHBlocked prepOutIdeal (fun rc ↦ prepMid (liFragEquiv rc))
      (liSelectBranch wOuter wInner2) = H₁ :=
    Top.Agree.liFullQuant_eq_of_pulledSOS hH₁ prepOutIdeal _ (liIdealSelect wOuter wInner2) _
      (fun ψ o' m ↦ liIdealSelect_mulVec_embedKet ψ o' m) hSOS₁
  have hop : ‖liFullQuantHBlocked prepOutImpl (fun rc ↦ prepMid (liFragEquiv rc))
      (liSelectBranch wOuter wInner2) - H₁‖ ≤ 2 * liLambda * εOut := by
    rw [← hEq]
    exact (Top.Agree.liNorm_fullQuant_sub_le_l1 prepOutImpl prepOutIdeal _ _).trans
      (mul_le_mul_of_nonneg_left hL1 Top.Agree.two_liLambda_nonneg)
  exact Top.Agree.liAgreesOnElectronSector_of_comm_opNorm_and_agrees
    (Top.Agree.liFullQuant_comm_electronSectorProjector prepOutImpl _ _ 113
      (fun o' m ↦ liSelectBranch_comm_electronSectorProjector wOuter wInner2 o' m 113))
    hop hInner hδ

end QC14.RouteA.Prep
