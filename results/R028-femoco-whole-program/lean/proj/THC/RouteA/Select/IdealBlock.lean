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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Outer8TwoRotWalk.lean, NoNegSOSWalkAux.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.IdealBranch

/-!
# Li block encoding of the exact spin-blocked SOS Hamiltonian (QC14 route A, unit U7 phase A)

`liFullQuantHBlocked prepOut prepMid B_sel` is the operator realized by the four-step
`U_B = liUbDirectXo9PureUnitary` for any outer and inner state preparations and any branchwise
`SELECT`; the pulled-reflection contract holds with zero walk error at
`(eLB, lam) = (liLowerBound, liLambda)`. The final theorem instantiates it at the ideal `SELECT`.
-/

@[expose] public section

namespace QC14.RouteA.Select

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QC14.RouteA.Qpe.TopIntegrationBridge
  (PulledSOSBlockEncoding walkWidth rSysInWalk rOutInWalk rMidInWalk rAllInWalk)

open Operator Matrix Circuit QProg Solution.CleanDyn
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

theorem liLambda_pos : (0 : ℝ) < liLambda :=
  lamOuter_pos

/-- Exact half-step system operator `∑ m, |prepMid(rc9)_{m, 0}|² B_sel(o', m)` for arbitrary
`(prepMid, B_sel)` without `< 361` support truncation. -/
noncomputable def fullHalfSystemOp {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76)))
    (o' : Fin (2 ^ mOutUB wOuter)) : Operator (2 ^ (2 * 76)) :=
  ∑ m : Fin (2 ^ mMidUB wInner2),
    (Complex.normSq ((prepMid ((rXo9Loc wOuter).extractIndex o')).1 m 0) : ℂ) • (B_sel o' m).1

/-- Exact spin-blocked SOS Hamiltonian realized by `liUbDirectXo9PureUnitary`
at `(eLB, lam) = (liLowerBound, liLambda)` (`δOut = 0`, `δIdx = 0`). -/
noncomputable def liFullQuantHBlocked {wOuter wInner2 : ℕ}
    (prepOut : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76))) :
    Operator (2 ^ (2 * 76)) :=
  (liLowerBound : ℂ) • 1 +
    ((2 * liLambda : ℝ) : ℂ) • ∑ o' : Fin (2 ^ mOutUB wOuter),
      (Complex.normSq (prepOut.1 o' 0) : ℂ) •
        ((fullHalfSystemOp prepMid B_sel o')ᴴ * fullHalfSystemOp prepMid B_sel o')

theorem sum_inv_ite_embedKet {wOuter wInner2 : ℕ} (U : Unitary (2 ^ mMidUB wInner2))
    (m : Fin (2 ^ mMidUB wInner2)) (A : Operator (2 ^ (2 * 76)))
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o : Fin (2 ^ mOutUB wOuter)) :
    (U.1 m 0) • (∑ x : Fin (2 ^ mMidUB wInner2), ((U⁻¹).1 x m) •
        if x = 0 then embedKet (w_gi := wInner2) (A *ᵥ ψ) o 0 else 0) =
      embedKet (w_gi := wInner2) (((Complex.normSq (U.1 m 0) : ℂ) • A) *ᵥ ψ) o 0 := by
  rw [Finset.sum_eq_single 0]
  · have hadj : (U⁻¹).1 0 m = star (U.1 m 0) := rfl
    rw [ite_eq_left rfl, hadj, smul_smul, Complex.star_def, Complex.mul_conj,
      ← embedKet_smul, Matrix.smul_mulVec]
  · intro x _ hx; rw [ite_eq_right hx, smul_zero]
  · intro h0; exact (h0 (Finset.mem_univ 0)).elim

theorem projMid_directXo9_selectPure_eq_fullHalfSystemOp {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (selectPure : Unitary (2 ^ nUB wOuter wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76)))
    (hSelAll : ∀ (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter))
      (m : Fin (2 ^ mMidUB wInner2)),
      selectPure.1 *ᵥ embedKet ψ o' m = embedKet ((B_sel o' m).1 *ᵥ ψ) o' m)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) :
    (rMidUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ
        (((prepMidDirectXo9MuxUnitary wOuter wInner2 prepMid)⁻¹ *
          selectPure * prepMidDirectXo9MuxUnitary wOuter wInner2 prepMid).1 *ᵥ embedKet ψ o' 0) =
      embedKet (fullHalfSystemOp prepMid B_sel o' *ᵥ ψ) o' 0 := by
  let rc9 := (rXo9Loc wOuter).extractIndex o'
  have hinv : (prepMidDirectXo9MuxUnitary wOuter wInner2 prepMid)⁻¹ =
      prepMidDirectXo9MuxUnitary wOuter wInner2 (fun r ↦ (prepMid r)⁻¹) := muxUnitary_inv _ _ _ _
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hinv,
    prepMidDirectXo9MuxUnitary_mulVec_embedKet, Matrix.mulVec_sum, Matrix.mulVec_smul]
  have hterm (m : Fin (2 ^ mMidUB wInner2)) :
      ((prepMid rc9).1 m 0) •
        ((rMidUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ
          ((prepMidDirectXo9MuxUnitary wOuter wInner2 fun r ↦ (prepMid r)⁻¹).1 *ᵥ
            (selectPure.1 *ᵥ embedKet ψ o' m))) =
      embedKet (((Complex.normSq ((prepMid rc9).1 m 0) : ℂ) • (B_sel o' m).1) *ᵥ ψ) o' 0 := by
    rw [hSelAll ψ o' m]
    simp only [prepMidDirectXo9MuxUnitary_mulVec_embedKet, Matrix.mulVec_sum,
      Matrix.mulVec_smul, projMid_mulVec_embedKet]
    exact sum_inv_ite_embedKet (prepMid rc9) m _ ψ o'
  refine (Finset.sum_congr rfl fun m _ ↦ hterm m).trans ?_
  rw [← embedKet_sum, ← Matrix.sum_mulVec]; rfl

theorem dotProduct_star_embedKet_ortho2 {wOuter wInner2 : ℕ}
    (α β : Fin (2 ^ (2 * 76)) → ℂ) (o₁ o₂ : Fin (2 ^ mOutUB wOuter)) :
    dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) α o₁ 0))
      (embedKet (w_go := wOuter) (w_gi := wInner2) β o₂ 0) =
    if o₁ = o₂ then dotProduct (star α) β else 0 := by
  dsimp only [dotProduct, Pi.star_apply]
  let term : Fin (2 ^ (2 * 76)) × Fin (2 ^ mOutUB wOuter) × Fin (2 ^ mMidUB wInner2) → ℂ :=
    fun ⟨s, o, m⟩ ↦ if (o = o₁ ∧ m = 0) ∧ (o = o₂ ∧ m = 0) then star (α s) * β s else 0
  have hpt (g : Fin (2 ^ nUB wOuter wInner2)) :
      star (embedKet (w_go := wOuter) (w_gi := wInner2) α o₁ 0 g) *
        embedKet (w_go := wOuter) (w_gi := wInner2) β o₂ 0 g =
      term (ubSplitEquiv wOuter wInner2 g) := by
    rw [ubSplitEquiv_apply]; dsimp only [embedKet, term]
    by_cases h1 : (rOutUB wOuter wInner2).extractIndex g = o₁ ∧
      (rMidUB wOuter wInner2).extractIndex g = 0
    · by_cases h2 : (rOutUB wOuter wInner2).extractIndex g = o₂ ∧
        (rMidUB wOuter wInner2).extractIndex g = 0
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
      · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 h.2), mul_zero]
    · rw [ite_eq_right h1, star_zero, zero_mul, ite_eq_right (fun h ↦ h1 h.1)]
  simp_rw [hpt]
  rw [Equiv.sum_comp (ubSplitEquiv wOuter wInner2), Fintype.sum_prod_type]
  by_cases hoo : o₁ = o₂
  · subst hoo; simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single o₁]
    · rw [Finset.sum_eq_single 0]
      · simp [term]
      · intro m _ hm; simp [term, hm]
      · simp
    · intro o _ ho; simp [term, ho]
    · simp
  · simp only [hoo, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun o _ ↦ Finset.sum_eq_zero fun m _ ↦ ?_
    dsimp [term]; split_ifs with hc
    · exact absurd (hc.1.1.symm.trans hc.2.1) hoo
    · rfl

theorem dotProduct_star_mulVec {d : ℕ} (A : Operator d) (x y : Fin d → ℂ) :
    dotProduct (star (A *ᵥ x)) y = dotProduct (star x) (Aᴴ *ᵥ y) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

theorem eq_of_projAll_and_dotProduct_embedKet2 {wOuter wInner2 : ℕ}
    {u w : Fin (2 ^ nUB wOuter wInner2) → ℂ}
    (hu : (rAllUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ u = u)
    (hw : (rAllUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ w = w)
    (hdot : ∀ φ : Fin (2 ^ (2 * 76)) → ℂ,
      dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0)) u =
        dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0)) w) :
    u = w := by
  let d := u - w
  have hd_proj : (rAllUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ d = d := by
    dsimp [d]; rw [Matrix.mulVec_sub, hu, hw]
  let dSys (s : Fin (2 ^ (2 * 76))) : ℂ := d ((ubSplitEquiv wOuter wInner2).symm (s, 0, 0))
  have hd_eq : d = embedKet (w_go := wOuter) (w_gi := wInner2) dSys 0 0 := by
    funext g
    have hall0 : (rAllUB wOuter wInner2).extractIndex g = 0 ↔
        (rOutUB wOuter wInner2).extractIndex g = 0 ∧ (rMidUB wOuter wInner2).extractIndex g =
            0 := by
      rw [rAllUB_eq_concat, Solution.CleanDyn.extractIndex_eq_zero_iff_basisBits_eq_zero,
        Solution.CleanDyn.extractIndex_eq_zero_iff_basisBits_eq_zero,
        Solution.CleanDyn.extractIndex_eq_zero_iff_basisBits_eq_zero]
      exact ⟨fun h ↦ ⟨fun i ↦ by simpa using h (Fin.castAdd _ i),
          fun j ↦ by simpa using h (Fin.natAdd _ j)⟩,
        fun ⟨ho, hm⟩ idx ↦ by
          obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective idx
          · simpa using ho i
          · simpa using hm j⟩
    by_cases hc : (rOutUB wOuter wInner2).extractIndex g = 0 ∧
      (rMidUB wOuter wInner2).extractIndex g = 0
    · have hsp : (ubSplitEquiv wOuter wInner2).symm ((rSysUB wOuter wInner2).extractIndex g, 0,
        0) = g := by
        rw [← hc.1, ← hc.2, ← ubSplitEquiv_apply, Equiv.symm_apply_apply]
      dsimp [embedKet, dSys]; rw [ite_eq_left hc, hsp]
    · have hnall : (rAllUB wOuter wInner2).extractIndex g ≠ 0 := fun h ↦ hc (hall0.mp h)
      have hdg := congrFun hd_proj.symm g
      rw [(rAllUB wOuter wInner2).basisOutcomeProjector_mulVec, ite_eq_right hnall] at hdg
      dsimp [embedKet]; rw [hdg, ite_eq_right hc]
  have hd0 : dotProduct (star dSys) dSys = 0 := by
    have h1 : dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) dSys 0 0)) d = 0 := by
      dsimp [d]; rw [dotProduct_sub, sub_eq_zero]; exact hdot dSys
    rw [hd_eq, dotProduct_star_embedKet_ortho2, ite_eq_left rfl] at h1; exact h1
  have hsum0 : (∑ s : Fin (2 ^ (2 * 76)), Complex.normSq (dSys s)) = 0 := by
    have hc : ((∑ s, Complex.normSq (dSys s) : ℝ) : ℂ) = dotProduct (star dSys) dSys := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [mul_comm, Complex.mul_conj]
    exact Complex.ofReal_eq_zero.mp (hc.trans hd0)
  have hdSys0 : dSys = 0 := funext fun s ↦ Complex.normSq_eq_zero.mp (le_antisymm
    ((Finset.single_le_sum (fun i _ ↦ Complex.normSq_nonneg (dSys i))
      (Finset.mem_univ s)).trans_eq hsum0) (Complex.normSq_nonneg _))
  have hd_zero : d = 0 := by rw [hd_eq, hdSys0]; ext g; simp [embedKet]
  exact sub_eq_zero.mp hd_zero

theorem fullQuant_pulledMid_quadForm {wOuter wInner2 : ℕ}
    (prepOut : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (selectPure : Unitary (2 ^ nUB wOuter wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76)))
    (hSelAll : ∀ (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter))
      (m : Fin (2 ^ mMidUB wInner2)),
      selectPure.1 *ᵥ embedKet ψ o' m = embedKet ((B_sel o' m).1 *ᵥ ψ) o' m)
    (φ χ : Fin (2 ^ (2 * 76)) → ℂ) :
    let U_B := liUbDirectXo9PureUnitary prepOut prepMid selectPure
    let P_mid := (rMidUB wOuter wInner2).basisOutcomeProjector 0
    dotProduct (star (P_mid *ᵥ (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0)))
        (P_mid *ᵥ (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) χ 0 0)) =
      dotProduct (star φ)
        (((2 * (liLambda : ℂ))⁻¹ •
          (liFullQuantHBlocked prepOut prepMid B_sel - (liLowerBound : ℂ) • 1)) *ᵥ χ) := by
  intro U_B P_mid
  have hfwd (ξ : Fin (2 ^ (2 * 76)) → ℂ) :
      P_mid *ᵥ (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) ξ 0 0) =
        ∑ o' : Fin (2 ^ mOutUB wOuter), (prepOut.1 o' 0) •
          embedKet (w_gi := wInner2) (fullHalfSystemOp prepMid B_sel o' *ᵥ ξ) o' 0 := by
    dsimp only [P_mid, U_B, liUbDirectXo9PureUnitary]
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, QRegister.embedUnitary_val,
      embedMatrix_rOutUB_mulVec_embedKet, Matrix.mulVec_sum, Matrix.mulVec_smul]
    refine Finset.sum_congr rfl fun o' _ ↦ ?_
    have h := projMid_directXo9_selectPure_eq_fullHalfSystemOp prepMid selectPure B_sel hSelAll ξ o'
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec] at h
    rw [h]
  rw [hfwd φ, hfwd χ, star_sum, sum_dotProduct]
  have hrow (o₁ : Fin (2 ^ mOutUB wOuter)) :
      dotProduct (star ((prepOut.1 o₁ 0) • embedKet (w_gi := wInner2)
          (fullHalfSystemOp prepMid B_sel o₁ *ᵥ φ) o₁ 0))
        (∑ o₂ : Fin (2 ^ mOutUB wOuter), (prepOut.1 o₂ 0) • embedKet (w_gi := wInner2)
          (fullHalfSystemOp prepMid B_sel o₂ *ᵥ χ) o₂ 0) =
      dotProduct (star φ)
        (((Complex.normSq (prepOut.1 o₁ 0) : ℂ) •
          ((fullHalfSystemOp prepMid B_sel o₁)ᴴ * fullHalfSystemOp prepMid B_sel o₁)) *ᵥ χ) := by
    rw [dotProduct_sum, Finset.sum_eq_single o₁]
    · rw [star_smul, smul_dotProduct, dotProduct_smul, dotProduct_star_embedKet_ortho2,
        ite_eq_left rfl, dotProduct_star_mulVec, Matrix.mulVec_mulVec,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, Complex.star_def,
        mul_comm (starRingEnd ℂ (prepOut.1 o₁ 0)) (prepOut.1 o₁ 0), Complex.mul_conj]
    · intro o₂ _ ho₂
      rw [star_smul, smul_dotProduct, dotProduct_smul, dotProduct_star_embedKet_ortho2,
        ite_eq_right ho₂.symm, smul_zero, smul_zero]
    · simp
  simp_rw [hrow, ← dotProduct_sum, ← Matrix.sum_mulVec]
  unfold liFullQuantHBlocked
  rw [add_sub_cancel_left, smul_smul]
  have hinv : (2 * (liLambda : ℂ))⁻¹ * ((2 * liLambda : ℝ) : ℂ) = 1 := by
    push_cast
    exact inv_mul_cancel₀ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr liLambda_pos.ne'))
  rw [hinv, one_smul]

/-- Zero-walk-error (`δOut = 0, δIdx = 0`) `PulledSOSBlockEncoding` for ANY `prepOut` and
`prepMid` when `selectPure` acts branchwise via `B_sel`. -/
theorem liPulledSOSBlockEncoding_ubDirectXo9Pure_fullQuant {wOuter wInner2 : ℕ}
    (prepOut : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (selectPure : Unitary (2 ^ nUB wOuter wInner2))
    (B_sel : Fin (2 ^ mOutUB wOuter) → Fin (2 ^ mMidUB wInner2) → Unitary (2 ^ (2 * 76)))
    (hSelAll : ∀ (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter))
      (m : Fin (2 ^ mMidUB wInner2)),
      selectPure.1 *ᵥ embedKet ψ o' m = embedKet ((B_sel o' m).1 *ᵥ ψ) o' m) :
    PulledSOSBlockEncoding (mOutUB wOuter) (mMidUB wInner2)
      (liFullQuantHBlocked prepOut prepMid B_sel) liLowerBound liLambda
      (liUbDirectXo9PureUnitary prepOut prepMid selectPure) := by
  let U_B := liUbDirectXo9PureUnitary prepOut prepMid selectPure
  let P_mid := (rMidUB wOuter wInner2).basisOutcomeProjector 0
  let P_in := (rAllUB wOuter wInner2).basisOutcomeProjector 0
  have hdot_mid := fullQuant_pulledMid_quadForm prepOut prepMid selectPure B_sel hSelAll
  refine ⟨liLambda_pos, fun ψ E heig hnorm ↦ ?_⟩
  let e₁ := (rSysUB wOuter wInner2).tensorState ψ (Pi.single 0 1)
  have he₁ : e₁ = embedKet (w_go := wOuter) (w_gi := wInner2) ψ 0 0 :=
    (embedKet_zero_zero_eq_tensorState ψ).symm
  have hPin : P_in *ᵥ e₁ = e₁ := by rw [he₁, projAll_mulVec_embedKet, ite_eq_left ⟨rfl, rfl⟩]
  have hdot_norm {d : ℕ} (v : Fin d → ℂ) :
      ((∑ i : Fin d, Complex.normSq (v i) : ℝ) : ℂ) = dotProduct (star v) v := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm, Complex.mul_conj]
  have he₁_norm : (∑ g : Fin (2 ^ nUB wOuter wInner2), Complex.normSq (e₁ g)) = 1 :=
    Complex.ofReal_injective
      ((hdot_norm e₁).trans (by rw [he₁, dotProduct_star_embedKet_ortho2, ite_eq_left rfl,
        ← hdot_norm ψ, hnorm]))
  have hvec : (((2 * (liLambda : ℂ))⁻¹ •
        (liFullQuantHBlocked prepOut prepMid B_sel - (liLowerBound : ℂ) • 1)) *ᵥ ψ) =
      (((E - liLowerBound) / (2 * liLambda) : ℝ) : ℂ) • ψ := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, heig, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← sub_smul, smul_smul]
    refine congrArg (· • ψ) ?_; push_cast; ring
  let v_mid := P_mid *ᵥ (U_B.1 *ᵥ e₁)
  have hsq_eq : (∑ g : Fin (2 ^ nUB wOuter wInner2), Complex.normSq (v_mid g)) =
      (E - liLowerBound) / (2 * liLambda) := by
    apply Complex.ofReal_injective
    rw [hdot_norm v_mid]; dsimp only [v_mid]; rw [he₁, hdot_mid ψ ψ, hvec, dotProduct_smul,
      ← hdot_norm ψ, hnorm, Complex.ofReal_one, smul_eq_mul, mul_one]
  have hsq_nn : 0 ≤ (E - liLowerBound) / (2 * liLambda) :=
    hsq_eq ▸ Finset.sum_nonneg fun g _ ↦ Complex.normSq_nonneg _
  have hsq_le1 : (E - liLowerBound) / (2 * liLambda) ≤ 1 := by
    rw [← hsq_eq, ← he₁_norm]
    have hproj_le : (∑ g, Complex.normSq (v_mid g)) ≤ ∑ g, Complex.normSq ((U_B.1 *ᵥ e₁) g) := by
      refine Finset.sum_le_sum fun g _ ↦ ?_
      dsimp only [v_mid, P_mid]
      rw [(rMidUB wOuter wInner2).basisOutcomeProjector_mulVec]
      split_ifs <;> [exact le_rfl; simp [Complex.normSq_nonneg]]
    have hiso : (∑ g, Complex.normSq ((U_B.1 *ᵥ e₁) g)) = ∑ g, Complex.normSq (e₁ g) := by
      apply Complex.ofReal_injective
      have hU : U_B.1ᴴ * U_B.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U_B.2.1
      rw [hdot_norm _, hdot_norm e₁, dotProduct_star_mulVec, Matrix.mulVec_mulVec, hU,
        Matrix.one_mulVec]
    exact hproj_le.trans hiso.le
  have hlo : liLowerBound ≤ E := by
    have : 0 ≤ E - liLowerBound :=
      ((div_nonneg_iff.mp hsq_nn).resolve_right (fun ⟨_, h⟩ ↦ by linarith [liLambda_pos])).1
    linarith
  have hhi : E ≤ liLowerBound + 2 * liLambda := by
    have : E - liLowerBound ≤ 2 * liLambda := (div_le_one (mul_pos two_pos liLambda_pos)).mp hsq_le1
    linarith
  refine ⟨hPin, he₁_norm, hlo, hhi, ?_⟩
  change P_in *ᵥ ((U_B.1ᴴ * P_mid * U_B.1) *ᵥ e₁) =
    (((E - liLowerBound) / (2 * liLambda) : ℝ) : ℂ) • e₁
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine eq_of_projAll_and_dotProduct_embedKet2 ?_ ?_ fun φ ↦ ?_
  · rw [Matrix.mulVec_mulVec, (rAllUB wOuter wInner2).basisOutcomeProjector_mul_self]
  · rw [Matrix.mulVec_smul, hPin]
  · have hPinφ : P_in *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0 =
        embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0 := by
      dsimp only [P_in]; rw [projAll_mulVec_embedKet, ite_eq_left ⟨rfl, rfl⟩]
    calc dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0))
            (P_in *ᵥ (U_B.1ᴴ *ᵥ (P_mid *ᵥ (U_B.1 *ᵥ e₁))))
        = dotProduct (star (P_in *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0))
            (U_B.1ᴴ *ᵥ (P_mid *ᵥ (U_B.1 *ᵥ e₁))) := by
          dsimp only [P_in]
          rw [dotProduct_star_mulVec, (rAllUB wOuter wInner2).basisOutcomeProjector_conjTranspose]
      _ = dotProduct (star (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0))
            ((P_mid * P_mid) *ᵥ (U_B.1 *ᵥ e₁)) := by
          rw [hPinφ, ← dotProduct_star_mulVec U_B.1]
          dsimp only [P_mid]
          rw [(rMidUB wOuter wInner2).basisOutcomeProjector_mul_self]
      _ = dotProduct (star (P_mid *ᵥ (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0)))
            (P_mid *ᵥ (U_B.1 *ᵥ embedKet (w_go := wOuter) (w_gi := wInner2) ψ 0 0)) := by
          rw [← Matrix.mulVec_mulVec, ← he₁]; dsimp only [P_mid]
          conv_rhs => rw [dotProduct_star_mulVec ((rMidUB wOuter wInner2).basisOutcomeProjector 0),
            (rMidUB wOuter wInner2).basisOutcomeProjector_conjTranspose]
      _ = dotProduct (star (embedKet (w_go := wOuter) (w_gi := wInner2) φ 0 0))
            ((((E - liLowerBound) / (2 * liLambda) : ℝ) : ℂ) • e₁) := by
          rw [hdot_mid φ ψ, hvec, he₁, ← embedKet_smul, dotProduct_star_embedKet_ortho2,
            ite_eq_left rfl]

/-- Zero-walk-error pulled SOS block encoding at the ideal `SELECT`, for any `PREP_out` and
any family of `PREP_mid` states read in the fragment order `liFragEquiv`. -/
theorem liPulledSOSBlockEncoding_fullQuant {wOuter wInner2 : ℕ}
    (prepOutImpl : Unitary (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)) :
    PulledSOSBlockEncoding (mOutUB wOuter) (mMidUB wInner2)
      (liFullQuantHBlocked prepOutImpl (fun rc ↦ prepMid (liFragEquiv rc))
        (liSelectBranch wOuter wInner2))
      liLowerBound liLambda
      (liUbDirectXo9PureUnitary prepOutImpl (fun rc ↦ prepMid (liFragEquiv rc))
        (liIdealSelect wOuter wInner2)) :=
  liPulledSOSBlockEncoding_ubDirectXo9Pure_fullQuant _ _ _ _
    (fun ψ o' m ↦ liIdealSelect_mulVec_embedKet ψ o' m)

end QC14.RouteA.Select
