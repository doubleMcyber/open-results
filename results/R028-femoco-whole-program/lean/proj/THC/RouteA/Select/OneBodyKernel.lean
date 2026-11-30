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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, NoNegSOSAndSuperWalk.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.PassBranches

/-!
# `OneBodyKernel`: post-`PREP_out` kernel invariance (QC14 route A, U7 phase I)

`PostOutInv` is the span of `|ψ⟩|o'⟩|0⟩` and `U_I |ψ⟩|o'⟩|0⟩` on fragment rows. `liKernelStep`
shows the ideal kernel `U_I R_mid U_I` keeps it and that the asymmetric Li kernel (spin-cancel
mux, `D_neg`, forward and backward passes) agrees with the ideal kernel on it. The three row
classes are fragments `x < 285`, one-body rows `285 ≤ x < 361` and padding `361 ≤ x`.
-/

@[expose] public section

namespace QC14.RouteA.Select

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QC14.RouteA.Prep.Inner (PrepMidSpinFactored liInnerSpinCancel)
open QC14.RouteA.Select.Pass
open QC14.RouteA.Select.Router (liInFirstPass)
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

theorem rXo9Loc_eq_rXoLoc (wOuter : ℕ) : rXo9Loc wOuter = rXoLoc wOuter :=
  CoherentAlias.qreg_ext fun i ↦ by simp [rXo9Loc, rXoLoc]

theorem liIdealSelect_mulVec_embedKet_of_lt361 {wOuter wInner2 : ℕ}
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h361 : ((rXoLoc wOuter).extractIndex o').val < 361) :
    (liIdealSelect wOuter wInner2).1 *ᵥ embedKet ψ o' m =
      embedKet ((liBranchUnitary (liXoEquiv ((rXoLoc wOuter).extractIndex o'))
        ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m)
        ((rSigInLoc wInner2).extractIndex m)).1 *ᵥ ψ) o' m := by
  rw [liIdealSelect_mulVec_embedKet]
  unfold liSelectBranch
  rw [ite_eq_left h361]

theorem liIdealSelect_mulVec_embedKet_of_ge361 {wOuter wInner2 : ℕ}
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h361 : 361 ≤ ((rXoLoc wOuter).extractIndex o').val) :
    (liIdealSelect wOuter wInner2).1 *ᵥ embedKet ψ o' m = embedKet ψ o' m := by
  rw [liIdealSelect_mulVec_embedKet]
  unfold liSelectBranch
  rw [ite_eq_right (Nat.not_lt.mpr h361), Submonoid.coe_one, Matrix.one_mulVec]

/-! ## `σ_in` gadgets -/

theorem circuitH0_mul_z_mul_circuitH0 :
    (Circuit.H (0 : Wire 1)).eval * (Circuit.Z 0).eval * (Circuit.H 0).eval =
      (Circuit.X 0).eval := by
  apply Subtype.ext
  refine QubitisedWalk.matrix_ext_ket fun β ↦ ?_
  have hup (v : ZMod 2) : Function.update β (0 : Wire 1) v 0 = v := by simp
  have hu (x y : ZMod 2) :
      Function.update (Function.update β (0 : Wire 1) x) 0 y = Function.update β 0 y := by
    funext w
    fin_cases w
    simp
  have hZH : (Circuit.Z (0 : Wire 1)).eval.1 *ᵥ ((Circuit.H 0).eval.1 *ᵥ QubitisedWalk.ket β) =
      ((√(1 / 2) : ℝ) : ℂ) • (QubitisedWalk.bitSign 0 • QubitisedWalk.ket (Function.update β 0 0) +
        QubitisedWalk.bitSign (β 0) • (QubitisedWalk.bitSign 1 •
            QubitisedWalk.ket (Function.update β 0 1))) := by
    rw [QubitisedWalk.ket_H, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
      QubitisedWalk.ket_Z, QubitisedWalk.ket_Z, hup 0, hup 1]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hZH,
    Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    Matrix.mulVec_smul, QubitisedWalk.ket_H, QubitisedWalk.ket_H, QubitisedWalk.ket_X]
  simp only [hu, hup, smul_add, smul_smul]
  have hsq : ((√(1 / 2) : ℝ) : ℂ) * ((√(1 / 2) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    push_cast
    rfl
  rcases QubitisedWalk.zmod2_eq_zero_or_one (β 0) with hb | hb
  · rw [hb, zero_add]
    simp only [QubitisedWalk.bitSign, one_ne_zero, ↓reduceIte, mul_one, one_mul, mul_neg, neg_mul,
      neg_neg, hsq]
    module
  · rw [hb, CharTwo.add_self_eq_zero 1]
    simp only [QubitisedWalk.bitSign, one_ne_zero, ↓reduceIte, mul_one, one_mul, mul_neg, neg_mul,
      neg_neg, hsq]
    module

theorem sigIn_embedUnitary_z_eq_diagonal (wInner2 : ℕ) :
    ((rSigInLoc wInner2).embedUnitary (Circuit.Z (0 : Wire 1)).eval).1 = Matrix.diagonal fun m' ↦
      if (rSigInLoc wInner2).extractIndex m' = 0 then (1 : ℂ) else -1 := by
  have hZ : (rSigInLoc wInner2).embedUnitary (Circuit.Z (0 : Wire 1)).eval =
      (Circuit.Z (rSigInLoc wInner2 0)).eval := by
    rw [Circuit.eval_single, Circuit.eval_single, ← QRegister.embedUnitary_compose]
    exact congrArg (QRegister.embedUnitary · _) (CoherentAlias.qreg_ext fun i ↦ by
      fin_cases i
      rfl)
  rw [hZ]
  refine QubitisedWalk.matrix_ext_ket fun β ↦ ?_
  let m' : Fin (2 ^ mMidUB wInner2) := (basisBits (mMidUB wInner2)).symm β
  have hket : QubitisedWalk.ket β = Pi.single m' 1 := by
    rw [QubitisedWalk.single_eq_ket m']
    exact congrArg QubitisedWalk.ket ((basisBits (mMidUB wInner2)).apply_symm_apply β).symm
  rw [QubitisedWalk.ket_Z, hket, Matrix.diagonal_mulVec_single]
  have hbit : β (rSigInLoc wInner2 0) = basisBits 1 ((rSigInLoc wInner2).extractIndex m') 0 := by
    rw [(rSigInLoc wInner2).basisBits_extractIndex]
    dsimp only [m']
    rw [Equiv.apply_symm_apply]
  have hsign : QubitisedWalk.bitSign (β (rSigInLoc wInner2 0)) =
      if (rSigInLoc wInner2).extractIndex m' = 0 then (1 : ℂ) else -1 := by
    rw [hbit]
    generalize (rSigInLoc wInner2).extractIndex m' = si
    rcases (show si = 0 ∨ si = 1 by fin_cases si <;> simp) with rfl | rfl <;>
      simp [show basisBits 1 (0 : Fin 2) 0 = 0 by decide,
        show basisBits 1 (1 : Fin 2) 0 = 1 by decide, QubitisedWalk.bitSign]
  ext k
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, hsign]
  split_ifs <;> ring

theorem sigIn_embedUnitary_x_zero_zero (wInner2 : ℕ) :
    ((rSigInLoc wInner2).embedUnitary (Circuit.X (0 : Wire 1)).eval).1 0 0 = 0 := by
  have hX : (rSigInLoc wInner2).embedUnitary (Circuit.X (0 : Wire 1)).eval =
      (Circuit.X (rSigInLoc wInner2 0)).eval := by
    rw [Circuit.eval_single, Circuit.eval_single, ← QRegister.embedUnitary_compose]
    exact congrArg (QRegister.embedUnitary · _) (CoherentAlias.qreg_ext fun i ↦ by
      fin_cases i
      rfl)
  have hv := congrFun (QubitisedWalk.ket_X (rSigInLoc wInner2 0) (basisBits (mMidUB wInner2) 0)) 0
  rw [← QubitisedWalk.single_eq_ket (0 : Fin (2 ^ mMidUB wInner2)), Matrix.mulVec_single_one,
    Matrix.col_apply, ← hX] at hv
  have hne : (0 : Fin (2 ^ mMidUB wInner2)) ≠ (basisBits (mMidUB wInner2)).symm
      (Function.update (basisBits (mMidUB wInner2) 0) (rSigInLoc wInner2 0)
        (basisBits (mMidUB wInner2) 0 (rSigInLoc wInner2 0) + 1)) := fun heq ↦ by
    have hq := congrFun (congrArg (basisBits (mMidUB wInner2)) heq) (rSigInLoc wInner2 0)
    rw [Equiv.apply_symm_apply] at hq
    rw [Function.update_self, CoherentAlias.basisBits_zero_apply, zero_add] at hq
    exact zero_ne_one hq
  have hket1 :
    QubitisedWalk.ket (Function.update (basisBits (mMidUB wInner2) 0) (rSigInLoc wInner2 0)
      (basisBits (mMidUB wInner2) 0 (rSigInLoc wInner2 0) + 1)) =
      (Pi.single ((basisBits (mMidUB wInner2)).symm
        (Function.update (basisBits (mMidUB wInner2) 0) (rSigInLoc wInner2 0)
          (basisBits (mMidUB wInner2) 0 (rSigInLoc wInner2 0) + 1))) (1 : ℂ)) := by
    rw [QubitisedWalk.single_eq_ket]
    exact congrArg QubitisedWalk.ket ((basisBits (mMidUB wInner2)).apply_symm_apply _).symm
  rw [hv, hket1, Pi.single_apply, ite_eq_right hne]

theorem prepMid_conj_sigInZ_eq_sigInX {wInner2 : ℕ}
    {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)} (hSpin : PrepMidSpinFactored prepMid)
    (rc : Fin (2 ^ 9)) :
    (prepMid rc)⁻¹ * (rSigInLoc wInner2).embedUnitary (Circuit.Z 0).eval * prepMid rc =
      (rSigInLoc wInner2).embedUnitary (Circuit.X 0).eval := by
  obtain ⟨core, hcore⟩ := hSpin
  let rCore : QRegister (6 + wInner2) (mMidUB wInner2) :=
    QRegister.block 0 (6 + wInner2) (by
      dsimp [mMidUB]
      omega)
  have hDisj : rCore.DisjointWires (rSigInLoc wInner2) := QRegister.disjoint_iff.mpr fun i _ h ↦ by
    have hv := congrArg Fin.val h
    have := i.isLt
    dsimp only [rCore, rSigInLoc, QRegister.block_apply_val] at hv
    omega
  have hHInv : ((Circuit.H (0 : Wire 1)).eval)⁻¹ = (Circuit.H 0).eval := by
    rw [← Circuit.eval_inverse]
    rfl
  have hComm : (rSigInLoc wInner2).embedUnitary (Circuit.X 0).eval * rCore.embedUnitary (core rc) =
      rCore.embedUnitary (core rc) * (rSigInLoc wInner2).embedUnitary (Circuit.X 0).eval :=
    Subtype.ext (rCore.embedMatrix_comm_of_disjoint (rSigInLoc wInner2) hDisj (core rc).1 _).symm
  rw [hcore, _root_.mul_inv_rev, ← (rSigInLoc wInner2).embedUnitary_inv, hHInv,
    show (rCore.embedUnitary (core rc))⁻¹ * (rSigInLoc wInner2).embedUnitary (Circuit.H 0).eval *
      (rSigInLoc wInner2).embedUnitary (Circuit.Z 0).eval *
      ((rSigInLoc wInner2).embedUnitary (Circuit.H 0).eval * rCore.embedUnitary (core rc)) =
      (rCore.embedUnitary (core rc))⁻¹ * ((rSigInLoc wInner2).embedUnitary
        ((Circuit.H 0).eval * (Circuit.Z 0).eval * (Circuit.H 0).eval) *
        rCore.embedUnitary (core rc)) by
      rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul]
      simp only [mul_assoc],
    circuitH0_mul_z_mul_circuitH0, hComm, ← mul_assoc, inv_mul_cancel, one_mul]

/-! ## Fragment half-steps -/

theorem liAsymHalfStep_of_lt285 {wOuter wInner2 : ℕ}
    {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)}
    (hB58 : ∀ (rc : Fin 285) (m : Fin (2 ^ mMidUB wInner2)),
      58 ≤ ((rBLoc wInner2).extractIndex m).val → (prepMid ⟨rc.val, by omega⟩).1 m 0 = 0)
    {dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool} (hd : LiValidDNegBit dBit)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter))
    (hxo' : ((rXoLoc wOuter).extractIndex o').val < 285) :
    let M_s := prepMidDirectXo9MuxUnitary wOuter wInner2 (fun rc ↦ prepMid (liFragEquiv rc))
    let M_a := asymMidMux wOuter wInner2 prepMid
    let U_I := M_s⁻¹ * liIdealSelect wOuter wInner2 * M_s
    let F_mid := M_a⁻¹ * (liDNegUB wOuter wInner2 dBit * liPassFwd wOuter wInner2) * M_a
    let B_mid := M_a⁻¹ * (liPassBwd wOuter wInner2 * liDNegUB wOuter wInner2 dBit) * M_a
    (F_mid.1 *ᵥ embedKet ψ o' 0 = U_I.1 *ᵥ embedKet ψ o' 0) ∧
      (B_mid.1 *ᵥ embedKet ψ o' 0 = U_I.1 *ᵥ embedKet ψ o' 0) ∧
      (B_mid.1 *ᵥ (U_I.1 *ᵥ embedKet ψ o' 0) = embedKet ψ o' 0) ∧
      (F_mid.1 *ᵥ (U_I.1 *ᵥ embedKet ψ o' 0) = embedKet ψ o' 0) := by
  intro M_s M_a U_I F_mid B_mid
  have hMsMulInv : M_s.1 * (M_s⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel M_s)
  have hInvMsMul : (M_s⁻¹).1 * M_s.1 = 1 := congrArg Subtype.val (inv_mul_cancel M_s)
  have hrc285 : ((rXo9Loc wOuter).extractIndex o').val < 285 := by
    rwa [rXo9Loc_eq_rXoLoc]
  have hb58 (m' : Fin (2 ^ mMidUB wInner2))
      (hnz : (prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 m' 0 ≠ 0) :
      ((rBLoc wInner2).extractIndex m').val < 58 :=
    Nat.lt_of_not_le fun hge ↦ hnz (hB58 ⟨_, hrc285⟩ m' hge)
  have hHalf (S_mid : Unitary (2 ^ nUB wOuter wInner2))
      (hSm : ∀ (ξ : Fin (2 ^ (2 * 76)) → ℂ) (m' : Fin (2 ^ mMidUB wInner2)),
        ((rBLoc wInner2).extractIndex m').val < 58 →
        S_mid.1 *ᵥ embedKet ξ o' m' = (liIdealSelect wOuter wInner2).1 *ᵥ embedKet ξ o' m') :
      ((M_a⁻¹ * S_mid * M_a).1 *ᵥ embedKet ψ o' 0 = U_I.1 *ᵥ embedKet ψ o' 0) ∧
        ((M_a⁻¹ * S_mid * M_a).1 *ᵥ (U_I.1 *ᵥ embedKet ψ o' 0) = embedKet ψ o' 0) := by
    have hMa (ξ : Fin (2 ^ (2 * 76)) → ℂ) (m : Fin (2 ^ mMidUB wInner2)) :
        M_a.1 *ᵥ embedKet ξ o' m = M_s.1 *ᵥ embedKet ξ o' m := by
      rw [asymMidMux_mulVec_embedKet, asymMidBranch_of_lt285 prepMid o' hxo',
        embedMatrix_rMidUB_mulVec_embedKet, prepMidDirectXo9MuxUnitary_mulVec_embedKet]
    have hMaInv (ξ : Fin (2 ^ (2 * 76)) → ℂ) (m : Fin (2 ^ mMidUB wInner2)) :
        (M_a⁻¹).1 *ᵥ embedKet ξ o' m = (M_s⁻¹).1 *ᵥ embedKet ξ o' m := by
      rw [asymMidMux_inv_mulVec_embedKet, asymMidBranch_of_lt285 prepMid o' hxo',
        embedMatrix_rMidUB_mulVec_embedKet,
        show M_s⁻¹ = prepMidDirectXo9MuxUnitary wOuter wInner2 (fun rc ↦
          (prepMid (liFragEquiv rc))⁻¹)
          from muxUnitary_inv _ _ _ _, prepMidDirectXo9MuxUnitary_mulVec_embedKet]
    have h1 : (M_a⁻¹ * S_mid * M_a).1 *ᵥ embedKet ψ o' 0 = U_I.1 *ᵥ embedKet ψ o' 0 := by
      simp only [U_I, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      rw [hMa, prepMidDirectXo9MuxUnitary_mulVec_embedKet, Matrix.mulVec_sum, Matrix.mulVec_sum,
        Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      by_cases hnz : (prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 m' 0 = 0
      · simp only [hnz, zero_smul, Matrix.mulVec_zero]
      · rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
          hSm ψ m' (hb58 m' hnz), liIdealSelect_mulVec_embedKet, hMaInv]
    refine ⟨h1, ?_⟩
    have hMsEq (f : Fin (2 ^ mMidUB wInner2) → Fin (2 ^ (2 * 76)) → ℂ) :
        M_a.1 *ᵥ ((M_s⁻¹).1 *ᵥ ∑ m', embedKet (f m') o' m') = ∑ m', embedKet (f m') o' m' := by
      rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have hInvMux := prepMidDirectXo9MuxUnitary_mulVec_embedKet (wOuter := wOuter)
        (wInner2 := wInner2) (fun rc ↦ (prepMid (liFragEquiv rc))⁻¹) (f m') o' m'
      have hInvEq : M_s⁻¹ = prepMidDirectXo9MuxUnitary wOuter wInner2
          (fun rc ↦ (prepMid (liFragEquiv rc))⁻¹) := muxUnitary_inv _ _ _ _
      rw [hInvEq, hInvMux, Matrix.mulVec_sum]
      have hs (x : Fin (2 ^ mMidUB wInner2)) :
          M_a.1 *ᵥ ((((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o')))⁻¹).1 x m') •
            embedKet (f m') o' x) =
          M_s.1 *ᵥ ((((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o')))⁻¹).1 x m') •
            embedKet (f m') o' x) := by rw [Matrix.mulVec_smul, hMa, Matrix.mulVec_smul]
      rw [Finset.sum_congr rfl fun x _ ↦ hs x, ← Matrix.mulVec_sum, ← hInvMux, ← hInvEq,
        Matrix.mulVec_mulVec, hMsMulInv, Matrix.one_mulVec]
    have hMaUI : M_a.1 *ᵥ (U_I.1 *ᵥ embedKet ψ o' 0) =
        (liIdealSelect wOuter wInner2).1 *ᵥ (M_s.1 *ᵥ embedKet ψ o' 0) := by
      simp only [U_I, Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
      have hSum : (liIdealSelect wOuter wInner2).1 *ᵥ (M_s.1 *ᵥ embedKet ψ o' 0) =
          ∑ m', embedKet (((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 m' 0) •
            ((liSelectBranch wOuter wInner2 o' m').1 *ᵥ ψ)) o' m' := by
        rw [prepMidDirectXo9MuxUnitary_mulVec_embedKet, Matrix.mulVec_sum]
        exact Finset.sum_congr rfl fun m' _ ↦ by
          rw [Matrix.mulVec_smul, liIdealSelect_mulVec_embedKet, Select.embedKet_smul]
      rw [hSum, hMsEq]
    simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec]
    have hFwdMux := prepMidDirectXo9MuxUnitary_mulVec_embedKet (wOuter := wOuter)
      (wInner2 := wInner2) (fun rc ↦ prepMid (liFragEquiv rc)) ψ o' 0
    rw [hMaUI, hFwdMux, Matrix.mulVec_sum, Matrix.mulVec_sum, Matrix.mulVec_sum]
    have hterm (m' : Fin (2 ^ mMidUB wInner2)) :
        (M_a⁻¹).1 *ᵥ (S_mid.1 *ᵥ ((liIdealSelect wOuter wInner2).1 *ᵥ
          (((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 m' 0) •
            embedKet ψ o' m'))) =
        (M_s⁻¹).1 *ᵥ
          (((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 m' 0) •
              embedKet ψ o' m') := by
      by_cases hnz : (prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 m' 0 = 0
      · simp only [hnz, zero_smul, Matrix.mulVec_zero]
      · rw [Matrix.mulVec_smul, liIdealSelect_mulVec_embedKet, Matrix.mulVec_smul,
          hSm _ m' (hb58 m' hnz), liIdealSelect_mulVec_embedKet, Matrix.mulVec_mulVec,
          ← Submonoid.coe_mul, liSelectBranch_mul_self, Submonoid.coe_one, Matrix.one_mulVec,
          Matrix.mulVec_smul, hMaInv, ← Matrix.mulVec_smul]
    rw [Finset.sum_congr rfl fun m' _ ↦ hterm m', ← Matrix.mulVec_sum, ← hFwdMux,
      Matrix.mulVec_mulVec, hInvMsMul, Matrix.one_mulVec]
  obtain ⟨hF1, hF2⟩ := hHalf (liDNegUB wOuter wInner2 dBit * liPassFwd wOuter wInner2)
    fun ξ m' hb ↦ by
      rw [(liDNegUB_mul_liPass_twoBody hd false ξ o' m' hxo' hb).1,
        liIdealSelect_mulVec_embedKet_of_lt361 ξ o' m' (by omega)]
  obtain ⟨hB1, hB2⟩ := hHalf (liPassBwd wOuter wInner2 * liDNegUB wOuter wInner2 dBit)
    fun ξ m' hb ↦ by
      rw [(liDNegUB_mul_liPass_twoBody hd true ξ o' m' hxo' hb).2,
        liIdealSelect_mulVec_embedKet_of_lt361 ξ o' m' (by omega)]
  exact ⟨hF1, hB1, hB2, hF2⟩

/-! ## Post-`PREP_out` invariant -/

/-- Post-`PREP_out` invariant: span of `|ψ⟩|o'⟩|0⟩` and of `U_I |ψ⟩|o'⟩|0⟩` on valid fragments. -/
inductive PostOutInv (wOuter wInner2 : ℕ) (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (bound361 : Bool) : (Fin (2 ^ nUB wOuter wInner2) → ℂ) → Prop
  | zero : PostOutInv wOuter wInner2 prepMid bound361 0
  | add {x y} : PostOutInv wOuter wInner2 prepMid bound361 x →
      PostOutInv wOuter wInner2 prepMid bound361 y →
      PostOutInv wOuter wInner2 prepMid bound361 (x + y)
  | smul (c : ℂ) {x} : PostOutInv wOuter wInner2 prepMid bound361 x →
      PostOutInv wOuter wInner2 prepMid bound361 (c • x)
  | midZero (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter))
      (hb : bound361 = true → ((rXoLoc wOuter).extractIndex o').val < 361) :
      PostOutInv wOuter wInner2 prepMid bound361 (embedKet ψ o' 0)
  | twoBodyU (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter))
      (h285 : ((rXoLoc wOuter).extractIndex o').val < 285) :
      PostOutInv wOuter wInner2 prepMid bound361
        (((prepMidDirectXo9MuxUnitary wOuter wInner2 (fun rc ↦ prepMid (liFragEquiv rc)))⁻¹ *
          liIdealSelect wOuter wInner2 *
          prepMidDirectXo9MuxUnitary wOuter wInner2 (fun rc ↦ prepMid (liFragEquiv rc))).1 *ᵥ
          embedKet ψ o' 0)

theorem PostOutInv.sum {ι : Type*} {wOuter wInner2 : ℕ}
    {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)} {bound361 : Bool} (s : Finset ι)
    (f : ι → Fin (2 ^ nUB wOuter wInner2) → ℂ)
    (hf : ∀ i ∈ s, PostOutInv wOuter wInner2 prepMid bound361 (f i)) :
    PostOutInv wOuter wInner2 prepMid bound361 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using PostOutInv.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ## Kernel step -/

theorem liKernelStep {wOuter wInner2 : ℕ} {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)}
    (hSpin : PrepMidSpinFactored prepMid)
    (hB58 : ∀ (rc : Fin 285) (m : Fin (2 ^ mMidUB wInner2)),
      58 ≤ ((rBLoc wInner2).extractIndex m).val → (prepMid ⟨rc.val, by omega⟩).1 m 0 = 0)
    {dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool} (hd : LiValidDNegBit dBit)
    {bound361 : Bool} {x : Fin (2 ^ nUB wOuter wInner2) → ℂ}
    (hx : PostOutInv wOuter wInner2 prepMid bound361 x) :
    let M_s := prepMidDirectXo9MuxUnitary wOuter wInner2 (fun rc ↦ prepMid (liFragEquiv rc))
    let M_a := asymMidMux wOuter wInner2 prepMid
    let R_mid := QubitisedWalk.reflMidUnitary (rMidUB wOuter wInner2)
    let U_I := M_s⁻¹ * liIdealSelect wOuter wInner2 * M_s
    let K_ideal := U_I * R_mid * U_I
    let K_asym :=
      (M_a⁻¹ * (liPassBwd wOuter wInner2 * liDNegUB wOuter wInner2 dBit) * M_a) *
        R_mid *
        (M_a⁻¹ * (liDNegUB wOuter wInner2 dBit * liPassFwd wOuter wInner2) * M_a)
    PostOutInv wOuter wInner2 prepMid bound361 (K_ideal.1 *ᵥ x) ∧ K_asym.1 *ᵥ x = K_ideal.1 *ᵥ x := by
  intro M_s M_a R_mid U_I K_ideal K_asym
  have hConjSq (S : Unitary (2 ^ nUB wOuter wInner2)) (hS : S * S = 1) :
      (M_s⁻¹ * S * M_s) * (M_s⁻¹ * S * M_s) = 1 := by
    rw [show (M_s⁻¹ * S * M_s) * (M_s⁻¹ * S * M_s) = M_s⁻¹ * S * (M_s * M_s⁻¹) * S * M_s by
      simp only [mul_assoc], mul_inv_cancel, mul_one, mul_assoc (M_s⁻¹), hS, mul_one,
      inv_mul_cancel]
  have hUI_sq : U_I * U_I = 1 := hConjSq _ (liIdealSelect_mul_self wOuter wInner2)
  have hRmid0 (ξ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) :
      R_mid.1 *ᵥ embedKet ξ o' 0 = (-1 : ℂ) • embedKet ξ o' 0 := by
    change (1 - (2 : ℂ) • (rMidUB wOuter wInner2).basisOutcomeProjector 0) *ᵥ embedKet ξ o' 0 = _
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, projMid_mulVec_embedKet,
      ite_eq_left rfl]
    module
  induction hx with
  | zero => simp only [Matrix.mulVec_zero, and_self, PostOutInv.zero]
  | add _ _ ihx ihy =>
    rw [Matrix.mulVec_add, Matrix.mulVec_add]
    exact ⟨.add ihx.1 ihy.1, by rw [ihx.2, ihy.2]⟩
  | smul c _ ih =>
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact ⟨.smul c ih.1, by rw [ih.2]⟩
  | twoBodyU ψ o' h285 =>
    let v₀ := U_I.1 *ᵥ embedKet ψ o' 0
    have hId : K_ideal.1 *ᵥ v₀ = (-1 : ℂ) • v₀ := by
      rw [show K_ideal.1 = U_I.1 * R_mid.1 * U_I.1 from rfl, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]
      dsimp only [v₀]
      rw [Matrix.mulVec_mulVec _ U_I.1 U_I.1, ← Submonoid.coe_mul, hUI_sq,
        Submonoid.coe_one, Matrix.one_mulVec, hRmid0, Matrix.mulVec_smul]
    have hAs := liAsymHalfStep_of_lt285 hB58 hd ψ o' h285
    have hAsEq : K_asym.1 *ᵥ v₀ = (-1 : ℂ) • v₀ := by
      dsimp only [K_asym, v₀]
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, hAs.2.2.2, hRmid0, Matrix.mulVec_smul, hAs.2.1]
    rw [hId]
    exact ⟨.smul (-1) (.twoBodyU ψ o' h285), hAsEq⟩
  | midZero ψ o' hb =>
    let xo' := (rXoLoc wOuter).extractIndex o'
    let P_m := prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))
    let fUI : Fin (2 ^ mMidUB wInner2) → Fin (2 ^ (2 * 76)) → ℂ := fun m'' ↦
      ∑ m', P_m.1 m' 0 • ((P_m⁻¹).1 m'' m' • ((liSelectBranch wOuter wInner2 o' m').1 *ᵥ ψ))
    have hUISum : U_I.1 *ᵥ embedKet ψ o' 0 = ∑ m'', embedKet (fUI m'') o' m'' := by
      have hMsInv : M_s⁻¹ = prepMidDirectXo9MuxUnitary wOuter wInner2
          (fun rc ↦ (prepMid (liFragEquiv rc))⁻¹) := muxUnitary_inv _ _ _ _
      rw [show U_I.1 = (M_s⁻¹).1 * (liIdealSelect wOuter wInner2).1 * M_s.1 from rfl,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMsInv,
        prepMidDirectXo9MuxUnitary_mulVec_embedKet, Matrix.mulVec_sum, Matrix.mulVec_sum]
      have ht (m' : Fin (2 ^ mMidUB wInner2)) :
          (prepMidDirectXo9MuxUnitary wOuter wInner2 fun rc ↦ (prepMid (liFragEquiv rc))⁻¹).1 *ᵥ
            ((liIdealSelect wOuter wInner2).1 *ᵥ (P_m.1 m' 0 • embedKet ψ o' m')) =
          ∑ m'', embedKet (P_m.1 m' 0 •
            ((P_m⁻¹).1 m'' m' • ((liSelectBranch wOuter wInner2 o' m').1 *ᵥ ψ))) o' m'' := by
        rw [Matrix.mulVec_smul, liIdealSelect_mulVec_embedKet, Matrix.mulVec_smul,
          prepMidDirectXo9MuxUnitary_mulVec_embedKet, Finset.smul_sum]
        exact Finset.sum_congr rfl fun m'' _ ↦ by
          rw [← Select.embedKet_smul, ← Select.embedKet_smul]
      rw [Finset.sum_congr rfl fun m' _ ↦ ht m', Finset.sum_comm]
      exact Finset.sum_congr rfl fun m'' _ ↦ (embedKet_sum Finset.univ _ o' m'').symm
    by_cases h285 : xo'.val < 285
    · have hφ : (rMidUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ (U_I.1 *ᵥ embedKet ψ o' 0) =
          embedKet (fUI 0) o' 0 := by
        rw [hUISum, Matrix.mulVec_sum, Finset.sum_eq_single 0
          (fun m'' _ hm ↦ by rw [projMid_mulVec_embedKet, ite_eq_right hm])
          (fun h0 ↦ absurd (Finset.mem_univ 0) h0), projMid_mulVec_embedKet, ite_eq_left rfl]
      have hRmidUI : R_mid.1 *ᵥ (U_I.1 *ᵥ embedKet ψ o' 0) =
          U_I.1 *ᵥ embedKet ψ o' 0 + (-2 : ℂ) • embedKet (fUI 0) o' 0 := by
        change (1 - (2 : ℂ) • (rMidUB wOuter wInner2).basisOutcomeProjector 0) *ᵥ _ = _
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hφ]
        module
      have hId : K_ideal.1 *ᵥ embedKet ψ o' 0 =
          embedKet ψ o' 0 + (-2 : ℂ) • (U_I.1 *ᵥ embedKet (fUI 0) o' 0) := by
        rw [show K_ideal.1 = U_I.1 * R_mid.1 * U_I.1 from rfl, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hRmidUI, Matrix.mulVec_add, Matrix.mulVec_smul,
          Matrix.mulVec_mulVec _ U_I.1 U_I.1, ← Submonoid.coe_mul, hUI_sq, Submonoid.coe_one,
          Matrix.one_mulVec]
      have hAsψ := liAsymHalfStep_of_lt285 hB58 hd ψ o' h285
      have hAsφ := liAsymHalfStep_of_lt285 hB58 hd (fUI 0) o' h285
      have hAsEq : K_asym.1 *ᵥ embedKet ψ o' 0 =
          embedKet ψ o' 0 + (-2 : ℂ) • (U_I.1 *ᵥ embedKet (fUI 0) o' 0) := by
        dsimp only [K_asym]
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, hAsψ.1, hRmidUI, Matrix.mulVec_add, Matrix.mulVec_smul,
          hAsψ.2.2.1, hAsφ.2.1]
      rw [hId]
      exact ⟨.add (.midZero ψ o' hb) (.smul (-2) (.twoBodyU (fUI 0) o' h285)), hAsEq⟩
    · have hge285 : 285 ≤ xo'.val := by omega
      have hMaConj (S_mid : Unitary (2 ^ nUB wOuter wInner2)) (V : Unitary (2 ^ (2 * 76)))
          (ξ : Fin (2 ^ (2 * 76)) → ℂ) (hBr : ∀ m', (asymMidBranch prepMid o').1 m' 0 ≠ 0 →
            S_mid.1 *ᵥ embedKet ξ o' m' = embedKet (V.1 *ᵥ ξ) o' m') :
          (M_a⁻¹ * S_mid * M_a).1 *ᵥ embedKet ξ o' 0 = embedKet (V.1 *ᵥ ξ) o' 0 := by
        rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          asymMidMux_mulVec_embedKet]
        have hMid : S_mid.1 *ᵥ ((rMidUB wOuter wInner2).embedMatrix (asymMidBranch prepMid o').1 *ᵥ
            embedKet ξ o' 0) =
            ∑ m', embedKet (((asymMidBranch prepMid o').1 m' 0) • (V.1 *ᵥ ξ)) o' m' := by
          rw [embedMatrix_rMidUB_mulVec_embedKet, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          by_cases hz : (asymMidBranch prepMid o').1 m' 0 = 0
          · simp only [hz, zero_smul, Matrix.mulVec_zero, embedKet_zero]
          · rw [Matrix.mulVec_smul, hBr m' hz, Select.embedKet_smul]
        have hInvSum (g : Fin (2 ^ mMidUB wInner2) → (Fin (2 ^ (2 * 76)) → ℂ)) :
            (M_a⁻¹).1 *ᵥ ∑ m', embedKet (g m') o' m' =
              (rMidUB wOuter wInner2).embedMatrix ((asymMidBranch prepMid o')⁻¹).1 *ᵥ
                ∑ m', embedKet (g m') o' m' := by
          rw [Matrix.mulVec_sum, Matrix.mulVec_sum]
          exact Finset.sum_congr rfl fun m' _ ↦
            asymMidMux_inv_mulVec_embedKet prepMid (g m') o' m'
        rw [hMid, hInvSum, ← hMid]
        exact conj_rMidUB_mulVec_embedKet_const_branch _ S_mid V ξ o' hBr
      have hUIConst (ξ : Fin (2 ^ (2 * 76)) → ℂ)
          (hS : ∀ m', (liIdealSelect wOuter wInner2).1 *ᵥ embedKet ξ o' m' =
            embedKet ξ o' m') :
          U_I.1 *ᵥ embedKet ξ o' 0 = embedKet ξ o' 0 := by
        have hInvMsMul : (M_s⁻¹).1 * M_s.1 = 1 := congrArg Subtype.val (inv_mul_cancel M_s)
        have hMux0 := prepMidDirectXo9MuxUnitary_mulVec_embedKet (wOuter := wOuter)
          (wInner2 := wInner2) (fun rc ↦ prepMid (liFragEquiv rc)) ξ o' 0
        rw [show U_I.1 = (M_s⁻¹).1 * (liIdealSelect wOuter wInner2).1 * M_s.1 from rfl,
          ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hMux0, Matrix.mulVec_sum,
          Matrix.mulVec_sum]
        have hs (m' : Fin (2 ^ mMidUB wInner2)) :
            (M_s⁻¹).1 *ᵥ ((liIdealSelect wOuter wInner2).1 *ᵥ (P_m.1 m' 0 •
              embedKet ξ o' m')) =
            (M_s⁻¹).1 *ᵥ (P_m.1 m' 0 • embedKet ξ o' m') := by rw [Matrix.mulVec_smul, hS]
        rw [Finset.sum_congr rfl fun m' _ ↦ hs m', ← Matrix.mulVec_sum, ← hMux0,
          Matrix.mulVec_mulVec, hInvMsMul, Matrix.one_mulVec]
      by_cases h361 : xo'.val < 361
      · have h1B : (liXoEquiv xo').val < 76 := liXoEquiv_oneBody xo' hge285 h361
        let so := (rSigOutLoc wOuter).extractIndex o'
        let br1 := liBranchUnitary (liXoEquiv xo') so 0 1
        have hbr1_sq : br1 * br1 = 1 := liBranchUnitary_mul_self _ _ _ _
        let VF : Unitary (2 ^ (2 * 76)) := if liInFirstPass xo' then br1 else 1
        let VB : Unitary (2 ^ (2 * 76)) := if !liInFirstPass xo' then br1 else 1
        have hVB_VF : VB * VF = br1 := by
          dsimp only [VB, VF]
          cases liInFirstPass xo' <;> simp [one_mul, mul_one]
        have hAsF (ξ : Fin (2 ^ (2 * 76)) → ℂ) := hMaConj
          (liDNegUB wOuter wInner2 dBit * liPassFwd wOuter wInner2) VF ξ fun m' hnz ↦ by
            have hsi0 := asymMidBranchZero_of_oneBody hSpin o' hge285 h361 m' hnz
            have h1s := (liPass_mulVec_oneBodyZero ξ o' m' hge285 h361 hsi0).1
            rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, h1s,
              liBranchUnitary_oneBody_b_indep _ so 1 ((rBLoc wInner2).extractIndex m') 0 h1B]
            dsimp only [VF, br1, xo', so]
            cases liInFirstPass ((rXoLoc wOuter).extractIndex o') <;>
              simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_one, Matrix.one_mulVec,
                liDNegUB_mulVec_embedKet, hd.2 ((rXoLoc wOuter).extractIndex o') _ hge285,
                one_smul]
        have hAsB (ξ : Fin (2 ^ (2 * 76)) → ℂ) := hMaConj
          (liPassBwd wOuter wInner2 * liDNegUB wOuter wInner2 dBit) VB ξ fun m' hnz ↦ by
            have hsi0 := asymMidBranchZero_of_oneBody hSpin o' hge285 h361 m' hnz
            have h2s := (liPass_mulVec_oneBodyZero ξ o' m' hge285 h361 hsi0).2
            rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, liDNegUB_mulVec_embedKet,
              hd.2 ((rXoLoc wOuter).extractIndex o') _ hge285, ite_eq_right Bool.false_ne_true,
              one_smul, h2s,
              liBranchUnitary_oneBody_b_indep _ so 1 ((rBLoc wInner2).extractIndex m') 0 h1B]
            dsimp only [VB, br1, xo', so]
            cases liInFirstPass ((rXoLoc wOuter).extractIndex o') <;>
              simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
                Submonoid.coe_one, Matrix.one_mulVec]
        have hAsEq : K_asym.1 *ᵥ embedKet ψ o' 0 = (-1 : ℂ) • embedKet (br1.1 *ᵥ ψ) o' 0 := by
          dsimp only [K_asym]
          rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hAsF, hRmid0, Matrix.mulVec_smul, hAsB, Matrix.mulVec_mulVec,
            ← Submonoid.coe_mul, hVB_VF]
        let φp := ψ + br1.1 *ᵥ ψ
        let φm := ψ - br1.1 *ᵥ ψ
        have hbr1_φp : br1.1 *ᵥ φp = φp := by
          dsimp only [φp]
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← Submonoid.coe_mul,
            hbr1_sq, Submonoid.coe_one, Matrix.one_mulVec, add_comm]
        have hbr1_φm : br1.1 *ᵥ φm = (-1 : ℂ) • φm := by
          dsimp only [φm]
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Submonoid.coe_mul,
            hbr1_sq, Submonoid.coe_one, Matrix.one_mulVec]
          module
        have hUI_φp : U_I.1 *ᵥ embedKet φp o' 0 = embedKet φp o' 0 := hUIConst φp fun m' ↦ by
          rw [liIdealSelect_mulVec_embedKet_of_lt361 φp o' m' h361]
          generalize (rSigInLoc wInner2).extractIndex m' = si
          rcases (show si = 0 ∨ si = 1 by fin_cases si <;> simp) with rfl | rfl
          · rw [liBranchUnitary_oneBody_sigZero _ _ _ h1B, Submonoid.coe_one, Matrix.one_mulVec]
          · rw [liBranchUnitary_oneBody_b_indep _ _ 1 _ 0 h1B, hbr1_φp]
        have hPmid_φm :
            (rMidUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ (U_I.1 *ᵥ embedKet φm o' 0) = 0 := by
          let Z_s := (rSigInLoc wInner2).embedUnitary (Circuit.Z 0).eval
          have hSelφm (m' : Fin (2 ^ mMidUB wInner2)) :
              (liIdealSelect wOuter wInner2).1 *ᵥ embedKet φm o' m' =
                (rMidUB wOuter wInner2).embedMatrix Z_s.1 *ᵥ embedKet φm o' m' := by
            rw [liIdealSelect_mulVec_embedKet_of_lt361 φm o' m' h361]
            dsimp only [Z_s]
            rw [sigIn_embedUnitary_z_eq_diagonal, embedMatrix_rMidUB_mulVec_embedKet]
            have hdiag (m'' : Fin (2 ^ mMidUB wInner2)) : Matrix.diagonal (fun k ↦
                if (rSigInLoc wInner2).extractIndex k = 0 then (1 : ℂ) else -1) m'' m' =
                if m'' = m' then (if (rSigInLoc wInner2).extractIndex m' = 0 then (1 : ℂ) else -1)
                else 0 := by by_cases h : m'' = m' <;> simp [h]
            simp_rw [hdiag]
            rw [Finset.sum_eq_single m' (fun m'' _ hm ↦ by rw [ite_eq_right hm, zero_smul])
              (fun hm ↦ absurd (Finset.mem_univ m') hm), ite_eq_left rfl]
            generalize (rSigInLoc wInner2).extractIndex m' = si
            rcases (show si = 0 ∨ si = 1 by fin_cases si <;> simp) with rfl | rfl
            · rw [liBranchUnitary_oneBody_sigZero _ _ _ h1B, Submonoid.coe_one, Matrix.one_mulVec]
              simp
            · rw [liBranchUnitary_oneBody_b_indep _ _ 1 _ 0 h1B, hbr1_φm, Select.embedKet_smul]
              simp
          have hStepA : (liIdealSelect wOuter wInner2).1 *ᵥ (M_s.1 *ᵥ embedKet φm o' 0) =
              (rMidUB wOuter wInner2).embedMatrix (Z_s * P_m).1 *ᵥ embedKet φm o' 0 := by
            rw [prepMidDirectXo9MuxUnitary_mulVec_embedKet, Matrix.mulVec_sum]
            have hs (x : Fin (2 ^ mMidUB wInner2)) :
                (liIdealSelect wOuter wInner2).1 *ᵥ (P_m.1 x 0 • embedKet φm o' x) =
                P_m.1 x 0 • ((rMidUB wOuter wInner2).embedMatrix Z_s.1 *ᵥ embedKet φm o' x) := by
              rw [Matrix.mulVec_smul, hSelφm]
            rw [Finset.sum_congr rfl fun x _ ↦ hs x, sum_smul_embedMatrix_rMidUB_embedKet]
            rfl
          have hUI_X : U_I.1 *ᵥ embedKet φm o' 0 = (rMidUB wOuter wInner2).embedMatrix
              ((rSigInLoc wInner2).embedUnitary (Circuit.X 0).eval).1 *ᵥ embedKet φm o' 0 := by
            rw [show U_I.1 = (M_s⁻¹).1 * (liIdealSelect wOuter wInner2).1 * M_s.1 from rfl,
              ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hStepA,
              embedMatrix_rMidUB_mulVec_embedKet, Matrix.mulVec_sum]
            have hs (x : Fin (2 ^ mMidUB wInner2)) :
                (M_s⁻¹).1 *ᵥ ((Z_s * P_m).1 x 0 • embedKet φm o' x) =
                (Z_s * P_m).1 x 0 •
                  ((rMidUB wOuter wInner2).embedMatrix (P_m⁻¹).1 *ᵥ embedKet φm o' x) := by
              rw [Matrix.mulVec_smul,
                show M_s⁻¹ = prepMidDirectXo9MuxUnitary wOuter wInner2
                    (fun rc ↦ (prepMid (liFragEquiv rc))⁻¹)
                  from muxUnitary_inv _ _ _ _,
                prepMidDirectXo9MuxUnitary_mulVec_embedKet, embedMatrix_rMidUB_mulVec_embedKet]
            rw [Finset.sum_congr rfl fun x _ ↦ hs x, sum_smul_embedMatrix_rMidUB_embedKet,
              ← Submonoid.coe_mul, ← mul_assoc, prepMid_conj_sigInZ_eq_sigInX hSpin]
          rw [hUI_X, embedMatrix_rMidUB_mulVec_embedKet, Matrix.mulVec_sum]
          refine Finset.sum_eq_zero fun m' _ ↦ ?_
          rw [Matrix.mulVec_smul, projMid_mulVec_embedKet]
          by_cases hm0 : m' = 0
          · subst hm0
            rw [ite_eq_left rfl, sigIn_embedUnitary_x_zero_zero, zero_smul]
          · rw [ite_eq_right hm0, smul_zero]
        have hSplit : embedKet (w_gi := wInner2) ψ o' 0 =
            (1 / 2 : ℂ) • embedKet (w_gi := wInner2) φp o' 0 +
              (1 / 2 : ℂ) • embedKet (w_gi := wInner2) φm o' 0 := by
          have hψ : ψ = (1 / 2 : ℂ) • φp + (1 / 2 : ℂ) • φm := by
            dsimp only [φp, φm]
            module
          conv_lhs => rw [hψ]
          rw [embedKet_add, Select.embedKet_smul, Select.embedKet_smul]
        have hPmid_ψ : (rMidUB wOuter wInner2).basisOutcomeProjector 0 *ᵥ (U_I.1 *ᵥ
          embedKet ψ o' 0) =
            (1 / 2 : ℂ) • embedKet φp o' 0 := by
          rw [hSplit, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hUI_φp,
            Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, projMid_mulVec_embedKet,
            ite_eq_left rfl, hPmid_φm, smul_zero, add_zero]
        have hId : K_ideal.1 *ᵥ embedKet ψ o' 0 = (-1 : ℂ) • embedKet (br1.1 *ᵥ ψ) o' 0 := by
          rw [show K_ideal.1 = U_I.1 * R_mid.1 * U_I.1 from rfl, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec]
          change U_I.1 *ᵥ ((1 - (2 : ℂ) •
              (rMidUB wOuter wInner2).basisOutcomeProjector 0) *ᵥ (U_I.1 *ᵥ embedKet ψ o' 0)) = _
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hPmid_ψ, smul_smul,
            Matrix.mulVec_sub, Matrix.mulVec_smul, hUI_φp, Matrix.mulVec_mulVec _ U_I.1 U_I.1,
            ← Submonoid.coe_mul, hUI_sq, Submonoid.coe_one, Matrix.one_mulVec,
            show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_smul, embedKet_add ψ (br1.1 *ᵥ ψ) o' 0]
          module
        rw [hId]
        exact ⟨.smul (-1) (.midZero (br1.1 *ᵥ ψ) o' hb), hAsEq⟩
      · have hge361 : 361 ≤ xo'.val := by omega
        have hUI_pad : U_I.1 *ᵥ embedKet ψ o' 0 = embedKet ψ o' 0 := hUIConst ψ fun m' ↦
          liIdealSelect_mulVec_embedKet_of_ge361 ψ o' m' hge361
        have hId : K_ideal.1 *ᵥ embedKet ψ o' 0 = (-1 : ℂ) • embedKet ψ o' 0 := by
          rw [show K_ideal.1 = U_I.1 * R_mid.1 * U_I.1 from rfl, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hUI_pad, hRmid0, Matrix.mulVec_smul, hUI_pad]
        have hAsF :=
          hMaConj (liDNegUB wOuter wInner2 dBit * liPassFwd wOuter wInner2) 1 ψ
          fun m' _ ↦ by
            rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
              liPass_mulVec_ge361 false ψ o' m' hge361,
              liDNegUB_mulVec_embedKet, hd.2 ((rXoLoc wOuter).extractIndex o') _ (by omega),
              ite_eq_right Bool.false_ne_true, one_smul, Submonoid.coe_one, Matrix.one_mulVec]
        have hAsB :=
          hMaConj (liPassBwd wOuter wInner2 * liDNegUB wOuter wInner2 dBit) 1 ψ
          fun m' _ ↦ by
            rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, liDNegUB_mulVec_embedKet,
              hd.2 ((rXoLoc wOuter).extractIndex o') _ (by omega), ite_eq_right Bool.false_ne_true,
              one_smul, liPass_mulVec_ge361 true ψ o' m' hge361,
              Submonoid.coe_one, Matrix.one_mulVec]
        have hAsEq : K_asym.1 *ᵥ embedKet ψ o' 0 = (-1 : ℂ) • embedKet ψ o' 0 := by
          dsimp only [K_asym]
          rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
            ← Matrix.mulVec_mulVec, hAsF, Submonoid.coe_one, Matrix.one_mulVec, hRmid0,
            Matrix.mulVec_smul, hAsB, Submonoid.coe_one, Matrix.one_mulVec]
        rw [hId]
        exact ⟨.smul (-1) (.midZero ψ o' hb), hAsEq⟩

end QC14.RouteA.Select
