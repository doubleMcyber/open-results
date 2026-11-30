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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, NoNegSOSWalkAux.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.DNegInterface
public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# `IdealMux`: spin-cancellation mux and asymmetric inner preparation (QC14 route A, U7 phase I)

`liSpinCancelUBMux` applies `H` on `σ_in` on the one-body rows `285 ≤ x < 361`
(`liInnerSpinCancel`), and `asymMidMux` is it composed with the direct `PREP_mid` mux.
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
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

theorem liInnerSpinCancel_of_lt285 {xo : Fin (2 ^ 9)} (h : xo.val < 285) :
    liInnerSpinCancel xo = false :=
  decide_eq_false (by omega)

theorem liInnerSpinCancel_of_oneBody {xo : Fin (2 ^ 9)} (h285 : 285 ≤ xo.val)
    (h361 : xo.val < 361) : liInnerSpinCancel xo = true := decide_eq_true ⟨h285, h361⟩

theorem liInnerSpinCancel_of_ge361 {xo : Fin (2 ^ 9)} (h : 361 ≤ xo.val) :
    liInnerSpinCancel xo = false :=
  decide_eq_false (by omega)

/-- Walk-space `rXoLoc`-controlled `H` spin-cancellation mux on `sig_in` for `liInnerSpinCancel`. -/
noncomputable def liSpinCancelUBMux (wOuter wInner2 : ℕ) : Unitary (2 ^ nUB wOuter wInner2) :=
  muxUnitary ((rOutUB wOuter wInner2).compose (rXoLoc wOuter)) ((rMidUB wOuter wInner2).compose
    (rSigInLoc wInner2))
    (QRegister.disjoint_iff.mpr fun _ _ h ↦ (disjoint_rOutUB_rMidUB wOuter wInner2).ne _ _ h)
    (fun xo' ↦ if liInnerSpinCancel xo' then (Circuit.H 0).eval else 1)

@[simp] theorem liSpinCancelUBMux_inv (wOuter wInner2 : ℕ) :
    (liSpinCancelUBMux wOuter wInner2)⁻¹ = liSpinCancelUBMux wOuter wInner2 := by
  unfold liSpinCancelUBMux
  rw [muxUnitary_inv]
  refine congrArg (muxUnitary _ _ _) (funext fun x ↦ ?_)
  cases liInnerSpinCancel x
  · simp only [Bool.false_eq_true, ↓reduceIte, inv_one]
  · simp only [↓reduceIte, ← Circuit.eval_inverse]
    rfl

@[simp] theorem liSpinCancelUBMux_mul_self (wOuter wInner2 : ℕ) :
    liSpinCancelUBMux wOuter wInner2 * liSpinCancelUBMux wOuter wInner2 = 1 :=
  mul_eq_one_iff_eq_inv.mpr (liSpinCancelUBMux_inv wOuter wInner2).symm

/-- Asymmetric `SiZero` inner preparation mux (`liSpinCancelUBMux * prepMidDirectXo9MuxUnitary`). -/
noncomputable abbrev asymMidMux (wOuter wInner2 : ℕ)
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)) : Unitary (2 ^ nUB wOuter wInner2) :=
  liSpinCancelUBMux wOuter wInner2 *
    prepMidDirectXo9MuxUnitary wOuter wInner2 (fun rc ↦ prepMid (liFragEquiv rc))

/-- Effective `mMidUB wInner2` branch unitary applied by `asymMidMux wOuter wInner2 prepMid` at
`o'`. -/
noncomputable def asymMidBranch {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)) (o' : Fin (2 ^ mOutUB wOuter)) :
    Unitary (2 ^ mMidUB wInner2) :=
  (if liInnerSpinCancel ((rXoLoc wOuter).extractIndex o') then (rSigInLoc wInner2).embedUnitary
   (Circuit.H 0).eval
   else 1) * prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))

theorem sum_smul_embedMatrix_rMidUB_embedKet {wOuter wInner2 : ℕ}
    (A B : Operator (2 ^ mMidUB wInner2))
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    (∑ x, B x m • ((rMidUB wOuter wInner2).embedMatrix A *ᵥ embedKet ψ o' x)) =
      (rMidUB wOuter wInner2).embedMatrix (A * B) *ᵥ embedKet ψ o' m := by
  have hs (x : Fin (2 ^ mMidUB wInner2)) :
      B x m • ((rMidUB wOuter wInner2).embedMatrix A *ᵥ embedKet ψ o' x) =
        (rMidUB wOuter wInner2).embedMatrix A *ᵥ (B x m • embedKet ψ o' x) :=
    (Matrix.mulVec_smul _ _ _).symm
  rw [Finset.sum_congr rfl fun x _ ↦ hs x, ← Matrix.mulVec_sum,
    ← embedMatrix_rMidUB_mulVec_embedKet, Matrix.mulVec_mulVec, ← QRegister.embedMatrix_mul]

theorem liSpinCancelUBMux_mulVec_embedKet {wOuter wInner2 : ℕ}
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    (liSpinCancelUBMux wOuter wInner2).1 *ᵥ embedKet ψ o' m = (rMidUB wOuter wInner2).embedMatrix
      (if liInnerSpinCancel ((rXoLoc wOuter).extractIndex o') then
        (rSigInLoc wInner2).embedUnitary (Circuit.H 0).eval else 1).1 *ᵥ embedKet ψ o' m := by
  have hxo (g : Fin (2 ^ nUB wOuter wInner2)) (hne : ((rOutUB wOuter wInner2).compose (rXoLoc
      wOuter)).extractIndex g
      ≠ (rXoLoc wOuter).extractIndex o') : embedKet ψ o' m g = 0 := by
    dsimp [embedKet]
    by_cases hc : (rOutUB wOuter wInner2).extractIndex g =
        o' ∧ (rMidUB wOuter wInner2).extractIndex g = m
    · exact absurd (by rw [QRegister.extractIndex_compose, hc.1]) hne
    · rw [ite_eq_right hc]
  unfold liSpinCancelUBMux
  rw [muxUnitary_mulVec_of_proj _ _ _ _ ((rXoLoc wOuter).extractIndex o') _ hxo]
  cases liInnerSpinCancel ((rXoLoc wOuter).extractIndex o')
  · simp only [Bool.false_eq_true, ↓reduceIte, Submonoid.coe_one, QRegister.embedMatrix_one]
  · simp only [↓reduceIte, QRegister.embedUnitary_val, QRegister.embedMatrix_compose]

theorem asymMidMux_mulVec_embedKet {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    (asymMidMux wOuter wInner2 prepMid).1 *ᵥ embedKet ψ o' m =
      (rMidUB wOuter wInner2).embedMatrix (asymMidBranch prepMid o').1 *ᵥ embedKet ψ o' m := by
  rw [asymMidMux, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    prepMidDirectXo9MuxUnitary_mulVec_embedKet, Matrix.mulVec_sum]
  have hs (x : Fin (2 ^ mMidUB wInner2)) :
      (liSpinCancelUBMux wOuter wInner2).1 *ᵥ
        (((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 x m) • embedKet ψ o' x) =
      ((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 x m) •
        ((rMidUB wOuter wInner2).embedMatrix
          (if liInnerSpinCancel ((rXoLoc wOuter).extractIndex o') then
            (rSigInLoc wInner2).embedUnitary (Circuit.H 0).eval else 1).1 *ᵥ embedKet ψ o' x) := by
    rw [Matrix.mulVec_smul, liSpinCancelUBMux_mulVec_embedKet]
  rw [Finset.sum_congr rfl fun x _ ↦ hs x, sum_smul_embedMatrix_rMidUB_embedKet]
  rfl

theorem asymMidMux_inv_mulVec_embedKet {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    ((asymMidMux wOuter wInner2 prepMid)⁻¹).1 *ᵥ embedKet ψ o' m =
      (rMidUB wOuter wInner2).embedMatrix ((asymMidBranch prepMid o')⁻¹).1 *ᵥ embedKet ψ o' m := by
  rw [asymMidMux, _root_.mul_inv_rev, liSpinCancelUBMux_inv,
    show (prepMidDirectXo9MuxUnitary wOuter wInner2 fun rc ↦ prepMid (liFragEquiv rc))⁻¹ =
      prepMidDirectXo9MuxUnitary wOuter wInner2 (fun rc ↦ (prepMid (liFragEquiv rc))⁻¹) from
      muxUnitary_inv _ _ _ _, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
    liSpinCancelUBMux_mulVec_embedKet, embedMatrix_rMidUB_mulVec_embedKet, Matrix.mulVec_sum]
  let S_c : Unitary (2 ^ mMidUB wInner2) :=
    if liInnerSpinCancel ((rXoLoc wOuter).extractIndex o') then
      (rSigInLoc wInner2).embedUnitary (Circuit.H 0).eval else 1
  have hs (x : Fin (2 ^ mMidUB wInner2)) :
      (prepMidDirectXo9MuxUnitary wOuter wInner2 fun rc ↦ (prepMid (liFragEquiv rc))⁻¹).1 *ᵥ
        (S_c.1 x m • embedKet ψ o' x) =
      S_c.1 x m • ((rMidUB wOuter wInner2).embedMatrix
        ((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o')))⁻¹).1 *ᵥ embedKet ψ o' x) := by
    rw [Matrix.mulVec_smul, prepMidDirectXo9MuxUnitary_mulVec_embedKet,
      embedMatrix_rMidUB_mulVec_embedKet]
  have hInv_3 : S_c⁻¹ = S_c := by
    dsimp only [S_c]
    cases liInnerSpinCancel ((rXoLoc wOuter).extractIndex o')
    · simp only [Bool.false_eq_true, ↓reduceIte, inv_one]
    · simp only [↓reduceIte, ← QRegister.embedUnitary_inv, ← Circuit.eval_inverse]
      rfl
  rw [Finset.sum_congr rfl fun x _ ↦ hs x, sum_smul_embedMatrix_rMidUB_embedKet,
    asymMidBranch, _root_.mul_inv_rev]
  change _ = (rMidUB wOuter wInner2).embedMatrix
      ((prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o')))⁻¹ * S_c⁻¹).1 *ᵥ _
  rw [hInv_3]
  rfl

theorem asymMidBranch_of_lt285 {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (o' : Fin (2 ^ mOutUB wOuter)) (hxo' : ((rXoLoc wOuter).extractIndex o').val < 285) :
    asymMidBranch prepMid o' = prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o')) := by
  rw [asymMidBranch, liInnerSpinCancel_of_lt285 hxo', ite_eq_right Bool.false_ne_true, one_mul]

theorem asymMidBranch_of_ge361 {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (o' : Fin (2 ^ mOutUB wOuter)) (hxo' : 361 ≤ ((rXoLoc wOuter).extractIndex o').val) :
    asymMidBranch prepMid o' = prepMid (liFragEquiv ((rXo9Loc wOuter).extractIndex o')) := by
  rw [asymMidBranch, liInnerSpinCancel_of_ge361 hxo', ite_eq_right Bool.false_ne_true, one_mul]

theorem asymMidBranchZero_of_oneBody {wOuter wInner2 : ℕ}
    {prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)} (hSpin : PrepMidSpinFactored prepMid)
    (o' : Fin (2 ^ mOutUB wOuter)) (h285 : 285 ≤ ((rXoLoc wOuter).extractIndex o').val)
    (h361 : ((rXoLoc wOuter).extractIndex o').val < 361)
    (m' : Fin (2 ^ mMidUB wInner2)) (hnz : (asymMidBranch prepMid o').1 m' 0 ≠ 0) :
    (rSigInLoc wInner2).extractIndex m' = 0 := by
  obtain ⟨core, hcore⟩ := hSpin
  have hHH : (Circuit.H (0 : Wire 1)).eval * (Circuit.H 0).eval = 1 :=
    mul_eq_one_iff_eq_inv.mpr (Circuit.eval_inverse (Circuit.H 0))
  let rCore : QRegister (6 + wInner2) (mMidUB wInner2) :=
    QRegister.block 0 (6 + wInner2) (by
      dsimp [mMidUB]
      omega)
  have hBr : asymMidBranch prepMid o' =
      rCore.embedUnitary (core (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))) := by
    rw [asymMidBranch, liInnerSpinCancel_of_oneBody h285 h361, ite_eq_left rfl, hcore, ← mul_assoc,
      ← QRegister.embedUnitary_mul, hHH, QRegister.embedUnitary_one, one_mul]
  rw [hBr] at hnz
  have hDisj : rCore.DisjointWires (rSigInLoc wInner2) := QRegister.disjoint_iff.mpr fun i _ h ↦ by
    have hv := congrArg Fin.val h
    have := i.isLt
    dsimp only [rCore, rSigInLoc, QRegister.block_apply_val] at hv
    omega
  have hComm := rCore.embedMatrix_comm_of_disjoint (rSigInLoc wInner2) hDisj
    (core (liFragEquiv ((rXo9Loc wOuter).extractIndex o'))).1 (compProj 0)
  by_contra hne
  have hProj0 : ((rSigInLoc wInner2).basisOutcomeProjector 0 *ᵥ
      ((rCore.embedUnitary (core (liFragEquiv ((rXo9Loc wOuter).extractIndex o')))).1 *ᵥ
        Pi.single 0 1)) m' = 0 := by
    rw [(rSigInLoc wInner2).basisOutcomeProjector_mulVec, ite_eq_right hne]
  have h00 : (rSigInLoc wInner2).basisOutcomeProjector 0 *ᵥ
      (Pi.single 0 1 : Fin (2 ^ mMidUB wInner2) → ℂ) =
      Pi.single 0 1 := by
    ext g
    rw [(rSigInLoc wInner2).basisOutcomeProjector_mulVec]
    by_cases hg : g = 0
    · subst hg
      have hex0 : (rSigInLoc wInner2).extractIndex 0 = 0 :=
        (basisBits 1).injective <| funext fun i ↦ by
          change basisBits 1 _ i = basisBits 1 0 i
          rw [(rSigInLoc wInner2).basisBits_extractIndex, CoherentAlias.basisBits_zero_apply,
            CoherentAlias.basisBits_zero_apply]
      rw [ite_eq_left hex0]
    · rw [Pi.single_eq_of_ne hg, ite_self]
  dsimp only [QRegister.basisOutcomeProjector] at hProj0 h00
  rw [QRegister.embedUnitary_val, Matrix.mulVec_mulVec _ _ _, ← hComm, ← Matrix.mulVec_mulVec, h00,
    Matrix.mulVec_single_one, Matrix.col_apply] at hProj0
  exact hnz hProj0

theorem single_eq_embedKet {wOuter wInner2 : ℕ} (g : Fin (2 ^ nUB wOuter wInner2)) :
    (Pi.single g 1 : Fin (2 ^ nUB wOuter wInner2) → ℂ) =
      embedKet (Pi.single ((rSysUB wOuter wInner2).extractIndex g) (1 : ℂ) : Fin (2 ^ (2 * 76)) → ℂ)
        ((rOutUB wOuter wInner2).extractIndex g) ((rMidUB wOuter wInner2).extractIndex g) := by
  ext g'
  dsimp only [embedKet]
  by_cases h : g' = g
  · subst h
    simp only [and_self, ↓reduceIte, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    by_cases hc : (rOutUB wOuter wInner2).extractIndex g' = (rOutUB wOuter wInner2).extractIndex g ∧
        (rMidUB wOuter wInner2).extractIndex g' = (rMidUB wOuter wInner2).extractIndex g
    · rw [ite_eq_left hc]
      have hne : (rSysUB wOuter wInner2).extractIndex g' ≠ (rSysUB wOuter wInner2).extractIndex g :=
          fun hs ↦
        h <| (basisBits (nUB wOuter wInner2)).injective <| funext fun q ↦ by
          change basisBits (nUB wOuter wInner2) g' q = basisBits (nUB wOuter wInner2) g q
          by_cases hq1 : q.val < 2 * 76
          · rw [show q = (rSysUB wOuter wInner2) ⟨q.val, hq1⟩ from Fin.ext (by simp [rSysUB]),
              ← QRegister.basisBits_extractIndex, ← QRegister.basisBits_extractIndex, hs]
          · by_cases hq2 : q.val < 2 * 76 + mOutUB wOuter
            · rw [show q = (rOutUB wOuter wInner2) ⟨q.val - 2 * 76, by omega⟩ from
                Fin.ext (by
                  dsimp [rOutUB]
                  omega),
                ← QRegister.basisBits_extractIndex, ← QRegister.basisBits_extractIndex, hc.1]
            · have hqLt := q.isLt
              rw [show q = (rMidUB wOuter wInner2)
                  ⟨q.val - (2 * 76 + mOutUB wOuter), by
                    dsimp [nUB, mAncUB] at hqLt
                    omega⟩
                from Fin.ext (by
                  dsimp [rMidUB, mAncUB]
                  omega),
                ← QRegister.basisBits_extractIndex, ← QRegister.basisBits_extractIndex, hc.2]
      rw [Pi.single_apply, ite_eq_right hne]
    · rw [ite_eq_right hc]

theorem conj_rMidUB_mulVec_embedKet_const_branch {wOuter wInner2 : ℕ}
    (B_mid : Unitary (2 ^ mMidUB wInner2)) (S : Unitary (2 ^ nUB wOuter wInner2))
    (V : Unitary (2 ^ (2 * 76)))
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter))
    (hS : ∀ m', B_mid.1 m' 0 ≠ 0 → S.1 *ᵥ embedKet ψ o' m' = embedKet (V.1 *ᵥ ψ) o' m') :
    (rMidUB wOuter wInner2).embedMatrix (B_mid⁻¹).1 *ᵥ
      (S.1 *ᵥ ((rMidUB wOuter wInner2).embedMatrix B_mid.1 *ᵥ embedKet ψ o' 0)) =
      embedKet (V.1 *ᵥ ψ) o' 0 := by
  have hBB : (B_mid⁻¹).1 * B_mid.1 = 1 := congrArg Subtype.val (inv_mul_cancel B_mid)
  rw [embedMatrix_rMidUB_mulVec_embedKet, Matrix.mulVec_sum, Matrix.mulVec_sum]
  have hterm (m' : Fin (2 ^ mMidUB wInner2)) :
      (rMidUB wOuter wInner2).embedMatrix (B_mid⁻¹).1 *ᵥ
        (S.1 *ᵥ (B_mid.1 m' 0 • embedKet ψ o' m')) =
      (rMidUB wOuter wInner2).embedMatrix (B_mid⁻¹).1 *ᵥ
        (B_mid.1 m' 0 • embedKet (V.1 *ᵥ ψ) o' m') := by
    by_cases hnz : B_mid.1 m' 0 = 0
    · simp only [hnz, zero_smul, Matrix.mulVec_zero]
    · rw [Matrix.mulVec_smul, hS m' hnz]
  rw [Finset.sum_congr rfl fun m' _ ↦ hterm m', ← Matrix.mulVec_sum,
    ← embedMatrix_rMidUB_mulVec_embedKet, Matrix.mulVec_mulVec, ← QRegister.embedMatrix_mul,
    hBB, QRegister.embedMatrix_one, Matrix.one_mulVec]

@[simp] theorem liIdealSelect_mul_self (wOuter wInner2 : ℕ) :
    liIdealSelect wOuter wInner2 * liIdealSelect wOuter wInner2 = 1 :=
  Subtype.ext <| matrix_eq_of_mulVec_single fun g ↦ by
    rw [single_eq_embedKet g, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      liIdealSelect_mulVec_embedKet, liIdealSelect_mulVec_embedKet,
      Matrix.mulVec_mulVec, ← Submonoid.coe_mul, liSelectBranch_mul_self]
    simp only [Submonoid.coe_one, Matrix.one_mulVec]

end QC14.RouteA.Select
