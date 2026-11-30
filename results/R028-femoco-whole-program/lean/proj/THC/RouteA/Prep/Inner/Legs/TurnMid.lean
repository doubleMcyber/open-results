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

QC14 route A, unit U6 phase 5.
-/
module

public import THC.RouteA.Prep.Inner.Legs.TurnA
public import THC.RouteA.Prep.Inner.Legs.TurnRefl
public import THC.RouteA.Prep.Inner.Legs.Bwd
public import THC.RouteA.Prep.Inner.Legs.CountA
public import THC.RouteA.Select.PassCleanRouter

/-!
# Li inner PREP, phase 5: the middle of the turnaround

With the row bank still loaded, the live context `liTCt` touches only the bank scratch, the
14 zero mid wires and the nine row-address wires. The 11 initializer wires and the spin wire
avoid that set, so the initializer, the 11-wire reflection and the half word commute with the
context. The backward initializer, the reflection and the forward initializer then act as
`In⁻¹`, `U` and `In` on the clean scratch. Finally `reflMid * P_S = P_S * U`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias (ctrlHHalf)
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU ketMapOp_congr mul_ketMapOp)
open QC14.RouteA.Select (mMidUB nUB rMidUB asymMidMux liSpinCancelUBMux)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3TM (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-- The initializer word on the 25 mid wires. -/
local notation "liZw" =>
  liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21))

/-- The 11-wire reflection as `1 - 2 |0⟩⟨0|`. -/
theorem liTU11_cp : liU11.1 = 1 - (2 : ℂ) • compProj (0 : Fin (2 ^ 11)) := by
  change Matrix.diagonal (fun y : Fin (2 ^ 11) ↦ if liZ11 (basisBits 11 y) then (-1 : ℂ) else 1) = _
  rw [compProj_eq_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
  congr 1
  funext y
  simp only [Pi.smul_apply, smul_eq_mul]
  have hz : liZ11 (basisBits 11 y) = true ↔ y = 0 := by
    unfold liZ11
    rw [decide_eq_true_iff]
    constructor
    · intro hy
      apply (basisBits 11).injective
      rw [_root_.basisBits_zero]
      funext i
      exact hy i
    · rintro rfl i
      rw [_root_.basisBits_zero]
      rfl
  by_cases hy : y = 0
  · rw [if_pos (hz.2 hy), if_pos hy]
    norm_num
  · rw [if_neg (fun e ↦ hy (hz.1 e)), if_neg hy]
    norm_num

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

/-- Wires the live row-bank context reads or writes. -/
def liTCtxA : Set (Wire N) :=
  {q | q ∈ liSet rUB rScrUb ∨ ∃ i, liRowA (liLegIdx rUB) i = q}

/-- The live row-bank context. -/
noncomputable def liTCt : Operator (2 ^ N) :=
  ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1) fun β ↦ liG1 rUB rScrUb h β

include hDisj in
theorem liTG1_local :
    QC14.RouteA.Select.Pass.PassLocal (liTCtxA rUB rScrUb) (liG1 rUB rScrUb h) := by
  refine ⟨fun β q hq ↦ liG1_off rUB rScrUb h β q fun k _ e ↦ hq (Or.inl (by
    rw [← e]; exact Finset.mem_union_left _ (liS_mem rScrUb h k))), fun β β' hb q hq ↦ ?_⟩
  by_cases hs : ∃ k, k < 593 ∧ liLegS rScrUb h k = q
  · obtain ⟨k, hk, rfl⟩ := hs
    have hk' : k < liRowBank.nSlots := by rw [liRowBank_shape.2.2.1]; exact hk
    have ha : addrNum (liRowA (liLegIdx rUB)) β = addrNum (liRowA (liLegIdx rUB)) β' :=
      ClassBank.topVal_congr _ (fun i ↦ hb _ (Or.inr ⟨i, rfl⟩)) _
    unfold liG1
    rw [ClassBank.out_slot _ _ _ (liLegRow_placed rUB rScrUb h hDisj) β k hk',
      ClassBank.out_slot _ _ _ (liLegRow_placed rUB rScrUb h hDisj) β' k hk']
    exact congrArg (liRowBank.slotVal k) ha
  · push_neg at hs
    rw [liG1_off rUB rScrUb h β q hs, liG1_off rUB rScrUb h β' q hs]
    exact hb q hq

theorem liTQS_local (β β' : BitAssignment N) (hb : ∀ q ∈ liTCtxA rUB rScrUb, β q = β' q) :
    liQS rUB rScrUb β ↔ liQS rUB rScrUb β' :=
  ⟨fun hq w hw ↦ by rw [← hb w (Or.inl hw)]; exact hq w hw,
    fun hq w hw ↦ by rw [hb w (Or.inl hw)]; exact hq w hw⟩

include hDisj in
theorem liTC_comm {k : ℕ} (r : QRegister k N) (hr : ∀ i, r i ∉ liTCtxA rUB rScrUb)
    (B : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    liTCt rUB rScrUb h * r.embedMatrix B = r.embedMatrix B * liTCt rUB rScrUb h := by
  have e : liTCt rUB rScrUb h =
      ketMapOp (liQS rUB rScrUb) (fun β ↦ XMeasCircuit.ket (liG1 rUB rScrUb h β)) := by
    unfold liTCt ClassBank.ctxOp
    exact ketMapOp_congr fun β _ ↦ one_smul ℂ _
  rw [e]
  exact QC14.RouteA.Select.Pass.ketMapOp_local_embed_comm (liTG1_local rUB rScrUb h hDisj)
    (liTQS_local rUB rScrUb) r hr B

include hDisj in
theorem liTSpin_notA : liLegSpinW rUB ∉ liTCtxA rUB rScrUb := by
  rw [liSpinW_eq]
  rintro (hs | ⟨j, hj⟩)
  · rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨j, hj⟩ := (QRegister.mem_image _ _).1 hs
      exact liUB_ne_scr rUB rScrUb hDisj _ _ hj.symm
    · obtain ⟨j, hj⟩ := (QRegister.mem_image _ _).1 hs
      rw [liP14_apply] at hj
      have := j.isLt
      exact liU_ne rUB (by dsimp only; omega) hj
  · simp only [liRowA] at hj
    rw [liIdx_apply] at hj
    have := j.isLt
    exact liU_ne rUB (by dsimp only; split <;> omega) hj

include hDisj in
theorem liTR11_notA (i : Fin 11) :
    ((liLegMid rUB).compose liInnerInit11Loc) i ∉ liTCtxA rUB rScrUb := by
  have hv := liInnerInit11Loc_val i
  have hi := i.isLt
  rw [QRegister.compose_apply, liMid_apply]
  rintro (hs | ⟨j, hj⟩)
  · rcases Finset.mem_union.1 hs with hs | hs
    · obtain ⟨j, hj⟩ := (QRegister.mem_image _ _).1 hs
      exact liUB_ne_scr rUB rScrUb hDisj _ _ hj.symm
    · obtain ⟨j, hj⟩ := (QRegister.mem_image _ _).1 hs
      rw [liP14_apply] at hj
      have := j.isLt
      exact liU_ne rUB (by dsimp only; split_ifs at hv <;> omega) hj
  · simp only [liRowA] at hj
    rw [liIdx_apply] at hj
    have := j.isLt
    exact liU_ne rUB (by dsimp only; split <;> omega) hj

include hDisj in
/-- The half word cancels against the inverse half word through the live context. -/
theorem liTXE :
    (liFc rUB).eval.1 * liTCt rUB rScrUb h *
        ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 =
      liTCt rUB rScrUb h := by
  have hCE : liTCt rUB rScrUb h *
        ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 =
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
        liTCt rUB rScrUb h := by
    rw [QRegister.embedUnitary_val]
    exact liTC_comm rUB rScrUb h hDisj _
      (fun _ ↦ by rw [QRegister.singleton_apply]; exact liTSpin_notA rUB rScrUb hDisj) _
  have hEiE : ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval⁻¹).1 *
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 = 1 := by
    have := congrArg Subtype.val
      (liEmbU_inv_mul (QRegister.singleton (liLegSpinW rUB)) ctrlHHalf.eval)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  rw [Matrix.mul_assoc, hCE, ← Matrix.mul_assoc, liFc_eval, hEiE, Matrix.one_mul]

/-- The aux scratch is zero on the live context. -/
theorem liTAux_ct :
    zeroProjOn (liLegAux rScrUb h).image * liTCt rUB rScrUb h = liTCt rUB rScrUb h := by
  unfold liTCt
  refine liZeroProj_ctx _ _ _ _ fun β hβ w hw ↦ ?_
  obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 hw
  show liG1 rUB rScrUb h β (liLegAux rScrUb h i) = 0
  rw [liG1_off rUB rScrUb h _ _ (fun k hk ↦ by
    rw [liS_apply, liAux_apply]
    apply liU_ne
    dsimp only
    omega), liAux_apply]
  exact hβ _ (Finset.mem_union_left _ ((QRegister.mem_image _ _).2 ⟨_, rfl⟩))

theorem liTInM_val :
    ((liLegMid rUB).embedUnitary liZw).1 =
      ((liLegMid rUB).compose liInnerInit11Loc).embedMatrix
        (liInnerInit11 (liInnerUniformWord liInnerWord21)).1 := by
  rw [← QRegister.embedUnitary_compose, QRegister.embedUnitary_val]

theorem liTInT_val :
    (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 =
      ((liLegMid rUB).compose liInnerInit11Loc).embedMatrix
        (liInnerInit11 (liInnerUniformWord liInnerWord21)).1 :=
  liIn_val rUB

include hDisj in
theorem liTMC :
    liTCt rUB rScrUb h * ((liLegMid rUB).embedUnitary liZw).1 =
      ((liLegMid rUB).embedUnitary liZw).1 * liTCt rUB rScrUb h := by
  rw [liTInM_val]
  exact liTC_comm rUB rScrUb h hDisj _ (liTR11_notA rUB rScrUb hDisj) _

theorem liTU_val :
    (((liLegMid rUB).compose liInnerInit11Loc).embedUnitary liU11).1 =
      1 - (2 : ℂ) • zeroProjOn ((liLegMid rUB).compose liInnerInit11Loc).image := by
  rw [QRegister.embedUnitary_val, liTU11_cp, QubitisedWalk.embedMatrix_sub_local,
    QRegister.embedMatrix_one, QRegister.embedMatrix_smul,
    ← SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn]
  rfl

theorem liTMid_union :
    (rUB.compose (rMidUB wOuter 18)).image ∪ liSet rUB rScrUb =
      liSet rUB rScrUb ∪ ((liLegMid rUB).compose liInnerInit11Loc).image := by
  change (liLegMid rUB).image ∪ (rScrUb.image ∪ (liP14 rUB).image) =
    (rScrUb.image ∪ (liP14 rUB).image) ∪ ((liLegMid rUB).compose liInnerInit11Loc).image
  ext q
  simp only [Finset.mem_union, QRegister.mem_image]
  constructor
  · rintro (⟨i, rfl⟩ | hs | hp)
    · have hi : i.val < 25 := i.isLt
      by_cases h1 : i.val < 6
      · refine Or.inr ⟨⟨i.val, by omega⟩, ?_⟩
        rw [QRegister.compose_apply]
        congr 1
        apply Fin.ext
        rw [liInnerInit11Loc_val]
        dsimp only
        rw [if_pos h1]
      by_cases h2 : i.val < 20
      · refine Or.inl (Or.inr ⟨⟨i.val - 6, by omega⟩, ?_⟩)
        rw [liP14_apply, liMid_apply]
        exact liU_eq rUB (by dsimp only; omega)
      · refine Or.inr ⟨⟨i.val - 14, by omega⟩, ?_⟩
        rw [QRegister.compose_apply]
        congr 1
        apply Fin.ext
        rw [liInnerInit11Loc_val]
        dsimp only
        rw [if_neg (by omega)]
        omega
    · exact Or.inl (Or.inl hs)
    · exact Or.inl (Or.inr hp)
  · rintro ((hs | ⟨k, rfl⟩) | ⟨j, rfl⟩)
    · exact Or.inr (Or.inl hs)
    · exact Or.inl ⟨QRegister.block 6 14 (by decide) k, by
        unfold liP14
        rw [QRegister.compose_apply]⟩
    · exact Or.inl ⟨liInnerInit11Loc j, by rw [QRegister.compose_apply]⟩

/-- On the clean set, the mid reflection equals the 11-wire reflection. -/
theorem liTRefl_P :
    (rUB.embedUnitary (QubitisedWalk.reflMidUnitary (rMidUB wOuter 18))).1 *
        zeroProjOn (liSet rUB rScrUb) =
      zeroProjOn (liSet rUB rScrUb) *
        (((liLegMid rUB).compose liInnerInit11Loc).embedUnitary liU11).1 := by
  rw [liTU_val, QRegister.embedUnitary_val, QubitisedWalk.reflMidUnitary_val,
    QubitisedWalk.embedMatrix_sub_local, QRegister.embedMatrix_one, QRegister.embedMatrix_smul,
    QubitisedWalk.projMid, ← CleanDyn.compose_basisOutcomeProjector,
    SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn,
    sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc, mul_smul_comm,
    zeroProjOn_mul_union, zeroProjOn_mul_union, liTMid_union]

end

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
theorem liTurn_initBwd (v : Var) :
    StepV v
      (liTCt rUB rScrUb h * (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1)
      (liTCt rUB rScrUb h) (liLegInitBwd v rUB rScrUb h) := by
  have hc := (cleanRealizes_iff_set v (liLegMid rUB) (liLegAux rScrUb h) _ _).1
    (liInnerInitBwd_clean v liInnerWord21 (liLegMid rUB) (liLegAux rScrUb h) (by omega)
      (liLegMid_aux_disj rUB rScrUb h hDisj))
  have hII : ((liLegMid rUB).embedUnitary liZw⁻¹).1 * ((liLegMid rUB).embedUnitary liZw).1 = 1 := by
    have := congrArg Subtype.val (liEmbU_inv_mul (liLegMid rUB) liZw)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  refine StepV.congr rfl ?_ (StepV.of_clean hc ?_)
  · rw [liTInT_val rUB, ← liTInM_val rUB, liTMC rUB rScrUb h hDisj, ← Matrix.mul_assoc, hII,
      Matrix.one_mul]
  · rw [← Matrix.mul_assoc, liTAux_ct]

include hDisj in
theorem liTurn_refl (v : Var) :
    StepV v (liTCt rUB rScrUb h)
      (liTCt rUB rScrUb h * (((liLegMid rUB).compose liInnerInit11Loc).embedUnitary liU11).1)
      (liLegRefl v rUB rScrUb h) := by
  have hc := (cleanRealizes_iff_set v _ _ _ _).1 (liLegRefl_clean v rUB rScrUb h hDisj)
  refine StepV.congr rfl ?_ (StepV.of_clean hc (liTAux_ct rUB rScrUb h))
  rw [QRegister.embedUnitary_val]
  exact (liTC_comm rUB rScrUb h hDisj _ (liTR11_notA rUB rScrUb hDisj) _).symm

include hDisj in
theorem liTurn_initFwd (v : Var) :
    StepV v
      (liTCt rUB rScrUb h * (((liLegMid rUB).compose liInnerInit11Loc).embedUnitary liU11).1)
      (liTCt rUB rScrUb h * ((rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 *
        (((liLegMid rUB).compose liInnerInit11Loc).embedUnitary liU11).1))
      (liLegInitFwd v rUB rScrUb h) := by
  have hc := (cleanRealizes_iff_set v (liLegMid rUB) (liLegAux rScrUb h) _ _).1
    (liInnerInitFwd_clean v liInnerWord21 (liLegMid rUB) (liLegAux rScrUb h) (by omega)
      (liLegMid_aux_disj rUB rScrUb h hDisj))
  refine StepV.congr rfl ?_ (StepV.of_clean hc ?_)
  · rw [← Matrix.mul_assoc, ← liTMC rUB rScrUb h hDisj, Matrix.mul_assoc, liTInT_val rUB,
      ← liTInM_val rUB]
  · rw [← Matrix.mul_assoc, liTAux_ct]

include hDisj in
/-- The backward initializer from the unloaded-row state (half word still attached). -/
theorem liTurn_ib (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * liTCt rUB rScrUb h *
        (((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
          (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1))
      (liTCt rUB rScrUb h) (liLegInitBwd v rUB rScrUb h) := by
  refine StepV.congr ?_ rfl (liTurn_initBwd rUB rScrUb h hDisj v)
  rw [← Matrix.mul_assoc ((liFc rUB).eval.1 * liTCt rUB rScrUb h), liTXE rUB rScrUb h hDisj]

include hDisj in
/-- The forward initializer back to the half-word form. -/
theorem liTurn_if (v : Var) :
    StepV v
      (liTCt rUB rScrUb h * (((liLegMid rUB).compose liInnerInit11Loc).embedUnitary liU11).1)
      ((liFc rUB).eval.1 * liTCt rUB rScrUb h *
        (((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
          ((rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 *
            (((liLegMid rUB).compose liInnerInit11Loc).embedUnitary liU11).1)))
      (liLegInitFwd v rUB rScrUb h) := by
  refine StepV.congr rfl ?_ (liTurn_initFwd rUB rScrUb h hDisj v)
  rw [← Matrix.mul_assoc ((liFc rUB).eval.1 * liTCt rUB rScrUb h), liTXE rUB rScrUb h hDisj]

end

end QC14.RouteA.Prep.Inner
