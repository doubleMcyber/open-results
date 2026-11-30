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

Modified 2026 (QC14 route A): composition skeleton of U8 and U10.
Measurement transfer chain for Li (conj/embed lemmas adapted from the P450 top bridge).
-/
module

public import THC.RouteA.Top.Heff
public import THC.RouteA.LiSos
public import THC.RouteA.LiUpper
public import THC.RouteA.LiUpperNA

/-!
# Li measurement chain (U10 skeleton)

`liEstTransferHyp` instantiates `TailShiftEstTransferHyp` for `liHBlocked`,
`thcHamiltonian liDfthc`, `fswapUninterleave 76`, eLB = `liLowerBound`, `Λ = liLambda`,
widths `(10, 19)` (numerically Select `(9, 18)`), `ko = 5`, `km = 14`, `M = 68095`.
The conj/embed lemmas are the DeepMind P450 top-bridge lemmas with `MeasuresLowEnergiesFG`
replaced by the identical `MeasuresLowEnergiesTS`.
-/

@[expose] public section

namespace QC14.RouteA.Top

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix Real
open QC14.RouteA.Qpe.BlockEncodingCore
open QC14.RouteA.Qpe.TopIntegrationBridge
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge
open QC14.RouteA.Qpe.DihedralWalkQPE
open QC14.RouteA.Qpe.DihedralWalkQPE.MultiGearQPE (exactPhaseGrad11RayUnitary)
open QC14.RouteA.Qpe.TwoGearBox
open QC14.RouteA.Qpe.TailShiftBox
open QC14.RouteA.Qpe.TwoGearQPEPhase5
open QC14.RouteA.Qpe.TailShiftWindow46847
open QC14.RouteA.Qpe.TailShiftThreeGear (TailShiftEstTransferHyp MeasuresLowEnergiesTS
  p450TailShiftEst)
open QC14.E8.LiSpec
open scoped Matrix BigOperators

/-! ## Conj / embed lemmas (from the P450 top bridge, predicate renamed) -/

theorem weighted_sum_basisOutcomeProbability_ts {k n : ℕ}
    (r : QRegister k n) (out : Fin (2 ^ n) → ℂ) (f : Fin (2 ^ k) → ℝ) :
    ∑ a : Fin (2 ^ k), r.basisOutcomeProbability a out * f a =
      ∑ g : Fin (2 ^ n), Complex.normSq (out g) * f (r.extractIndex g) := by
  simp only [QRegister.basisOutcomeProbability, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  have hterm (a : Fin (2 ^ k)) :
      Complex.normSq ((r.basisOutcomeProjector a).mulVec out g) * f a =
        if r.extractIndex g = a then Complex.normSq (out g) * f a else 0 := by
    rw [r.basisOutcomeProjector_mulVec]
    by_cases h : r.extractIndex g = a
    · simp [h]
    · simp [h]
  simp_rw [hterm]
  simp

theorem measuresLowEnergiesTS_of_unitary_conj {k m : ℕ}
    (H : Operator (2 ^ k)) (η : ℕ) (Δ ε : ℝ)
    (estimate : Fin (2 ^ m) → ℝ)
    (U_sys : Unitary (2 ^ k))
    (hsec : U_sys.1 * electronSectorProjector k η * U_sys.1ᴴ = electronSectorProjector k η)
    (W_blk : Unitary (2 ^ (k + m)))
    (hblk : MeasuresLowEnergiesTS (U_sys.1 * H * U_sys.1ᴴ) η Δ ε estimate W_blk) :
    let sys : QRegister k (k + m) := .block 0 k (by omega)
    MeasuresLowEnergiesTS H η Δ ε estimate
      (sys.embedUnitary U_sys⁻¹ * W_blk * sys.embedUnitary U_sys) := by
  intro sys T hT E ψ hEigen hnorm
  let anc : QRegister m (k + m) := .block k m le_rfl
  have hdisj : sys.DisjointWires anc :=
    QRegister.block_disjoint_of_le 0 k k m (by omega) le_rfl (by omega)
  have hU_mul : U_sys.1ᴴ * U_sys.1 = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact U_sys.2.1
  have hU_mul' : U_sys.1 * U_sys.1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact U_sys.2.2
  have heig_fwd {E' : ℝ} {φ : Fin (2 ^ k) → ℂ}
      (he : H *ᵥ φ = (E' : ℂ) • φ ∧ electronSectorProjector k η *ᵥ φ = φ ∧ φ ≠ 0) :
      (U_sys.1 * H * U_sys.1ᴴ) *ᵥ (U_sys.1 *ᵥ φ) = (E' : ℂ) • (U_sys.1 *ᵥ φ) ∧
        electronSectorProjector k η *ᵥ (U_sys.1 *ᵥ φ) = U_sys.1 *ᵥ φ ∧ U_sys.1 *ᵥ φ ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · calc (U_sys.1 * H * U_sys.1ᴴ) *ᵥ (U_sys.1 *ᵥ φ)
          = U_sys.1 *ᵥ (H *ᵥ ((U_sys.1ᴴ * U_sys.1) *ᵥ φ)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (E' : ℂ) • (U_sys.1 *ᵥ φ) := by
            rw [hU_mul, Matrix.one_mulVec, he.1, Matrix.mulVec_smul]
    · calc electronSectorProjector k η *ᵥ (U_sys.1 *ᵥ φ)
          = (U_sys.1 * electronSectorProjector k η * U_sys.1ᴴ) *ᵥ (U_sys.1 *ᵥ φ) := by
            rw [hsec]
        _ = U_sys.1 *ᵥ (electronSectorProjector k η *ᵥ ((U_sys.1ᴴ * U_sys.1) *ᵥ φ)) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U_sys.1 *ᵥ φ := by
            rw [hU_mul, Matrix.one_mulVec, he.2.1]
    · intro hz
      apply he.2.2
      calc φ = (U_sys.1ᴴ * U_sys.1) *ᵥ φ := by
            rw [hU_mul, Matrix.one_mulVec]
        _ = U_sys.1ᴴ *ᵥ (U_sys.1 *ᵥ φ) := (Matrix.mulVec_mulVec φ U_sys.1ᴴ U_sys.1).symm
        _ = 0 := by
            rw [hz, Matrix.mulVec_zero]
  have heig_bwd {E' : ℝ} {φ' : Fin (2 ^ k) → ℂ}
      (he : (U_sys.1 * H * U_sys.1ᴴ) *ᵥ φ' = (E' : ℂ) • φ' ∧
        electronSectorProjector k η *ᵥ φ' = φ' ∧ φ' ≠ 0) :
      H *ᵥ (U_sys.1ᴴ *ᵥ φ') = (E' : ℂ) • (U_sys.1ᴴ *ᵥ φ') ∧
        electronSectorProjector k η *ᵥ (U_sys.1ᴴ *ᵥ φ') = U_sys.1ᴴ *ᵥ φ' ∧
          U_sys.1ᴴ *ᵥ φ' ≠ 0 := by
    refine ⟨?_, ?_, ?_⟩
    · calc H *ᵥ (U_sys.1ᴴ *ᵥ φ')
          = (U_sys.1ᴴ * U_sys.1) *ᵥ (H *ᵥ (U_sys.1ᴴ *ᵥ φ')) := by
            rw [hU_mul, Matrix.one_mulVec]
        _ = U_sys.1ᴴ *ᵥ ((U_sys.1 * H * U_sys.1ᴴ) *ᵥ φ') := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = (E' : ℂ) • (U_sys.1ᴴ *ᵥ φ') := by
            rw [he.1, Matrix.mulVec_smul]
    · have hsec_inv : U_sys.1ᴴ * electronSectorProjector k η * U_sys.1 =
          electronSectorProjector k η := by
        calc U_sys.1ᴴ * electronSectorProjector k η * U_sys.1
            = U_sys.1ᴴ * (U_sys.1 * electronSectorProjector k η * U_sys.1ᴴ) * U_sys.1 := by
              rw [hsec]
          _ = (U_sys.1ᴴ * U_sys.1) * electronSectorProjector k η * (U_sys.1ᴴ * U_sys.1) := by
              simp only [Matrix.mul_assoc]
          _ = electronSectorProjector k η := by
              rw [hU_mul, one_mul, mul_one]
      calc electronSectorProjector k η *ᵥ (U_sys.1ᴴ *ᵥ φ')
          = (U_sys.1ᴴ * electronSectorProjector k η * U_sys.1) *ᵥ (U_sys.1ᴴ *ᵥ φ') := by
            rw [hsec_inv]
        _ = U_sys.1ᴴ *ᵥ (electronSectorProjector k η *ᵥ ((U_sys.1 * U_sys.1ᴴ) *ᵥ φ')) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U_sys.1ᴴ *ᵥ φ' := by
            rw [hU_mul', Matrix.one_mulVec, he.2.1]
    · intro hz
      apply he.2.2
      calc φ' = (U_sys.1 * U_sys.1ᴴ) *ᵥ φ' := by
            rw [hU_mul', Matrix.one_mulVec]
        _ = U_sys.1 *ᵥ (U_sys.1ᴴ *ᵥ φ') := (Matrix.mulVec_mulVec φ' U_sys.1 U_sys.1ᴴ).symm
        _ = 0 := by
            rw [hz, Matrix.mulVec_zero]
  have hT_blk : ∀ (E' : ℝ) (φ' : Fin (2 ^ k) → ℂ),
      ((U_sys.1 * H * U_sys.1ᴴ) *ᵥ φ' = (E' : ℂ) • φ' ∧
        electronSectorProjector k η *ᵥ φ' = φ' ∧ φ' ≠ 0) → T ≤ E' + Δ :=
    fun E' φ' he' ↦ hT E' (U_sys.1ᴴ *ᵥ φ') (heig_bwd he')
  have hnorm_fwd : ∑ i, Complex.normSq ((U_sys.1 *ᵥ ψ) i) = 1 := by
    let v : EuclideanSpace ℂ (Fin (2 ^ k)) := WithLp.toLp 2 ψ
    let u : EuclideanSpace ℂ (Fin (2 ^ k)) := WithLp.toLp 2 (U_sys.1 *ᵥ ψ)
    have h1 : ∑ i, Complex.normSq ((U_sys.1 *ᵥ ψ) i) = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [u, Complex.normSq_eq_norm_sq]
    have h2 : ∑ i, Complex.normSq (ψ i) = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, Complex.normSq_eq_norm_sq]
    have hu_sq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hdot : star (U_sys.1 *ᵥ ψ) ⬝ᵥ (U_sys.1 *ᵥ ψ) = star ψ ⬝ᵥ ψ := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          hU_mul, Matrix.vecMul_one]
      have hre := congrArg Complex.re hdot
      have hsum_eq : ∀ w : Fin (2 ^ k) → ℂ,
          (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := fun w ↦ by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
          Complex.normSq_eq_norm_sq]
      rwa [hsum_eq, hsum_eq] at hre
    rw [h1, hu_sq, ← h2, hnorm]
  have hinit_fwd : (sys.embedUnitary U_sys).1 *ᵥ sys.tensorState ψ (Pi.single 0 1) =
      sys.tensorState (U_sys.1 *ᵥ ψ) (Pi.single 0 1) :=
    sys.embedMatrix_mulVec_tensorState U_sys.1 ψ (Pi.single 0 1)
  let u_blk := W_blk.1 *ᵥ sys.tensorState (U_sys.1 *ᵥ ψ) (Pi.single 0 1)
  have hprob_eq (a : Fin (2 ^ m)) :
      anc.basisOutcomeProbability a
        (((sys.embedUnitary U_sys⁻¹ * W_blk * sys.embedUnitary U_sys).1) *ᵥ
          sys.tensorState ψ (Pi.single 0 1)) =
      anc.basisOutcomeProbability a u_blk := by
    have hvec : ((sys.embedUnitary U_sys⁻¹ * W_blk * sys.embedUnitary U_sys).1) *ᵥ
        sys.tensorState ψ (Pi.single 0 1) =
        (sys.embedUnitary U_sys⁻¹).1 *ᵥ u_blk := by
      simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, hinit_fwd, u_blk]
    rw [hvec]
    unfold QRegister.basisOutcomeProbability
    have hcomm : anc.basisOutcomeProjector a * (sys.embedUnitary U_sys⁻¹).1 =
        (sys.embedUnitary U_sys⁻¹).1 * anc.basisOutcomeProjector a :=
      (sys.embedMatrix_comm_of_disjoint anc hdisj (U_sys⁻¹).1 (compProj a)).symm
    rw [Matrix.mulVec_mulVec, hcomm, ← Matrix.mulVec_mulVec]
    let w := anc.basisOutcomeProjector a *ᵥ u_blk
    let V := sys.embedUnitary U_sys⁻¹
    have hV_mul : V.1ᴴ * V.1 = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact V.2.1
    have hdot : star (V.1 *ᵥ w) ⬝ᵥ (V.1 *ᵥ w) = star w ⬝ᵥ w := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        hV_mul, Matrix.vecMul_one]
    have hre := congrArg Complex.re hdot
    have hsum_normSq : ∀ z : Fin (2 ^ (k + m)) → ℂ,
        ∑ g, Complex.normSq (z g) = (star z ⬝ᵥ z).re := fun z ↦ by
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
    rw [hsum_normSq, hsum_normSq, hre]
  have hgoal := hblk T hT_blk E (U_sys.1 *ᵥ ψ) (heig_fwd hEigen) hnorm_fwd
  dsimp only at hgoal ⊢
  have hsum_eq :
      (∑ a : Fin (2 ^ m),
        anc.basisOutcomeProbability a
          (((sys.embedUnitary U_sys⁻¹ * W_blk * sys.embedUnitary U_sys).1) *ᵥ
            sys.tensorState ψ (Pi.single 0 1)) *
          (min (estimate a) T - min E T) ^ 2) =
      ∑ a : Fin (2 ^ m),
        anc.basisOutcomeProbability a u_blk * (min (estimate a) T - min E T) ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by
      rw [hprob_eq a]
  exact hsum_eq.le.trans hgoal


theorem measuresLowEnergiesTS_embed_block {k m_act m_scr : ℕ}
    (H : Operator (2 ^ k)) (η : ℕ) (Δ ε : ℝ)
    (estimate₀ : Fin (2 ^ m_act) → ℝ)
    (U_act : Unitary (2 ^ (k + m_act)))
    (hest : MeasuresLowEnergiesTS H η Δ ε estimate₀ U_act) :
    let sub_act : QRegister m_act (m_act + m_scr) := .block 0 m_act (by omega)
    MeasuresLowEnergiesTS H η Δ ε (fun a ↦ estimate₀ (sub_act.extractIndex a))
      ((QRegister.block 0 (k + m_act)
          (by omega : 0 + (k + m_act) ≤ k + (m_act + m_scr))).embedUnitary U_act) := by
  intro sub_act T hT E ψ hEigen hnorm
  let rAct_loc : QRegister (k + m_act) (k + (m_act + m_scr)) := .block 0 (k + m_act) (by omega)
  have hbase := hest T hT E ψ hEigen hnorm
  let sys_act : QRegister k (k + m_act) := .block 0 k (by omega)
  let anc_act : QRegister m_act (k + m_act) := .block k m_act le_rfl
  let sys_big : QRegister k (k + (m_act + m_scr)) := .block 0 k (by omega)
  let anc_big : QRegister (m_act + m_scr) (k + (m_act + m_scr)) := .block k (m_act + m_scr) le_rfl
  let out_act := U_act.1 *ᵥ sys_act.tensorState ψ (Pi.single 0 1)
  let out_big := (rAct_loc.embedUnitary U_act).1 *ᵥ sys_big.tensorState ψ (Pi.single 0 1)
  have htensor : sys_big.tensorState ψ (Pi.single 0 1) =
      rAct_loc.tensorState (sys_act.tensorState ψ (Pi.single 0 1)) (Pi.single 0 1) := by
    funext g
    have hextr : sys_big.extractIndex g = sys_act.extractIndex (rAct_loc.extractIndex g) := by
      rw [← QRegister.extractIndex_compose]
      congr 1
      ext i
      simp [sys_big, rAct_loc, sys_act]
    have henv : ((sys_big.basisSplitEquiv g).2 = 0) ↔
        ((sys_act.basisSplitEquiv (rAct_loc.extractIndex g)).2 = 0 ∧
          (rAct_loc.basisSplitEquiv g).2 = 0) := by
      constructor
      · intro h
        have hbits : ∀ w : Wire (k + (m_act + m_scr)), k ≤ w.val →
            basisBits (k + (m_act + m_scr)) g w = 0 := by
          intro w hw
          have hnotin : w ∉ Set.range sys_big.wires := by
            rintro ⟨i, hi⟩
            have hval := congrArg Fin.val hi
            simp [sys_big] at hval
            omega
          exact congrFun h ⟨w, hnotin⟩
        refine ⟨?_, ?_⟩
        · funext ⟨w, hw⟩
          have hwk : k ≤ w.val := by
            by_contra hlt
            exact hw ⟨⟨w.val, Nat.lt_of_not_ge hlt⟩, by
              ext
              simp [sys_act]⟩
          simp only [QRegister.basisSplitEquiv_apply_snd, QRegister.basisBits_extractIndex,
            Pi.zero_apply]
          exact hbits (rAct_loc w) (by
            simp [rAct_loc]
            omega)
        · funext ⟨w, hw⟩
          have hwm : k ≤ w.val := by
            by_contra hlt
            exact hw ⟨⟨w.val, by omega⟩, by
              ext
              simp [rAct_loc]⟩
          exact hbits w hwm
      · rintro ⟨h₁, h₂⟩
        funext ⟨w, hw⟩
        have hwk : k ≤ w.val := by
          by_contra hlt
          exact hw ⟨⟨w.val, Nat.lt_of_not_ge hlt⟩, by
            ext
            simp [sys_big]⟩
        by_cases hlt : w.val < k + m_act
        · let w' : Wire (k + m_act) := ⟨w.val, hlt⟩
          have hw' : w' ∉ Set.range sys_act.wires := by
            rintro ⟨i, hi⟩
            have hval := congrArg Fin.val hi
            simp [sys_act, w'] at hval
            omega
          have hbit := congrFun h₁ ⟨w', hw'⟩
          simp only [QRegister.basisSplitEquiv_apply_snd, QRegister.basisBits_extractIndex,
            Pi.zero_apply] at hbit
          have hrw : rAct_loc w' = w := by
            ext
            simp [rAct_loc, w']
          rwa [hrw] at hbit
        · have hw₂ : w ∉ Set.range rAct_loc.wires := by
            rintro ⟨i, hi⟩
            have hval := congrArg Fin.val hi
            simp [rAct_loc] at hval
            omega
          exact congrFun h₂ ⟨w, hw₂⟩
    dsimp [QRegister.tensorState]
    rw [hextr]
    by_cases h : (sys_big.basisSplitEquiv g).2 = 0
    · obtain ⟨h₁, h₂⟩ := henv.mp h
      simp [h, h₁, h₂]
    · have hnot := mt henv.mpr h
      rcases not_and_or.mp hnot with h₁ | h₂
      · simp [Pi.single_apply, h, h₁]
      · simp [Pi.single_apply, h, h₂]
  have hout : out_big = rAct_loc.tensorState out_act (Pi.single 0 1) := by
    dsimp [out_big, out_act]
    rw [htensor, rAct_loc.embedMatrix_mulVec_tensorState]
  let f : Fin (2 ^ m_act) → ℝ := fun a₀ ↦ (min (estimate₀ a₀) T - min E T) ^ 2
  suffices hsum_eq :
      (∑ a : Fin (2 ^ (m_act + m_scr)),
        anc_big.basisOutcomeProbability a out_big * f (sub_act.extractIndex a)) =
      ∑ a₀ : Fin (2 ^ m_act), anc_act.basisOutcomeProbability a₀ out_act * f a₀ by
    exact hsum_eq.le.trans hbase
  rw [weighted_sum_basisOutcomeProbability_ts anc_big out_big (fun a ↦ f (sub_act.extractIndex a)),
    weighted_sum_basisOutcomeProbability_ts anc_act out_act f, hout]
  have hextr_anc (g : Fin (2 ^ (k + (m_act + m_scr)))) :
      sub_act.extractIndex (anc_big.extractIndex g) =
        anc_act.extractIndex (rAct_loc.extractIndex g) := by
    rw [← QRegister.extractIndex_compose, ← QRegister.extractIndex_compose]
    congr 1
    ext i
    simp [anc_big, sub_act, rAct_loc, anc_act]
  simp_rw [hextr_anc]
  let term : Fin (2 ^ (k + (m_act + m_scr))) → ℝ := fun g ↦
    Complex.normSq (rAct_loc.tensorState out_act (Pi.single 0 1) g) *
      f (anc_act.extractIndex (rAct_loc.extractIndex g))
  change ∑ g, term g = _
  rw [← rAct_loc.basisSplitEquiv.symm.sum_comp term, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g₀ _
  rw [Finset.sum_eq_single (0 : rAct_loc.Environment → ZMod 2)]
  · have hg₀ : rAct_loc.extractIndex (rAct_loc.basisSplitEquiv.symm (g₀, 0)) = g₀ := by
      rw [← QRegister.basisSplitEquiv_apply_fst, Equiv.apply_symm_apply]
    simp [term, QRegister.tensorState, hg₀]
  · intro e _ he
    simp [term, QRegister.tensorState, Pi.single_apply, he]
  · simp

/-! ## Li spectral facts transported through `fswapUninterleave 76` -/

/-- The fermionic swap network of the Li system register. -/
noncomputable abbrev liU : Unitary (2 ^ (2 * 76)) := (fswapUninterleave 76).eval

theorem liU_mul : liU.1ᴴ * liU.1 = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact liU.2.1

theorem liU_mul' : liU.1 * liU.1ᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact liU.2.2

theorem liHBlocked_eq : liHBlocked = liU.1 * thcHamiltonian liDfthc * liU.1ᴴ := rfl

theorem liU_sector :
    liU.1 * electronSectorProjector (2 * 76) 113 * liU.1ᴴ = electronSectorProjector (2 * 76) 113 :=
  fswapUninterleave_conj_electronSectorProjector 76 113

theorem liEig_fwd {E : ℝ} {φ : Fin (2 ^ (2 * 76)) → ℂ}
    (he : thcHamiltonian liDfthc *ᵥ φ = (E : ℂ) • φ ∧
      electronSectorProjector (2 * 76) 113 *ᵥ φ = φ ∧ φ ≠ 0) :
    liHBlocked *ᵥ (liU.1 *ᵥ φ) = (E : ℂ) • (liU.1 *ᵥ φ) ∧
      electronSectorProjector (2 * 76) 113 *ᵥ (liU.1 *ᵥ φ) = liU.1 *ᵥ φ ∧ liU.1 *ᵥ φ ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · calc liHBlocked *ᵥ (liU.1 *ᵥ φ)
        = liU.1 *ᵥ (thcHamiltonian liDfthc *ᵥ ((liU.1ᴴ * liU.1) *ᵥ φ)) := by
          rw [liHBlocked_eq]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = (E : ℂ) • (liU.1 *ᵥ φ) := by
          rw [liU_mul, Matrix.one_mulVec, he.1, Matrix.mulVec_smul]
  · calc electronSectorProjector (2 * 76) 113 *ᵥ (liU.1 *ᵥ φ)
        = (liU.1 * electronSectorProjector (2 * 76) 113 * liU.1ᴴ) *ᵥ (liU.1 *ᵥ φ) := by
          rw [liU_sector]
      _ = liU.1 *ᵥ (electronSectorProjector (2 * 76) 113 *ᵥ ((liU.1ᴴ * liU.1) *ᵥ φ)) := by
          simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = liU.1 *ᵥ φ := by
          rw [liU_mul, Matrix.one_mulVec, he.2.1]
  · intro hz
    apply he.2.2
    calc φ = (liU.1ᴴ * liU.1) *ᵥ φ := by rw [liU_mul, Matrix.one_mulVec]
      _ = liU.1ᴴ *ᵥ (liU.1 *ᵥ φ) := (Matrix.mulVec_mulVec φ liU.1ᴴ liU.1).symm
      _ = 0 := by rw [hz, Matrix.mulVec_zero]

theorem liEig_bwd {E : ℝ} {φ : Fin (2 ^ (2 * 76)) → ℂ}
    (h1 : liHBlocked *ᵥ φ = (E : ℂ) • φ) :
    thcHamiltonian liDfthc *ᵥ (liU.1ᴴ *ᵥ φ) = (E : ℂ) • (liU.1ᴴ *ᵥ φ) := by
  calc thcHamiltonian liDfthc *ᵥ (liU.1ᴴ *ᵥ φ)
      = (liU.1ᴴ * liU.1) *ᵥ (thcHamiltonian liDfthc *ᵥ (liU.1ᴴ *ᵥ φ)) := by
        rw [liU_mul, Matrix.one_mulVec]
    _ = liU.1ᴴ *ᵥ (liHBlocked *ᵥ φ) := by
        rw [liHBlocked_eq]; simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (E : ℂ) • (liU.1ᴴ *ᵥ φ) := by rw [h1, Matrix.mulVec_smul]

theorem liUH_ne {φ : Fin (2 ^ (2 * 76)) → ℂ} (hne : φ ≠ 0) : liU.1ᴴ *ᵥ φ ≠ 0 := by
  intro hz
  apply hne
  calc φ = (liU.1 * liU.1ᴴ) *ᵥ φ := by rw [liU_mul', Matrix.one_mulVec]
    _ = liU.1 *ᵥ (liU.1ᴴ *ᵥ φ) := (Matrix.mulVec_mulVec φ liU.1 liU.1ᴴ).symm
    _ = 0 := by rw [hz, Matrix.mulVec_zero]

theorem sum_normSq_eq_re_dot {k : ℕ} (z : Fin (2 ^ k) → ℂ) :
    ∑ g, Complex.normSq (z g) = (star z ⬝ᵥ z).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem liUH_normSq (φ : Fin (2 ^ (2 * 76)) → ℂ) :
    ∑ i, Complex.normSq ((liU.1ᴴ *ᵥ φ) i) = ∑ i, Complex.normSq (φ i) := by
  have hdot : star (liU.1ᴴ *ᵥ φ) ⬝ᵥ (liU.1ᴴ *ᵥ φ) = star φ ⬝ᵥ φ := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.conjTranspose_conjTranspose, liU_mul', Matrix.vecMul_one]
  rw [sum_normSq_eq_re_dot, sum_normSq_eq_re_dot, hdot]

theorem liHBlocked_quad (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    star ψ ⬝ᵥ (liHBlocked *ᵥ ψ) =
      star (liU.1ᴴ *ᵥ ψ) ⬝ᵥ (thcHamiltonian liDfthc *ᵥ (liU.1ᴴ *ᵥ ψ)) := by
  rw [liHBlocked_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]

theorem liHBlocked_upper (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    (star ψ ⬝ᵥ (liHBlocked *ᵥ ψ)).re ≤ liUpperBound * ∑ i, Complex.normSq (ψ i) := by
  rw [liHBlocked_quad, ← liUH_normSq ψ]
  exact thcHamiltonian_liDfthc_quadForm_re_le _

theorem liHBlocked_elb (E : ℝ) (ψ : Fin (2 ^ (2 * 76)) → ℂ) (h1 : liHBlocked *ᵥ ψ = (E : ℂ) • ψ)
    (_h2 : electronSectorProjector (2 * 76) 113 *ᵥ ψ = ψ)
    (hn : ∑ i, Complex.normSq (ψ i) = 1) : liLowerBound ≤ E := by
  have hne : ψ ≠ 0 := by
    rintro rfl
    simp at hn
  exact (thcHamiltonian_liDfthc_eigenvalue_mem_Icc E _ (liEig_bwd h1) (liUH_ne hne)).1

theorem liHBlocked_refVar : MultiGearQPE.P450RefVarBound liHBlocked eLi := by
  intro T hT
  have h := QC14.RouteA.li_refVarBound_dec T fun E' φ he ↦ hT E' (liU.1 *ᵥ φ) (liEig_fwd he)
  have h' := eRef_Li_le
  linarith

theorem liLambda_ge : (21 / 2 : ℝ) ≤ liLambda := by
  unfold liLambda QC14.E8.LiData.lamOuter
  norm_num

theorem measuresLowEnergiesTS_li_of_liHBlocked {m : ℕ} {Δ ε : ℝ}
    {estimate : Fin (2 ^ m) → ℝ}
    (W_blk : Unitary (2 ^ (2 * 76 + m)))
    (hblk : MeasuresLowEnergiesTS liHBlocked 113 Δ ε estimate W_blk) :
    let sys : QRegister (2 * 76) (2 * 76 + m) := .block 0 (2 * 76) (by omega)
    MeasuresLowEnergiesTS (thcHamiltonian liDfthc) 113 Δ ε estimate
      (sys.embedUnitary liU⁻¹ * W_blk * sys.embedUnitary liU) :=
  measuresLowEnergiesTS_of_unitary_conj (thcHamiltonian liDfthc) 113 Δ ε estimate
    liU liU_sector W_blk hblk

/-! ## Transfer hypothesis instance -/

theorem liEstTransferHyp (sRem : ℕ) :
    TailShiftEstTransferHyp liHBlocked (thcHamiltonian liDfthc) liU liLowerBound liLambda
      10 19 5 14 68095 sRem liMainUB threeGearWin_Li_11_8.base.uIdeal dhLi eLi gLi kpLi
      (p450TailShiftEst liLowerBound liLambda 10 19 5 14 sRem) := by
  intro ζ hζ wBlk δWUb hδWUb0 hVbox hGap hgH11 hδH0 hBud hPert
  have hBlk : MeasuresLowEnergiesTS liHBlocked 113 0.1 0.001
      (p450TwoGearEst liLowerBound liLambda 10 19) wBlk :=
    capped_perturbed_measuresLowEnergiesAt_box_tg 10 19 68095 liHBlocked liLambda_ge
      liHBlocked_upper liHBlocked_elb (liUpperBound_le_nonAliasing le_rfl) liMainHeff
      exactPhaseGrad11RayUnitary threeGearWin_Li_11_8.base.uIdeal ζ hζ liMainUB wBlk hVbox
      liMainHeff_isHermitian hδH0 liMainHeff_agree liMainUB_sos
      threeGearWin_Li_11_8.base.ideal_mulVec_zero hPert liHBlocked_refVar hδWUb0 hGap hgH11 hBud
  exact measuresLowEnergiesTS_embed_block
    (m_scr := scrAncillas 17 0 (combARem 10 19 5 14) (midRemWidth 19 14) sRem)
    (thcHamiltonian liDfthc) 113 0.1 0.001
    (p450TwoGearEst liLowerBound liLambda 10 19) _ (measuresLowEnergiesTS_li_of_liHBlocked wBlk hBlk)

end QC14.RouteA.Top

end
