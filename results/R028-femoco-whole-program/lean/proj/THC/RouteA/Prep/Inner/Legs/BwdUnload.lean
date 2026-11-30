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

public import THC.RouteA.Prep.Inner.Legs.RouteKet

/-!
# Li inner PREP, phase 5: the measured unload inside a live row bank

The CZ grid between a column bank compute and erase multiplies a row-bank context by the grid
phase (`liGrid_stepU`, any predicate). The X-measured unload of the 14 payload wires followed by
the outcome phase leaf maps the loaded context back to the unloaded one (`liUnload_stepV`).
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

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3U (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

/-- Scratch and payload: the clean set of the unload contracts. -/
def liSet : Finset (Wire N) := rScrUb.image ∪ (liP14 rUB).image

/-- Clean predicate of `liSet`. -/
def liQS (β : BitAssignment N) : Prop := ∀ w ∈ liSet rUB rScrUb, β w = 0

theorem liPS_ctx :
    zeroProjOn (liSet rUB rScrUb) = ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1) (fun β ↦ β) :=
  liZeroProj_eq_ctx _

theorem liQS_Q (β : BitAssignment N) (hβ : liQS rUB rScrUb β) : liQ rScrUb β :=
  fun w hw ↦ hβ w (Finset.mem_union_left _ hw)

theorem liQS_pay (β : BitAssignment N) (hβ : liQS rUB rScrUb β) (k : Fin 14) :
    β (liP14 rUB k) = 0 :=
  hβ _ (Finset.mem_union_right _ ((QRegister.mem_image _ _).2 ⟨k, rfl⟩))

/-- The unload register is the payload. -/
theorem liUR_eq (k : Fin 14) : ((liLegMX rUB).compose liMid34Payload) k = liP14 rUB k := by
  rw [QRegister.compose_apply, liMX_apply, liP14_apply]
  apply liU_eq
  have hk : 6 + k.val < 25 := by have := k.isLt; omega
  simp only [liMid34Payload, QRegister.block_apply_val, hk, ↓reduceIte]
  omega

theorem liFc_supp : (liFc rUB).support ⊆ {liLegSpinW rUB} := by
  unfold liFc
  refine (Circuit.support_onRegister_subset _ _).trans ?_
  rw [QRegister.image_singleton]

theorem liFc_comm_kraus (m : Fin (2 ^ 14)) :
    liKraus 14 ((liLegMX rUB).compose liMid34Payload) m * (liFc rUB).eval.1 =
      (liFc rUB).eval.1 * liKraus 14 ((liLegMX rUB).compose liMid34Payload) m :=
  liKraus_comm (liFc rUB) 14 _ m fun i hi ↦ by
    have := Finset.mem_singleton.1 (liFc_supp rUB hi)
    rw [liUR_eq] at this
    exact liSpin_ne_P14 rUB i this.symm

theorem liPays_at (Pl : QRegister 797 N) (x : Fin 14 → ZMod 2) (γ : BitAssignment N)
    (j : Fin 14) :
    addPaysA Pl x (List.finRange 14) γ (Pl (ldPay j)) = γ (Pl (ldPay j)) + x j := by
  have hres := congrFun (liRes_addPaysA Pl x (List.finRange 14) γ) (ldPay j)
  unfold liRes at hres
  rw [hres, addPays_apply, ← Fin.sum_univ_def]
  simp only [liLdPay_inj]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]

theorem liBz_eq (b : Bool) : decide (bz b = 1) = b := by
  cases b <;> decide

end

/-! ## The grid step -/

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
theorem liClean_colRow (γ : BitAssignment N) (hγ : liQ rScrUb γ) :
    liColBank.clean (liColS (liLegS rScrUb h)) (liG1 rUB rScrUb h γ) := by
  unfold ClassBank.clean
  intro k hk
  rw [liColBank_shape.2.2.1] at hk
  show liG1 rUB rScrUb h γ (liLegS rScrUb h (k + 593)) = 0
  rw [liG1_off rUB rScrUb h γ _ (fun j hj ↦ liS_ne rScrUb h j (k + 593) (by omega) (by omega)
    (by omega))]
  exact liQ_S rScrUb h γ hγ _

include hDisj in
/-- The column bank, a CZ grid on the rails and the column erase multiply a live row-bank context
by the grid phase. -/
theorem liGrid_stepU (v : Var) (p : ℕ → ℕ → Bool) (Q : BitAssignment N → Prop)
    (φ : BitAssignment N → ℂ) (g : BitAssignment N → BitAssignment N)
    (hg : ∀ β, Q β → liQ rScrUb (g β)) :
    SubspaceStepU (Var := Var) (ClassBank.ctxOp Q φ fun β ↦ liG1 rUB rScrUb h (g β))
      (ClassBank.ctxOp Q (fun β ↦ XMeasCircuit.bitSign (gridF p (liRowRail (liLegS rScrUb h))
          (liColRail (liLegS rScrUb h)) 285 58
          (liColBank.out (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h))
            (liG1 rUB rScrUb h (g β)))) * φ β)
        fun β ↦ liG1 rUB rScrUb h (g β))
      (liLegGrid v rUB rScrUb h p) := by
  have hPc := liLegCol_placed rUB rScrUb h hDisj
  have hcl : ∀ β, Q β → liColBank.clean (liColS (liLegS rScrUb h)) (liG1 rUB rScrUb h (g β)) :=
    fun β hβ ↦ liClean_colRow rUB rScrUb h hDisj _ (hg β hβ)
  unfold liLegGrid liColEnc liColDec ClassBank.ctxOp
  refine Select.Prefix.SubspaceStepU.seq (ClassBank.encDyn_ctx liColBank _ _ liColBank_ok hPc Q
    (fun β ↦ liG1 rUB rScrUb h (g β)) φ hcl) ?_
  refine Select.Prefix.SubspaceStepU.seq (phase_ctx Q φ _ _ _ (czGridC_eval _ _ _ 285 58)) ?_
  exact ClassBank.decDyn_ctx v liColBank _ _ liColBank_ok hPc Q
    (fun β ↦ liG1 rUB rScrUb h (g β)) _ hcl

include hDisj in
theorem liGrid_supp (v : Var) (p : ℕ → ℕ → Bool) :
    (liLegGrid v rUB rScrUb h p).support ⊆ liAvoid (liLegSpinW rUB) := by
  have hb : ∀ k, liLegS rScrUb h k ≠ liLegSpinW rUB := liS_ne_spin rUB rScrUb h hDisj
  have hCA : ∀ i, liColA (liLegIdx rUB) i ≠ liLegSpinW rUB := fun i ↦ by
    unfold liColA
    exact liIdx_ne_spin rUB _
  unfold liLegGrid liColEnc liColDec
  simp only [DynamicCircuit.support_seq, DynamicCircuit.support_circuit, Finset.union_subset_iff]
  exact ⟨liSupp_encDyn_aux (Var := Var) (S := liColS (liLegS rScrUb h)) (b := liLegSpinW rUB)
      (hS := fun k ↦ hb _) liColBank _ hCA,
    liSupp_czGridC _ p _ _ (fun j ↦ hb _) (fun j ↦ hb _) 58 285,
    liSupp_decDyn_aux (Var := Var) (S := liColS (liLegS rScrUb h)) (b := liLegSpinW rUB)
      (hS := fun k ↦ hb _) v liColBank _ hCA⟩

theorem liGrid_storeFree (v : Var) (p : ℕ → ℕ → Bool) :
    StoreFree v (liLegGrid v rUB rScrUb h p) :=
  StoreFree.seq (StoreFree.encDyn v liColBank _ _)
    (StoreFree.seq (StoreFree.circuit v _) (StoreFree.decDyn v liColBank _ _))

include hDisj in
/-- The grid step behind the inverse half word. -/
theorem liGrid_stepV (v : Var) (p : ℕ → ℕ → Bool) (Q : BitAssignment N → Prop)
    (φ : BitAssignment N → ℂ) (g : BitAssignment N → BitAssignment N)
    (hg : ∀ β, Q β → liQ rScrUb (g β)) :
    StepV v ((liFc rUB).eval.1 * ClassBank.ctxOp Q φ fun β ↦ liG1 rUB rScrUb h (g β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp Q (fun β ↦ XMeasCircuit.bitSign
          (gridF p (liRowRail (liLegS rScrUb h)) (liColRail (liLegS rScrUb h)) 285 58
          (liColBank.out (liColA (liLegIdx rUB)) (liColS (liLegS rScrUb h))
            (liG1 rUB rScrUb h (g β)))) * φ β)
        fun β ↦ liG1 rUB rScrUb h (g β))
      (liLegGrid v rUB rScrUb h p) :=
  StepV.of_stepU (liGrid_storeFree rUB rScrUb h v p)
    (liStep_mul_left _ (liDisj_avoid _ (liGrid_supp rUB rScrUb h hDisj v p) _)
      (liGrid_stepU rUB rScrUb h hDisj v p Q φ g hg))

end

/-! ## The measured unload -/

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

/-- After the ideal load. -/
def liGi (β : BitAssignment N) : BitAssignment N :=
  addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β) (List.finRange 14) β

theorem liGi_pay (β : BitAssignment N) (hβ : liQS rUB rScrUb β) (j : Fin 14) :
    liGi rUB rScrUb h hDisj β (liP14 rUB j) = liWord rUB β j := by
  unfold liGi
  rw [← liPl_pay rUB rScrUb h hDisj j, liPays_at, liPl_pay, liQS_pay rUB rScrUb β hβ, zero_add]

theorem liGi_off (β : BitAssignment N) (q : Wire N) (hq : ∀ k, liP14 rUB k ≠ q) :
    liGi rUB rScrUb h hDisj β q = β q := by
  unfold liGi
  exact addPaysA_off _ _ q (fun k ↦ by rw [liPl_pay]; exact hq k) _ β

theorem liRow_Gi (β : BitAssignment N) :
    liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β) =
      addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β) (List.finRange 14)
        (liG1 rUB rScrUb h β) := by
  unfold liG1 liGi
  exact addPaysA_out _ liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h)
    (fun k j _ ↦ liS_ne_pay rUB rScrUb h hDisj k j)
    (fun k i ↦ liIdx_ne_pay rUB rScrUb h hDisj _ k) _ _ _

theorem liZero_rowGi (β : BitAssignment N) (hβ : liQS rUB rScrUb β) :
    liZero 14 ((liLegMX rUB).compose liMid34Payload) (liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β)) =
      liG1 rUB rScrUb h β := by
  funext q
  rw [liZero_apply]
  by_cases hq : ∃ i, ((liLegMX rUB).compose liMid34Payload) i = q
  · obtain ⟨i, rfl⟩ := hq
    rw [if_pos ⟨i, rfl⟩, liUR_eq]
    unfold liG1
    rw [ClassBank.out_off liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h) _ _ (fun k _ ↦ by
      rw [← liPl_pay rUB rScrUb h hDisj]; exact liS_ne_pay rUB rScrUb h hDisj i k)]
    exact (liQS_pay rUB rScrUb β hβ i).symm
  · rw [if_neg hq, liRow_Gi]
    exact addPaysA_off _ _ q (fun k e ↦ hq ⟨k, by rw [liUR_eq, ← liPl_pay rUB rScrUb h hDisj]; exact e⟩) _ _

theorem liChar_rowGi (β : BitAssignment N) (hβ : liQS rUB rScrUb β) (m : Fin (2 ^ 14)) :
    liChar 14 ((liLegMX rUB).compose liMid34Payload) m
        (liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β)) =
      parityPhaseTable 14 liInnerFlatP m
        ((basisBits 15).symm fun i ↦ β (liLegIdx rUB i)).val := by
  unfold liChar
  refine liPPT_congr 14 _ _ m 0 _ fun j ↦ ?_
  rw [liUR_eq]
  unfold liG1
  rw [ClassBank.out_off liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h) _ _ (fun k _ ↦ by
      rw [← liPl_pay rUB rScrUb h hDisj]; exact liS_ne_pay rUB rScrUb h hDisj j k),
    liGi_pay rUB rScrUb h hDisj β hβ, liWord, liBz_eq, liRowA_addrNum, liColA_addrNum]
  generalize ((basisBits 15).symm fun i ↦ β (liLegIdx rUB i)) = J
  have hJ : J.val < 32768 := J.isLt
  rw [liF_class _ _ _ (by omega) (by omega), ← liInnerFlatP_eq_liF]

theorem liMul_ctx_smul (M : Operator (2 ^ N)) (Q : BitAssignment N → Prop) (c : ℂ)
    (G : BitAssignment N → BitAssignment N) :
    c • (M * ClassBank.ctxOp Q (fun _ ↦ 1) G) = M * ClassBank.ctxOp Q (fun _ ↦ c) G := by
  rw [liCtx_const Q c G, Matrix.mul_smul]

theorem liSign_sq (b : Bool) :
    (if b then (-1 : ℂ) else 1) * (if b then (-1 : ℂ) else 1) = 1 := by
  cases b <;> norm_num

include hDisj in
/-- Outcome `m` of the unload: the Kraus operator and the phase leaf. -/
theorem liUnload_branch (v : Var) (m : Fin (2 ^ 14)) :
    StepV v (liKraus 14 ((liLegMX rUB).compose liMid34Payload) m *
        ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
          fun β ↦ liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β)))
      (sqrtHalf ^ 14 • ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
          fun β ↦ liG1 rUB rScrUb h β))
      (liLegGrid v rUB rScrUb h (liLeafP m)) := by
  have hst := liGrid_stepV rUB rScrUb h hDisj v (liLeafP m) (liQS rUB rScrUb)
    (fun β ↦ sqrtHalf ^ 14 *
      (if parityPhaseTable 14 liInnerFlatP m ((basisBits 15).symm fun i ↦ β (liLegIdx rUB i)).val
        then (-1 : ℂ) else 1)) (fun β ↦ β) (fun β hβ ↦ liQS_Q rUB rScrUb β hβ)
  refine StepV.congr ?_ ?_ hst
  · rw [← Matrix.mul_assoc, liFc_comm_kraus, Matrix.mul_assoc]
    congr 1
    unfold ClassBank.ctxOp
    rw [mul_ketMapOp]
    refine ketMapOp_congr fun β hβ ↦ ?_
    rw [Matrix.mulVec_smul, liKraus_ket, one_smul, liZero_rowGi rUB rScrUb h hDisj β hβ,
      liChar_rowGi rUB rScrUb h hDisj β hβ m]
  · refine Eq.trans ?_ (liMul_ctx_smul _ _ _ _).symm
    refine congrArg ((liFc rUB).eval.1 * ·) ?_
    unfold ClassBank.ctxOp
    refine ketMapOp_congr fun β hβ ↦ ?_
    refine congrArg (· • XMeasCircuit.ket (liG1 rUB rScrUb h β)) ?_
    have hL := leaf_phase (liLegIdx rUB) (liLegScr rScrUb h) (by omega)
      (liLegIdx_scr_disj rUB rScrUb h hDisj) m β
    have hJ : ((basisBits 15).symm fun i ↦ β (liLegIdx rUB i)).val < 32768 :=
      ((basisBits 15).symm fun i ↦ β (liLegIdx rUB i)).isLt
    simp only [hJ, true_and, mul_one] at hL
    change XMeasCircuit.bitSign (gridF (liLeafP m) (liRowRail (liLegS rScrUb h))
      (liColRail (liLegS rScrUb h)) 285 58 (liColBank.out (liColA (liLegIdx rUB))
        (liColS (liLegS rScrUb h)) (liRowBank.out (liRowA (liLegIdx rUB)) (liLegS rScrUb h) β))) =
      _ at hL
    show XMeasCircuit.bitSign (gridF (liLeafP m) (liRowRail (liLegS rScrUb h))
      (liColRail (liLegS rScrUb h)) 285 58 (liColBank.out (liColA (liLegIdx rUB))
        (liColS (liLegS rScrUb h)) (liRowBank.out (liRowA (liLegIdx rUB)) (liLegS rScrUb h) β))) *
      _ = _
    rw [hL, mul_left_comm, liSign_sq, mul_one]

include hDisj in
/-- The measured unload maps the loaded row-bank context to the unloaded one. -/
theorem liUnload_stepV (v : Var) :
    StepV v ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h (liGi rUB rScrUb h hDisj β))
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
        fun β ↦ liG1 rUB rScrUb h β)
      (liLegUnload v rUB rScrUb h) :=
  StepV.mxr 14 _ _ _ _ fun m ↦ liUnload_branch rUB rScrUb h hDisj v m

end

end QC14.RouteA.Prep.Inner
