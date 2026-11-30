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

public import THC.RouteA.Prep.Inner.Legs.WpStep
public import THC.RouteA.Prep.Inner.Legs.Fwd
public import THC.RouteA.Prep.Inner.DistKet
public import THC.RouteA.Prep.Inner.RouteClean
public import THC.RouteA.Select.BellCommute

/-!
# Li inner PREP, phase 5: helpers for the measured legs

Supports of the CZ grid, commutation of the unload Kraus operators with a disjoint circuit,
the basis action of the embedded mid swap (`liSwN`) and its commutation with the row bank, and
the clean projector of the unload contracts as a context operator.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias (ctrlHHalf)
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU ketMapOp_congr ketMapOp_mulVec_ket mul_ketMapOp)
open QC14.RouteA.Select (mMidUB nUB rMidUB asymMidMux liSpinCancelUBMux)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3R (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Supports -/

section
variable {n : ℕ} (b : Wire n)

theorem liSupp_czIf (p : Bool) (a c : Wire n) (ha : a ≠ b) (hc : c ≠ b) :
    (czIf p a c).support ⊆ liAvoid b := by
  unfold czIf
  split_ifs <;> simp [SelectSwapQROM.czCircuit, Circuit.support_cnot, Circuit.support_single,
    Circuit.H, Finset.insert_subset_iff, liAvoid_mem, ha, hc]

theorem liSupp_czRowC (p : ℕ → Bool) (a : Wire n) (c : ℕ → Wire n) (ha : a ≠ b)
    (hc : ∀ j, c j ≠ b) : ∀ C, (czRowC p a c C).support ⊆ liAvoid b
  | 0 => by simp [czRowC]
  | C + 1 => by
    simp only [czRowC, Circuit.support_seq, Finset.union_subset_iff]
    exact ⟨liSupp_czRowC p a c ha hc C, liSupp_czIf b _ _ _ ha (hc C)⟩

theorem liSupp_czGridC (p : ℕ → ℕ → Bool) (a c : ℕ → Wire n) (ha : ∀ j, a j ≠ b)
    (hc : ∀ j, c j ≠ b) (C : ℕ) : ∀ R, (czGridC p a c C R).support ⊆ liAvoid b
  | 0 => by simp [czGridC]
  | R + 1 => by
    simp only [czGridC, Circuit.support_seq, Finset.union_subset_iff]
    exact ⟨liSupp_czGridC p a c ha hc C R, liSupp_czRowC b _ _ _ (ha R) hc C⟩

end

/-! ## Kraus operators against a disjoint circuit -/

section
variable {N : ℕ}

theorem liCirc_comm_single (g : PrimitiveGate 1) (w : Wire N) (c : Circuit N)
    (hw : w ∉ c.support) :
    (Circuit.single g w).eval.1 * c.eval.1 = c.eval.1 * (Circuit.single g w).eval.1 := by
  have h := congrArg Subtype.val (Select.circuit_eval_comm_of_disjoint (Circuit.single g w) c
    (by rw [Circuit.support_single]; exact Finset.disjoint_singleton_left.2 hw))
  simpa only [Submonoid.coe_mul] using h

theorem liProj_comm (w : Wire N) (m : Fin (2 ^ 1)) (c : Circuit N) (hw : w ∉ c.support) :
    (QRegister.singleton w).basisOutcomeProjector m * c.eval.1 =
      c.eval.1 * (QRegister.singleton w).basisOutcomeProjector m :=
  Select.embedMatrix_comm_circuit_of_disjoint (QRegister.singleton w) _ c
    (by rw [QRegister.image_singleton]; exact Finset.disjoint_singleton_left.2 hw)

theorem liL0_comm (w : Wire N) (c : Circuit N) (hw : w ∉ c.support) :
    liL0 w * c.eval.1 = c.eval.1 * liL0 w := by
  unfold liL0
  rw [Matrix.mul_assoc, liCirc_comm_single _ w c hw, ← Matrix.mul_assoc, liProj_comm w 0 c hw,
    Matrix.mul_assoc]

theorem liL1_comm (w : Wire N) (c : Circuit N) (hw : w ∉ c.support) :
    liL1 w * c.eval.1 = c.eval.1 * liL1 w := by
  unfold liL1
  rw [Matrix.mul_assoc, liCirc_comm_single _ w c hw, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ c.eval.1,
    liProj_comm w 1 c hw, ← Matrix.mul_assoc, liCirc_comm_single _ w c hw]
  simp only [Matrix.mul_assoc]

theorem liKraus_comm (c : Circuit N) : ∀ (b : ℕ) (r : QRegister b N) (m : Fin (2 ^ b)),
    (∀ i, r i ∉ c.support) → liKraus b r m * c.eval.1 = c.eval.1 * liKraus b r m
  | 0, r, m, _ => by
    rw [show liKraus 0 r m = 1 from rfl, Matrix.one_mul, Matrix.mul_one]
  | b + 1, r, m, hr => by
    rw [liKraus_succ]
    split_ifs
    · rw [Matrix.mul_assoc, liL0_comm _ c (hr _), ← Matrix.mul_assoc,
        liKraus_comm c b _ _ (fun i ↦ hr _), Matrix.mul_assoc]
    · rw [Matrix.mul_assoc, liL1_comm _ c (hr _), ← Matrix.mul_assoc,
        liKraus_comm c b _ _ (fun i ↦ hr _), Matrix.mul_assoc]

/-! ## Context operators -/

theorem liCtx_const (Q : BitAssignment N → Prop) (c : ℂ) (G : BitAssignment N → BitAssignment N) :
    ClassBank.ctxOp Q (fun _ ↦ c) G = c • ClassBank.ctxOp Q (fun _ ↦ 1) G := by
  classical
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  unfold ClassBank.ctxOp
  rw [Matrix.smul_mulVec, ketMapOp_mulVec_ket, ketMapOp_mulVec_ket]
  split_ifs <;> simp

theorem liZeroProj_ctx (T : Finset (Wire N)) (Q : BitAssignment N → Prop)
    (φ : BitAssignment N → ℂ) (G : BitAssignment N → BitAssignment N)
    (h : ∀ β, Q β → ∀ w ∈ T, G β w = 0) :
    zeroProjOn T * ClassBank.ctxOp Q φ G = ClassBank.ctxOp Q φ G := by
  unfold ClassBank.ctxOp
  rw [mul_ketMapOp]
  refine ketMapOp_congr fun β hβ ↦ ?_
  rw [Matrix.mulVec_smul]
  have e := zeroProjOn_mulVec_ket T (G β)
  rw [if_pos (h β hβ)] at e
  exact congrArg _ e

theorem liZeroProj_eq_ctx (T : Finset (Wire N)) :
    zeroProjOn T = ClassBank.ctxOp (fun β ↦ ∀ w ∈ T, β w = 0) (fun _ ↦ 1) (fun β ↦ β) := by
  classical
  refine XMeasCircuit.matrix_ext_ket fun β ↦ ?_
  unfold ClassBank.ctxOp
  rw [ketMapOp_mulVec_ket]
  refine (zeroProjOn_mulVec_ket T β).trans ?_
  by_cases hβ : ∀ w ∈ T, β w = 0
  · rw [if_pos hβ, if_pos hβ, one_smul]
  · rw [if_neg hβ, if_neg hβ]

theorem liPPT_congr : ∀ (b : ℕ) (T T' : ℕ → Fin b → Bool) (m : Fin (2 ^ b)) (i i' : ℕ),
    (∀ j, T i j = T' i' j) → parityPhaseTable b T m i = parityPhaseTable b T' m i'
  | 0, _, _, _, _, _, _ => rfl
  | b + 1, T, T', m, i, i', h => by
    simp only [parityPhaseTable]
    split_ifs
    · exact liPPT_congr b _ _ _ i i' fun j ↦ h _
    · rw [liPPT_congr b _ (fun q j ↦ T' q (Fin.castLE (Nat.le_succ b) j)) _ i i' fun j ↦ h _, h]

end

/-! ## The embedded mid swap on basis states -/

section
variable {N wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N)

/-- Basis action of the mid swap. -/
noncomputable def liSwN (γ : BitAssignment N) : BitAssignment N :=
  CoherentAlias.writeReg γ (liLegMid rUB) (liSwapBits fun i ↦ γ (liLegMid rUB i))

theorem liSw_ket (γ : BitAssignment N) :
    (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary (liSwap24Loc.embedUnitary liInnerSwap))).1 *ᵥ
      XMeasCircuit.ket γ = XMeasCircuit.ket (liSwN rUB γ) := by
  rw [← QRegister.embedUnitary_compose]
  have := liEmbedU_ket (liLegMid rUB) (liSwap24Loc.embedUnitary liInnerSwap) γ 1
    (liSwapBits fun i ↦ γ (liLegMid rUB i)) (by rw [one_smul]; exact liSwapEmb_ket _)
  rw [one_smul] at this
  exact this

theorem liSwN_swN (γ : BitAssignment N) : liSwN rUB (liSwN rUB γ) = γ := by
  unfold liSwN
  have e : (fun i ↦ CoherentAlias.writeReg γ (liLegMid rUB)
      (liSwapBits fun i ↦ γ (liLegMid rUB i)) (liLegMid rUB i)) =
      liSwapBits fun i ↦ γ (liLegMid rUB i) :=
    funext fun i ↦ CoherentAlias.writeReg_apply_reg _ _ _ i
  rw [e, liWr_wr, liSwapBits_involutive, liWr_self]

theorem liSwN_off (γ : BitAssignment N) (q : Wire N) (hq : ∀ i, liLegMid rUB i ≠ q) :
    liSwN rUB γ q = γ q :=
  liWr_off _ _ _ _ hq

theorem liMid_apply (i : Fin (mMidUB 18)) :
    liLegMid rUB i = rUB ⟨162 + wOuter + i.val, by have := i.isLt; rw [liNUB]; dsimp [mMidUB] at this; omega⟩ := by
  unfold liLegMid
  simp only [QRegister.compose_apply]
  exact liU_eq rUB (by show 2 * 76 + (9 + wOuter + 1) + i.val = 162 + wOuter + i.val; omega)

theorem liMid_ne_rowA (i : Fin (mMidUB 18)) (j : Fin 9) :
    liLegMid rUB i ≠ liRowA (liLegIdx rUB) j := by
  unfold liRowA
  rw [liMid_apply, liIdx_apply]
  apply liU_ne
  dsimp only
  have := j.isLt
  split_ifs <;> omega

variable {sUb : ℕ} (rScrUb : QRegister sUb N) (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
theorem liS_ne_mid (k : ℕ) (i : Fin (mMidUB 18)) : liLegS rScrUb h k ≠ liLegMid rUB i := by
  rw [liS_apply, liMid_apply]
  exact fun e ↦ QRegister.disjoint_iff.1 hDisj _ _ e.symm

include hDisj in
theorem liSwN_row (γ : BitAssignment N) :
    liSwN rUB (liRowBank.out (liRowA (liLegIdx rUB)) (liLegS rScrUb h) γ) =
      liRowBank.out (liRowA (liLegIdx rUB)) (liLegS rScrUb h) (liSwN rUB γ) := by
  have hSm := liS_ne_mid rUB rScrUb h hDisj
  funext q
  by_cases hq : ∃ i, liLegMid rUB i = q
  · obtain ⟨i, rfl⟩ := hq
    have hoff : (fun j ↦ liRowBank.out (liRowA (liLegIdx rUB)) (liLegS rScrUb h) γ
        (liLegMid rUB j)) = fun j ↦ γ (liLegMid rUB j) :=
      funext fun j ↦ ClassBank.out_off liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h) γ
        (liLegMid rUB j) (fun k _ ↦ hSm k j)
    have e1 : liSwN rUB (liRowBank.out (liRowA (liLegIdx rUB)) (liLegS rScrUb h) γ)
        (liLegMid rUB i) = liSwapBits (fun j ↦ γ (liLegMid rUB j)) i :=
      (CoherentAlias.writeReg_apply_reg _ _ _ i).trans
        (congrArg (fun f ↦ liSwapBits f i) hoff)
    have e2 : liRowBank.out (liRowA (liLegIdx rUB)) (liLegS rScrUb h) (liSwN rUB γ)
        (liLegMid rUB i) = liSwapBits (fun j ↦ γ (liLegMid rUB j)) i :=
      (ClassBank.out_off liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h) (liSwN rUB γ)
        (liLegMid rUB i) (fun k _ ↦ hSm k i)).trans
        (CoherentAlias.writeReg_apply_reg _ _ _ i)
    exact e1.trans e2.symm
  · have hq' : ∀ i, liLegMid rUB i ≠ q := fun i e ↦ hq ⟨i, e⟩
    unfold liSwN
    rw [liWr_off _ _ _ _ hq']
    by_cases hs : ∃ k, k < liRowBank.nSlots ∧ liLegS rScrUb h k = q
    · obtain ⟨k, hk, rfl⟩ := hs
      rw [ClassBank.out_slot _ _ _ (liLegRow_placed rUB rScrUb h hDisj) _ k hk,
        ClassBank.out_slot _ _ _ (liLegRow_placed rUB rScrUb h hDisj) _ k hk]
      congr 1
      unfold addrNum
      exact (ClassBank.topVal_congr _
        (fun j ↦ liWr_off _ _ _ _ (fun i ↦ liMid_ne_rowA rUB i j)) _).symm
    · have hs' : ∀ k, k < liRowBank.nSlots → liLegS rScrUb h k ≠ q :=
        fun k hk e ↦ hs ⟨k, hk, e⟩
      exact (ClassBank.out_off liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h) γ q hs').trans
        ((liWr_off _ _ _ _ hq').symm.trans
          (ClassBank.out_off liRowBank (liRowA (liLegIdx rUB)) (liLegS rScrUb h) _ q hs').symm)

end

end QC14.RouteA.Prep.Inner
