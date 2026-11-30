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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Outer8TwoRotWalk.lean, for the Li instance.
Unit U6 phase 2: basis-ket action of the Li inner xor load. The swap after
it sends `ket β` to `ket (liInnerPost rc β)`.
-/
module

public import THC.RouteA.Prep.Inner.DistKet

/-!
# Li inner PREP, phase 2: ket action of the xor load
-/

@[expose] public section

noncomputable section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Comparators (conjCNOTDyn conjXDyn)
open QC14.RouteA.Prep.Route
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select (mMidUB rBLoc rGInLoc rSigInLoc)
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder
private theorem liReg_eq' {k n : ℕ} {r s : QRegister k n} (h : ∀ i, (r i).val = (s i).val) :
    r = s :=
  QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext (h i))

theorem liPayIdxOut_disjoint :
    (QRegister.block 0 6 (by dsimp [mMidUB]; omega) : QRegister 6 (mMidUB 18)).DisjointWires
      (QRegister.block 6 14 (by dsimp [mMidUB]; omega)) :=
  QRegister.block_disjoint_of_le 0 6 6 14 (by dsimp [mMidUB]; omega) (by dsimp [mMidUB]; omega)
    (by omega)

theorem liSourcePayload20Loc_eq_concat :
    liSourcePayload20Loc =
      (QRegister.block 0 6 (by dsimp [mMidUB]; omega) : QRegister 6 (mMidUB 18)).concat
        (QRegister.block 6 14 (by dsimp [mMidUB]; omega)) liPayIdxOut_disjoint :=
  liReg_eq' (by decide +kernel)

/-- The embedded xor load of row `rc` acts on basis kets as `liInnerXorBits rc`. -/
theorem liXorEmb_ket (rc : Fin (2 ^ 9)) (β : BitAssignment (mMidUB 18)) :
    (liSourcePayload20Loc.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc))).1 *ᵥ
        SelectSwapQROM.ket β = SelectSwapQROM.ket (liInnerXorBits rc β) := by
  have hk := embed_xorLoadUnitary_mulVec_ket
    (QRegister.block 0 6 (by dsimp [mMidUB]; omega) : QRegister 6 (mMidUB 18))
    (QRegister.block 6 14 (by dsimp [mMidUB]; omega)) liPayIdxOut_disjoint
    (L := 64) (liInnerRowFlat rc) β
  dsimp only at hk
  rw [liSourcePayload20Loc_eq_concat]
  refine hk.trans (congrArg SelectSwapQROM.ket ?_)
  have hidx : (basisBits 6).symm (fun i ↦ β
      ((QRegister.block 0 6 (by dsimp [mMidUB]; omega) : QRegister 6 (mMidUB 18)) i)) =
      liInnerIdxOf β := by
    unfold liInnerIdxOf
    congr 1
    funext i
    congr 1
    exact Fin.ext (by simp)
  funext w
  by_cases hw : 6 ≤ w.val ∧ w.val < 20
  · obtain ⟨j, hjw⟩ : ∃ j : Fin 14,
        (QRegister.block 6 14 (by dsimp [mMidUB]; omega) : QRegister 14 (mMidUB 18)) j = w :=
      ⟨⟨w.val - 6, by omega⟩, Fin.ext (by simp only [QRegister.block_apply_val]; omega)⟩
    rw [← hjw]
    have hj14 := j.isLt
    rw [xorRegBits_apply_reg, liInnerXorBits_apply_in _ _ _
      (by simp only [QRegister.block_apply_val]; omega), hidx]
    have hj6 : (⟨((QRegister.block 6 14 (by dsimp [mMidUB]; omega) :
        QRegister 14 (mMidUB 18)) j).val - 6,
        by simp only [QRegister.block_apply_val]; omega⟩ : Fin 14) = j :=
      Fin.ext (by simp only [QRegister.block_apply_val]; omega)
    rw [hj6]
    have hlt : (liInnerIdxOf β).val < 64 := (liInnerIdxOf β).isLt
    simp only [hlt, true_and, decide_eq_true_eq]
  · rw [xorRegBits_apply_of_not_mem, liInnerXorBits_apply_out _ _ _ hw]
    rw [QRegister.mem_image]
    rintro ⟨j, hj⟩
    have hv := congrArg Fin.val hj
    have hj14 := j.isLt
    simp only [QRegister.block_apply_val] at hv
    omega

/-- Swap after xor acts on basis kets as `liInnerPost rc`. -/
theorem liPerm_ket (rc : Fin (2 ^ 9)) (β : BitAssignment (mMidUB 18)) :
    (liSwap24Loc.embedUnitary liInnerSwap *
        liSourcePayload20Loc.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc))).1 *ᵥ
      SelectSwapQROM.ket β = SelectSwapQROM.ket (liInnerPost rc β) := by
  show ((liSwap24Loc.embedUnitary liInnerSwap).1 *
      (liSourcePayload20Loc.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc))).1) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, liXorEmb_ket, liSwapEmb_ket, liInnerPost]

end QC14.RouteA.Prep.Inner

end

end
