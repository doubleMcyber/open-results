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
Effective Hamiltonian of the Li walk and its SOS / agreement facts.
-/
module

public import THC.RouteA.Top.Pending

/-!
# Li effective Hamiltonian (U8 skeleton)

`liMainHeff` is the quantized blocked SOS Hamiltonian of the Li walk: implemented outer word
`liWord16`, inner preparation `liMainInner`, Select widths `(9, 18)`. `liMainUB_sos` is closed by
the accepted `liPulledSOSBlockEncoding_fullQuant`. `liMainHeff_agree` uses the U8 draft
`liAgreesOnElectronSector_fullQuant`, the U5 draft `liPrepOutWordL1` and the U8-inner stand-in
(all `PENDING` in `Top/Pending.lean`); the outer `L¹` budget `8 / 10 ^ 10` is the accepted
`liCheckWord_word16` certificate.
-/

@[expose] public section

namespace QC14.RouteA.Top

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QC14.E8.LiSpec
open QC14.RouteA.Qpe.TopIntegrationBridge (PulledSOSBlockEncoding)
open Operator Matrix

/-- Effective Hamiltonian of the Li walk (Select widths `(9, 18)`). -/
noncomputable abbrev liMainHeff : Operator (2 ^ (2 * 76)) :=
  Select.liFullQuantHBlocked (Prep.liPrepOutWordImpl Prep.liWord16)
    (fun rc ↦ Prep.Inner.liMainInner (Select.liFragEquiv rc)) (Select.liSelectBranch 9 18)

/-- Pure `U_B` of the Li walk (same as `Top.Pending.liUB`). -/
noncomputable abbrev liMainUB : Unitary (2 ^ Select.nUB 9 18) := Top.Pending.liUB

theorem liMainHeff_isHermitian : liMainHeff.IsHermitian := by
  unfold liMainHeff Select.liFullQuantHBlocked
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, RCLike.star_def, Complex.conj_ofReal]

theorem liMainUB_sos :
    PulledSOSBlockEncoding (Select.mOutUB 9) (Select.mMidUB 18) liMainHeff liLowerBound liLambda
      liMainUB :=
  Select.liPulledSOSBlockEncoding_fullQuant (Prep.liPrepOutWordImpl Prep.liWord16)
    Prep.Inner.liMainInner

/-- Outer `L¹` distance of the implemented word `liWord16` from the ideal coin. -/
theorem liPrepOut_L1 :
    (∑ o' : Fin (2 ^ Select.mOutUB 9),
      |Complex.normSq ((Prep.liPrepOutWordImpl Prep.liWord16).1 o' 0) -
        Complex.normSq (Prep.liPrepOutIdeal.1 o' 0)|) ≤ 8 / 10 ^ 10 := by
  rw [Prep.liPrepOutWordL1 Prep.liWord16 Prep.liIdealCoin Prep.liIdealCoin_normSq]
  exact (Prep.liCheckWord_sound Prep.liCheckWord_word16).2.trans (by norm_num)

theorem liMainHeff_agree :
    AgreesOnElectronSector 76 113 liMainHeff liHBlocked dhLi := by
  obtain ⟨H₁, hH₁, hSOS₁, hInner⟩ := liInner_agree_of Prep.liPrepOutIdeal Prep.liIdealValid
  exact Prep.liAgreesOnElectronSector_fullQuant hH₁ Prep.liPrepOutIdeal
    (Prep.liPrepOutWordImpl Prep.liWord16) Prep.Inner.liMainInner hSOS₁ liPrepOut_L1
    hInner (le_of_eq (by unfold dhLi; ring))

end QC14.RouteA.Top

end
