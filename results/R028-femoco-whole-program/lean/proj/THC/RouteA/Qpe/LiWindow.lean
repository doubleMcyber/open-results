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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, ThreeGearWindow47487.lean, for the Li instance.
-/
module

public import THC.RouteA.Qpe.LiWindowCheck
public import THC.RouteA.Qpe.TailShiftWindow46847

/-!
# Certified zero-ancilla Three-Gear window `threeGearWin_Li_11_8` (`tWin = 154326`)
-/

@[expose] public section

namespace QC14.RouteA
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.TwoGearQPEPhase5
open QC14.RouteA.Qpe.TailShiftWindow46847

/-- Generic form of the `toCirc` identity (proved for abstract `d`, so no data is unfolded). -/
theorem mkThreeGearBondDeferSpec_zeroAnc_toCirc_generic (d : TwoGearRegimeData) (m2 : ℕ)
    (hok : checkTwoGearRegime d = true) (hm12 : d.mLow ≤ m2) (hm2_14 : m2 ≤ 14)
    (hM15 : 2 ^ 16 ≤ d.M) (hm1 : 1 ≤ d.mLow) :
    (mkThreeGearBondDeferSpec_zeroAnc d m2 hok hm12 hm2_14 hM15).toCirc =
      mkThreeGearWindowCirc_zeroAnc d m2 hm1 hm12 hm2_14 := rfl

/-- Generic form of the `cWinC` identity. -/
theorem mkThreeGearBondDeferSpec_zeroAnc_cWinC_generic (d : TwoGearRegimeData) (m2 : ℕ)
    (hok : checkTwoGearRegime d = true) (hm12 : d.mLow ≤ m2) (hm2_14 : m2 ≤ 14)
    (hM15 : 2 ^ 16 ≤ d.M) :
    (mkThreeGearBondDeferSpec_zeroAnc d m2 hok hm12 hm2_14 hM15).cWinC =
      (mottonenCascade (17 - m2) (17 - m2) le_rfl
        ((d.hiTrees.take (17 - d.mLow)).take (17 - m2))).onRegister
        (QRegister.block 0 (17 - m2) le_rfl) := rfl

/-- Certified `0`-ancilla `ThreeGearBondDeferSpec 68095 11 8 0` (`tWin = 154326`). -/
noncomputable def threeGearWin_Li_11_8 : ThreeGearBondDeferSpec 68095 11 8 0 :=
  mkThreeGearBondDeferSpec_zeroAnc regData_Li_8 11 regData_Li_8_ok

@[simp] theorem threeGearWin_Li_11_8_tWin :
    threeGearWin_Li_11_8.base.tWin = 154326 := rfl

@[simp] theorem threeGearWin_Li_11_8_δWin :
    threeGearWin_Li_11_8.base.δWin = 5 / 10 ^ 9 := rfl

/-- Computable `ThreeGearWindowCirc 11 8 0` for `(68095, 11, 8)`. -/
def threeGearWinCirc_Li_11_8 : ThreeGearWindowCirc 11 8 0 :=
  mkThreeGearWindowCirc_zeroAnc regData_Li_8 11

@[simp] theorem threeGearWin_Li_11_8_toCirc :
    threeGearWin_Li_11_8.toCirc = threeGearWinCirc_Li_11_8 :=
  mkThreeGearBondDeferSpec_zeroAnc_toCirc_generic regData_Li_8 11 _ _ _ _ _

/-- `cWinPrefixAt regData_Li_8 11` of the draft, unfolded (`cWinPrefixAt` is not accepted). -/
@[simp] theorem threeGearWin_Li_11_8_cWinC :
    threeGearWin_Li_11_8.cWinC =
      (mottonenCascade (17 - 11) (17 - 11) le_rfl
        ((regData_Li_8.hiTrees.take (17 - 8)).take (17 - 11))).onRegister
        (QRegister.block 0 (17 - 11) le_rfl) :=
  mkThreeGearBondDeferSpec_zeroAnc_cWinC_generic regData_Li_8 11 _ _ _ _

end QC14.RouteA
