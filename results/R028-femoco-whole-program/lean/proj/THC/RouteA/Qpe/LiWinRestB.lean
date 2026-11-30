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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, ThreeGearWindow47487.lean and TwoGearCheck.lean, for the Li instance.
Modified 2026 (QC14 route A): part of the split of `checkTwoGearRest` for the Li instance.
-/
module

public import THC.RouteA.Qpe.LiWinRestB2
public import THC.RouteA.Qpe.LiWinSumSplit

/-!
# High error sum
-/

@[expose] public section

set_option exponentiation.threshold 256

namespace QC14.RouteA
open QC14.RouteA.Qpe.TwoGearQPEPhase5 QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (SInt TrigCert scale24)

namespace LiWinData
def liBlk (c : ℕ) : ℕ :=
  sumTerms (fun j ↦ termHi 266 ⟨.ofNat regData_Li_8.a0Nat, 0⟩ ⟨.ofNat regData_Li_8.a1Nat, 0⟩
    ampsHi10Lit liHiRLit (128 * c + j)) 128

theorem liBlk0 : liBlk 0 = 208409460481530622767062 := by
  decide +kernel

theorem liBlk1 : liBlk 1 = 7896487544287133528341585 := by
  decide +kernel

theorem liBlk2 : liBlk 2 = 2346252584853196038042179 := by
  decide +kernel

theorem liBlk3 : liBlk 3 = 6060 := by
  decide +kernel

theorem liRestE1 : sumHiErrSq regData_Li_8.D ⟨.ofNat regData_Li_8.a0Nat, 0⟩
    ⟨.ofNat regData_Li_8.a1Nat, 0⟩ ampsHi10 liHiR (2 ^ regData_Li_8.mHi) 0 =
    10451149589621860189156886 := by
  rw [ampsHi10_eq_lit, liHiR_eq_lit, sumHiErrSq_eq]
  have h2 : 2 ^ regData_Li_8.mHi = 128 + 128 + 128 + 128 := by decide +kernel
  have hD : regData_Li_8.D = 266 := rfl
  rw [h2, hD]
  set f := termHi 266 ⟨.ofNat regData_Li_8.a0Nat, 0⟩ ⟨.ofNat regData_Li_8.a1Nat, 0⟩
    ampsHi10Lit liHiRLit with hf
  have e3 := sumTerms_add f (128 + 128 + 128) 128
  have e2 := sumTerms_add f (128 + 128) 128
  have e1 := sumTerms_add f 128 128
  have e0 : sumTerms f 128 = liBlk 0 := by simp [liBlk, hf]
  have b1 : sumTerms (fun i ↦ f (128 + i)) 128 = liBlk 1 := by simp [liBlk, hf]
  have b2 : sumTerms (fun i ↦ f (128 + 128 + i)) 128 = liBlk 2 := by
    simp only [liBlk, hf]
  have b3 : sumTerms (fun i ↦ f (128 + 128 + 128 + i)) 128 = liBlk 3 := by
    simp only [liBlk, hf]
  rw [e3, e2, e1, e0, b1, b2, b3, liBlk0, liBlk1, liBlk2, liBlk3]

end LiWinData

end QC14.RouteA
