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

Modified 2026 (QC14 route A): the frozen U7 phase H statement for the Li SELECT pass.
-/
module

public import THC.RouteA.Select.PassWitCK
public import THC.RouteA.Select.PassWitComm
public import THC.RouteA.Select.PassCleanCore

/-!
# `PassWit`: the Li SELECT pass realizes its select unitary next to the catalyst

The witness is `liSelWit` built from the two plane multiplexers of `liPassWitPlanes`.  The
operator identity is `liSelWit_hCK`, the catalytic conjunct `liSelWit_hSel` and the one-body
commutation `liSelWit_hComm`; `cleanRealizesSet_liCanonicalSelectPass_of` assembles them.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (CleanRealizesSet)
open QC14.RouteA.Select.Router
open Operator Matrix

theorem cleanRealizesSet_liCanonicalSelectPass (oddPass : Bool) :
    ∃ selectCat : Unitary (2 ^ (nUB 0 0 + 11)),
      CleanRealizesSet () liPassScratch.image (liPassMain.embedUnitary selectCat)
        (liCanonicalSelectPass oddPass) ∧
      LiSelCatEqOuterInner 0 0 selectCat (liPassPure oddPass 0 0) ∧
      LiSelCatEqOuterInner 0 0 selectCat⁻¹ (liPassPure oddPass 0 0)⁻¹ ∧
      LiOneBodyMidCoreComm selectCat := by
  obtain ⟨Wp', Wn', hp, hn, hpF, hnF⟩ := liPassWitPlanes
  exact cleanRealizesSet_liCanonicalSelectPass_of oddPass (fun c ↦ Wp' (liSmallIdx c))
    (fun c ↦ Wn' (liSmallIdx c)) hp hn
    (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)))
    (liSelWit_hCK oddPass Wp' Wn') (liSelWit_hSel oddPass Wp' Wn' hpF hnF)
    (liSelWit_hComm oddPass Wp' Wn')

end QC14.RouteA.Select.Pass

end
