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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Keep9Symp14Tables.lean, for the Li instance.
-/
module

public import THC.RouteA.Prep.Inner.Alias.Table
public import THC.RouteA.Engine.CoherentAlias

/-!
# Validity of the Li inner alias tables

Each of the 285 rows is a valid alias table with eight-bit thresholds for the weights
`|innerW - 16384|`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution

theorem liInnerAliasValid (rc : Fin 285) :
    CoherentAlias.IsValidAliasTable 58 8 (fun b ↦ (liInnerMantissaFlat rc b).natAbs)
      (fun x ↦ (liInnerAlias rc x).alt)
      (fun x ↦ (liInnerAlias rc x).keep) := by
  refine ⟨fun x ↦ (liInnerKeepLt rc x).le, fun i ↦ ?_⟩
  rw [Finset.sum_add_distrib]
  exact liInnerBins rc i

end QC14.RouteA.Prep.Inner
