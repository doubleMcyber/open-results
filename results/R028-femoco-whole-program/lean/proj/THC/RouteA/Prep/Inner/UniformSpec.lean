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
Unit U6 phase 2: the residual statement file. It re-exports the phase-2 modules.
The eight frozen statements of the first stage are proved here; each proof calls the
`D`-suffixed lemma of the same statement in the `Dist*` modules (umbrella `DistQuant`).
Frozen copy of the stage-1 file: `Spec_frozen.lean`.
-/
module

public import THC.RouteA.Prep.Inner.UniformLegs
public import THC.RouteA.Prep.Inner.Packet
public import THC.RouteA.Prep.Inner.RouteBits
public import THC.RouteA.Prep.Inner.RouteClean
public import THC.RouteA.Prep.Inner.Distribution
public import THC.RouteA.Prep.Inner.DistQuant

/-!
# Li inner PREP, phase 2: re-export and open statements

Proved statements live in `UniformDefs`, `UniformWord`, `UniformOracles`, `UniformLegs`, `Packet`,
`RouteBits`, `RouteCirc`, `RouteClean` and `Distribution` (spin factorization). The statements
below are the analytic ones (support, marginals, quantization, column `L1`) and are still open.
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

theorem liInnerSupported (rc : Fin 285) (m : Fin (2 ^ mMidUB 18))
    (hm : 58 ≤ ((rBLoc 18).extractIndex m).val) :
    (liMainInner ⟨rc.val, by omega⟩).1 m 0 = 0 :=
  liInnerSupportedD rc m hm

theorem liInnerMarginalL1  (rc : Fin 285) : (∑ b : Fin 58,
    |liInnerMarginal rc b - liExactInnerProb rc b|) ≤ liInnerL1 (wordToCircuit1 liInnerWord21).eval :=
  liInnerMarginalL1D rc

theorem liInnerQuantIdeal (W : Unitary 2) (hw : Complex.normSq (W.1 0 0) = 8 / 29) : LiInnerQuant
    liExactInnerProb (liInnerMid W) :=
  liInnerQuantIdealD W hw

theorem liInnerQuantImpl  : LiInnerQuant
    liInnerMarginal liMainInner :=
  liInnerQuantImplD

theorem liInnerColumnL1
    (rc : Fin (2 ^ 9)) (rotWord : List Gate1) (W_id : Unitary (2 ^ 1))
    (hWid : Complex.normSq (W_id.1 0 0) = 8 / 29) :
    (∑ o' : Fin (2 ^ mMidUB 18),
      |Complex.normSq ((liInnerWordMid rotWord rc).1 o' 0) -
        Complex.normSq ((liInnerMid W_id rc).1 o' 0)|) =
      liInnerL1 (wordToCircuit1 rotWord).eval :=
  liInnerColumnL1D rc rotWord W_id hWid

theorem liInnerMarginal_spin (rc : Fin 285) (b : Fin 58) (si : Fin 2) :
    (∑ m ∈ Finset.univ.filter (fun m : Fin (2 ^ mMidUB 18) ↦
        ((rBLoc 18).extractIndex m).val = b.val ∧ (rSigInLoc 18).extractIndex m = si),
      Complex.normSq ((liMainInner ⟨rc.val, by omega⟩).1 m 0)) = liInnerMarginal rc b / 2 :=
  liInnerMarginal_spinD rc b si

theorem liInnerColumnL1_word21 (rc : Fin (2 ^ 9)) (W_id : Unitary (2 ^ 1))
    (hWid : Complex.normSq (W_id.1 0 0) = 8 / 29) :
    (∑ o' : Fin (2 ^ mMidUB 18),
      |Complex.normSq ((liMainInner rc).1 o' 0) -
        Complex.normSq ((liInnerMid W_id rc).1 o' 0)|) ≤ 2 / 10 ^ 12 :=
  liInnerColumnL1_word21D rc W_id hWid

theorem liInnerMarginalL1_word21 (rc : Fin 285) :
    (∑ b : Fin 58, |liInnerMarginal rc b - liExactInnerProb rc b|) ≤ 2 / 10 ^ 12 :=
  liInnerMarginalL1_word21D rc


end QC14.RouteA.Prep.Inner

end

end
