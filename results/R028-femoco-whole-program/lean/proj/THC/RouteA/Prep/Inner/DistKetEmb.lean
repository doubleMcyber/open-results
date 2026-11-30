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
Unit U6 phase 2: basis-ket action of a basis permutation embedded on a
register.
-/
module

public import THC.RouteA.Prep.Inner.RouteBits
public import THC.RouteA.Engine.AliasComparator

/-!
# Li inner PREP, phase 2: embedded basis permutations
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
/-- A unitary that permutes basis kets by `f` acts, once embedded on `r`, by `f` on the `r` bits. -/
theorem liEmb_ket_of {n k : ℕ} (r : QRegister k n) (U : Unitary (2 ^ k))
    (f : BitAssignment k → BitAssignment k)
    (hU : ∀ γ, U.1 *ᵥ SelectSwapQROM.ket γ = SelectSwapQROM.ket (f γ)) (β : BitAssignment n) :
    (r.embedUnitary U).1 *ᵥ CoherentAlias.ket β =
      CoherentAlias.ket (CoherentAlias.writeReg β r (f (fun i ↦ β (r i)))) := by
  have hcol : ∀ l j : Fin (2 ^ k), U.1 l j =
      if l = (basisBits k).symm (f (basisBits k j)) then 1 else 0 := by
    intro l j
    have h1 : U.1 l j = (U.1 *ᵥ Pi.single j 1) l := by
      first
        | (rw [Matrix.mulVec_single_one, Matrix.col_apply])
        | simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, SelectSwapQROM.single_eq_ket, hU]
    simp only [SelectSwapQROM.ket, basisState, Pi.single_apply]
  rw [QRegister.embedUnitary_val, CoherentAlias.embedMatrix_mulVec_ket]
  simp only [hcol, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte, CoherentAlias.localIdx, Equiv.apply_symm_apply]

end QC14.RouteA.Prep.Inner

end

end
