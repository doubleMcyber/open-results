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

Modified 2026 (QC14 route A, unit U6 phase 5): adapted from DeepMind lean-discoveries a88de8f,
MidReflCtxRetain.lean and MidReflSandwich.lean (the two contract definitions), for the Li legs.
-/
module

public import THC.RouteA.Engine.SelectSwapQROM

/-!
# Li inner PREP, phase 5: subspace contracts of the turn and the final leg

`CleanTurnaroundWp v S W_in W_out P`: `P` has no Toffoli, is invariant under the measurement
variable `v`, and on inputs zero on `S`, running `W_in` then `P` has the weakest precondition of
running `W_out`. `CleanUnloadsWp v S W P`: running `W` then `P` acts as the identity on inputs zero
on `S`. Both definitions are copied from P450, where they are not part of the THC engine.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open Operator Matrix QProg

/-- Turnaround subspace contract (P450 `MidReflCtxRetain.CleanTurnaroundWp`). -/
def CleanTurnaroundWp {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    (v : Var) (S : Finset (Wire N)) (W_in W_out : Unitary (2 ^ N))
    (P : DynamicCircuit Var N) : Prop :=
  P.count PrimitiveGate.TOFF = 0 ∧
  (∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    ∀ σ val, (wp P.compile Θ) (Function.update σ v val) = (wp P.compile Θ) σ) ∧
  (∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    SelectSwapQROM.restrictZeroSet (qcWpQAssign W_in (wp P.compile Θ)) S =
      SelectSwapQROM.restrictZeroSet (qcWpQAssign W_out Θ) S)

/-- Measured-unload subspace contract (P450 `MidReflSandwich.CleanUnloadsWp`). -/
def CleanUnloadsWp {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    (v : Var) (S : Finset (Wire N)) (W_load : Unitary (2 ^ N))
    (P : DynamicCircuit Var N) : Prop :=
  P.count PrimitiveGate.TOFF = 0 ∧
  (∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    ∀ σ val, (wp P.compile Θ) (Function.update σ v val) = (wp P.compile Θ) σ) ∧
  (∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    SelectSwapQROM.restrictZeroSet (qcWpQAssign W_load (wp P.compile Θ)) S =
      SelectSwapQROM.restrictZeroSet Θ S)

end QC14.RouteA.Prep.Inner
