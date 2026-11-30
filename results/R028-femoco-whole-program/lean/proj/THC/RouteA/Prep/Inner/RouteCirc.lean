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
Unit U6 phase 2: the Li inner route circuit (eight temporary-AND multiplexers
for the keep selector and six Fredkins on `24 + 9` wires) with exact `T` and `TOFF` counts.
-/
module

public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# Li inner PREP, phase 2: the route circuit and its counts

Fourteen temporary ANDs, `4 T` each: `56 T`, `0 TOFF`, on the local layout and after placement.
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

/-- `out ← x ⊕ s ∧ (x ⊕ y)` around `body` (one temporary AND on the fresh wire `out`). -/
def liMuxDyn {Var : Type} {n : ℕ} (v : Var) (s x y out : ℕ) (hs : s < out) (hy : y < out)
    (hout : out < n) (hsy : s ≠ y) (hx : x < n) (hxy : x ≠ y) (hxo : x ≠ out)
    (body : DynamicCircuit Var n) : DynamicCircuit Var n :=
  conjCNOTDyn ⟨x, hx⟩ ⟨y, by omega⟩ (Fin.ne_of_val_ne hxy) <|
    andSandBlock v s y out hs hy hout hsy <|
      conjCNOTDyn ⟨x, hx⟩ ⟨out, hout⟩ (Fin.ne_of_val_ne hxo) body

/-- Fredkin on `(g, i, 6 + i)` through one temporary AND on wire `32`. -/
def liFredkinDyn {Var : Type} (v : Var) (i : ℕ) (hi : i < 6) : DynamicCircuit Var (24 + 9) :=
  conjCNOTDyn ⟨6 + i, by omega⟩ ⟨i, by omega⟩ (by simp only [ne_eq, Fin.mk.injEq]; omega)
    (andSandBlock v 31 i 32 (by omega) (by omega) (by omega) (by omega)
      (.circuit (Circuit.CNOT ⟨32, by omega⟩ ⟨6 + i, by omega⟩
        (by simp only [ne_eq, Fin.mk.injEq]; omega))))

/-- The six conditional swaps, controlled on `g = 0` (wire `31`). -/
def liInnerSwapsDyn {Var : Type} (v : Var) : DynamicCircuit Var (24 + 9) :=
  conjXBlock 31 (by omega) <|
    .seq (liFredkinDyn v 0 (by omega)) <| .seq (liFredkinDyn v 1 (by omega)) <|
    .seq (liFredkinDyn v 2 (by omega)) <| .seq (liFredkinDyn v 3 (by omega)) <|
    .seq (liFredkinDyn v 4 (by omega)) (liFredkinDyn v 5 (by omega))

/-- Keep-select tree `liKeepSel8` into wires `24..31` (`a b c d e f h g`), then the swaps. -/
def liInnerRouteLoc {Var : Type} (v : Var) : DynamicCircuit Var (24 + 9) :=
  liMuxDyn v 21 12 17 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) <|
  liMuxDyn v 21 16 13 25 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) <|
  liMuxDyn v 21 18 14 26 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) <|
  liMuxDyn v 20 25 26 27 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) <|
  liMuxDyn v 21 15 19 28 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) <|
  liMuxDyn v 22 24 27 29 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) <|
  conjXBlock 22 (by omega) (andSandBlock v 22 28 30 (by omega) (by omega) (by omega) (by omega) <|
  liMuxDyn v 23 29 30 31 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) <|
  liInnerSwapsDyn v)

theorem liFredkinDyn_count_t {Var : Type} (v : Var) (i : ℕ) (hi : i < 6) :
    (liFredkinDyn v i hi).count PrimitiveGate.T = 4 := by
  simp [liFredkinDyn, Circuit.CNOT]

theorem liFredkinDyn_count_toff {Var : Type} (v : Var) (i : ℕ) (hi : i < 6) :
    (liFredkinDyn v i hi).count PrimitiveGate.TOFF = 0 := by
  simp [liFredkinDyn, Circuit.CNOT]

theorem liMuxDyn_count_t {Var : Type} {n : ℕ} (v : Var) (s x y out : ℕ) (hs : s < out)
    (hy : y < out) (hout : out < n) (hsy : s ≠ y) (hx : x < n) (hxy : x ≠ y) (hxo : x ≠ out)
    (body : DynamicCircuit Var n) :
    (liMuxDyn v s x y out hs hy hout hsy hx hxy hxo body).count PrimitiveGate.T =
      4 + body.count PrimitiveGate.T := by
  simp [liMuxDyn]

theorem liMuxDyn_count_toff {Var : Type} {n : ℕ} (v : Var) (s x y out : ℕ) (hs : s < out)
    (hy : y < out) (hout : out < n) (hsy : s ≠ y) (hx : x < n) (hxy : x ≠ y) (hxo : x ≠ out)
    (body : DynamicCircuit Var n) :
    (liMuxDyn v s x y out hs hy hout hsy hx hxy hxo body).count PrimitiveGate.TOFF =
      body.count PrimitiveGate.TOFF := by
  simp [liMuxDyn]

theorem liInnerSwapsDyn_count_t {Var : Type} (v : Var) :
    (liInnerSwapsDyn v).count PrimitiveGate.T = 24 := by
  simp [liInnerSwapsDyn, liFredkinDyn_count_t]

theorem liInnerSwapsDyn_count_toff {Var : Type} (v : Var) :
    (liInnerSwapsDyn v).count PrimitiveGate.TOFF = 0 := by
  simp [liInnerSwapsDyn, liFredkinDyn_count_toff]

theorem liInnerRouteLoc_count_t {Var : Type} (v : Var) :
    (liInnerRouteLoc v).count PrimitiveGate.T = 56 := by
  simp only [liInnerRouteLoc, liMuxDyn_count_t, count_conjXBlock_t, count_andSandBlock_t,
    liInnerSwapsDyn_count_t]

theorem liInnerRouteLoc_count_toff {Var : Type} (v : Var) :
    (liInnerRouteLoc v).count PrimitiveGate.TOFF = 0 := by
  simp only [liInnerRouteLoc, liMuxDyn_count_toff, count_conjXBlock_toff, count_andSandBlock_toff,
    liInnerSwapsDyn_count_toff]

/-- The route on the mid register `rMid` with nine scratch wires from `rScr`. -/
def liInnerRoute {Var : Type} {N sScr : ℕ} (v : Var)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N) : DynamicCircuit Var N :=
  placeWithScratchPrefix (liInnerRouteLoc v) (rMid.compose liSwap24Loc) rScr

theorem liInnerRoute_count_t {Var : Type} {N sScr : ℕ} (v : Var)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N)
    (hs : 9 ≤ sScr) (hMidScr : rMid.DisjointWires rScr) :
    (liInnerRoute v rMid rScr).count PrimitiveGate.T = 56 := by
  rw [liInnerRoute, count_placeWithScratchPrefix_t_eq _ _ _ hs (hMidScr.compose_left _),
    liInnerRouteLoc_count_t]

theorem liInnerRoute_count_toff {Var : Type} {N sScr : ℕ} (v : Var)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N) :
    (liInnerRoute v rMid rScr).count PrimitiveGate.TOFF = 0 := by
  exact count_placeWithScratchPrefix_toff (liInnerRouteLoc_count_toff v) _ _


end QC14.RouteA.Prep.Inner

end

end
