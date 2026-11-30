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

Modified 2026 (QC14 route A): definitions of unit U5 phase F (outer PREP export),
moved from the stage-1 statement file OuterFSpec.lean.
-/
module

public import THC.RouteA.Prep.Uniform.Legs
public import THC.RouteA.Prep.Uniform.Ideal
public import THC.RouteA.Prep.Route.FramePerm
public import THC.RouteA.Prep.Route.FrameCirc
public import THC.RouteA.Prep.Route.Shift
public import THC.RouteA.Prep.Route.TagLoad
public import THC.RouteA.Prep.Route.Leaf
public import THC.RouteA.Select.IdealBlock
public import THC.RouteA.Select.OrderPerm
public import THC.RouteA.LiSosTables

/-!
# U5 phase F: definitions

Layout bindings, `liPostBits`, `liPrepOutUnit u = D · S · X · Init(u)` and the word, ideal and
contract definitions of the outer PREP export (outer block: address `0..8`, tag `9..13`, packet
`14..17`, spin `18`).
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open QC14.RouteA.Prep.Route
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (CleanRealizesSet CleanUnloadsSet xorLoadUnitary)
open QC14.RouteA.Qpe.TopIntegrationBridge (PulledSOSBlockEncoding)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Layout bindings -/

/-- The 13 index wires of the tag load: address `0..8`, then packet `14..17`. -/
def liIdx13Loc : QRegister 13 (mOutUB 9) :=
  (QRegister.block 0 9 (by decide)).concat (QRegister.block 14 4 (by decide))
    (QRegister.block_disjoint_of_le 0 9 14 4 (by decide) (by decide) (by decide))

/-- Address, packet, tag (wires `0..8`, `14..17`, `9..13`). -/
def liIdxTag18Loc : QRegister 18 (mOutUB 9) :=
  liIdx13Loc.concat liTag5Loc (by rw [QRegister.disjoint_iff]; decide +kernel)

/-- Reads the packed index `z + 512 q` (address `z`, packet `q`) and XORs the five-bit word
`liTagTable (z + 512 q)` into the tag wires `9..13`. -/
def liTagXorBits (γ : BitAssignment (mOutUB 9)) : BitAssignment (mOutUB 9) :=
  let idx : Fin (2 ^ 13) := (basisBits 13).symm (fun i ↦ γ (liIdx13Loc i))
  fun w ↦ if h : 9 ≤ w.val ∧ w.val < 14 then
      γ w + if liTagTable idx.val ⟨w.val - 9, by omega⟩ then 1 else 0
    else γ w

/-- Writes the internal address `x`, packet `c` and spin `s`, with tag zero. -/
def liInputBits (x : Fin (2 ^ 9)) (s : Fin 2) (c : Fin 16) : BitAssignment (mOutUB 9) :=
  fun w ↦
    if h : w.val < 9 then basisBits 9 x ⟨w.val, h⟩
    else if w.val < 14 then 0
    else if h' : w.val < 18 then basisBits 4 c ⟨w.val - 14, by omega⟩
    else basisBits 1 s ⟨0, by decide⟩


/-! ## Unit, words and post-load bits -/

def liPostBits (γ : BitAssignment (mOutUB 9)) : BitAssignment (mOutUB 9) :=
  liDecodeShiftBits (liTagXorBits γ)
noncomputable def liPrepOutUnit (uUnif10 : Unitary (2 ^ 10)) : Unitary (2 ^ mOutUB 9) :=
  (liAddr9Loc.embedUnitary liDecodeUnitary * liAddrTag14Loc.embedUnitary liShiftUnitary *
    liIdxTag18Loc.embedUnitary (xorLoadUnitary 13 5 8192 liTagTable)) *
  liNonTag14Loc.embedUnitary (liInit14Unitary uUnif10)

noncomputable abbrev liPrepOutWordImpl (rotWord : List Gate1) : Unitary (2 ^ mOutUB 9) :=
  liPrepOutUnit (liUnifWord rotWord)

noncomputable abbrev liPrepOutWordIdeal (W_ideal : Unitary (2 ^ 1)) : Unitary (2 ^ mOutUB 9) :=
  liPrepOutUnit (prepGroverUnitary 0 9 361 W_ideal)

noncomputable abbrev liPrepOutIdeal : Unitary (2 ^ mOutUB 9) :=
  liPrepOutWordIdeal liIdealCoin

/-! ## Local contracts (the accepted copies live in modules this unit may not import) -/

/-- Unload contract without residual unitary (copy of `Prep.Inner.CleanUnloadsWp`, Prep/Inner/
Legs/Contracts, which this unit may not import). -/
def CleanUnloadsWp {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ} [NeZero (2 ^ N)]
    (v : Var) (S : Finset (Wire N)) (W_load : Unitary (2 ^ N))
    (P : DynamicCircuit Var N) : Prop :=
  P.count PrimitiveGate.TOFF = 0 ∧
  (∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    ∀ σ val, (wp P.compile Θ) (Function.update σ v val) = (wp P.compile Θ) σ) ∧
  (∀ Θ : QCAssertion Var (2 ^ N), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
    SelectSwapQROM.restrictZeroSet (qcWpQAssign W_load (wp P.compile Θ)) S =
      SelectSwapQROM.restrictZeroSet Θ S)

/-- Matrix `A` preserves computational-basis wire values on `T` (same body as
`Select.PreservesWires` and P450 `AliasPrep.PreservesWires`). -/
def LiPreservesWires {N : ℕ} (A : Operator (2 ^ N)) (T : Finset (Wire N)) : Prop :=
  ∀ i j : Fin (2 ^ N), (∃ w ∈ T, basisBits N i w ≠ basisBits N j w) → A i j = 0

/-- Li-layout (`mOutUB w = 9 + w + 1`) copy of P450 `OuterConjPreservesZero`: wire preservation
of `S_ext ∪ (rOut.compose (liOutZeroPrefixReg wOuter kZeroOut hkOut)).image` under conjugation
by `rOut.embedUnitary prepOutImpl` whenever `U_core` preserves `rOut.image ∪ S_ext`. -/
def OuterConjPreservesZero (wOuter kZeroOut : ℕ) (hkOut : kZeroOut ≤ wOuter)
    (prepOutImpl : Unitary (2 ^ mOutUB wOuter)) : Prop :=
  ∀ {N : ℕ} (rOut : QRegister (mOutUB wOuter) N) (S_ext : Finset (Wire N)),
    Disjoint rOut.image S_ext →
    ∀ {U_core : Operator (2 ^ N)},
      LiPreservesWires U_core (rOut.image ∪ S_ext) →
      LiPreservesWires
        ((rOut.embedUnitary prepOutImpl)⁻¹.1 * U_core * (rOut.embedUnitary prepOutImpl).1)
        (S_ext ∪ (rOut.compose (liOutZeroPrefixReg wOuter kZeroOut hkOut)).image)

end QC14.RouteA.Prep
