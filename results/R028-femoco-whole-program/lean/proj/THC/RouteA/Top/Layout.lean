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

Modified 2026 (QC14 route A, GLUE M4): Li relabelling of the Qpe clean-zero
prefix registers (Qpe/DWSetup.lean, Qpe/Cat11Glue.lean), Qpe/* unchanged.
-/
module

public import THC.RouteA.Qpe.TwoGearCirc

/-!
# Li walk layout: clean-zero prefixes at offsets 9 / 6

The Qpe layout keeps out wires `[8 .. 8 + ko)` and mid wires `[5 .. 5 + km)` at `|0⟩`. The Li
PREP legs keep the tag wires `[9 .. 14)` of the out block and the alternate and keep wires
`[6 .. 20)` of the mid block at `|0⟩`. At `(ko, km) = (5, 14)` the widths agree and the wire sets
differ: `qpe_out_prefix_has_wire8`, `li_out_prefix_lacks_wire8`, `qpe_mid_prefix_has_wire5`,
`li_mid_prefix_lacks_wire5`.

This file builds the Li copy: `liOutZeroReg`, `liMidZeroReg`, `liAncZero`, the reduced
reflection bundle `liWalkReflRegs` (same widths `aRem = 25`, `mRem = 11` as
`combWalkReflRegs 11 10 19 5 14`), its coverage `liWalkReflCovers`, and the Li clean
two-reflection contract `LiCleanWalkRefl2At` on the same physical layout `combQubitsAt`.
-/

@[expose] public section

namespace QC14.RouteA.Top.Layout
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix
open QC14.RouteA.Qpe.BlockEncodingCore
open QC14.RouteA.Qpe.TopIntegrationBridge
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge
open QC14.RouteA.Qpe.DihedralWalkQPE.MultiGearQPE
open QC14.RouteA.Qpe.TwoGearQPEPhase5

/-- Li clean-zero out prefix: the tag wires `[9 .. 14)` of the 19-wire out block. -/
abbrev liOutZeroReg : QRegister 5 (mOutUB 10) :=
  blockZeroReg (mOutUB 10) 9 5 (by decide)

/-- Active Li out complement `[0 .. 9) ++ [14 .. 19)`. -/
abbrev liOutRemReg : QRegister (blockRemWidth (mOutUB 10) 9 5) (mOutUB 10) :=
  blockComplementReg (mOutUB 10) 9 5 (by decide)

/-- Li clean-zero mid prefix: the alternate and keep wires `[6 .. 20)` of the 25-wire mid block. -/
abbrev liMidZeroReg : QRegister 14 (mMidUB 19) :=
  blockZeroReg (mMidUB 19) 6 14 (by decide)

/-- Active Li mid complement `[0 .. 6) ++ [20 .. 25)`. -/
abbrev liMidRemReg : QRegister (blockRemWidth (mMidUB 19) 6 14) (mMidUB 19) :=
  blockComplementReg (mMidUB 19) 6 14 (by decide)

/-- Li clean-zero ancilla register inside `mOut + mMid`. -/
abbrev liAncZero : QRegister (5 + 14) (mOutUB 10 + mMidUB 19) :=
  liftOutMidZeroToAnc (mOutUB 10) (mMidUB 19) liOutZeroReg liMidZeroReg

theorem liOutRem_width : blockRemWidth (mOutUB 10) 9 5 = outRemWidth 10 5 := by decide

theorem liMidRem_width : blockRemWidth (mMidUB 19) 6 14 = midRemWidth 19 14 := by decide

theorem liARem_eq : blockRemWidth (mOutUB 10) 9 5 + blockRemWidth (mMidUB 19) 6 14 =
    combARem 10 19 5 14 := by decide

theorem liARem_val : combARem 10 19 5 14 = 25 := by decide

/-- Li reduced-reflection bundle (`aRem = 25`, `mRem = 11`), widths as `combWalkReflRegs 11 10 19
5 14`, wires on the Li complements. -/
def liWalkReflRegs :
    WalkReflRegs 11 (mOutUB 10) (mMidUB 19) (combARem 10 19 5 14) (midRemWidth 19 14) :=
  reducedOutMidWalkReflRegs 11 (mOutUB 10) (mMidUB 19) liOutRemReg liMidRemReg
    (by decide) (by decide)

theorem liWalkReflCovers (bQPE mLow s : ℕ) :
    WalkReflCovers bQPE 11 (mOutUB 10) (mMidUB 19) mLow s liWalkReflRegs liAncZero :=
  reducedOutMidWalkReflCovers bQPE 11 (mOutUB 10) (mMidUB 19) mLow s liOutRemReg liMidRemReg
    (by decide) (by decide) liOutZeroReg liMidZeroReg
    (blockComplementReg_cover (mOutUB 10) 9 5 (by decide))
    (blockComplementReg_cover (mMidUB 19) 6 14 (by decide))

/-- Li clean two-reflection contract on `(combWalkCatRegAt, rFullZeroLoc liAncZero)`: the Qpe
`CleanWalkRefl2At bQPE 10 19 5 14 mLow sUb` with the zero prefixes at offsets 9 / 6. -/
abbrev LiCleanWalkRefl2At {Var : Type} [Fintype Var] [DecidableEq Var] (bQPE mLow sUb : ℕ)
    (v : Var) (uRefl2 : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)))
    (pRefl2 : DynamicCircuit Var (combQubitsAt bQPE 10 19 5 14 mLow sUb)) : Prop :=
  XMeasCircuit.CleanRealizes v (combWalkCatRegAt bQPE 10 19 5 14 mLow sUb)
    (rFullZeroLoc bQPE 11 (mOutUB 10) (mMidUB 19) mLow (combARem 10 19 5 14)
      (midRemWidth 19 14) sUb liAncZero)
    uRefl2 pRefl2

/-! ## The two layouts differ -/

theorem qpe_out_prefix_has_wire8 :
    (⟨8, by decide⟩ : Fin (mOutUB 10)) ∈ (outZeroPrefixReg 10 5 (by decide)).image :=
  (QRegister.mem_image _ _).mpr ⟨⟨0, by decide⟩, Fin.ext (by
    simp only [outZeroPrefixReg, blockZeroReg, QRegister.block_apply_val])⟩

theorem li_out_prefix_lacks_wire8 :
    (⟨8, by decide⟩ : Fin (mOutUB 10)) ∉ liOutZeroReg.image := by
  rw [QRegister.mem_image]
  rintro ⟨i, hi⟩
  have h := congrArg Fin.val hi
  simp only [liOutZeroReg, blockZeroReg, QRegister.block_apply_val] at h
  omega

theorem qpe_mid_prefix_has_wire5 :
    (⟨5, by decide⟩ : Fin (mMidUB 19)) ∈ (midZeroPrefixReg 19 14 (by decide)).image :=
  (QRegister.mem_image _ _).mpr ⟨⟨0, by decide⟩, Fin.ext (by
    simp only [midZeroPrefixReg, blockZeroReg, QRegister.block_apply_val])⟩

theorem li_mid_prefix_lacks_wire5 :
    (⟨5, by decide⟩ : Fin (mMidUB 19)) ∉ liMidZeroReg.image := by
  rw [QRegister.mem_image]
  rintro ⟨i, hi⟩
  have h := congrArg Fin.val hi
  simp only [liMidZeroReg, blockZeroReg, QRegister.block_apply_val] at h
  omega

/-- The Qpe and Li clean-zero ancilla registers select different wires. -/
theorem qpe_li_ancZero_ne :
    (outZeroPrefixReg 10 5 (by decide)).image ≠ liOutZeroReg.image := fun h ↦
  li_out_prefix_lacks_wire8 (h ▸ qpe_out_prefix_has_wire8)

end QC14.RouteA.Top.Layout
