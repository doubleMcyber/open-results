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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, BlockEncoding.lean, Cat11MidReflBridge.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.IdealLayout
public import THC.RouteA.Qpe.Cat11Glue

/-!
# Li inner PREP: register layout

The mid register `mMidUB 18` has 25 wires: `b` on `0..5`, the alternate on `6..11`, the keep
threshold on `12..19`, the packet `q` on `20..23` (wire `20` is also the incoming Grover flag) and
the inner spin on `24`. `mMidUB`, `rBLoc`, `rGInLoc` and `rSigInLoc` are imported from
`THC.RouteA.Select.IdealLayout`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner

open QC14.RouteA.Select (mMidUB rBLoc rMidUB rXoUB nUB)
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge (blockZeroReg)

/-! ## Clean prefix of the mid register -/

abbrev midZeroPrefixReg (wInner2 kZeroMid : ℕ) (hk : kZeroMid ≤ wInner2) :
    QRegister kZeroMid (mMidUB wInner2) :=
  blockZeroReg (mMidUB wInner2) 6 kZeroMid
    (by dsimp [mMidUB]; omega)

/-! ## The 11-wire initializer -/

/-- Index and flag wires `0..6` of the 11-wire initializer. -/
def liInitIndexFlag7 : QRegister 7 11 := QRegister.block 0 7 (by omega)

/-- Packet wires `6..9` of the 11-wire initializer; wire `6` is the flag. -/
def liInitPacket4 : QRegister 4 11 := QRegister.block 6 4 (by omega)

/-- Spin wire of the 11-wire initializer. -/
def liInitSpinWire : Fin 11 := 10

theorem liInnerInit11_disjoint :
    (QRegister.block 0 6 (by omega) : QRegister 6 25).DisjointWires
      (QRegister.block 20 5 (by omega)) :=
  QRegister.block_disjoint_of_le 0 6 20 5 (by omega) (by omega) (by omega)

/-- The initializer inside the 25-wire register: wires `0..5` and `20..24`. -/
def liInnerInit11Loc : QRegister 11 25 :=
  (QRegister.block 0 6 (by omega) : QRegister 6 25).concat (QRegister.block 20 5 (by omega))
    liInnerInit11_disjoint

theorem liInnerInit11Loc_val (i : Fin 11) :
    (liInnerInit11Loc i).val = if i.val < 6 then i.val else i.val + 14 := by
  revert i
  decide

/-! ## Payload and swap registers -/

/-- Wires `0..19`: `b`, alternate and keep. -/
def liSourcePayload20Loc : QRegister 20 25 := QRegister.block 0 20 (by omega)

/-- Wires `0..23`: everything except the spin. -/
def liSwap24Loc : QRegister 24 25 := QRegister.block 0 24 (by omega)

/-! ## The 34-wire `mid ++ row` register -/

/-- Alternate and keep wires `6..19` of `mid ++ row`. -/
def liMid34Payload : QRegister 14 34 := QRegister.block 6 14 (by omega)

theorem liMid34_disjoint_b_row :
    (QRegister.block 0 6 (by omega) : QRegister 6 34).DisjointWires
      (QRegister.block 25 9 (by omega)) :=
  QRegister.block_disjoint_of_le 0 6 25 9 (by omega) (by omega) (by omega)

theorem liMid34_disjoint_address_payload :
    ((QRegister.block 0 6 (by omega) : QRegister 6 34).concat (QRegister.block 25 9 (by omega))
      liMid34_disjoint_b_row).DisjointWires (QRegister.block 6 14 (by omega)) := by
  rw [QRegister.disjoint_iff]
  decide

/-- QROM view of `mid ++ row`: `mid[0..5]`, `row[0..8]`, `mid[6..19]`. -/
def liMid34Qrom29 : QRegister 29 34 :=
  ((QRegister.block 0 6 (by omega) : QRegister 6 34).concat (QRegister.block 25 9 (by omega))
    liMid34_disjoint_b_row).concat (QRegister.block 6 14 (by omega))
      liMid34_disjoint_address_payload

theorem liMid34Qrom29_val (i : Fin 29) :
    (liMid34Qrom29 i).val =
      if i.val < 6 then i.val else if i.val < 15 then i.val + 19 else i.val - 9 := by
  revert i
  decide

/-! ## The `b ++ x` address inside the block encoding -/

theorem liBXo15UB_disjoint (wOuter wInner2 : ℕ) :
    ((rMidUB wOuter wInner2).compose (rBLoc wInner2)).DisjointWires (rXoUB wOuter wInner2) :=
  QRegister.DisjointWires.compose_left
    (QRegister.DisjointWires.compose_right
      (QRegister.disjoint_comm.mp
        (QC14.RouteA.Select.disjoint_rOutUB_rMidUB wOuter wInner2))
      (QC14.RouteA.Select.rXoLoc wOuter))
    (rBLoc wInner2)

/-- `b` (6 wires) followed by the outer index `x` (9 wires). -/
def liBXo15UB (wOuter wInner2 : ℕ) : QRegister 15 (nUB wOuter wInner2) :=
  ((rMidUB wOuter wInner2).compose (rBLoc wInner2)).concat (rXoUB wOuter wInner2)
    (liBXo15UB_disjoint wOuter wInner2)

end QC14.RouteA.Prep.Inner
