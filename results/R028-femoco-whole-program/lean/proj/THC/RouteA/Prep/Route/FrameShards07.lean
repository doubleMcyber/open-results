/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameSemCheck

/-!
# Li outer PREPARE, phase D: encode per-address certificate (QC14 route A, unit U5)

`liAddrOk liEncPlanes liFrame` on every address `z < 512`, kernel-checked in chunks of 8.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QC14.RouteA.Prep

theorem liEncAddrChunk00 : liChunk8 0 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk01 : liChunk8 1 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk02 : liChunk8 2 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk03 : liChunk8 3 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk04 : liChunk8 4 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk05 : liChunk8 5 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk06 : liChunk8 6 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk07 : liChunk8 7 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk08 : liChunk8 8 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk09 : liChunk8 9 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk10 : liChunk8 10 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk11 : liChunk8 11 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk12 : liChunk8 12 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk13 : liChunk8 13 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk14 : liChunk8 14 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk15 : liChunk8 15 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

end QC14.RouteA.Prep.Route
