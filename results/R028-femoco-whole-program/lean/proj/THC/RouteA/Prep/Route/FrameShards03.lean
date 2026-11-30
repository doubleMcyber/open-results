/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameSemCheck

/-!
# Li outer PREPARE, phase D: decode per-address certificate (QC14 route A, unit U5)

`liAddrOk liDecPlanes liFrame.symm` on every address `z < 512`, kernel-checked in chunks of 8.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QC14.RouteA.Prep

theorem liDecAddrChunk00 : liChunk8 0 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk01 : liChunk8 1 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk02 : liChunk8 2 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk03 : liChunk8 3 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk04 : liChunk8 4 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk05 : liChunk8 5 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk06 : liChunk8 6 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk07 : liChunk8 7 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk08 : liChunk8 8 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk09 : liChunk8 9 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk10 : liChunk8 10 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk11 : liChunk8 11 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk12 : liChunk8 12 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk13 : liChunk8 13 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk14 : liChunk8 14 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk15 : liChunk8 15 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

end QC14.RouteA.Prep.Route
