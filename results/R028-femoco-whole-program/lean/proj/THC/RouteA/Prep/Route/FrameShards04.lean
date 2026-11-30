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

theorem liDecAddrChunk16 : liChunk8 16 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk17 : liChunk8 17 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk18 : liChunk8 18 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk19 : liChunk8 19 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk20 : liChunk8 20 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk21 : liChunk8 21 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk22 : liChunk8 22 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk23 : liChunk8 23 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk24 : liChunk8 24 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk25 : liChunk8 25 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk26 : liChunk8 26 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk27 : liChunk8 27 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk28 : liChunk8 28 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk29 : liChunk8 29 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk30 : liChunk8 30 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk31 : liChunk8 31 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

end QC14.RouteA.Prep.Route
