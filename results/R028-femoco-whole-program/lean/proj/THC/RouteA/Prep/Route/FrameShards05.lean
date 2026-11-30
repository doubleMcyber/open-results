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

theorem liDecAddrChunk32 : liChunk8 32 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk33 : liChunk8 33 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk34 : liChunk8 34 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk35 : liChunk8 35 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk36 : liChunk8 36 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk37 : liChunk8 37 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk38 : liChunk8 38 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk39 : liChunk8 39 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk40 : liChunk8 40 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk41 : liChunk8 41 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk42 : liChunk8 42 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk43 : liChunk8 43 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk44 : liChunk8 44 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk45 : liChunk8 45 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk46 : liChunk8 46 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk47 : liChunk8 47 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

end QC14.RouteA.Prep.Route
