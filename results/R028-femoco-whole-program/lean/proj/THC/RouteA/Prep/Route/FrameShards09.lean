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

theorem liEncAddrChunk32 : liChunk8 32 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk33 : liChunk8 33 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk34 : liChunk8 34 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk35 : liChunk8 35 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk36 : liChunk8 36 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk37 : liChunk8 37 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk38 : liChunk8 38 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk39 : liChunk8 39 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk40 : liChunk8 40 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk41 : liChunk8 41 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk42 : liChunk8 42 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk43 : liChunk8 43 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk44 : liChunk8 44 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk45 : liChunk8 45 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk46 : liChunk8 46 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk47 : liChunk8 47 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

end QC14.RouteA.Prep.Route
