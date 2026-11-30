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

theorem liEncAddrChunk16 : liChunk8 16 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk17 : liChunk8 17 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk18 : liChunk8 18 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk19 : liChunk8 19 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk20 : liChunk8 20 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk21 : liChunk8 21 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk22 : liChunk8 22 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk23 : liChunk8 23 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk24 : liChunk8 24 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk25 : liChunk8 25 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk26 : liChunk8 26 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk27 : liChunk8 27 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk28 : liChunk8 28 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk29 : liChunk8 29 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk30 : liChunk8 30 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk31 : liChunk8 31 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

end QC14.RouteA.Prep.Route
