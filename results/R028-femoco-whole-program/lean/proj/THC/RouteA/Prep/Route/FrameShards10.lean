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

theorem liEncAddrChunk48 : liChunk8 48 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk49 : liChunk8 49 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk50 : liChunk8 50 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk51 : liChunk8 51 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk52 : liChunk8 52 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk53 : liChunk8 53 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk54 : liChunk8 54 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk55 : liChunk8 55 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk56 : liChunk8 56 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk57 : liChunk8 57 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk58 : liChunk8 58 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk59 : liChunk8 59 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk60 : liChunk8 60 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk61 : liChunk8 61 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk62 : liChunk8 62 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

theorem liEncAddrChunk63 : liChunk8 63 (liAddrOk liEncPlanes liFrame) = true := by
  decide +kernel

end QC14.RouteA.Prep.Route
