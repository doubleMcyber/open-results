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

theorem liDecAddrChunk48 : liChunk8 48 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk49 : liChunk8 49 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk50 : liChunk8 50 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk51 : liChunk8 51 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk52 : liChunk8 52 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk53 : liChunk8 53 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk54 : liChunk8 54 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk55 : liChunk8 55 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk56 : liChunk8 56 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk57 : liChunk8 57 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk58 : liChunk8 58 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk59 : liChunk8 59 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk60 : liChunk8 60 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk61 : liChunk8 61 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk62 : liChunk8 62 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

theorem liDecAddrChunk63 : liChunk8 63 (liAddrOk liDecPlanes liFrame.symm) = true := by
  decide +kernel

end QC14.RouteA.Prep.Route
