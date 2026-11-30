/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 50, 51 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_400 : psOk 400 = true := by decide +kernel
theorem psOk_401 : psOk 401 = true := by decide +kernel
theorem psOk_402 : psOk 402 = true := by decide +kernel
theorem psOk_403 : psOk 403 = true := by decide +kernel
theorem psOk_404 : psOk 404 = true := by decide +kernel
theorem psOk_405 : psOk 405 = true := by decide +kernel
theorem psOk_406 : psOk 406 = true := by decide +kernel
theorem psOk_407 : psOk 407 = true := by decide +kernel

theorem psChunk050 : liEChunk 8 50 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_400, psOk_401, psOk_402, psOk_403, psOk_404, psOk_405, psOk_406, psOk_407]

theorem psOk_408 : psOk 408 = true := by decide +kernel
theorem psOk_409 : psOk 409 = true := by decide +kernel
theorem psOk_410 : psOk 410 = true := by decide +kernel
theorem psOk_411 : psOk 411 = true := by decide +kernel
theorem psOk_412 : psOk 412 = true := by decide +kernel
theorem psOk_413 : psOk 413 = true := by decide +kernel
theorem psOk_414 : psOk 414 = true := by decide +kernel
theorem psOk_415 : psOk 415 = true := by decide +kernel

theorem psChunk051 : liEChunk 8 51 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_408, psOk_409, psOk_410, psOk_411, psOk_412, psOk_413, psOk_414, psOk_415]

end QC14.RouteA.Prep.Route
