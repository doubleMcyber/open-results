/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 44, 45 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_352 : psOk 352 = true := by decide +kernel
theorem psOk_353 : psOk 353 = true := by decide +kernel
theorem psOk_354 : psOk 354 = true := by decide +kernel
theorem psOk_355 : psOk 355 = true := by decide +kernel
theorem psOk_356 : psOk 356 = true := by decide +kernel
theorem psOk_357 : psOk 357 = true := by decide +kernel
theorem psOk_358 : psOk 358 = true := by decide +kernel
theorem psOk_359 : psOk 359 = true := by decide +kernel

theorem psChunk044 : liEChunk 8 44 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_352, psOk_353, psOk_354, psOk_355, psOk_356, psOk_357, psOk_358, psOk_359]

theorem psOk_360 : psOk 360 = true := by decide +kernel
theorem psOk_361 : psOk 361 = true := by decide +kernel
theorem psOk_362 : psOk 362 = true := by decide +kernel
theorem psOk_363 : psOk 363 = true := by decide +kernel
theorem psOk_364 : psOk 364 = true := by decide +kernel
theorem psOk_365 : psOk 365 = true := by decide +kernel
theorem psOk_366 : psOk 366 = true := by decide +kernel
theorem psOk_367 : psOk 367 = true := by decide +kernel

theorem psChunk045 : liEChunk 8 45 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_360, psOk_361, psOk_362, psOk_363, psOk_364, psOk_365, psOk_366, psOk_367]

end QC14.RouteA.Prep.Route
