/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 54, 55 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_432 : psOk 432 = true := by decide +kernel
theorem psOk_433 : psOk 433 = true := by decide +kernel
theorem psOk_434 : psOk 434 = true := by decide +kernel
theorem psOk_435 : psOk 435 = true := by decide +kernel
theorem psOk_436 : psOk 436 = true := by decide +kernel
theorem psOk_437 : psOk 437 = true := by decide +kernel
theorem psOk_438 : psOk 438 = true := by decide +kernel
theorem psOk_439 : psOk 439 = true := by decide +kernel

theorem psChunk054 : liEChunk 8 54 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_432, psOk_433, psOk_434, psOk_435, psOk_436, psOk_437, psOk_438, psOk_439]

theorem psOk_440 : psOk 440 = true := by decide +kernel
theorem psOk_441 : psOk 441 = true := by decide +kernel
theorem psOk_442 : psOk 442 = true := by decide +kernel
theorem psOk_443 : psOk 443 = true := by decide +kernel
theorem psOk_444 : psOk 444 = true := by decide +kernel
theorem psOk_445 : psOk 445 = true := by decide +kernel
theorem psOk_446 : psOk 446 = true := by decide +kernel
theorem psOk_447 : psOk 447 = true := by decide +kernel

theorem psChunk055 : liEChunk 8 55 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_440, psOk_441, psOk_442, psOk_443, psOk_444, psOk_445, psOk_446, psOk_447]

end QC14.RouteA.Prep.Route
