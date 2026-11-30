/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 62, 63 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_496 : psOk 496 = true := by decide +kernel
theorem psOk_497 : psOk 497 = true := by decide +kernel
theorem psOk_498 : psOk 498 = true := by decide +kernel
theorem psOk_499 : psOk 499 = true := by decide +kernel
theorem psOk_500 : psOk 500 = true := by decide +kernel
theorem psOk_501 : psOk 501 = true := by decide +kernel
theorem psOk_502 : psOk 502 = true := by decide +kernel
theorem psOk_503 : psOk 503 = true := by decide +kernel

theorem psChunk062 : liEChunk 8 62 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_496, psOk_497, psOk_498, psOk_499, psOk_500, psOk_501, psOk_502, psOk_503]

theorem psOk_504 : psOk 504 = true := by decide +kernel
theorem psOk_505 : psOk 505 = true := by decide +kernel
theorem psOk_506 : psOk 506 = true := by decide +kernel
theorem psOk_507 : psOk 507 = true := by decide +kernel
theorem psOk_508 : psOk 508 = true := by decide +kernel
theorem psOk_509 : psOk 509 = true := by decide +kernel
theorem psOk_510 : psOk 510 = true := by decide +kernel
theorem psOk_511 : psOk 511 = true := by decide +kernel

theorem psChunk063 : liEChunk 8 63 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_504, psOk_505, psOk_506, psOk_507, psOk_508, psOk_509, psOk_510, psOk_511]

end QC14.RouteA.Prep.Route
