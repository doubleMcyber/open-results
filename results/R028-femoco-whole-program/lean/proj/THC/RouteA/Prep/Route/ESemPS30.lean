/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 60, 61 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_480 : psOk 480 = true := by decide +kernel
theorem psOk_481 : psOk 481 = true := by decide +kernel
theorem psOk_482 : psOk 482 = true := by decide +kernel
theorem psOk_483 : psOk 483 = true := by decide +kernel
theorem psOk_484 : psOk 484 = true := by decide +kernel
theorem psOk_485 : psOk 485 = true := by decide +kernel
theorem psOk_486 : psOk 486 = true := by decide +kernel
theorem psOk_487 : psOk 487 = true := by decide +kernel

theorem psChunk060 : liEChunk 8 60 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_480, psOk_481, psOk_482, psOk_483, psOk_484, psOk_485, psOk_486, psOk_487]

theorem psOk_488 : psOk 488 = true := by decide +kernel
theorem psOk_489 : psOk 489 = true := by decide +kernel
theorem psOk_490 : psOk 490 = true := by decide +kernel
theorem psOk_491 : psOk 491 = true := by decide +kernel
theorem psOk_492 : psOk 492 = true := by decide +kernel
theorem psOk_493 : psOk 493 = true := by decide +kernel
theorem psOk_494 : psOk 494 = true := by decide +kernel
theorem psOk_495 : psOk 495 = true := by decide +kernel

theorem psChunk061 : liEChunk 8 61 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_488, psOk_489, psOk_490, psOk_491, psOk_492, psOk_493, psOk_494, psOk_495]

end QC14.RouteA.Prep.Route
