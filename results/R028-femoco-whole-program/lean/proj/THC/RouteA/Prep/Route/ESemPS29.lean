/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 58, 59 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_464 : psOk 464 = true := by decide +kernel
theorem psOk_465 : psOk 465 = true := by decide +kernel
theorem psOk_466 : psOk 466 = true := by decide +kernel
theorem psOk_467 : psOk 467 = true := by decide +kernel
theorem psOk_468 : psOk 468 = true := by decide +kernel
theorem psOk_469 : psOk 469 = true := by decide +kernel
theorem psOk_470 : psOk 470 = true := by decide +kernel
theorem psOk_471 : psOk 471 = true := by decide +kernel

theorem psChunk058 : liEChunk 8 58 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_464, psOk_465, psOk_466, psOk_467, psOk_468, psOk_469, psOk_470, psOk_471]

theorem psOk_472 : psOk 472 = true := by decide +kernel
theorem psOk_473 : psOk 473 = true := by decide +kernel
theorem psOk_474 : psOk 474 = true := by decide +kernel
theorem psOk_475 : psOk 475 = true := by decide +kernel
theorem psOk_476 : psOk 476 = true := by decide +kernel
theorem psOk_477 : psOk 477 = true := by decide +kernel
theorem psOk_478 : psOk 478 = true := by decide +kernel
theorem psOk_479 : psOk 479 = true := by decide +kernel

theorem psChunk059 : liEChunk 8 59 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_472, psOk_473, psOk_474, psOk_475, psOk_476, psOk_477, psOk_478, psOk_479]

end QC14.RouteA.Prep.Route
