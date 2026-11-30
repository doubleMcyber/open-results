/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 56, 57 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_448 : psOk 448 = true := by decide +kernel
theorem psOk_449 : psOk 449 = true := by decide +kernel
theorem psOk_450 : psOk 450 = true := by decide +kernel
theorem psOk_451 : psOk 451 = true := by decide +kernel
theorem psOk_452 : psOk 452 = true := by decide +kernel
theorem psOk_453 : psOk 453 = true := by decide +kernel
theorem psOk_454 : psOk 454 = true := by decide +kernel
theorem psOk_455 : psOk 455 = true := by decide +kernel

theorem psChunk056 : liEChunk 8 56 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_448, psOk_449, psOk_450, psOk_451, psOk_452, psOk_453, psOk_454, psOk_455]

theorem psOk_456 : psOk 456 = true := by decide +kernel
theorem psOk_457 : psOk 457 = true := by decide +kernel
theorem psOk_458 : psOk 458 = true := by decide +kernel
theorem psOk_459 : psOk 459 = true := by decide +kernel
theorem psOk_460 : psOk 460 = true := by decide +kernel
theorem psOk_461 : psOk 461 = true := by decide +kernel
theorem psOk_462 : psOk 462 = true := by decide +kernel
theorem psOk_463 : psOk 463 = true := by decide +kernel

theorem psChunk057 : liEChunk 8 57 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_456, psOk_457, psOk_458, psOk_459, psOk_460, psOk_461, psOk_462, psOk_463]

end QC14.RouteA.Prep.Route
