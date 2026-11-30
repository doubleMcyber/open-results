/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 52, 53 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_416 : psOk 416 = true := by decide +kernel
theorem psOk_417 : psOk 417 = true := by decide +kernel
theorem psOk_418 : psOk 418 = true := by decide +kernel
theorem psOk_419 : psOk 419 = true := by decide +kernel
theorem psOk_420 : psOk 420 = true := by decide +kernel
theorem psOk_421 : psOk 421 = true := by decide +kernel
theorem psOk_422 : psOk 422 = true := by decide +kernel
theorem psOk_423 : psOk 423 = true := by decide +kernel

theorem psChunk052 : liEChunk 8 52 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_416, psOk_417, psOk_418, psOk_419, psOk_420, psOk_421, psOk_422, psOk_423]

theorem psOk_424 : psOk 424 = true := by decide +kernel
theorem psOk_425 : psOk 425 = true := by decide +kernel
theorem psOk_426 : psOk 426 = true := by decide +kernel
theorem psOk_427 : psOk 427 = true := by decide +kernel
theorem psOk_428 : psOk 428 = true := by decide +kernel
theorem psOk_429 : psOk 429 = true := by decide +kernel
theorem psOk_430 : psOk 430 = true := by decide +kernel
theorem psOk_431 : psOk 431 = true := by decide +kernel

theorem psChunk053 : liEChunk 8 53 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_424, psOk_425, psOk_426, psOk_427, psOk_428, psOk_429, psOk_430, psOk_431]

end QC14.RouteA.Prep.Route
