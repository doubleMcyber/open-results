/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 48, 49 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_384 : psOk 384 = true := by decide +kernel
theorem psOk_385 : psOk 385 = true := by decide +kernel
theorem psOk_386 : psOk 386 = true := by decide +kernel
theorem psOk_387 : psOk 387 = true := by decide +kernel
theorem psOk_388 : psOk 388 = true := by decide +kernel
theorem psOk_389 : psOk 389 = true := by decide +kernel
theorem psOk_390 : psOk 390 = true := by decide +kernel
theorem psOk_391 : psOk 391 = true := by decide +kernel

theorem psChunk048 : liEChunk 8 48 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_384, psOk_385, psOk_386, psOk_387, psOk_388, psOk_389, psOk_390, psOk_391]

theorem psOk_392 : psOk 392 = true := by decide +kernel
theorem psOk_393 : psOk 393 = true := by decide +kernel
theorem psOk_394 : psOk 394 = true := by decide +kernel
theorem psOk_395 : psOk 395 = true := by decide +kernel
theorem psOk_396 : psOk 396 = true := by decide +kernel
theorem psOk_397 : psOk 397 = true := by decide +kernel
theorem psOk_398 : psOk 398 = true := by decide +kernel
theorem psOk_399 : psOk 399 = true := by decide +kernel

theorem psChunk049 : liEChunk 8 49 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_392, psOk_393, psOk_394, psOk_395, psOk_396, psOk_397, psOk_398, psOk_399]

end QC14.RouteA.Prep.Route
