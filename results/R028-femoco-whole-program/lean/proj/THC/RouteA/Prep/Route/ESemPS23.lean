/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 46, 47 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_368 : psOk 368 = true := by decide +kernel
theorem psOk_369 : psOk 369 = true := by decide +kernel
theorem psOk_370 : psOk 370 = true := by decide +kernel
theorem psOk_371 : psOk 371 = true := by decide +kernel
theorem psOk_372 : psOk 372 = true := by decide +kernel
theorem psOk_373 : psOk 373 = true := by decide +kernel
theorem psOk_374 : psOk 374 = true := by decide +kernel
theorem psOk_375 : psOk 375 = true := by decide +kernel

theorem psChunk046 : liEChunk 8 46 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_368, psOk_369, psOk_370, psOk_371, psOk_372, psOk_373, psOk_374, psOk_375]

theorem psOk_376 : psOk 376 = true := by decide +kernel
theorem psOk_377 : psOk 377 = true := by decide +kernel
theorem psOk_378 : psOk 378 = true := by decide +kernel
theorem psOk_379 : psOk 379 = true := by decide +kernel
theorem psOk_380 : psOk 380 = true := by decide +kernel
theorem psOk_381 : psOk 381 = true := by decide +kernel
theorem psOk_382 : psOk 382 = true := by decide +kernel
theorem psOk_383 : psOk 383 = true := by decide +kernel

theorem psChunk047 : liEChunk 8 47 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_376, psOk_377, psOk_378, psOk_379, psOk_380, psOk_381, psOk_382, psOk_383]

end QC14.RouteA.Prep.Route
