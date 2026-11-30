/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 42, 43 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_336 : psOk 336 = true := by decide +kernel
theorem psOk_337 : psOk 337 = true := by decide +kernel
theorem psOk_338 : psOk 338 = true := by decide +kernel
theorem psOk_339 : psOk 339 = true := by decide +kernel
theorem psOk_340 : psOk 340 = true := by decide +kernel
theorem psOk_341 : psOk 341 = true := by decide +kernel
theorem psOk_342 : psOk 342 = true := by decide +kernel
theorem psOk_343 : psOk 343 = true := by decide +kernel

theorem psChunk042 : liEChunk 8 42 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_336, psOk_337, psOk_338, psOk_339, psOk_340, psOk_341, psOk_342, psOk_343]

theorem psOk_344 : psOk 344 = true := by decide +kernel
theorem psOk_345 : psOk 345 = true := by decide +kernel
theorem psOk_346 : psOk 346 = true := by decide +kernel
theorem psOk_347 : psOk 347 = true := by decide +kernel
theorem psOk_348 : psOk 348 = true := by decide +kernel
theorem psOk_349 : psOk 349 = true := by decide +kernel
theorem psOk_350 : psOk 350 = true := by decide +kernel
theorem psOk_351 : psOk 351 = true := by decide +kernel

theorem psChunk043 : liEChunk 8 43 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_344, psOk_345, psOk_346, psOk_347, psOk_348, psOk_349, psOk_350, psOk_351]

end QC14.RouteA.Prep.Route
