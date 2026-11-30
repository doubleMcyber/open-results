/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 40, 41 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_320 : psOk 320 = true := by decide +kernel
theorem psOk_321 : psOk 321 = true := by decide +kernel
theorem psOk_322 : psOk 322 = true := by decide +kernel
theorem psOk_323 : psOk 323 = true := by decide +kernel
theorem psOk_324 : psOk 324 = true := by decide +kernel
theorem psOk_325 : psOk 325 = true := by decide +kernel
theorem psOk_326 : psOk 326 = true := by decide +kernel
theorem psOk_327 : psOk 327 = true := by decide +kernel

theorem psChunk040 : liEChunk 8 40 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_320, psOk_321, psOk_322, psOk_323, psOk_324, psOk_325, psOk_326, psOk_327]

theorem psOk_328 : psOk 328 = true := by decide +kernel
theorem psOk_329 : psOk 329 = true := by decide +kernel
theorem psOk_330 : psOk 330 = true := by decide +kernel
theorem psOk_331 : psOk 331 = true := by decide +kernel
theorem psOk_332 : psOk 332 = true := by decide +kernel
theorem psOk_333 : psOk 333 = true := by decide +kernel
theorem psOk_334 : psOk 334 = true := by decide +kernel
theorem psOk_335 : psOk 335 = true := by decide +kernel

theorem psChunk041 : liEChunk 8 41 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_328, psOk_329, psOk_330, psOk_331, psOk_332, psOk_333, psOk_334, psOk_335]

end QC14.RouteA.Prep.Route
