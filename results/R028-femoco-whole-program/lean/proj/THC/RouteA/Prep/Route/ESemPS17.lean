/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 34, 35 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_272 : psOk 272 = true := by decide +kernel
theorem psOk_273 : psOk 273 = true := by decide +kernel
theorem psOk_274 : psOk 274 = true := by decide +kernel
theorem psOk_275 : psOk 275 = true := by decide +kernel
theorem psOk_276 : psOk 276 = true := by decide +kernel
theorem psOk_277 : psOk 277 = true := by decide +kernel
theorem psOk_278 : psOk 278 = true := by decide +kernel
theorem psOk_279 : psOk 279 = true := by decide +kernel

theorem psChunk034 : liEChunk 8 34 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_272, psOk_273, psOk_274, psOk_275, psOk_276, psOk_277, psOk_278, psOk_279]

theorem psOk_280 : psOk 280 = true := by decide +kernel
theorem psOk_281 : psOk 281 = true := by decide +kernel
theorem psOk_282 : psOk 282 = true := by decide +kernel
theorem psOk_283 : psOk 283 = true := by decide +kernel
theorem psOk_284 : psOk 284 = true := by decide +kernel
theorem psOk_285 : psOk 285 = true := by decide +kernel
theorem psOk_286 : psOk 286 = true := by decide +kernel
theorem psOk_287 : psOk 287 = true := by decide +kernel

theorem psChunk035 : liEChunk 8 35 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_280, psOk_281, psOk_282, psOk_283, psOk_284, psOk_285, psOk_286, psOk_287]

end QC14.RouteA.Prep.Route
