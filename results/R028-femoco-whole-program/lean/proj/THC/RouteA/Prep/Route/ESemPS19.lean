/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 38, 39 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_304 : psOk 304 = true := by decide +kernel
theorem psOk_305 : psOk 305 = true := by decide +kernel
theorem psOk_306 : psOk 306 = true := by decide +kernel
theorem psOk_307 : psOk 307 = true := by decide +kernel
theorem psOk_308 : psOk 308 = true := by decide +kernel
theorem psOk_309 : psOk 309 = true := by decide +kernel
theorem psOk_310 : psOk 310 = true := by decide +kernel
theorem psOk_311 : psOk 311 = true := by decide +kernel

theorem psChunk038 : liEChunk 8 38 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_304, psOk_305, psOk_306, psOk_307, psOk_308, psOk_309, psOk_310, psOk_311]

theorem psOk_312 : psOk 312 = true := by decide +kernel
theorem psOk_313 : psOk 313 = true := by decide +kernel
theorem psOk_314 : psOk 314 = true := by decide +kernel
theorem psOk_315 : psOk 315 = true := by decide +kernel
theorem psOk_316 : psOk 316 = true := by decide +kernel
theorem psOk_317 : psOk 317 = true := by decide +kernel
theorem psOk_318 : psOk 318 = true := by decide +kernel
theorem psOk_319 : psOk 319 = true := by decide +kernel

theorem psChunk039 : liEChunk 8 39 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_312, psOk_313, psOk_314, psOk_315, psOk_316, psOk_317, psOk_318, psOk_319]

end QC14.RouteA.Prep.Route
