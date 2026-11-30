/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 36, 37 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_288 : psOk 288 = true := by decide +kernel
theorem psOk_289 : psOk 289 = true := by decide +kernel
theorem psOk_290 : psOk 290 = true := by decide +kernel
theorem psOk_291 : psOk 291 = true := by decide +kernel
theorem psOk_292 : psOk 292 = true := by decide +kernel
theorem psOk_293 : psOk 293 = true := by decide +kernel
theorem psOk_294 : psOk 294 = true := by decide +kernel
theorem psOk_295 : psOk 295 = true := by decide +kernel

theorem psChunk036 : liEChunk 8 36 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_288, psOk_289, psOk_290, psOk_291, psOk_292, psOk_293, psOk_294, psOk_295]

theorem psOk_296 : psOk 296 = true := by decide +kernel
theorem psOk_297 : psOk 297 = true := by decide +kernel
theorem psOk_298 : psOk 298 = true := by decide +kernel
theorem psOk_299 : psOk 299 = true := by decide +kernel
theorem psOk_300 : psOk 300 = true := by decide +kernel
theorem psOk_301 : psOk 301 = true := by decide +kernel
theorem psOk_302 : psOk 302 = true := by decide +kernel
theorem psOk_303 : psOk 303 = true := by decide +kernel

theorem psChunk037 : liEChunk 8 37 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_296, psOk_297, psOk_298, psOk_299, psOk_300, psOk_301, psOk_302, psOk_303]

end QC14.RouteA.Prep.Route
