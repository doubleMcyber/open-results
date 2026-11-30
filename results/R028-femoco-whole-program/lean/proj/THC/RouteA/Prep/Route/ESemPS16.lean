/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 32, 33 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_256 : psOk 256 = true := by decide +kernel
theorem psOk_257 : psOk 257 = true := by decide +kernel
theorem psOk_258 : psOk 258 = true := by decide +kernel
theorem psOk_259 : psOk 259 = true := by decide +kernel
theorem psOk_260 : psOk 260 = true := by decide +kernel
theorem psOk_261 : psOk 261 = true := by decide +kernel
theorem psOk_262 : psOk 262 = true := by decide +kernel
theorem psOk_263 : psOk 263 = true := by decide +kernel

theorem psChunk032 : liEChunk 8 32 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_256, psOk_257, psOk_258, psOk_259, psOk_260, psOk_261, psOk_262, psOk_263]

theorem psOk_264 : psOk 264 = true := by decide +kernel
theorem psOk_265 : psOk 265 = true := by decide +kernel
theorem psOk_266 : psOk 266 = true := by decide +kernel
theorem psOk_267 : psOk 267 = true := by decide +kernel
theorem psOk_268 : psOk 268 = true := by decide +kernel
theorem psOk_269 : psOk 269 = true := by decide +kernel
theorem psOk_270 : psOk 270 = true := by decide +kernel
theorem psOk_271 : psOk 271 = true := by decide +kernel

theorem psChunk033 : liEChunk 8 33 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_264, psOk_265, psOk_266, psOk_267, psOk_268, psOk_269, psOk_270, psOk_271]

end QC14.RouteA.Prep.Route
