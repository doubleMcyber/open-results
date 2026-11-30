/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 28, 29 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_224 : psOk 224 = true := by decide +kernel
theorem psOk_225 : psOk 225 = true := by decide +kernel
theorem psOk_226 : psOk 226 = true := by decide +kernel
theorem psOk_227 : psOk 227 = true := by decide +kernel
theorem psOk_228 : psOk 228 = true := by decide +kernel
theorem psOk_229 : psOk 229 = true := by decide +kernel
theorem psOk_230 : psOk 230 = true := by decide +kernel
theorem psOk_231 : psOk 231 = true := by decide +kernel

theorem psChunk028 : liEChunk 8 28 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_224, psOk_225, psOk_226, psOk_227, psOk_228, psOk_229, psOk_230, psOk_231]

theorem psOk_232 : psOk 232 = true := by decide +kernel
theorem psOk_233 : psOk 233 = true := by decide +kernel
theorem psOk_234 : psOk 234 = true := by decide +kernel
theorem psOk_235 : psOk 235 = true := by decide +kernel
theorem psOk_236 : psOk 236 = true := by decide +kernel
theorem psOk_237 : psOk 237 = true := by decide +kernel
theorem psOk_238 : psOk 238 = true := by decide +kernel
theorem psOk_239 : psOk 239 = true := by decide +kernel

theorem psChunk029 : liEChunk 8 29 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_232, psOk_233, psOk_234, psOk_235, psOk_236, psOk_237, psOk_238, psOk_239]

end QC14.RouteA.Prep.Route
