/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 30, 31 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_240 : psOk 240 = true := by decide +kernel
theorem psOk_241 : psOk 241 = true := by decide +kernel
theorem psOk_242 : psOk 242 = true := by decide +kernel
theorem psOk_243 : psOk 243 = true := by decide +kernel
theorem psOk_244 : psOk 244 = true := by decide +kernel
theorem psOk_245 : psOk 245 = true := by decide +kernel
theorem psOk_246 : psOk 246 = true := by decide +kernel
theorem psOk_247 : psOk 247 = true := by decide +kernel

theorem psChunk030 : liEChunk 8 30 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_240, psOk_241, psOk_242, psOk_243, psOk_244, psOk_245, psOk_246, psOk_247]

theorem psOk_248 : psOk 248 = true := by decide +kernel
theorem psOk_249 : psOk 249 = true := by decide +kernel
theorem psOk_250 : psOk 250 = true := by decide +kernel
theorem psOk_251 : psOk 251 = true := by decide +kernel
theorem psOk_252 : psOk 252 = true := by decide +kernel
theorem psOk_253 : psOk 253 = true := by decide +kernel
theorem psOk_254 : psOk 254 = true := by decide +kernel
theorem psOk_255 : psOk 255 = true := by decide +kernel

theorem psChunk031 : liEChunk 8 31 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_248, psOk_249, psOk_250, psOk_251, psOk_252, psOk_253, psOk_254, psOk_255]

end QC14.RouteA.Prep.Route
