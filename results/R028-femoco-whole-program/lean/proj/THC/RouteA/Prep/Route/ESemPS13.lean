/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 26, 27 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_208 : psOk 208 = true := by decide +kernel
theorem psOk_209 : psOk 209 = true := by decide +kernel
theorem psOk_210 : psOk 210 = true := by decide +kernel
theorem psOk_211 : psOk 211 = true := by decide +kernel
theorem psOk_212 : psOk 212 = true := by decide +kernel
theorem psOk_213 : psOk 213 = true := by decide +kernel
theorem psOk_214 : psOk 214 = true := by decide +kernel
theorem psOk_215 : psOk 215 = true := by decide +kernel

theorem psChunk026 : liEChunk 8 26 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_208, psOk_209, psOk_210, psOk_211, psOk_212, psOk_213, psOk_214, psOk_215]

theorem psOk_216 : psOk 216 = true := by decide +kernel
theorem psOk_217 : psOk 217 = true := by decide +kernel
theorem psOk_218 : psOk 218 = true := by decide +kernel
theorem psOk_219 : psOk 219 = true := by decide +kernel
theorem psOk_220 : psOk 220 = true := by decide +kernel
theorem psOk_221 : psOk 221 = true := by decide +kernel
theorem psOk_222 : psOk 222 = true := by decide +kernel
theorem psOk_223 : psOk 223 = true := by decide +kernel

theorem psChunk027 : liEChunk 8 27 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_216, psOk_217, psOk_218, psOk_219, psOk_220, psOk_221, psOk_222, psOk_223]

end QC14.RouteA.Prep.Route
