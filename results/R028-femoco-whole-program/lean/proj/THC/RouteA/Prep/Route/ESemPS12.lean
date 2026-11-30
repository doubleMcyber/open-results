/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 24, 25 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_192 : psOk 192 = true := by decide +kernel
theorem psOk_193 : psOk 193 = true := by decide +kernel
theorem psOk_194 : psOk 194 = true := by decide +kernel
theorem psOk_195 : psOk 195 = true := by decide +kernel
theorem psOk_196 : psOk 196 = true := by decide +kernel
theorem psOk_197 : psOk 197 = true := by decide +kernel
theorem psOk_198 : psOk 198 = true := by decide +kernel
theorem psOk_199 : psOk 199 = true := by decide +kernel

theorem psChunk024 : liEChunk 8 24 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_192, psOk_193, psOk_194, psOk_195, psOk_196, psOk_197, psOk_198, psOk_199]

theorem psOk_200 : psOk 200 = true := by decide +kernel
theorem psOk_201 : psOk 201 = true := by decide +kernel
theorem psOk_202 : psOk 202 = true := by decide +kernel
theorem psOk_203 : psOk 203 = true := by decide +kernel
theorem psOk_204 : psOk 204 = true := by decide +kernel
theorem psOk_205 : psOk 205 = true := by decide +kernel
theorem psOk_206 : psOk 206 = true := by decide +kernel
theorem psOk_207 : psOk 207 = true := by decide +kernel

theorem psChunk025 : liEChunk 8 25 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_200, psOk_201, psOk_202, psOk_203, psOk_204, psOk_205, psOk_206, psOk_207]

end QC14.RouteA.Prep.Route
