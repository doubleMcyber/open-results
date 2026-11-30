/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 22, 23 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_176 : psOk 176 = true := by decide +kernel
theorem psOk_177 : psOk 177 = true := by decide +kernel
theorem psOk_178 : psOk 178 = true := by decide +kernel
theorem psOk_179 : psOk 179 = true := by decide +kernel
theorem psOk_180 : psOk 180 = true := by decide +kernel
theorem psOk_181 : psOk 181 = true := by decide +kernel
theorem psOk_182 : psOk 182 = true := by decide +kernel
theorem psOk_183 : psOk 183 = true := by decide +kernel

theorem psChunk022 : liEChunk 8 22 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_176, psOk_177, psOk_178, psOk_179, psOk_180, psOk_181, psOk_182, psOk_183]

theorem psOk_184 : psOk 184 = true := by decide +kernel
theorem psOk_185 : psOk 185 = true := by decide +kernel
theorem psOk_186 : psOk 186 = true := by decide +kernel
theorem psOk_187 : psOk 187 = true := by decide +kernel
theorem psOk_188 : psOk 188 = true := by decide +kernel
theorem psOk_189 : psOk 189 = true := by decide +kernel
theorem psOk_190 : psOk 190 = true := by decide +kernel
theorem psOk_191 : psOk 191 = true := by decide +kernel

theorem psChunk023 : liEChunk 8 23 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_184, psOk_185, psOk_186, psOk_187, psOk_188, psOk_189, psOk_190, psOk_191]

end QC14.RouteA.Prep.Route
