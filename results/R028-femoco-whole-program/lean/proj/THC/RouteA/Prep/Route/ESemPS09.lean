/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 18, 19 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_144 : psOk 144 = true := by decide +kernel
theorem psOk_145 : psOk 145 = true := by decide +kernel
theorem psOk_146 : psOk 146 = true := by decide +kernel
theorem psOk_147 : psOk 147 = true := by decide +kernel
theorem psOk_148 : psOk 148 = true := by decide +kernel
theorem psOk_149 : psOk 149 = true := by decide +kernel
theorem psOk_150 : psOk 150 = true := by decide +kernel
theorem psOk_151 : psOk 151 = true := by decide +kernel

theorem psChunk018 : liEChunk 8 18 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_144, psOk_145, psOk_146, psOk_147, psOk_148, psOk_149, psOk_150, psOk_151]

theorem psOk_152 : psOk 152 = true := by decide +kernel
theorem psOk_153 : psOk 153 = true := by decide +kernel
theorem psOk_154 : psOk 154 = true := by decide +kernel
theorem psOk_155 : psOk 155 = true := by decide +kernel
theorem psOk_156 : psOk 156 = true := by decide +kernel
theorem psOk_157 : psOk 157 = true := by decide +kernel
theorem psOk_158 : psOk 158 = true := by decide +kernel
theorem psOk_159 : psOk 159 = true := by decide +kernel

theorem psChunk019 : liEChunk 8 19 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_152, psOk_153, psOk_154, psOk_155, psOk_156, psOk_157, psOk_158, psOk_159]

end QC14.RouteA.Prep.Route
