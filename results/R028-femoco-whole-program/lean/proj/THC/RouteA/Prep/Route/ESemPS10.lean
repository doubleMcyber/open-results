/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 20, 21 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_160 : psOk 160 = true := by decide +kernel
theorem psOk_161 : psOk 161 = true := by decide +kernel
theorem psOk_162 : psOk 162 = true := by decide +kernel
theorem psOk_163 : psOk 163 = true := by decide +kernel
theorem psOk_164 : psOk 164 = true := by decide +kernel
theorem psOk_165 : psOk 165 = true := by decide +kernel
theorem psOk_166 : psOk 166 = true := by decide +kernel
theorem psOk_167 : psOk 167 = true := by decide +kernel

theorem psChunk020 : liEChunk 8 20 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_160, psOk_161, psOk_162, psOk_163, psOk_164, psOk_165, psOk_166, psOk_167]

theorem psOk_168 : psOk 168 = true := by decide +kernel
theorem psOk_169 : psOk 169 = true := by decide +kernel
theorem psOk_170 : psOk 170 = true := by decide +kernel
theorem psOk_171 : psOk 171 = true := by decide +kernel
theorem psOk_172 : psOk 172 = true := by decide +kernel
theorem psOk_173 : psOk 173 = true := by decide +kernel
theorem psOk_174 : psOk 174 = true := by decide +kernel
theorem psOk_175 : psOk 175 = true := by decide +kernel

theorem psChunk021 : liEChunk 8 21 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_168, psOk_169, psOk_170, psOk_171, psOk_172, psOk_173, psOk_174, psOk_175]

end QC14.RouteA.Prep.Route
