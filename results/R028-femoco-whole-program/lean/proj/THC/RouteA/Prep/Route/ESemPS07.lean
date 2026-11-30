/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 14, 15 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_112 : psOk 112 = true := by decide +kernel
theorem psOk_113 : psOk 113 = true := by decide +kernel
theorem psOk_114 : psOk 114 = true := by decide +kernel
theorem psOk_115 : psOk 115 = true := by decide +kernel
theorem psOk_116 : psOk 116 = true := by decide +kernel
theorem psOk_117 : psOk 117 = true := by decide +kernel
theorem psOk_118 : psOk 118 = true := by decide +kernel
theorem psOk_119 : psOk 119 = true := by decide +kernel

theorem psChunk014 : liEChunk 8 14 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_112, psOk_113, psOk_114, psOk_115, psOk_116, psOk_117, psOk_118, psOk_119]

theorem psOk_120 : psOk 120 = true := by decide +kernel
theorem psOk_121 : psOk 121 = true := by decide +kernel
theorem psOk_122 : psOk 122 = true := by decide +kernel
theorem psOk_123 : psOk 123 = true := by decide +kernel
theorem psOk_124 : psOk 124 = true := by decide +kernel
theorem psOk_125 : psOk 125 = true := by decide +kernel
theorem psOk_126 : psOk 126 = true := by decide +kernel
theorem psOk_127 : psOk 127 = true := by decide +kernel

theorem psChunk015 : liEChunk 8 15 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_120, psOk_121, psOk_122, psOk_123, psOk_124, psOk_125, psOk_126, psOk_127]

end QC14.RouteA.Prep.Route
