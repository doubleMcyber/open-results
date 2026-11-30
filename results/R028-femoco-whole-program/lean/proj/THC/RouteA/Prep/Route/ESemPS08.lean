/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 16, 17 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_128 : psOk 128 = true := by decide +kernel
theorem psOk_129 : psOk 129 = true := by decide +kernel
theorem psOk_130 : psOk 130 = true := by decide +kernel
theorem psOk_131 : psOk 131 = true := by decide +kernel
theorem psOk_132 : psOk 132 = true := by decide +kernel
theorem psOk_133 : psOk 133 = true := by decide +kernel
theorem psOk_134 : psOk 134 = true := by decide +kernel
theorem psOk_135 : psOk 135 = true := by decide +kernel

theorem psChunk016 : liEChunk 8 16 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_128, psOk_129, psOk_130, psOk_131, psOk_132, psOk_133, psOk_134, psOk_135]

theorem psOk_136 : psOk 136 = true := by decide +kernel
theorem psOk_137 : psOk 137 = true := by decide +kernel
theorem psOk_138 : psOk 138 = true := by decide +kernel
theorem psOk_139 : psOk 139 = true := by decide +kernel
theorem psOk_140 : psOk 140 = true := by decide +kernel
theorem psOk_141 : psOk 141 = true := by decide +kernel
theorem psOk_142 : psOk 142 = true := by decide +kernel
theorem psOk_143 : psOk 143 = true := by decide +kernel

theorem psChunk017 : liEChunk 8 17 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_136, psOk_137, psOk_138, psOk_139, psOk_140, psOk_141, psOk_142, psOk_143]

end QC14.RouteA.Prep.Route
