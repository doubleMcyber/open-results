/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 12, 13 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_096 : psOk 96 = true := by decide +kernel
theorem psOk_097 : psOk 97 = true := by decide +kernel
theorem psOk_098 : psOk 98 = true := by decide +kernel
theorem psOk_099 : psOk 99 = true := by decide +kernel
theorem psOk_100 : psOk 100 = true := by decide +kernel
theorem psOk_101 : psOk 101 = true := by decide +kernel
theorem psOk_102 : psOk 102 = true := by decide +kernel
theorem psOk_103 : psOk 103 = true := by decide +kernel

theorem psChunk012 : liEChunk 8 12 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_096, psOk_097, psOk_098, psOk_099, psOk_100, psOk_101, psOk_102, psOk_103]

theorem psOk_104 : psOk 104 = true := by decide +kernel
theorem psOk_105 : psOk 105 = true := by decide +kernel
theorem psOk_106 : psOk 106 = true := by decide +kernel
theorem psOk_107 : psOk 107 = true := by decide +kernel
theorem psOk_108 : psOk 108 = true := by decide +kernel
theorem psOk_109 : psOk 109 = true := by decide +kernel
theorem psOk_110 : psOk 110 = true := by decide +kernel
theorem psOk_111 : psOk 111 = true := by decide +kernel

theorem psChunk013 : liEChunk 8 13 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_104, psOk_105, psOk_106, psOk_107, psOk_108, psOk_109, psOk_110, psOk_111]

end QC14.RouteA.Prep.Route
