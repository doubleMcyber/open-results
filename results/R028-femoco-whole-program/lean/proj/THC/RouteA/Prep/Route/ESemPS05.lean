/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 10, 11 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_080 : psOk 80 = true := by decide +kernel
theorem psOk_081 : psOk 81 = true := by decide +kernel
theorem psOk_082 : psOk 82 = true := by decide +kernel
theorem psOk_083 : psOk 83 = true := by decide +kernel
theorem psOk_084 : psOk 84 = true := by decide +kernel
theorem psOk_085 : psOk 85 = true := by decide +kernel
theorem psOk_086 : psOk 86 = true := by decide +kernel
theorem psOk_087 : psOk 87 = true := by decide +kernel

theorem psChunk010 : liEChunk 8 10 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_080, psOk_081, psOk_082, psOk_083, psOk_084, psOk_085, psOk_086, psOk_087]

theorem psOk_088 : psOk 88 = true := by decide +kernel
theorem psOk_089 : psOk 89 = true := by decide +kernel
theorem psOk_090 : psOk 90 = true := by decide +kernel
theorem psOk_091 : psOk 91 = true := by decide +kernel
theorem psOk_092 : psOk 92 = true := by decide +kernel
theorem psOk_093 : psOk 93 = true := by decide +kernel
theorem psOk_094 : psOk 94 = true := by decide +kernel
theorem psOk_095 : psOk 95 = true := by decide +kernel

theorem psChunk011 : liEChunk 8 11 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_088, psOk_089, psOk_090, psOk_091, psOk_092, psOk_093, psOk_094, psOk_095]

end QC14.RouteA.Prep.Route
