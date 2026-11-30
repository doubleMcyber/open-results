/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 8, 9 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_064 : psOk 64 = true := by decide +kernel
theorem psOk_065 : psOk 65 = true := by decide +kernel
theorem psOk_066 : psOk 66 = true := by decide +kernel
theorem psOk_067 : psOk 67 = true := by decide +kernel
theorem psOk_068 : psOk 68 = true := by decide +kernel
theorem psOk_069 : psOk 69 = true := by decide +kernel
theorem psOk_070 : psOk 70 = true := by decide +kernel
theorem psOk_071 : psOk 71 = true := by decide +kernel

theorem psChunk008 : liEChunk 8 8 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_064, psOk_065, psOk_066, psOk_067, psOk_068, psOk_069, psOk_070, psOk_071]

theorem psOk_072 : psOk 72 = true := by decide +kernel
theorem psOk_073 : psOk 73 = true := by decide +kernel
theorem psOk_074 : psOk 74 = true := by decide +kernel
theorem psOk_075 : psOk 75 = true := by decide +kernel
theorem psOk_076 : psOk 76 = true := by decide +kernel
theorem psOk_077 : psOk 77 = true := by decide +kernel
theorem psOk_078 : psOk 78 = true := by decide +kernel
theorem psOk_079 : psOk 79 = true := by decide +kernel

theorem psChunk009 : liEChunk 8 9 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_072, psOk_073, psOk_074, psOk_075, psOk_076, psOk_077, psOk_078, psOk_079]

end QC14.RouteA.Prep.Route
