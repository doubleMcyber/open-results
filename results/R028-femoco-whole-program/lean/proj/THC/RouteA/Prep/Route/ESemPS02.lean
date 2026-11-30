/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 4, 5 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_032 : psOk 32 = true := by decide +kernel
theorem psOk_033 : psOk 33 = true := by decide +kernel
theorem psOk_034 : psOk 34 = true := by decide +kernel
theorem psOk_035 : psOk 35 = true := by decide +kernel
theorem psOk_036 : psOk 36 = true := by decide +kernel
theorem psOk_037 : psOk 37 = true := by decide +kernel
theorem psOk_038 : psOk 38 = true := by decide +kernel
theorem psOk_039 : psOk 39 = true := by decide +kernel

theorem psChunk004 : liEChunk 8 4 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_032, psOk_033, psOk_034, psOk_035, psOk_036, psOk_037, psOk_038, psOk_039]

theorem psOk_040 : psOk 40 = true := by decide +kernel
theorem psOk_041 : psOk 41 = true := by decide +kernel
theorem psOk_042 : psOk 42 = true := by decide +kernel
theorem psOk_043 : psOk 43 = true := by decide +kernel
theorem psOk_044 : psOk 44 = true := by decide +kernel
theorem psOk_045 : psOk 45 = true := by decide +kernel
theorem psOk_046 : psOk 46 = true := by decide +kernel
theorem psOk_047 : psOk 47 = true := by decide +kernel

theorem psChunk005 : liEChunk 8 5 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_040, psOk_041, psOk_042, psOk_043, psOk_044, psOk_045, psOk_046, psOk_047]

end QC14.RouteA.Prep.Route
