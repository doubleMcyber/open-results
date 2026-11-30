/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 0, 1 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_000 : psOk 0 = true := by decide +kernel
theorem psOk_001 : psOk 1 = true := by decide +kernel
theorem psOk_002 : psOk 2 = true := by decide +kernel
theorem psOk_003 : psOk 3 = true := by decide +kernel
theorem psOk_004 : psOk 4 = true := by decide +kernel
theorem psOk_005 : psOk 5 = true := by decide +kernel
theorem psOk_006 : psOk 6 = true := by decide +kernel
theorem psOk_007 : psOk 7 = true := by decide +kernel

theorem psChunk000 : liEChunk 8 0 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_000, psOk_001, psOk_002, psOk_003, psOk_004, psOk_005, psOk_006, psOk_007]

theorem psOk_008 : psOk 8 = true := by decide +kernel
theorem psOk_009 : psOk 9 = true := by decide +kernel
theorem psOk_010 : psOk 10 = true := by decide +kernel
theorem psOk_011 : psOk 11 = true := by decide +kernel
theorem psOk_012 : psOk 12 = true := by decide +kernel
theorem psOk_013 : psOk 13 = true := by decide +kernel
theorem psOk_014 : psOk 14 = true := by decide +kernel
theorem psOk_015 : psOk 15 = true := by decide +kernel

theorem psChunk001 : liEChunk 8 1 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_008, psOk_009, psOk_010, psOk_011, psOk_012, psOk_013, psOk_014, psOk_015]

end QC14.RouteA.Prep.Route
