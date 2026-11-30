/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 2, 3 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_016 : psOk 16 = true := by decide +kernel
theorem psOk_017 : psOk 17 = true := by decide +kernel
theorem psOk_018 : psOk 18 = true := by decide +kernel
theorem psOk_019 : psOk 19 = true := by decide +kernel
theorem psOk_020 : psOk 20 = true := by decide +kernel
theorem psOk_021 : psOk 21 = true := by decide +kernel
theorem psOk_022 : psOk 22 = true := by decide +kernel
theorem psOk_023 : psOk 23 = true := by decide +kernel

theorem psChunk002 : liEChunk 8 2 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_016, psOk_017, psOk_018, psOk_019, psOk_020, psOk_021, psOk_022, psOk_023]

theorem psOk_024 : psOk 24 = true := by decide +kernel
theorem psOk_025 : psOk 25 = true := by decide +kernel
theorem psOk_026 : psOk 26 = true := by decide +kernel
theorem psOk_027 : psOk 27 = true := by decide +kernel
theorem psOk_028 : psOk 28 = true := by decide +kernel
theorem psOk_029 : psOk 29 = true := by decide +kernel
theorem psOk_030 : psOk 30 = true := by decide +kernel
theorem psOk_031 : psOk 31 = true := by decide +kernel

theorem psChunk003 : liEChunk 8 3 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_024, psOk_025, psOk_026, psOk_027, psOk_028, psOk_029, psOk_030, psOk_031]

end QC14.RouteA.Prep.Route
