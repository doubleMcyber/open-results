/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-! # Li outer PREPARE, phase E: per-coordinate checks of `liPreSwap`, chunks 6, 7 -/

@[expose] public section

namespace QC14.RouteA.Prep.Route

theorem psOk_048 : psOk 48 = true := by decide +kernel
theorem psOk_049 : psOk 49 = true := by decide +kernel
theorem psOk_050 : psOk 50 = true := by decide +kernel
theorem psOk_051 : psOk 51 = true := by decide +kernel
theorem psOk_052 : psOk 52 = true := by decide +kernel
theorem psOk_053 : psOk 53 = true := by decide +kernel
theorem psOk_054 : psOk 54 = true := by decide +kernel
theorem psOk_055 : psOk 55 = true := by decide +kernel

theorem psChunk006 : liEChunk 8 6 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_048, psOk_049, psOk_050, psOk_051, psOk_052, psOk_053, psOk_054, psOk_055]

theorem psOk_056 : psOk 56 = true := by decide +kernel
theorem psOk_057 : psOk 57 = true := by decide +kernel
theorem psOk_058 : psOk 58 = true := by decide +kernel
theorem psOk_059 : psOk 59 = true := by decide +kernel
theorem psOk_060 : psOk 60 = true := by decide +kernel
theorem psOk_061 : psOk 61 = true := by decide +kernel
theorem psOk_062 : psOk 62 = true := by decide +kernel
theorem psOk_063 : psOk 63 = true := by decide +kernel

theorem psChunk007 : liEChunk 8 7 psOk = true := by
  refine List.all_eq_true.2 fun i hi ↦ ?_
  have h := List.mem_range.1 hi
  interval_cases i
  exacts [psOk_056, psOk_057, psOk_058, psOk_059, psOk_060, psOk_061, psOk_062, psOk_063]

end QC14.RouteA.Prep.Route
