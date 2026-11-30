/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemX
public import THC.RouteA.Prep.Route.Leaf

/-! # Li outer PREPARE, phase E: per-value bank checks of the zero leaf `liLeafZeroDyn` -/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select QC14.RouteA.Prep
open Operator QProg Matrix Circuit HermitianMat Real
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation


/-- Wires touched by the bank `liEZHi` (index bits `4..8`, scratch `13..40`, shared `69`). -/
def lzNH (w : ℕ) : Bool :=
  (decide (4 ≤ w) && decide (w < 9)) || (decide (13 ≤ w) && decide (w < 41)) || decide (w = 69)
/-- Wires touched by the bank `liEZFib` (index bits `9..12`, scratch `41..52`, shared `69`). -/
def lzNF (w : ℕ) : Bool :=
  (decide (9 ≤ w) && decide (w < 13)) || (decide (41 ≤ w) && decide (w < 53)) || decide (w = 69)
/-- Wires touched by the bank `liEZLo` (index bits `0..3`, scratch `53..69`). -/
def lzNL (w : ℕ) : Bool := decide (w < 4) || (decide (53 ≤ w) && decide (w < 70))

/-- `c` has no bit on the wires `N` below `109`. -/
def avoidB (N : ℕ → Bool) (c : ℕ) : Bool := (List.range 109).all fun w ↦ !(N w && c.testBit w)

def lzCH (z : ℕ) : ℕ :=
  bankCode liEZHiTop liEZHiR0 liEZHiR1 (liEZHiSteps.map LiETreeStep.toL) liEZHiFin z
def lzCF (z : ℕ) : ℕ :=
  bankCode liEZFibTop liEZFibR0 liEZFibR1 (liEZFibSteps.map LiETreeStep.toL) liEZFibFin z
def lzCL (z : ℕ) : ℕ :=
  bankCode liEZLoTop liEZLoR0 liEZLoR1 (liEZLoSteps.map LiETreeStep.toL) liEZLoFin z

/-- Checks of the hi bank at its own index value `z`. -/
def lzHOk (z : ℕ) : Bool :=
  bankOk liEZHiTop liEZHiR0 liEZHiR1 (liEZHiSteps.map LiETreeStep.toL) z &&
  (unlevelsOk liEZHiUn (cnotsCode liEZHiFin (lzCH z)) &&
  (unbankCode liEZHiTop liEZHiR0 liEZHiR1 liEZHiUn liEZHiFin (lzCH z) == z &&
  (avoidB lzNF (lzCH z) && avoidB lzNL (lzCH z))))
/-- Checks of the fiber bank at its own index value `z`. -/
def lzFOk (z : ℕ) : Bool :=
  bankOk liEZFibTop liEZFibR0 liEZFibR1 (liEZFibSteps.map LiETreeStep.toL) z &&
  (unlevelsOk liEZFibUn (cnotsCode liEZFibFin (lzCF z)) &&
  (unbankCode liEZFibTop liEZFibR0 liEZFibR1 liEZFibUn liEZFibFin (lzCF z) == z &&
  avoidB lzNL (lzCF z)))
/-- Checks of the low bank at its own index value `z`. -/
def lzLOk (z : ℕ) : Bool :=
  bankOk liEZLoTop liEZLoR0 liEZLoR1 (liEZLoSteps.map LiETreeStep.toL) z &&
  (unlevelsOk liEZLoUn (cnotsCode liEZLoFin (lzCL z)) &&
  unbankCode liEZLoTop liEZLoR0 liEZLoR1 liEZLoUn liEZLoFin (lzCL z) == z)

theorem lzHNd : bankNd lzNH liEZHiTop liEZHiR0 liEZHiR1 (liEZHiSteps.map LiETreeStep.toL)
    liEZHiFin = true := by decide +kernel
theorem lzFNd : bankNd lzNF liEZFibTop liEZFibR0 liEZFibR1 (liEZFibSteps.map LiETreeStep.toL)
    liEZFibFin = true := by decide +kernel
theorem lzLNd : bankNd lzNL liEZLoTop liEZLoR0 liEZLoR1 (liEZLoSteps.map LiETreeStep.toL)
    liEZLoFin = true := by decide +kernel
theorem lzHUnNd : unbankNd lzNH liEZHiTop liEZHiR0 liEZHiR1 liEZHiUn liEZHiFin = true := by
  decide +kernel
theorem lzFUnNd : unbankNd lzNF liEZFibTop liEZFibR0 liEZFibR1 liEZFibUn liEZFibFin = true := by
  decide +kernel
theorem lzLUnNd : unbankNd lzNL liEZLoTop liEZLoR0 liEZLoR1 liEZLoUn liEZLoFin = true := by
  decide +kernel
theorem lzHUnW : unlevelsWOk liEZHiUn = true := by decide +kernel
theorem lzFUnW : unlevelsWOk liEZFibUn = true := by decide +kernel
theorem lzLUnW : unlevelsWOk liEZLoUn = true := by decide +kernel

theorem lzH_00 : lzHOk (0 * 2 ^ 4) = true := by decide +kernel
theorem lzH_01 : lzHOk (1 * 2 ^ 4) = true := by decide +kernel
theorem lzH_02 : lzHOk (2 * 2 ^ 4) = true := by decide +kernel
theorem lzH_03 : lzHOk (3 * 2 ^ 4) = true := by decide +kernel
theorem lzH_04 : lzHOk (4 * 2 ^ 4) = true := by decide +kernel
theorem lzH_05 : lzHOk (5 * 2 ^ 4) = true := by decide +kernel
theorem lzH_06 : lzHOk (6 * 2 ^ 4) = true := by decide +kernel
theorem lzH_07 : lzHOk (7 * 2 ^ 4) = true := by decide +kernel
theorem lzH_08 : lzHOk (8 * 2 ^ 4) = true := by decide +kernel
theorem lzH_09 : lzHOk (9 * 2 ^ 4) = true := by decide +kernel
theorem lzH_10 : lzHOk (10 * 2 ^ 4) = true := by decide +kernel
theorem lzH_11 : lzHOk (11 * 2 ^ 4) = true := by decide +kernel
theorem lzH_12 : lzHOk (12 * 2 ^ 4) = true := by decide +kernel
theorem lzH_13 : lzHOk (13 * 2 ^ 4) = true := by decide +kernel
theorem lzH_14 : lzHOk (14 * 2 ^ 4) = true := by decide +kernel
theorem lzH_15 : lzHOk (15 * 2 ^ 4) = true := by decide +kernel
theorem lzH_16 : lzHOk (16 * 2 ^ 4) = true := by decide +kernel
theorem lzH_17 : lzHOk (17 * 2 ^ 4) = true := by decide +kernel
theorem lzH_18 : lzHOk (18 * 2 ^ 4) = true := by decide +kernel
theorem lzH_19 : lzHOk (19 * 2 ^ 4) = true := by decide +kernel
theorem lzH_20 : lzHOk (20 * 2 ^ 4) = true := by decide +kernel
theorem lzH_21 : lzHOk (21 * 2 ^ 4) = true := by decide +kernel
theorem lzH_22 : lzHOk (22 * 2 ^ 4) = true := by decide +kernel
theorem lzH_23 : lzHOk (23 * 2 ^ 4) = true := by decide +kernel
theorem lzH_24 : lzHOk (24 * 2 ^ 4) = true := by decide +kernel
theorem lzH_25 : lzHOk (25 * 2 ^ 4) = true := by decide +kernel
theorem lzH_26 : lzHOk (26 * 2 ^ 4) = true := by decide +kernel
theorem lzH_27 : lzHOk (27 * 2 ^ 4) = true := by decide +kernel
theorem lzH_28 : lzHOk (28 * 2 ^ 4) = true := by decide +kernel
theorem lzH_29 : lzHOk (29 * 2 ^ 4) = true := by decide +kernel
theorem lzH_30 : lzHOk (30 * 2 ^ 4) = true := by decide +kernel
theorem lzH_31 : lzHOk (31 * 2 ^ 4) = true := by decide +kernel
theorem lzF_00 : lzFOk (0 * 2 ^ 9) = true := by decide +kernel
theorem lzF_01 : lzFOk (1 * 2 ^ 9) = true := by decide +kernel
theorem lzF_02 : lzFOk (2 * 2 ^ 9) = true := by decide +kernel
theorem lzF_03 : lzFOk (3 * 2 ^ 9) = true := by decide +kernel
theorem lzF_04 : lzFOk (4 * 2 ^ 9) = true := by decide +kernel
theorem lzF_05 : lzFOk (5 * 2 ^ 9) = true := by decide +kernel
theorem lzF_06 : lzFOk (6 * 2 ^ 9) = true := by decide +kernel
theorem lzF_07 : lzFOk (7 * 2 ^ 9) = true := by decide +kernel
theorem lzF_08 : lzFOk (8 * 2 ^ 9) = true := by decide +kernel
theorem lzF_09 : lzFOk (9 * 2 ^ 9) = true := by decide +kernel
theorem lzF_10 : lzFOk (10 * 2 ^ 9) = true := by decide +kernel
theorem lzF_11 : lzFOk (11 * 2 ^ 9) = true := by decide +kernel
theorem lzF_12 : lzFOk (12 * 2 ^ 9) = true := by decide +kernel
theorem lzF_13 : lzFOk (13 * 2 ^ 9) = true := by decide +kernel
theorem lzF_14 : lzFOk (14 * 2 ^ 9) = true := by decide +kernel
theorem lzF_15 : lzFOk (15 * 2 ^ 9) = true := by decide +kernel
theorem lzL_00 : lzLOk (0) = true := by decide +kernel
theorem lzL_01 : lzLOk (1) = true := by decide +kernel
theorem lzL_02 : lzLOk (2) = true := by decide +kernel
theorem lzL_03 : lzLOk (3) = true := by decide +kernel
theorem lzL_04 : lzLOk (4) = true := by decide +kernel
theorem lzL_05 : lzLOk (5) = true := by decide +kernel
theorem lzL_06 : lzLOk (6) = true := by decide +kernel
theorem lzL_07 : lzLOk (7) = true := by decide +kernel
theorem lzL_08 : lzLOk (8) = true := by decide +kernel
theorem lzL_09 : lzLOk (9) = true := by decide +kernel
theorem lzL_10 : lzLOk (10) = true := by decide +kernel
theorem lzL_11 : lzLOk (11) = true := by decide +kernel
theorem lzL_12 : lzLOk (12) = true := by decide +kernel
theorem lzL_13 : lzLOk (13) = true := by decide +kernel
theorem lzL_14 : lzLOk (14) = true := by decide +kernel
theorem lzL_15 : lzLOk (15) = true := by decide +kernel

theorem lzH_all : ∀ k, k < 32 → lzHOk (k * 2 ^ 4) = true := by
  intro k hk
  interval_cases k
  exacts [lzH_00, lzH_01, lzH_02, lzH_03, lzH_04, lzH_05, lzH_06, lzH_07, lzH_08, lzH_09, lzH_10, lzH_11, lzH_12, lzH_13, lzH_14, lzH_15, lzH_16, lzH_17, lzH_18, lzH_19, lzH_20, lzH_21, lzH_22, lzH_23, lzH_24, lzH_25, lzH_26, lzH_27, lzH_28, lzH_29, lzH_30, lzH_31]

theorem lzF_all : ∀ k, k < 16 → lzFOk (k * 2 ^ 9) = true := by
  intro k hk
  interval_cases k
  exacts [lzF_00, lzF_01, lzF_02, lzF_03, lzF_04, lzF_05, lzF_06, lzF_07, lzF_08, lzF_09, lzF_10, lzF_11, lzF_12, lzF_13, lzF_14, lzF_15]

theorem lzL_all : ∀ k, k < 16 → lzLOk (k) = true := by
  intro k hk
  interval_cases k
  exacts [lzL_00, lzL_01, lzL_02, lzL_03, lzL_04, lzL_05, lzL_06, lzL_07, lzL_08, lzL_09, lzL_10, lzL_11, lzL_12, lzL_13, lzL_14, lzL_15]

end QC14.RouteA.Prep.Route
