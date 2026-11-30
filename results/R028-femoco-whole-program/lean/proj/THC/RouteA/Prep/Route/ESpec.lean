/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.TagLoad
public import THC.RouteA.Prep.Route.Leaf
public import THC.RouteA.Prep.Route.ESemPTop
public import THC.RouteA.Prep.Route.ESemLM

/-!
# Li outer PREPARE, phase E: re-export and the semantic statements (stage 2)

Imports the proved phase-E modules `TagLoad` (tag XOR, its counts and plane data) and `Leaf`
(phase leaf, measured leaf, counts, parity data, instances). Phase E is complete: the two semantic
statements `liPreSwap_clean` and `liLeaf_clean` are proved (commit 677cf91, via `ESem*`), with
their frozen statements; `liMeasLeaf_cleanUnloads` follows from `liLeaf_clean` through the proved reduction
`liMeasLeaf_cleanUnloads_of`.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select QC14.RouteA.Prep
open Operator QProg Matrix Circuit HermitianMat Real
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowRouteESpec (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (CleanRealizesSet CleanUnloadsSet xorLoadUnitary diagPhaseUnitary
  parityPhaseTable measureXResetAndBranch)

theorem liPreSwap_clean {Var : Type} [Fintype Var] [DecidableEq Var]
    (v : Var) : Solution.CleanDyn.CleanRealizes v (QRegister.block 0 18 (by decide) :
      QRegister 18 130)
      (QRegister.block 18 112 (by decide) : QRegister 112 130)
      (xorLoadUnitary 13 5 8192 liTagTable) (liPreSwap v) := liPreSwap_clean_proof v

theorem liLeaf_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (m : Fin (2 ^ 5)) : Solution.CleanDyn.CleanRealizes v
      (QRegister.block 0 13 (by decide) : QRegister 13 109)
      (QRegister.block 13 96 (by decide) : QRegister 96 109)
      (diagPhaseUnitary 13 8192 (parityPhaseTable 5 liTagTable m))
      (liPhaseLeaf v m) := liLeaf_clean_proof v m

theorem liMeasLeaf_cleanUnloads {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanUnloadsSet v liMLSet liMLTag.image
      ((liMLIdx.concat liMLTag liMLIdx_disj_tag).embedUnitary
        (xorLoadUnitary 13 5 8192 liTagTable)) 1 (liMeasLeaf v) :=
  liMeasLeaf_cleanUnloads_of v (liLeaf_clean v)

end QC14.RouteA.Prep.Route
