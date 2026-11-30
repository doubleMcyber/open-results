/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPT
public import THC.RouteA.Prep.Route.ESemPS00
public import THC.RouteA.Prep.Route.ESemPS01
public import THC.RouteA.Prep.Route.ESemPS02
public import THC.RouteA.Prep.Route.ESemPS03
public import THC.RouteA.Prep.Route.ESemPS04
public import THC.RouteA.Prep.Route.ESemPS05
public import THC.RouteA.Prep.Route.ESemPS06
public import THC.RouteA.Prep.Route.ESemPS07
public import THC.RouteA.Prep.Route.ESemPS08
public import THC.RouteA.Prep.Route.ESemPS09
public import THC.RouteA.Prep.Route.ESemPS10
public import THC.RouteA.Prep.Route.ESemPS11
public import THC.RouteA.Prep.Route.ESemPS12
public import THC.RouteA.Prep.Route.ESemPS13
public import THC.RouteA.Prep.Route.ESemPS14
public import THC.RouteA.Prep.Route.ESemPS15
public import THC.RouteA.Prep.Route.ESemPS16
public import THC.RouteA.Prep.Route.ESemPS17
public import THC.RouteA.Prep.Route.ESemPS18
public import THC.RouteA.Prep.Route.ESemPS19
public import THC.RouteA.Prep.Route.ESemPS20
public import THC.RouteA.Prep.Route.ESemPS21
public import THC.RouteA.Prep.Route.ESemPS22
public import THC.RouteA.Prep.Route.ESemPS23
public import THC.RouteA.Prep.Route.ESemPS24
public import THC.RouteA.Prep.Route.ESemPS25
public import THC.RouteA.Prep.Route.ESemPS26
public import THC.RouteA.Prep.Route.ESemPS27
public import THC.RouteA.Prep.Route.ESemPS28
public import THC.RouteA.Prep.Route.ESemPS29
public import THC.RouteA.Prep.Route.ESemPS30
public import THC.RouteA.Prep.Route.ESemPS31

/-! # Li outer PREPARE, phase E: `liPreSwap` from the 512 per-coordinate checks -/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select QC14.RouteA.Prep
open Operator QProg Matrix Circuit HermitianMat Real
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowRouteESemPTop (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩


/-- The per-coordinate check holds on all 512 selector coordinates (64 chunks of 8). -/
theorem psOk_all : ∀ z, z < 512 → psOk z = true := by
  intro z hz
  refine liEChunk_all (w := 8) (K := 64) (by norm_num) (fun c hc ↦ ?_) z (by omega)
  interval_cases c
  exacts [psChunk000, psChunk001, psChunk002, psChunk003, psChunk004, psChunk005, psChunk006, psChunk007, psChunk008, psChunk009, psChunk010, psChunk011, psChunk012, psChunk013, psChunk014, psChunk015, psChunk016, psChunk017, psChunk018, psChunk019, psChunk020, psChunk021, psChunk022, psChunk023, psChunk024, psChunk025, psChunk026, psChunk027, psChunk028, psChunk029, psChunk030, psChunk031, psChunk032, psChunk033, psChunk034, psChunk035, psChunk036, psChunk037, psChunk038, psChunk039, psChunk040, psChunk041, psChunk042, psChunk043, psChunk044, psChunk045, psChunk046, psChunk047, psChunk048, psChunk049, psChunk050, psChunk051, psChunk052, psChunk053, psChunk054, psChunk055, psChunk056, psChunk057, psChunk058, psChunk059, psChunk060, psChunk061, psChunk062, psChunk063]

/-- The frozen `liPreSwap_clean`, proved. -/
theorem liPreSwap_clean_proof {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    Solution.CleanDyn.CleanRealizes v (QRegister.block 0 18 (by decide) : QRegister 18 130)
      (QRegister.block 18 112 (by decide) : QRegister 112 130)
      (Solution.SelectSwapQROM.xorLoadUnitary 13 5 8192 liTagTable) (liPreSwap v) :=
  liPreSwap_clean_of v psOk_all

end QC14.RouteA.Prep.Route
