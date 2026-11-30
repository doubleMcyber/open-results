/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemX

/-!
# Li outer PREPARE, phase E: per-coordinate checks of the tag XOR `liPreSwap`

`psOk z` collects, for one private coordinate `z < 512`, every per-code check of the blocks of
`liPreSwap` on the code `z`, the plane bits against `liTagPlaneVal`, the selector stage on all 16
packet values (`psBq`), the phase cancellation and the return to `z`. The tag and packet bits are
handled by transparency (`ESemX`), so only the 512 private coordinates are evaluated.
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

/-- Codes of `z` after the hi bank, lo bank, planes, plane erases, lo unbank and hi unbank. -/
def psC1 (z : ℕ) : ℕ :=
  bankCode liETHiTop liETHiR0 liETHiR1 (liETHiSteps.map LiETreeStep.toL) liETHiFin z
def psC2 (z : ℕ) : ℕ :=
  bankCode liETLoTop liETLoR0 liETLoR1 (liETLoSteps.map LiETreeStep.toL) liETLoFin (psC1 z)
def psC3 (z : ℕ) : ℕ := planesCode liETT liETD liETD_ne liETPlanes (psC2 z)
def psC4 (z : ℕ) : ℕ := planeErasesCode liETPlanes (psC3 z)
def psC6 (z : ℕ) : ℕ := unbankCode liETLoTop liETLoR0 liETLoR1 liETLoUn liETLoFin (psC4 z)
def psC7 (z : ℕ) : ℕ := unbankCode liETHiTop liETHiR0 liETHiR1 liETHiUn liETHiFin (psC6 z)

/-- The tag bits `13..17` as a code. -/
def tagX (b : Fin 5 → Bool) : ℕ :=
  (if b 0 then 2 ^ 13 else 0) ^^^ (if b 1 then 2 ^ 14 else 0) ^^^ (if b 2 then 2 ^ 15 else 0) ^^^
    (if b 3 then 2 ^ 16 else 0) ^^^ (if b 4 then 2 ^ 17 else 0)

/-- The packet value `q` as `ZMod 2` digits. -/
def psQ (q : ℕ) (i : Fin 4) : ZMod 2 := b2z (q.testBit i.val)

/-- Tag bit `j` written by the selector stage on the plane bits of `x` and packet `q`. -/
def psTagBit (x q : ℕ) (j : Fin 5) : Bool :=
  (liKeepSel8 (fun i ↦ b2z (x.testBit (80 + i.val))) (psQ q) == 0) && x.testBit (88 + j.val)

/-- The selector stage on the code `x` with packet `q`. -/
def psBq (x q : ℕ) : Bool :=
  andsOk liETAnds (x ^^^ q * 2 ^ 9) &&
  (measErasesOk liETMuxErase (andsCode liETAnds (x ^^^ q * 2 ^ 9)) &&
  (measErasesCode liETMuxErase (andsCode liETAnds (x ^^^ q * 2 ^ 9)) ==
    (x ^^^ q * 2 ^ 9) ^^^ tagX (psTagBit x q)))

/-- All per-code checks of `liPreSwap` at the private coordinate `z`. -/
def psOk (z : ℕ) : Bool :=
  bankOk liETHiTop liETHiR0 liETHiR1 (liETHiSteps.map LiETreeStep.toL) z &&
  (bankOk liETLoTop liETLoR0 liETLoR1 (liETLoSteps.map LiETreeStep.toL) (psC1 z) &&
  (planesOk liETT liETD liETD_ne liETPlanes (psC2 z) &&
  ((List.finRange 13).all (fun j ↦ (psC3 z).testBit (80 + j.val) == liTagPlaneVal j z) &&
  ((List.range 16).all (fun q ↦ psBq (psC3 z) q) &&
  (planeErasesOk liETT liETD liETD_ne liETRows liETCols 0 0 liETPlanes (psC3 z) &&
  (liOneHotB liETRows (liHot liETRows (psC4 z) 0) (psC4 z) &&
  (liOneHotB liETCols (liHot liETCols (psC4 z) 0) (psC4 z) &&
  (decide (planesSign liETT liETD liETD_ne liETPlanes (psC2 z) +
      liESignTab liETT liETD liETD_ne liETRows liETCols (liETPlanes.map fun p ↦ p.2.1)
        (liHot liETRows (psC4 z) 0) (liHot liETCols (psC4 z) 0) = 0) &&
  (unlevelsOk liETLoUn (cnotsCode liETLoFin (psC4 z)) &&
  (unlevelsOk liETHiUn (cnotsCode liETHiFin (psC6 z)) &&
  psC7 z == z))))))))))

end QC14.RouteA.Prep.Route
