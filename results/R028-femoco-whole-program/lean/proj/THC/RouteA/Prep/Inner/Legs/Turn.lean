/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

QC14 route A, unit U6 phase 5.
-/
module

public import THC.RouteA.Prep.Inner.Legs.TurnMid
public import THC.RouteA.Prep.Inner.Legs.Count

/-!
# Li inner PREP, phase 5: the turnaround as a clean turnaround

`D * asymMidMux` on the clean set is the inverse half word times the phased context `liG0`,
times the half word and the initializer; with the mid reflection appended it gains the
11-wire reflection on the right. The thirteen legs carry the first form to the second.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias (ctrlHHalf)
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU ketMapOp_congr)
open QC14.RouteA.Select (mMidUB nUB rMidUB asymMidMux liSpinCancelUBMux)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3T (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-- The initializer word on the 25 mid wires. -/
local notation "liZw" =>
  liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21))

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
theorem liTurn_start :
    (rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit * asymMidMux wOuter 18 liMainInner)).1 *
        zeroProjOn (liSet rUB rScrUb) =
      (liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb)
          (fun β ↦ liDph rUB (liG0 rUB rScrUb h hDisj β) * 1) (liG0 rUB rScrUb h hDisj) *
        (((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
          (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1) := by
  rw [QRegister.embedUnitary_mul, Submonoid.coe_mul, Matrix.mul_assoc,
    liBwd_start rUB rScrUb h hDisj]
  simp only [← Matrix.mul_assoc]
  rw [liD_comm_Fc rUB, Matrix.mul_assoc (liFc rUB).eval.1
    (rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit)).1, liD_ctx rUB]

include hDisj in
theorem liTurn_end :
    (rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit * asymMidMux wOuter 18 liMainInner) *
        rUB.embedUnitary (QubitisedWalk.reflMidUnitary (rMidUB wOuter 18))).1 *
        zeroProjOn (liSet rUB rScrUb) =
      (liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb)
          (fun β ↦ liDph rUB (liG0 rUB rScrUb h hDisj β) * 1) (liG0 rUB rScrUb h hDisj) *
        (((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
          ((rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 *
            (((liLegMid rUB).compose liInnerInit11Loc).embedUnitary liU11).1)) := by
  simp only [Submonoid.coe_mul]
  rw [Matrix.mul_assoc _ _ (zeroProjOn (liSet rUB rScrUb)), liTRefl_P rUB rScrUb,
    ← Matrix.mul_assoc _ (zeroProjOn (liSet rUB rScrUb)), liTurn_start rUB rScrUb h hDisj]
  simp only [Matrix.mul_assoc]

end

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
/-- The whole turnaround as one step from `W_in * P_S` to `W_out * P_S`. -/
theorem liTurn_stepV (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb) (v : Var) :
    StepV v
      ((rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit * asymMidMux wOuter 18 liMainInner)).1 *
        zeroProjOn (liSet rUB rScrUb))
      ((rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit * asymMidMux wOuter 18 liMainInner) *
        rUB.embedUnitary (QubitisedWalk.reflMidUnitary (rMidUB wOuter 18))).1 *
        zeroProjOn (liSet rUB rScrUb))
      (liInnerTurn rUB rScrUb kInner hk hUb hDisj v) := by
  have h : 768 ≤ sUb := le_trans hk hUb
  have hg0 := liG0_scr rUB rScrUb h hDisj
  refine StepV.congr (liTurn_start rUB rScrUb h hDisj).symm
    (liTurn_end rUB rScrUb h hDisj).symm ?_
  exact StepV.seq
    ((liEnc_gen rUB rScrUb h hDisj v
      (fun β ↦ liDph rUB (liG0 rUB rScrUb h hDisj β) * 1) (liG0 rUB rScrUb h hDisj) hg0).mul_right _)
    (StepV.seq ((liSign_off rUB rScrUb h hDisj v).mul_right _)
    (StepV.seq ((liBwd_spin rUB rScrUb h hDisj v).mul_right _)
    (StepV.seq ((liBwd_route rUB rScrUb h hDisj v).mul_right _)
    (StepV.seq ((liUnload_stepV rUB rScrUb h hDisj v).mul_right _)
    (StepV.seq (liTurn_ib rUB rScrUb h hDisj v)
    (StepV.seq (liTurn_refl rUB rScrUb h hDisj v)
    (StepV.seq (liTurn_if rUB rScrUb h hDisj v)
    (StepV.seq ((liLoad_stepV rUB rScrUb h hDisj v).mul_right _)
    (StepV.seq ((liRoute_fwd rUB rScrUb h hDisj v).mul_right _)
    (StepV.seq ((liSpin_fwd rUB rScrUb h hDisj v).mul_right _)
    (StepV.seq ((liSign_on rUB rScrUb h hDisj v).mul_right _)
      ((liDec_gen rUB rScrUb h hDisj v
        (fun β ↦ liDph rUB (liG0 rUB rScrUb h hDisj β) * 1) (liG0 rUB rScrUb h hDisj)
          hg0).mul_right _))))))))))))

end

theorem liInnerTurn_wp {Var : Type} [Fintype Var] [DecidableEq Var]
    {N wOuter sUb : ℕ}  (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (kInner : ℕ) (hk : 768 ≤ kInner)
    (hUb : kInner ≤ sUb) (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    CleanTurnaroundWp v
      (rScrUb.image ∪
        ((rUB.compose (rMidUB wOuter 18)).compose (midZeroPrefixReg 18 14 (by decide))).image)
      (rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit * asymMidMux wOuter 18 liMainInner))
      ((rUB.embedUnitary (dNegUB wOuter 18 liInnerDBit * asymMidMux wOuter 18 liMainInner)) *
        rUB.embedUnitary (QubitisedWalk.reflMidUnitary (rMidUB wOuter 18)))
      (liInnerTurn rUB
        rScrUb kInner hk hUb hDisj v) := by
  exact cleanTurnaroundWp_of_stepV (liInnerTurn_toff rUB rScrUb kInner hk hUb hDisj v)
    (liTurn_stepV rUB rScrUb hDisj kInner hk hUb v)

end QC14.RouteA.Prep.Inner
