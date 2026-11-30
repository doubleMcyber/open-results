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

public import THC.RouteA.Prep.Inner.Legs.ReduceA

/-!
# Li inner PREP, phase 5: reducing `liInnerFwd_wp` to its middle

`liInnerFwd_wp_of_middle` proves the frozen conclusion of `liInnerFwd_wp` from one hypothesis:
the middle `RowEnc; Spin; Load; RowDec` cleanly realizes `liSpinCancelUBMux * liIdealLoadMux` on
`(rUB, rScrUb)`. The initializer and the route come from `Legs.Mux`, the ideal side from
`Legs.Ideal`, and the spin mux commutes past the embedded swap (`Legs.ReduceA`).
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore (muxUnitary)
open QC14.RouteA.Select (mMidUB nUB rMidUB rXo9UB asymMidMux liSpinCancelUBMux rOutUB rXoLoc
  rSigInLoc disjoint_rOutUB_rMidUB)
open Operator Matrix QProg

/-- `liInnerFwd_wp` from the clean realization of the tail of the leg (everything after the
initializer). -/
theorem liInnerFwd_wp_of_tail {Var : Type} [Fintype Var] [DecidableEq Var]
    {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
    (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var)
    (hTail : CleanDyn.CleanRealizes v rUB rScrUb
      ((rMidUB wOuter 18).embedUnitary (liSwap24Loc.embedUnitary liInnerSwap) *
        (liSpinCancelUBMux wOuter 18 * liIdealLoadMux wOuter))
      (.seq (liLegRowEnc rUB rScrUb (le_trans hk hUb))
        (.seq (liLegSpin rUB rScrUb (le_trans hk hUb) hDisj)
          (.seq (liLegLoad v rUB rScrUb (le_trans hk hUb) hDisj)
            (.seq (liLegRowDec v rUB rScrUb (le_trans hk hUb))
              (liLegRoute v rUB rScrUb (le_trans hk hUb))))))) :
    SelectSwapQROM.CleanRealizesSet v rScrUb.image (rUB.embedUnitary (asymMidMux wOuter 18 liMainInner))
      (liInnerFwd rUB rScrUb kInner hk hUb hDisj v) := by
  have hU : ((rMidUB wOuter 18).embedUnitary (liSwap24Loc.embedUnitary liInnerSwap) *
      (liSpinCancelUBMux wOuter 18 * liIdealLoadMux wOuter)) *
      (rMidUB wOuter 18).embedUnitary
        (liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21))) =
      asymMidMux wOuter 18 liMainInner := by
    rw [asymMidMux_liMainInner_factor]
    simp only [← mul_assoc]
    rw [liSpinMux_comm_swap]
  exact (SelectSwapQROM.cleanRealizes_iff_set v rUB rScrUb (asymMidMux wOuter 18 liMainInner)
    (liInnerFwd rUB rScrUb kInner hk hUb hDisj v)).mp
    (((liLegInitFwd_cleanUB v rUB rScrUb (le_trans hk hUb) hDisj).seq hTail).congr_unitary hU)

section assoc
variable {Var : Type} [Fintype Var] [DecidableEq Var] {N k s : ℕ} [NeZero (2 ^ N)]
  {v : Var} {rA : QRegister k N} {rS : QRegister s N} {U : Unitary (2 ^ k)}

/-- Clean realization is invariant under reassociating `seq`. -/
theorem liClean_assoc0 {a b c : DynamicCircuit Var N}
    (h : CleanDyn.CleanRealizes v rA rS U (.seq (.seq a b) c)) :
    CleanDyn.CleanRealizes v rA rS U (.seq a (.seq b c)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, h2, h3, h4⟩
  simp only [DynamicCircuit.count] at h1 ⊢
  omega

/-- Reassociation under one prefix. -/
theorem liClean_assoc1 {e a b c : DynamicCircuit Var N}
    (h : CleanDyn.CleanRealizes v rA rS U (.seq e (.seq (.seq a b) c))) :
    CleanDyn.CleanRealizes v rA rS U (.seq e (.seq a (.seq b c))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, h2, h3, h4⟩
  simp only [DynamicCircuit.count] at h1 ⊢
  omega

/-- Reassociation under two prefixes. -/
theorem liClean_assoc2 {e f a b c : DynamicCircuit Var N}
    (h : CleanDyn.CleanRealizes v rA rS U (.seq e (.seq f (.seq (.seq a b) c)))) :
    CleanDyn.CleanRealizes v rA rS U (.seq e (.seq f (.seq a (.seq b c)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, h2, h3, h4⟩
  simp only [DynamicCircuit.count] at h1 ⊢
  omega

end assoc

/-- `liInnerFwd_wp` from the clean realization of the middle `RowEnc; Spin; Load; RowDec` as
`liSpinCancelUBMux * liIdealLoadMux`. This is the single remaining obligation of the forward leg. -/
theorem liInnerFwd_wp_of_middle {Var : Type} [Fintype Var] [DecidableEq Var]
    {N wOuter sUb : ℕ}
    (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
    (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var)
    (hMid : CleanDyn.CleanRealizes v rUB rScrUb
      (liSpinCancelUBMux wOuter 18 * liIdealLoadMux wOuter)
      (.seq (liLegRowEnc rUB rScrUb (le_trans hk hUb))
        (.seq (liLegSpin rUB rScrUb (le_trans hk hUb) hDisj)
          (.seq (liLegLoad v rUB rScrUb (le_trans hk hUb) hDisj)
            (liLegRowDec v rUB rScrUb (le_trans hk hUb)))))) :
    SelectSwapQROM.CleanRealizesSet v rScrUb.image (rUB.embedUnitary (asymMidMux wOuter 18 liMainInner))
      (liInnerFwd rUB rScrUb kInner hk hUb hDisj v) :=
  liInnerFwd_wp_of_tail rUB rScrUb kInner hk hUb hDisj v
    (liClean_assoc2 (liClean_assoc1 (liClean_assoc0
      (hMid.seq (liLegRoute_cleanUB v rUB rScrUb (le_trans hk hUb) hDisj)))))

end QC14.RouteA.Prep.Inner
