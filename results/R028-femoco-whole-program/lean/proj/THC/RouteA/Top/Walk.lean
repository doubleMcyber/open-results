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

Modified 2026 (QC14 route A): GLUE M5 and the `K`-step composition of the Li
walk, adapted from DeepMind lean-discoveries a88de8f, Pi145Select24.lean and PureSelect55Bridge.lean.
-/
module

public import THC.RouteA.Top.Refl
public import THC.RouteA.Top.Agree.Inner
public import THC.RouteA.Select.WalkInv
public import THC.RouteA.Select.SliceClean
public import THC.RouteA.Qpe.TailShiftThreeGearD
public import THC.RouteA.Prep.OuterExports
public import THC.RouteA.Prep.Inner.Legs.Fwd

/-!
# Li walk: GLUE M5, the ideal `K`-step contract and the `K`-step composition

* `liWalkKStep_bridge` (GLUE M5): the Select-width `WalkKStepRefl2InvErrLe 9 18` is the Qpe
  `WalkKStepRefl2InvErrLe 10 19` (same widths `19`, `25`, `196`).
* `liWalkKStep_ideal`: the asymmetric catalysed Li walk reflection `liURefl2 sF sB` gives the exact
  (`δ = 0`) `K`-step contract for the pure `U_B` of the Li walk, for any SELECT witnesses `sF`, `sB`
  with the outer/inner factorisation of `cleanRealizesSetLiSelectSlice`.
* `liSelectRun_clean_of_step`: one clean step and the clean reduced reflection `liReflIn` give the
  clean `K`-step run `Select.Slice.liSelectRun` realizing `u * (R₀ * u) ^ (K - 1)`.
-/

@[expose] public section

namespace QC14.RouteA.Top
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix
open QC14.RouteA.Qpe.BlockEncodingCore
open QC14.RouteA.Qpe.TopIntegrationBridge
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge
open QC14.RouteA.Qpe.DihedralWalkQPE.MultiGearQPE
open QC14.RouteA.Qpe.TwoGearQPEPhase5
open QC14.RouteA.Top.Gear (liN)
open QC14.RouteA.Top.Layout

/-! ## GLUE M5 -/

/-- GLUE M5: the Li-width `K`-step contract is the Qpe one at `(10, 19)`. -/
theorem liWalkKStep_bridge (K : ℕ) (uB : Unitary (2 ^ Select.nUB 9 18))
    (uK : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19))) (δ : ℝ)
    (h : Select.TailShiftThreeGear.WalkKStepRefl2InvErrLe 9 18 K uB uK δ) :
    QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K uB uK δ := h

/-! ## The ideal `K`-step contract -/

/-- Pure `U_B` of the Li walk (body of the `Top/Pending` `liUB`). -/
noncomputable abbrev wLiUB : Unitary (2 ^ Select.nUB 9 18) :=
  Select.liUbDirectXo9PureUnitary (Prep.liPrepOutWordImpl Prep.liWord16)
    (fun rc ↦ Prep.Inner.liMainInner (Select.liFragEquiv rc)) (Select.liIdealSelect 9 18)

/-- Asymmetric catalysed Li walk reflection for SELECT witnesses `sF`, `sB`. -/
noncomputable abbrev liURefl2 (sF sB : Unitary (2 ^ (Select.nUB 9 18 + 11))) :
    Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)) :=
  Select.asymURefl2 (wOuter := 9) (wInner2 := 18) (Prep.liPrepOutWordImpl Prep.liWord16)
    Prep.Inner.liMainInner Prep.Inner.liInnerDBit sF sB

/-- Full input reflection `R₀` on the walk catalyst layout. -/
noncomputable abbrev liR0 : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)) :=
  QubitisedWalk.reflInUnitary (inAllWalkCat 11 (mOutUB 10) (mMidUB 19))

theorem liWalkKStep_ideal (K : ℕ) (hK : 1 ≤ K) {sF sB : Unitary (2 ^ (Select.nUB 9 18 + 11))}
    (hsF : Select.Pass.LiSelCatEqOuterInner 9 18 sF (Select.Pass.liPassPure false 9 18))
    (hsB : Select.Pass.LiSelCatEqOuterInner 9 18 sB (Select.Pass.liPassPure true 9 18)) :
    QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K wLiUB
      (liURefl2 sF sB * (liR0 * liURefl2 sF sB) ^ (K - 1)) 0 :=
  liWalkKStep_bridge K _ _ 0 (Select.liWalkKStepRefl2InvErrLe_zero_of_exact hK
    (Select.liWalkRefl2InvErrLe_ideal (Prep.liPrepOutWordImpl Prep.liWord16)
      Prep.Inner.liInnerSpinFactored (fun rc m hm ↦ Prep.Inner.liInnerSupportedD rc m hm)
      Prep.Inner.liInnerDBit_valid hsF hsB))

/-! ## The `K`-step composition -/

/-- Walk-local registers (bodies of the `Top/Pending` `liRMain`, `liRScr`). -/
abbrev wLiRMain (sRem : ℕ) : QRegister (Select.nUB 9 18 + 11) (liN sRem) :=
  combWalkCatRegAt 17 10 19 5 14 0 sRem

abbrev wLiRScr (sRem : ℕ) : QRegister sRem (liN sRem) :=
  combScrUbRegAt 17 10 19 5 14 0 sRem

/-- One Li walk step: `pOutFwd, P_1, slice false, pTurn, slice true, P_4, pOutBwd` (the `pStep` of
`Select.Slice.liSelectRun`). -/
noncomputable def liWalkStep {Var : Type} (sRem : ℕ) (hs : 4096 ≤ sRem) (v : Var)
    (pOutFwd pOutBwd P_1 pTurn P_4 : DynamicCircuit Var (liN sRem)) :
    DynamicCircuit Var (liN sRem) :=
  .seq pOutFwd (.seq P_1
    (.seq (Select.Slice.liSelectSlice false hs v 9 18 (by decide) (wLiRMain sRem) (wLiRScr sRem))
      (.seq pTurn
        (.seq (Select.Slice.liSelectSlice true hs v 9 18 (by decide) (wLiRMain sRem)
            (wLiRScr sRem))
          (.seq P_4 pOutBwd)))))

theorem liWalk_pow_mul_comm {M : Type*} [Monoid M] (a b : M) (n : ℕ) :
    (a * b) ^ n * a = a * (b * a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, ih, pow_succ']; simp only [mul_assoc]

/-- A clean step and the clean `liReflIn` give the clean `K`-step `liSelectRun`. -/
theorem liSelectRun_clean_of_step {Var : Type} [Fintype Var] [DecidableEq Var] (sRem : ℕ)
    (hs : 4096 ≤ sRem) (v : Var) (K : ℕ)
    (u : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)))
    (pOutFwd pOutBwd P_1 pTurn P_4 : DynamicCircuit Var (liN sRem))
    (hStep : LiCleanWalkRefl2At 17 0 sRem v u
      (liWalkStep sRem hs v pOutFwd pOutBwd P_1 pTurn P_4)) :
    LiCleanWalkRefl2At 17 0 sRem v (u * (liR0 * u) ^ (K - 1))
      (Select.Slice.liSelectRun 9 18 K (by decide) hs v (wLiRMain sRem) (wLiRScr sRem)
        (liReflIn v sRem) pOutFwd pOutBwd P_1 pTurn P_4) := by
  have hBody := (liReflIn_clean v sRem).seq hStep
  have hRun := hStep.seq (QC14.RouteA.Qpe.DihedralWalkQPE.BlockReflection.cleanRealizes_iterBinDyn
    hBody (K - 1))
  rw [← liWalk_pow_mul_comm]
  exact hRun

end QC14.RouteA.Top
