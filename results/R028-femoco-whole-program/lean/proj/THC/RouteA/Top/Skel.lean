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


Modified 2026 (QC14 route A; split out of `Top/Top.lean`): composition
skeleton of U8 and U10, without the frozen spec.
-/
module

public import THC.RouteA.Top.Chain
public import THC.RouteA.Top.IntBounds
public import THC.RouteA.Top.WClose
public import THC.RouteA.Top.PermGear

/-!
# Li top composition skeleton, spec-free part (U8 + U10)

The walk, the program `liSkelProg`, its gate counts and the decoder constants. `Top/Top.lean` and
the solution file `THC/RouteA/Solution/LiGroundEnergy.lean` fill the frozen spec's holes with them.
This module does not import the spec, so the solution can import it under the spec's module name.
-/

@[expose] public section

/-! ## Walk and program -/

namespace QC14.RouteA.Top

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs
open Operator Matrix Real
open QC14.RouteA.Qpe.BlockEncodingCore
open QC14.RouteA.Qpe.TopIntegrationBridge
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge (midRemWidth)
open QC14.RouteA.Qpe.DihedralWalkQPE
open QC14.RouteA.Qpe.TwoGearQPEPhase5
open QC14.RouteA.Qpe.TailShiftWindow46847
open QC14.RouteA.Qpe.TailShiftThreeGear (p450TailShiftEst)
open QC14.RouteA.Top.Pending (liRMain liRScr)
open QC14.RouteA.Top.Gear (liN)
open QC14.E8.LiSpec
open scoped Matrix BigOperators

/-- Scratch width of the Li program (U7 slices need `4096`, U6 `768`, U5 `112`). The U10 closure
also runs the walk at `liSRem - 6` (super stage), so `liSRem = 4102` keeps `4096 ≤ s` at both. -/
abbrev liSRem : ℕ := 4102

/-- `U_B` register (Select layout `(9, 18)`) inside the walk register at scratch `s`. -/
abbrev liRUB (s : ℕ) : QRegister (Select.nUB 9 18) (liN s) :=
  (liRMain s).compose (QRegister.block 0 (Select.nUB 9 18) (by omega))

/-- Outer preparation register inside `U_B`. -/
abbrev liROut (s : ℕ) : QRegister (Select.mOutUB 9) (liN s) :=
  (liRUB s).compose (Select.rOutUB 9 18)

/-- U5 scratch (the first `112` scratch wires). -/
abbrev liRScr5 (s : ℕ) (hs : 4096 ≤ s) : QRegister 112 (liN s) :=
  (liRScr s).compose (QRegister.block 0 112 (by omega))

theorem liRMain_disjoint_liRScr (s : ℕ) : (liRMain s).DisjointWires (liRScr s) :=
  QubitisedWalk.disjointWires_compose_right
    (rWalkCatLoc_disjoint_rScrLoc 17 11 (mOutUB 10) (mMidUB 19) 0 (combARem 10 19 5 14)
      (midRemWidth 19 14) s)

theorem liRUB_disjoint_liRScr (s : ℕ) : (liRUB s).DisjointWires (liRScr s) :=
  QubitisedWalk.disjointWires_compose_left (liRMain_disjoint_liRScr s)

theorem liROut_disjoint_liRScr (s : ℕ) : (liROut s).DisjointWires (liRScr s) :=
  QubitisedWalk.disjointWires_compose_left (liRUB_disjoint_liRScr s)

theorem liROut_disjoint_liRScr5 (s : ℕ) (hs : 4096 ≤ s) : (liROut s).DisjointWires (liRScr5 s hs) :=
  QubitisedWalk.disjointWires_compose_right (liROut_disjoint_liRScr s)

theorem liRScr5_image_subset (s : ℕ) (hs : 4096 ≤ s) : (liRScr5 s hs).image ⊆ (liRScr s).image :=
  QRegister.image_compose_subset _ _

/-- `K`-step Li walk at scratch `s ≥ 4096`: U7 `liSelectRun` with the U5 outer legs, the U6 inner
legs and the reduced reflection. -/
noncomputable def liSkelWalkAt {Var : Type} (v : Var) (s : ℕ) (hs : 4096 ≤ s) (K : ℕ) :
    DynamicCircuit Var (liN s) :=
  Select.Slice.liSelectRun 9 18 K (by decide) hs v (liRMain s) (liRScr s)
    (liReflIn v s)
    (Prep.liPrepOutFwd Prep.liWord16 v (liROut s) (liRScr5 s hs) le_rfl
      (liROut_disjoint_liRScr5 s hs))
    (Prep.liPrepOutBwd Prep.liWord16 v (liROut s) (liRScr5 s hs) (by norm_num)
      (liROut_disjoint_liRScr5 s hs))
    (Prep.Inner.liInnerFwd (liRUB s) (liRScr s) 768 le_rfl (by omega) (liRUB_disjoint_liRScr s) v)
    (Prep.Inner.liInnerTurn (liRUB s) (liRScr s) 768 le_rfl (by omega) (liRUB_disjoint_liRScr s) v)
    (Prep.Inner.liInnerBwd (liRUB s) (liRScr s) 768 le_rfl (by omega) (liRUB_disjoint_liRScr s) v)

/-- The walk family consumed by the U10 closure (`pWalk s K`); the identity below scratch `4096`,
where it is never used (the closure needs it at `liSRem` and `liSRem - 6`). -/
noncomputable def liSkelWalk {Var : Type} (v : Var) (s K : ℕ) : DynamicCircuit Var (liN s) :=
  if hs : 4096 ≤ s then liSkelWalkAt v s hs K else .circuit .identity

theorem liSkelWalk_eq {Var : Type} (v : Var) (s : ℕ) (hs : 4096 ≤ s) (K : ℕ) :
    liSkelWalk v s K = liSkelWalkAt v s hs K := dif_pos hs

theorem liSkelWalk_ok {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) (s : ℕ)
    (hs : 4096 ≤ s) (K : ℕ) (hK : 1 ≤ K) :
    ∃ uK : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)),
      Top.Layout.LiCleanWalkRefl2At 17 0 s v uK (liSkelWalk v s K) ∧
      QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K liMainUB uK 0 := by
  rw [liSkelWalk_eq v s hs K]
  exact Top.WClose.liWalk_contract_li s hs v K hK (liRMain_disjoint_liRScr s)
    (liRScr5 s hs) (liROut_disjoint_liRScr5 s hs) (liRUB_disjoint_liRScr s)
    (Prep.liPrepOutFwd_clean Prep.liWord16 v (liROut s) (liRScr5 s hs) le_rfl
      (liROut_disjoint_liRScr5 s hs) _ (liRScr5_image_subset s hs)
      (QubitisedWalk.disjoint_image_of_disjointWires (liROut_disjoint_liRScr s)))
    (Prep.liPrepOutBwd_unloads Prep.liWord16 v (liROut s) (liRScr5 s hs) (by norm_num)
      (liROut_disjoint_liRScr5 s hs) _ (liRScr5_image_subset s hs)
      (QubitisedWalk.disjoint_image_of_disjointWires (liROut_disjoint_liRScr s)))
    (Prep.Inner.liInnerFwd_wp (liRUB s) (liRScr s) 768 le_rfl (by omega)
      (liRUB_disjoint_liRScr s) v)

theorem liSkelWalkAt_count_toff {Var : Type} (v : Var) (s : ℕ) (hs : 4096 ≤ s) (K : ℕ) :
    (liSkelWalkAt v s hs K).count .TOFF = 0 :=
  Select.Slice.count_liSelectRun_toff 9 18 K _ _ v _ _
    (Top.liReflIn_count_toff v s)
    (Prep.liPrepOutFwd_count_toff _ _ _ _ _ _)
    (Prep.liPrepOutBwd_count_toff _ _ _ _ _ _)
    (Prep.Inner.liInnerFwd_toff _ _ _ _ _ _ _)
    (Prep.Inner.liInnerTurn_toff _ _ _ _ _ _ _)
    (Prep.Inner.liInnerBwd_toff _ _ _ _ _ _ _)

theorem liSkelWalk_count_toff {Var : Type} (v : Var) (s K : ℕ) :
    (liSkelWalk v s K).count .TOFF = 0 := by
  unfold liSkelWalk
  split
  · exact liSkelWalkAt_count_toff v s _ K
  · simp

/-- Walk call T count: `708 + 2421 + 39664 + 3326 + 1581 + 614 = 48314`. -/
theorem liSkelWalkAt_count_t {Var : Type} (v : Var) (s : ℕ) (hs : 4096 ≤ s) (K : ℕ)
    (hK : 1 ≤ K) : (liSkelWalkAt v s hs K).count .T = K * 48314 + (K - 1) * 92 := by
  unfold liSkelWalkAt
  rw [Select.Slice.count_liSelectRun_t 9 18 K hK _ _ v _ _ (liRMain_disjoint_liRScr s),
    Top.liReflIn_count_t, Prep.liPrepOutFwd_count_t,
    Prep.liPrepOutBwd_count_t, Prep.Inner.liInnerFwd_t,
    Prep.Inner.liInnerTurn_t, Prep.Inner.liInnerBwd_t, Prep.liWord16_count]
  simp only [Select.liSelectStepTCount]

theorem liSkelWalk_count_t {Var : Type} (v : Var) (s K : ℕ) (hK : 1 ≤ K) :
    (liSkelWalk v s K).count .T ≤ K * 48314 + (K - 1) * 92 := by
  unfold liSkelWalk
  split
  · exact (liSkelWalkAt_count_t v s _ K hK).le
  · simp

/-- The Li program at system register `rSys` and ancillas `rAnc`. -/
noncomputable def liSkelProg {Var : Type} {n : ℕ} (v : Var) (rSys : QRegister (2 * 76) n)
    (rAnc : QRegister (combAncillasB 10 19 5 14 liSRem) n) : DynamicCircuit Var n :=
  Top.Gear.liGearProg liSRem v (fun s K ↦ Top.Perm.liPermDyn s (liSkelWalk v s K)) rSys rAnc

theorem liSkelProg_count_toff {Var : Type} {n : ℕ} (v : Var) (rSys : QRegister (2 * 76) n)
    (rAnc : QRegister (combAncillasB 10 19 5 14 liSRem) n) :
    (liSkelProg v rSys rAnc).count .TOFF = 0 :=
  Top.Perm.liPermGearProg_count_toff liSRem v (liSkelWalk v) rSys rAnc (liSkelWalk_count_toff v)

theorem liSkelProg_count_t {Var : Type} {n : ℕ} (v : Var) (rSys : QRegister (2 * 76) n)
    (rAnc : QRegister (combAncillasB 10 19 5 14 liSRem) n) :
    (liSkelProg v rSys rAnc).count .T ≤ 3296386866 := by
  have h := Top.Perm.liPermGearProg_count_t liSRem v (liSkelWalk v) rSys rAnc
    (tStep := 48314) (tRefl := 92) (by norm_num) (fun s K hK ↦ liSkelWalk_count_t v s K hK)
  exact h.trans (by unfold Top.Gear.liGearTCount; norm_num)

/-- The U10 walk hypothesis at the two scratch widths `liSRem` and `liSRem - 6`, on the Li zero-prefix layout
(the gear closure `Top.Perm.realizesEst_liGear_of_liBox` moves it to the P450 layout by a wire swap). -/
theorem liSkelWalk_ok_gear {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    ∀ s, s = liSRem ∨ s = liSRem - 6 → ∀ K, 1 ≤ K →
      ∃ uK : Unitary (2 ^ walkCatWidth 11 (mOutUB 10) (mMidUB 19)),
        Top.Layout.LiCleanWalkRefl2At 17 0 s v uK (liSkelWalk v s K) ∧
        QC14.RouteA.Qpe.TailShiftThreeGear.WalkKStepRefl2InvErrLe 10 19 K liMainUB uK 0 :=
  fun s hs K hK ↦ liSkelWalk_ok v s (by rcases hs with rfl | rfl <;> norm_num [liSRem]) K hK

/-- Decoder constants: `offset = liLowerBound + liLambda`, `scale = -liLambda`. -/
theorem qpeDecodeEnergy_li_eq (y : Fin (2 ^ 17)) :
    qpeDecodeEnergy liLowerBound liLambda 17 y =
      ((-95331919033920414686649507 / 2800224973761146790084608 : ℚ) : ℝ) +
        ((-1580918079225663 / 8796093022208 : ℚ) : ℝ) *
          |cos ((2 * π * (y.val : ℝ) / 2 ^ 17) / 2)| := by
  unfold qpeDecodeEnergy qpeHalfPhase
  rw [cos_foldAngle_div_two (qpeAngle_nonneg 17 y) (qpeAngle_le_two_pi 17 y),
    liLowerBound_eq_rat]
  unfold qpeAngle liLambda QC14.E8.LiData.lamOuter
  push_cast
  ring

end QC14.RouteA.Top

end
