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

Modified 2026 (QC14 route A): the Li gear QPE program (U10 closure) on the
17-bit port of DeepMind's symbolic seven-gear engine (Qpe/SevenGear*.lean).
-/
module

public import THC.RouteA.Qpe.SevenGearD1
public import THC.RouteA.Qpe.TailShiftThreeGearC
public import THC.RouteA.Qpe.LiWindow
public import THC.RouteA.Qpe.LiIqftCheck
public import THC.RouteA.Engine.FermionPerm

/-!
# The Li gear QPE program

`liGearProg` instantiates the 17-bit symbolic seven-gear program `p450SymbolicSevenGearProg`
at the Li instance (`M = 68095`, `nStd = 32`, `kTail = 512`, `tShift = 48`, gears `11/8`,
walk widths `(10, 19, 5, 14)`). Each gear slot holds one member of the walk family, relabeled
onto the leading wires of the gear layout; the three empty peel slots `p1B`, `p2B`, `p3B` are the
identity. The super stage needs a walk on a layout six scratch wires narrower than `liN sRem`, so
the walk family is indexed by the scratch width.

Walk powers (`peelK g = 2048 * 2 ^ g`, `peelTail`): `32768, 2560 | 16384, 0 | 8192, 0 | 4096, 0 |
1536, 512`, super `7 x 256`, fine `255 x 1`; total `68095`.
-/

@[expose] public section

namespace QC14.RouteA.Top.Gear
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix HermitianMat Circuit Real
open QC14.RouteA.Qpe.BlockEncodingCore
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.XMeasCircuit
  (dynOnRegister count_dynOnRegister)
open QC14.RouteA.Qpe.TopIntegrationBridge
open QC14.RouteA.Qpe.Cat11CompactPhase2Bridge
open QC14.RouteA.Qpe.DihedralWalkQPE
open QC14.RouteA.Qpe.DihedralWalkQPE.BlockReflection
open QC14.RouteA.Qpe.DihedralWalkQPE.ApproxIqft16
open QC14.RouteA.Qpe.DihedralWalkQPE.PhaseSwar
open QC14.RouteA.Qpe.DihedralWalkQPE.SineWindowFlexM
open QC14.RouteA.Qpe.DihedralWalkQPE.MultiGearQPE (
  outRemWidth outZeroPrefixReg combARem combAncillas combQubits combWalkCatReg
  combWalkReflRegs combWalkReflCovers comb_hbScr16
  CleanWalkRefl2 WalkRefl2ErrLe P450RefVarBound ReordSosHyp RealizesP450GroundQPE
  tensorWalkCat_smul_right
  approxPhaseGrad11Ray exactPhaseGrad11RayUnitary norm_phaseGrad11RayScalar
  exactPhaseGrad11RayUnitary_mulVec_zero approxPhaseGrad11Ray_count_toff
  approxPhaseGrad11Ray_count_t norm_approxPhaseGrad11Ray_sub_le
)
open QC14.RouteA.Qpe.TwoGearBox
open QC14.RouteA.Qpe.TailShiftBox
open QC14.RouteA.Qpe.TwoGearQPEPhase5
open QC14.RouteA.Qpe.TwoGearBondDefer
open QC14.RouteA.Qpe.TailShiftWindow46847
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Comparators hiding CleanRealizes
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Comparators.ComparatorProofs
open scoped Matrix BigOperators Matrix.Norms.L2Operator
open QC14.RouteA.Qpe.TailShiftThreeGear
open QC14.RouteA.Qpe.SevenGearBondDefer

/-- Local qubit count of the Li walk program at scratch `sRem` (stage B, `17` QPE bits). -/
abbrev liN (sRem : ℕ) : ℕ := combQubitsAt 17 10 19 5 14 0 sRem

/-- Ledger T count of the Li tail-shift three-gear QPE (`17` bits, `M = 68095`, gears `11/8`)
given a walk step cost `tStep` and a reflection cost `tRefl` (skeleton figure). -/
def liGearTCount (tStep tRefl : ℕ) : ℕ :=
  180704 + 68095 * tStep + 68077 * tRefl + 13 * (tRefl + 4)

/-- Relabel a walk circuit on `liN s` onto the leading `liN s` wires of the gear layout
`(b, sUb)`; the identity if the gear layout is narrower. -/
def gearOn {Var : Type} (b sUb s : ℕ) (P : DynamicCircuit Var (liN s)) :
    DynamicCircuit Var (combQubitsAt b 10 19 5 14 0 sUb) :=
  if h : liN s ≤ combQubitsAt b 10 19 5 14 0 sUb then
    dynOnRegister (QRegister.block 0 (liN s) (by rw [Nat.zero_add]; exact h)) P
  else .circuit .identity

theorem gearOn_count_le {Var : Type} (b sUb s : ℕ) (P : DynamicCircuit Var (liN s))
    {a : ℕ} (g : PrimitiveGate a) : (gearOn b sUb s P).count g ≤ P.count g := by
  unfold gearOn
  split
  · rw [count_dynOnRegister]
  · simp

theorem hw10_c_Li : threeGearWin_Li_11_8.cWinC = cWinPrefixAt regData_Li_8 11 := by
  rw [threeGearWin_Li_11_8_cWinC]; rfl

theorem hw10_t_Li : threeGearWin_Li_11_8.base.cWinHi.count .T +
    threeGearWin_Li_11_8.base.cWinLo.count .T ≤ 154326 :=
  (threeGearWin_Li_11_8.base.count_t.trans threeGearWin_Li_11_8_tWin).le

theorem combARem_Li : combARem 10 19 5 14 = 25 := by decide

theorem walkCtrlTCount_super_Li (t : ℕ) :
    walkCtrlTCount 3 7 (combARem 10 19 5 14) t = 752 + 7 * t := by
  have h0 : ctrlAddConstModTCount (3 - 1) (7 + 1 - 2 ^ (3 - 1)) = 0 := by rfl
  simp only [walkCtrlTCount, combARem_Li]
  rw [h0]
  omega

theorem walkCtrlTCount_fine_Li (t : ℕ) :
    walkCtrlTCount 8 255 (combARem 10 19 5 14) t = 23588 + 255 * t := by
  have h0 : ctrlAddConstModTCount (8 - 1) (255 + 1 - 2 ^ (8 - 1)) = 0 := by rfl
  simp only [walkCtrlTCount, combARem_Li]
  rw [h0]
  omega

/-- The Li gear QPE program around the walk family `pWalk s K` (`K` walk steps at scratch `s`). -/
noncomputable def liGearProg {Var : Type} {n : ℕ} (sRem : ℕ) (v : Var)
    (pWalk : (s : ℕ) → ℕ → DynamicCircuit Var (liN s))
    (rSys : QRegister (2 * 76) n) (rAnc : QRegister (combAncillasB 10 19 5 14 sRem) n) :
    DynamicCircuit Var n :=
  p450SymbolicSevenGearProg 10 19 5 14 sRem (sRem + 15) (sRem + 14) (sRem + 13) (sRem + 12)
    (sRem + 11) (sRem + 8) (by decide) (by decide) (by decide) le_rfl le_rfl le_rfl le_rfl le_rfl
    le_rfl regData_Li_8 threeGearWinCirc_Li_11_8 (tailShiftParams_Li_11 8) v
    (fswapUninterleave 76) fastIqft17Circuit
    (gearOn 2 _ sRem (pWalk sRem 32768)) (gearOn 2 _ sRem (pWalk sRem 2560))
    (gearOn 3 _ sRem (pWalk sRem 16384)) (.circuit .identity)
    (gearOn 4 _ sRem (pWalk sRem 8192)) (.circuit .identity)
    (gearOn 5 _ sRem (pWalk sRem 4096)) (.circuit .identity)
    (gearOn 6 _ sRem (pWalk sRem 1536)) (gearOn 6 _ sRem (pWalk sRem 512))
    (gearOn 3 _ (sRem - 6) (pWalk (sRem - 6) 256)) (pWalk sRem 1) rSys rAnc

theorem liGearProg_count_toff {Var : Type} {n : ℕ} (sRem : ℕ) (v : Var)
    (pWalk : (s : ℕ) → ℕ → DynamicCircuit Var (liN s))
    (rSys : QRegister (2 * 76) n) (rAnc : QRegister (combAncillasB 10 19 5 14 sRem) n)
    (hWalk0 : ∀ s K, (pWalk s K).count .TOFF = 0) :
    (liGearProg sRem v pWalk rSys rAnc).count .TOFF = 0 := by
  have hg : ∀ (b sUb s K : ℕ), (gearOn (Var := Var) b sUb s (pWalk s K)).count .TOFF = 0 :=
    fun b sUb s K ↦ Nat.le_zero.mp ((gearOn_count_le _ _ _ _ _).trans (hWalk0 s K).le)
  have hz : ∀ (b sUb : ℕ),
      (DynamicCircuit.circuit (Var := Var)
        (Circuit.identity : Circuit (combQubitsAt b 10 19 5 14 0 sUb))).count .TOFF = 0 := by
    intros; simp
  exact (p450SymbolicSevenGearProg_const_cost_of_eq (by decide) (by decide) (by decide)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl regData_Li_8 threeGearWinCirc_Li_11_8
    threeGearWin_Li_11_8 threeGearWin_Li_11_8_toCirc hw10_c_Li hw10_t_Li (tailShiftParams_Li_11 8) v
    (fswapUninterleave_count_toff 76) (fswapUninterleave_count_t 76)
    fastIqft17Circuit_count_toff fastIqft17Circuit_count_t.le
    (hg _ _ _ _) (hg _ _ _ _) (hg _ _ _ _) (hz _ _) (hg _ _ _ _) (hz _ _) (hg _ _ _ _) (hz _ _)
    (hg _ _ _ _) (hg _ _ _ _) (hg _ _ _ _) (hWalk0 _ _)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
    rSys rAnc rfl rfl).1

/-- True `T` bound of `liGearProg`: frame constant `195896`; `68095` walk steps and `67826`
reflections (each nonempty gear slot of `K` steps costs `K - 1` reflections; the super stage
pays `7 * 255`). -/
theorem liGearProg_count_t_of {Var : Type} {n : ℕ} (sRem : ℕ) (v : Var)
    (pWalk : (s : ℕ) → ℕ → DynamicCircuit Var (liN s))
    (rSys : QRegister (2 * 76) n) (rAnc : QRegister (combAncillasB 10 19 5 14 sRem) n)
    {tStep tRefl : ℕ}
    (hWalkT : ∀ s K, 1 ≤ K → (pWalk s K).count .T ≤ K * tStep + (K - 1) * tRefl) :
    (liGearProg sRem v pWalk rSys rAnc).count .T ≤ 195896 + 68095 * tStep + 67826 * tRefl := by
  have hg : ∀ (b sUb s K : ℕ), (gearOn (Var := Var) b sUb s (pWalk s K)).count .T ≤
      (pWalk s K).count .T := fun b sUb s K ↦ gearOn_count_le _ _ _ _ _
  have hz : ∀ (b sUb : ℕ),
      (DynamicCircuit.circuit (Var := Var)
        (Circuit.identity : Circuit (combQubitsAt b 10 19 5 14 0 sUb))).count .T ≤ 0 := by
    intros; simp
  have w0A : (pWalk sRem 32768).count .T ≤ 32768 * tStep + 32767 * tRefl :=
    hWalkT _ _ (by decide)
  have w0B : (pWalk sRem 2560).count .T ≤ 2560 * tStep + 2559 * tRefl := hWalkT _ _ (by decide)
  have w1A : (pWalk sRem 16384).count .T ≤ 16384 * tStep + 16383 * tRefl :=
    hWalkT _ _ (by decide)
  have w2A : (pWalk sRem 8192).count .T ≤ 8192 * tStep + 8191 * tRefl := hWalkT _ _ (by decide)
  have w3A : (pWalk sRem 4096).count .T ≤ 4096 * tStep + 4095 * tRefl := hWalkT _ _ (by decide)
  have w4A : (pWalk sRem 1536).count .T ≤ 1536 * tStep + 1535 * tRefl := hWalkT _ _ (by decide)
  have w4B : (pWalk sRem 512).count .T ≤ 512 * tStep + 511 * tRefl := hWalkT _ _ (by decide)
  have wM : (pWalk (sRem - 6) 256).count .T ≤ 256 * tStep + 255 * tRefl :=
    hWalkT _ _ (by decide)
  have wF : (pWalk sRem 1).count .T ≤ 1 * tStep + 0 * tRefl := hWalkT _ _ (by decide)
  let refl := combWalkReflRegs 11 10 19 5 14 (by decide : 5 ≤ 10) (by decide : 14 ≤ 19)
  have hc0 := topG0LocalDyn_count_t 11 (mOutUB 10) (mMidUB 19) (sRem + 15) v refl
    (gearOn 2 (sRem + 15) sRem (pWalk sRem 32768)) (gearOn 2 (sRem + 15) sRem (pWalk sRem 2560))
  have hc1 := peelGearLocalDyn_count_t_le 3 11 (mOutUB 10) (mMidUB 19) (sRem + 14)
    (peelTop 32 3) _ 0 (by decide) (peelTop_lt_pow (by decide) 3 3) v refl
    (hg 3 (sRem + 14) sRem 16384) (hz 3 (sRem + 14))
  have hc2 := peelGearLocalDyn_count_t_le 4 11 (mOutUB 10) (mMidUB 19) (sRem + 13)
    (peelTop 32 2) _ 0 (by decide) (peelTop_lt_pow (by decide) 2 4) v refl
    (hg 4 (sRem + 13) sRem 8192) (hz 4 (sRem + 13))
  have hc3 := peelGearLocalDyn_count_t_le 5 11 (mOutUB 10) (mMidUB 19) (sRem + 12)
    (peelTop 32 1) _ 0 (by decide) (peelTop_lt_pow (by decide) 1 5) v refl
    (hg 5 (sRem + 12) sRem 4096) (hz 5 (sRem + 12))
  have hc4 := peelGearLocalDyn_count_t_le 6 11 (mOutUB 10) (mMidUB 19) (sRem + 11)
    (peelTop 32 0) _ _ (by decide) (peelTop_lt_pow (by decide) 0 6) v refl
    (hg 6 (sRem + 11) sRem 1536) (hg 6 (sRem + 11) sRem 512)
  have hTop := genTopCircProg_count_t_le 10 19 5 14 sRem (sRem + 15) (sRem + 14) (sRem + 13)
    (sRem + 12) (sRem + 11) (sRem + 8) 1036 154326 14206 _ _ _ _ _ _ _ (by decide) (by decide)
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl regData_Li_8 threeGearWinCirc_Li_11_8
    threeGearWin_Li_11_8 threeGearWin_Li_11_8_toCirc hw10_c_Li hw10_t_Li
    (tailShiftParams_Li_11 8) v (fswapUninterleave_count_t 76) approxPhaseGrad11Ray_count_t.le
    fastIqft17Circuit_count_t.le hc0.le hc1 hc2 hc3 hc4
    ((hg 3 (sRem + 8) (sRem - 6) 256).trans wM) wF rSys rAnc
  refine hTop.trans ?_
  rw [walkCtrlTCount_super_Li, walkCtrlTCount_fine_Li]
  have hA := combARem_Li
  have hz0 := hz 2 (sRem + 15)
  have hg0A := hg 2 (sRem + 15) sRem 32768
  have hg0B := hg 2 (sRem + 15) sRem 2560
  omega

/-- The skeleton bound `liGearTCount` holds for every reflection cost `tRefl ≥ 58`
(`195896 + 67826 * tRefl ≤ 180756 + 68090 * tRefl` iff `15140 ≤ 264 * tRefl`). -/
theorem liGearProg_count_t {Var : Type} {n : ℕ} (sRem : ℕ) (v : Var)
    (pWalk : (s : ℕ) → ℕ → DynamicCircuit Var (liN s))
    (rSys : QRegister (2 * 76) n) (rAnc : QRegister (combAncillasB 10 19 5 14 sRem) n)
    {tStep tRefl : ℕ} (hRefl : 58 ≤ tRefl)
    (hWalkT : ∀ s K, 1 ≤ K → (pWalk s K).count .T ≤ K * tStep + (K - 1) * tRefl) :
    (liGearProg sRem v pWalk rSys rAnc).count .T ≤ liGearTCount tStep tRefl := by
  refine (liGearProg_count_t_of sRem v pWalk rSys rAnc hWalkT).trans ?_
  unfold liGearTCount
  omega

end QC14.RouteA.Top.Gear
