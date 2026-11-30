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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, LowBitPi145Select.lean, for the Li instance.
The statements in this file are new (they are not copies); they specialize the ported plane
declarations of `THC.RouteA.Select.PlaneRay`.
-/

module

public import THC.RouteA.Select.PlaneRay

/-!
# Plane counts, the `d = 0` ordinary plane (`102 T`), and `K`-plane chains.

The Li core uses ordinary planes only, at `d = 0`: `75` forward planes and `75` backward planes
on `76` spin modes in each pass, `2 * 75 * 102 = 15300` plane `T` gates per pass.  The central
controlled `Z` and the local sign conjugation of a pass are not part of these chains.
-/

@[expose] public section

namespace QC14.RouteA.Select.Plane
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.GivensOps
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CleanDyn
open QC14.RouteA.Select.CircuitModular
open QC14.RouteA.Select.CompactStepFast176Select
open QC14.RouteA.Select.PhaseB154Pi145Select
open Operator QProg Matrix HermitianMat Real
open scoped Matrix ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator Circuit.Notation

open QC14.RouteA.Select.CompactStepFast176Select.UnsignedGivens (affinePlaneEffK)

/-! ## Counts for general `d` -/

section General

variable {Var : Type} {n N k_ctrl G' d m : ℕ} (v : Var) (hd : d ≤ 10) (p : ℕ) (hp : p + 1 < N)
  (row : Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n)
  (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
  (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 - d ≤ m)
  (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
  (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)

theorem count_compactLac2PlaneKickDyn_t :
    (compactLac2PlaneKickDyn v hd p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac
      hdisj).count .T = 102 + 4 * d := by
  simp [compactLac2PlaneKickDyn]

theorem count_compactLac2PlaneKickDyn_toff :
    (compactLac2PlaneKickDyn v hd p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac
      hdisj).count .TOFF = 0 := by
  simp [compactLac2PlaneKickDyn]

theorem count_compactLac2PlanePosDyn_t :
    (compactLac2PlanePosDyn v hd p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac
      hdisj).count .T = 102 + 4 * d := by
  rw [compactLac2PlanePosDyn, UnsignedGivens.count_framedPlanePosDyn_t]
  exact count_compactLac2PlaneKickDyn_t ..

theorem count_compactLac2PlanePosDyn_toff :
    (compactLac2PlanePosDyn v hd p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac
      hdisj).count .TOFF = 0 := by
  rw [compactLac2PlanePosDyn, UnsignedGivens.count_framedPlanePosDyn_toff]
  exact count_compactLac2PlaneKickDyn_toff ..

theorem count_compactLac2PlaneNegDyn_t :
    (compactLac2PlaneNegDyn v hd p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac
      hdisj).count .T = 102 + 4 * d := by
  rw [compactLac2PlaneNegDyn, UnsignedGivens.count_framedPlaneNegDyn_t]
  exact count_compactLac2PlaneKickDyn_t ..

theorem count_compactLac2PlaneNegDyn_toff :
    (compactLac2PlaneNegDyn v hd p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac
      hdisj).count .TOFF = 0 := by
  rw [compactLac2PlaneNegDyn, UnsignedGivens.count_framedPlaneNegDyn_toff]
  exact count_compactLac2PlaneKickDyn_toff ..

end General

/-! ## The `d = 0` ordinary plane -/

section DZero

variable {Var : Type} {n N k_ctrl G' m : ℕ} (v : Var) (p : ℕ) (hp : p + 1 < N)
  (row : Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister N n) (rCtrl : QRegister k_ctrl n)
  (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl) (subIdx : Fin k_ctrl)
  (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 ≤ m)
  (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
  (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)

/-- Ordinary forward catalytic Givens plane (`d = 0`). -/
def planePosDyn : DynamicCircuit Var n :=
  compactLac2PlanePosDyn v (Nat.zero_le 10) p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork
    hm hac hdisj

/-- Ordinary backward catalytic Givens plane (`d = 0`). -/
def planeNegDyn : DynamicCircuit Var n :=
  compactLac2PlaneNegDyn v (Nat.zero_le 10) p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork
    hm hac hdisj

theorem count_planePosDyn_t :
    (planePosDyn v p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj).count .T =
      102 :=
  count_compactLac2PlanePosDyn_t ..

theorem count_planePosDyn_toff :
    (planePosDyn v p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj).count .TOFF =
      0 :=
  count_compactLac2PlanePosDyn_toff ..

theorem count_planeNegDyn_t :
    (planeNegDyn v p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj).count .T =
      102 :=
  count_compactLac2PlaneNegDyn_t ..

theorem count_planeNegDyn_toff :
    (planeNegDyn v p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj).count .TOFF =
      0 :=
  count_compactLac2PlaneNegDyn_toff ..

theorem ctrlMuxCatalytic_planePosDyn [Fintype Var] [DecidableEq Var] [NeZero (2 ^ n)] :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (fun c ↦ (GivensOps.pairAdj N p hp).embedUnitary
        (UnsignedGivens.genGivensPosUnitary
          (2 * π * (affinePlaneEffK row selHot' subIdx 0 c : ℝ) / (2 : ℝ) ^ 14)
          (2 * π * (affinePlaneEffK row selHot' subIdx 1 c : ℝ) / (2 : ℝ) ^ 14)))
      (planePosDyn v p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_compactLac2PlanePosDyn v (Nat.zero_le 10) p hp row rSpin rCtrl hsc selHot'
    subIdx rCat rWork hm hac hdisj

theorem ctrlMuxCatalytic_planeNegDyn [Fintype Var] [DecidableEq Var] [NeZero (2 ^ n)] :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (fun c ↦ (GivensOps.pairAdj N p hp).embedUnitary
        (UnsignedGivens.genGivensNegUnitary
          (2 * π * (affinePlaneEffK row selHot' subIdx 0 c : ℝ) / (2 : ℝ) ^ 14)
          (2 * π * (affinePlaneEffK row selHot' subIdx 1 c : ℝ) / (2 : ℝ) ^ 14)))
      (planeNegDyn v p hp row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_compactLac2PlaneNegDyn v (Nat.zero_le 10) p hp row rSpin rCtrl hsc selHot'
    subIdx rCat rWork hm hac hdisj

end DZero

/-! ## Sequential composition of finitely many dynamic circuits -/

/-- `f 0` first, then `f 1`, ..., `f (k - 1)` last. -/
def seqFin {Var : Type} {n : ℕ} :
    (k : ℕ) → (Fin k → DynamicCircuit Var n) → DynamicCircuit Var n
  | 0, _ => .identity
  | k + 1, f => .seq (seqFin k fun i ↦ f i.castSucc) (f (Fin.last k))

/-- The matching operator product `F (k - 1) * ... * F 1 * F 0`. -/
noncomputable def prodFin {M : Type*} [Monoid M] : (k : ℕ) → (Fin k → M) → M
  | 0, _ => 1
  | k + 1, F => F (Fin.last k) * prodFin k fun i ↦ F i.castSucc

theorem count_seqFin {Var : Type} {n a : ℕ} (g : PrimitiveGate a) (k : ℕ)
    (f : Fin k → DynamicCircuit Var n) :
    (seqFin k f).count g = ∑ i, (f i).count g := by
  induction k with
  | zero => simp [seqFin, DynamicCircuit.count]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc, ← ih fun i ↦ f i.castSucc]
    simp [seqFin, DynamicCircuit.count]

theorem ctrlMuxCatalytic_seqFin {Var : Type} [Fintype Var] [DecidableEq Var]
    {n k_sys b k_ctrl m : ℕ} [NeZero (2 ^ n)]
    {φ_cat : Fin (2 ^ b) → ℂ}
    {rSys : QRegister k_sys n} {rCat : QRegister b n} {hSysCat : rSys.DisjointWires rCat}
    {rCtrl : QRegister k_ctrl n} {hCtrl2 : (rSys.concat rCat hSysCat).DisjointWires rCtrl}
    {rWork : QRegister m n}
    (hdisj : ((rSys.concat rCat hSysCat).concat rCtrl hCtrl2).DisjointWires rWork)
    (k : ℕ) (F : Fin k → Fin (2 ^ k_ctrl) → Unitary (2 ^ k_sys))
    (f : Fin k → DynamicCircuit Var n)
    (h : ∀ i, OneHotMux.CtrlMuxCatalyticWith φ_cat rSys rCat hSysCat rCtrl hCtrl2 rWork
      (F i) (f i)) :
    OneHotMux.CtrlMuxCatalyticWith φ_cat rSys rCat hSysCat rCtrl hCtrl2 rWork
      (fun c ↦ prodFin k fun i ↦ F i c) (seqFin k f) := by
  induction k with
  | zero => exact OneHotMux.CtrlMuxCatalyticWith.identity _ _ _ _ _ _ _
  | succ k ih =>
    exact OneHotMux.CtrlMuxCatalyticWith.seq hdisj
      (ih (fun i ↦ F i.castSucc) (fun i ↦ f i.castSucc) fun i ↦ h i.castSucc) (h (Fin.last k))

/-! ## `K` forward planes and `K` backward planes on `K + 1` spin modes -/

section Chains

variable {Var : Type} {n K k_ctrl G' m : ℕ} (v : Var)
  (row : Fin K → Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister (K + 1) n)
  (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl)
  (subIdx : Fin k_ctrl) (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 ≤ m)
  (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
  (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork)

/-- Forward (`Pos`) planes, executed on mode pairs `(K - 1, K), ..., (1, 2), (0, 1)` in that order,
as in `genericTailPosDyn` (here down to plane `0`); plane `p` reads the angle rows `row p`. -/
def planesPosDyn : DynamicCircuit Var n :=
  seqFin K fun i ↦ planePosDyn v i.rev.val (Nat.succ_lt_succ i.rev.isLt) (row i.rev) rSpin rCtrl
    hsc selHot' subIdx rCat rWork hm hac hdisj

/-- Backward (`Neg`) planes, executed on mode pairs `(0, 1), (1, 2), ..., (K - 1, K)` in that order,
as in `genericTailNegDyn` (here from plane `0`); plane `p` reads the angle rows `row p`. -/
def planesNegDyn : DynamicCircuit Var n :=
  seqFin K fun i ↦ planeNegDyn v i.val (Nat.succ_lt_succ i.isLt) (row i) rSpin rCtrl hsc selHot'
    subIdx rCat rWork hm hac hdisj

theorem count_planesPosDyn_t :
    (planesPosDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj).count .T =
      K * 102 := by
  simp [planesPosDyn, count_seqFin, count_planePosDyn_t]

theorem count_planesPosDyn_toff :
    (planesPosDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj).count .TOFF =
      0 := by
  simp [planesPosDyn, count_seqFin, count_planePosDyn_toff]

theorem count_planesNegDyn_t :
    (planesNegDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj).count .T =
      K * 102 := by
  simp [planesNegDyn, count_seqFin, count_planeNegDyn_t]

theorem count_planesNegDyn_toff :
    (planesNegDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj).count .TOFF =
      0 := by
  simp [planesNegDyn, count_seqFin, count_planeNegDyn_toff]

/-- Ideal action `G 0 * G 1 * ... * G (K - 1)` (the order of `givensCascadePrefix`). -/
theorem ctrlMuxCatalytic_planesPosDyn [Fintype Var] [DecidableEq Var] [NeZero (2 ^ n)] :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (fun c ↦ prodFin K fun i ↦
        (GivensOps.pairAdj (K + 1) i.rev.val (Nat.succ_lt_succ i.rev.isLt)).embedUnitary
          (UnsignedGivens.genGivensPosUnitary
            (2 * π * (affinePlaneEffK (row i.rev) selHot' subIdx 0 c : ℝ) / (2 : ℝ) ^ 14)
            (2 * π * (affinePlaneEffK (row i.rev) selHot' subIdx 1 c : ℝ) / (2 : ℝ) ^ 14)))
      (planesPosDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_seqFin (OneHotMux.disj_sysCatCtrl_work_of hsc hac hdisj) K _ _ fun i ↦
    ctrlMuxCatalytic_planePosDyn v i.rev.val (Nat.succ_lt_succ i.rev.isLt) (row i.rev) rSpin rCtrl
      hsc selHot' subIdx rCat rWork hm hac hdisj

/-- Ideal action `H (K - 1) * ... * H 1 * H 0` with `H p` the backward plane unitary. -/
theorem ctrlMuxCatalytic_planesNegDyn [Fintype Var] [DecidableEq Var] [NeZero (2 ^ n)] :
    OneHotMux.CtrlMuxCatalyticWith (phaseGradientFineLow 11 3) rSpin rCat
      (OneHotMux.disj_sys_cat_of hsc hac) rCtrl (OneHotMux.disj_sysCat_ctrl_of hsc hac) rWork
      (fun c ↦ prodFin K fun i ↦
        (GivensOps.pairAdj (K + 1) i.val (Nat.succ_lt_succ i.isLt)).embedUnitary
          (UnsignedGivens.genGivensNegUnitary
            (2 * π * (affinePlaneEffK (row i) selHot' subIdx 0 c : ℝ) / (2 : ℝ) ^ 14)
            (2 * π * (affinePlaneEffK (row i) selHot' subIdx 1 c : ℝ) / (2 : ℝ) ^ 14)))
      (planesNegDyn v row rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj) :=
  ctrlMuxCatalytic_seqFin (OneHotMux.disj_sysCatCtrl_work_of hsc hac hdisj) K _ _ fun i ↦
    ctrlMuxCatalytic_planeNegDyn v i.val (Nat.succ_lt_succ i.isLt) (row i) rSpin rCtrl hsc selHot'
      subIdx rCat rWork hm hac hdisj

end Chains

/-! ## One Li pass: `75` planes each way on `76` spin modes -/

/-- The plane circuit of one pass, `planesPosDyn` followed by `planesNegDyn`, has
`2 * 75 * 102 = 15300` `T` gates.  The two row tables are independent.  The Clifford middle
operation of a pass goes between the two chains and is not included here. -/
theorem count_li_pass_planes_t {Var : Type} {n k_ctrl G' m : ℕ} (v : Var)
    (rowPos rowNeg : Fin 75 → Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister 76 n)
    (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl)
    (subIdx : Fin k_ctrl) (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (DynamicCircuit.seq
      (planesPosDyn v rowPos rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)
      (planesNegDyn v rowNeg rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)).count .T =
        15300 := by
  simp [DynamicCircuit.count, count_planesPosDyn_t, count_planesNegDyn_t]

theorem count_li_pass_planes_toff {Var : Type} {n k_ctrl G' m : ℕ} (v : Var)
    (rowPos rowNeg : Fin 75 → Fin (G' + 1) → Bool → ℕ) (rSpin : QRegister 76 n)
    (rCtrl : QRegister k_ctrl n) (hsc : rSpin.DisjointWires rCtrl) (selHot' : QRegister G' k_ctrl)
    (subIdx : Fin k_ctrl) (rCat : QRegister 11 n) (rWork : QRegister m n) (hm : 23 ≤ m)
    (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat)
    (hdisj : ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork) :
    (DynamicCircuit.seq
      (planesPosDyn v rowPos rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)
      (planesNegDyn v rowNeg rSpin rCtrl hsc selHot' subIdx rCat rWork hm hac hdisj)).count .TOFF =
        0 := by
  simp [DynamicCircuit.count, count_planesPosDyn_toff, count_planesNegDyn_toff]

/-! ## A concrete register layout satisfying every hypothesis -/

/-- `76` spin wires, then `2` control wires, `11` catalyst wires and `23` work wires. -/
theorem exists_li_plane_layout :
    ∃ (rSpin : QRegister 76 112) (rCtrl : QRegister 2 112) (hsc : rSpin.DisjointWires rCtrl)
      (_ : QRegister 1 2) (_ : Fin 2) (rCat : QRegister 11 112) (rWork : QRegister 23 112)
      (hac : (rSpin.concat rCtrl hsc).DisjointWires rCat),
      ((rSpin.concat rCtrl hsc).concat rCat hac).DisjointWires rWork := by
  have hsc : (QRegister.block (n := 112) 0 76 (by omega)).DisjointWires
      (QRegister.block 76 2 (by omega)) := by
    rw [QRegister.disjoint_iff]
    intro i j h
    have := congrArg Fin.val h
    simp only [QRegister.block_apply_val] at this
    omega
  have hac : ((QRegister.block (n := 112) 0 76 (by omega)).concat
      (QRegister.block 76 2 (by omega)) hsc).DisjointWires (QRegister.block 78 11 (by omega)) := by
    rw [QRegister.disjoint_iff]
    intro i j h
    have hv := congrArg Fin.val h
    revert hv
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i <;>
      simp only [QRegister.concat_apply_left, QRegister.concat_apply_right,
        QRegister.block_apply_val] <;> omega
  refine ⟨_, _, hsc, QRegister.block 0 1 (by omega), 1, _, QRegister.block 89 23 (by omega),
    hac, ?_⟩
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  revert hv
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · refine Fin.addCases (fun a₁ ↦ ?_) (fun a₂ ↦ ?_) a <;>
      simp only [QRegister.concat_apply_left, QRegister.concat_apply_right,
        QRegister.block_apply_val] <;> omega
  · simp only [QRegister.concat_apply_right, QRegister.block_apply_val]
    omega

end QC14.RouteA.Select.Plane

end
