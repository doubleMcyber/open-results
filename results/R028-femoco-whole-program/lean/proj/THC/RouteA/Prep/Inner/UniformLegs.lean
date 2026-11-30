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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Outer8TwoRotWalk.lean, for the Li instance.
Unit U6 phase 2: the 11-wire Li inner initializer legs (Grover, spin `H`, packet
coin) and their placement on the mid register. The proofs follow `liInitFwdLoc_clean`,
`liInitBwdLoc_clean` and the placed legs in Prep/Uniform/Legs.lean.
-/
module

public import THC.RouteA.Prep.Inner.UniformOracles

/-!
# Li inner PREP, phase 2: the initializer legs

The local leg acts on `11 + 5` wires: index and flag `0..6`, packet `6..9` (wire `6` is both the
Grover flag and the first packet wire), spin `10`, scratch `11..15`. It is placed on the mid wires
`0..5, 20..24` through `liInnerInit11Loc`.
-/

@[expose] public section

noncomputable section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.Comparators (conjCNOTDyn conjXDyn)
open QC14.RouteA.Prep.Route
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select (mMidUB rBLoc rGInLoc rSigInLoc)
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-- Grover wires inside the local leg: index and flag `0..6` and the five scratch wires. -/
def liInnerGrov12Loc : QRegister ((0 + (6 + 1)) + 5) (11 + 5) :=
  (QRegister.block 0 7 (by decide)).concat (QRegister.block 11 5 (by decide))
    (QRegister.block_disjoint_of_le 0 7 11 5 (by decide) (by decide) (by decide))

/-- Forward local leg: Grover on wires `0..6`, `H` on wire `10`, packet coin on wires `6..9`. -/
def liInnerInitFwdLoc {Var : Type} (v : Var) (w : List Gate1) : DynamicCircuit Var (11 + 5) :=
  .seq ((liInnerGroverFwdLoc v w).onRegister liInnerGrov12Loc)
    (.seq (.circuit (Circuit.H ⟨10, by decide⟩))
      (.circuit (liCoinCircuit.onRegister (QRegister.block 6 4 (by decide)))))

/-- Backward local leg: packet coin inverse, `H`, Grover unpreparation. -/
def liInnerInitBwdLoc {Var : Type} (v : Var) (w : List Gate1) : DynamicCircuit Var (11 + 5) :=
  .seq (.circuit (liCoinInvCircuit.onRegister (QRegister.block 6 4 (by decide))))
    (.seq (.circuit (Circuit.H ⟨10, by decide⟩))
      ((liInnerGroverBwdLoc v w).onRegister liInnerGrov12Loc))

/-! ### Register bookkeeping for the local legs -/

private theorem liInner_act11_scr5_disjoint :
    (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5)).DisjointWires
      (QRegister.block 11 5 (by decide) : QRegister 5 (11 + 5)) :=
  QRegister.block_disjoint_of_le 0 11 11 5 (by decide) (by decide) (by decide)

private theorem liInnerGrov12Loc_act :
    liInnerGrov12Loc.compose (QRegister.block 0 (0 + (6 + 1)) (by omega)) =
      (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5)).compose
        (QRegister.block 0 7 (by decide) : QRegister 7 11) := by
  ext i; revert i; decide +kernel

private theorem liInnerGrov12Loc_scr :
    liInnerGrov12Loc.compose (QRegister.block (0 + (6 + 1)) 5 (by omega)) =
      (QRegister.block 11 5 (by decide) : QRegister 5 (11 + 5)) := by
  ext i; revert i; decide +kernel

private theorem liInner_block64_compose :
    (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5)).compose
        (QRegister.block 6 4 (by decide) : QRegister 4 11) =
      (QRegister.block 6 4 (by decide) : QRegister 4 (11 + 5)) := by
  ext i; revert i; decide +kernel

private theorem liInner_single10_compose :
    (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5)).compose
        (QRegister.singleton liInitSpinWire) =
      QRegister.singleton (⟨10, by decide⟩ : Wire (11 + 5)) := by
  ext i; revert i; decide +kernel

private theorem liInner_spinH_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5))
      (QRegister.block 11 5 (by decide) : QRegister 5 (11 + 5))
      (Circuit.H liInitSpinWire).eval
      (.circuit (Circuit.H (⟨10, by decide⟩ : Wire (11 + 5)))) := by
  have h := CleanDyn.CleanRealizes.circuit v
    (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5))
    (QRegister.block 11 5 (by decide)) liInner_act11_scr5_disjoint (Circuit.H liInitSpinWire)
    (by rfl)
  have hprog : (Circuit.H liInitSpinWire).onRegister
      (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5)) =
        Circuit.H (⟨10, by decide⟩ : Wire (11 + 5)) := by
    simp only [Circuit.H, Circuit.single, Circuit.onRegister_relocates_gate,
      liInner_single10_compose]
  rw [hprog] at h
  exact h

private theorem liInner_coin_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (c : Circuit 4) (hc : c.count PrimitiveGate.TOFF = 0) :
    CleanDyn.CleanRealizes v (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5))
      (QRegister.block 11 5 (by decide) : QRegister 5 (11 + 5))
      ((QRegister.block 6 4 (by decide) : QRegister 4 11).embedUnitary c.eval)
      (.circuit (c.onRegister (QRegister.block 6 4 (by decide) : QRegister 4 (11 + 5)))) := by
  have h := CleanDyn.CleanRealizes.circuit v
    (QRegister.block 0 11 (by decide) : QRegister 11 (11 + 5))
    (QRegister.block 11 5 (by decide)) liInner_act11_scr5_disjoint
    (c.onRegister (QRegister.block 6 4 (by decide) : QRegister 4 11))
    (by rw [Circuit.count_onRegister]; exact hc)
  rwa [Circuit.onRegister_compose, liInner_block64_compose, Circuit.eval_onRegister] at h

private theorem liInner_spinH_inv :
    ((Circuit.H liInitSpinWire).eval)⁻¹ = (Circuit.H liInitSpinWire).eval := by
  show ((QRegister.singleton liInitSpinWire).embedUnitary Qubit.H)⁻¹ =
    (QRegister.singleton liInitSpinWire).embedUnitary Qubit.H
  rw [← QRegister.embedUnitary_inv]
  congr 1
  exact (eq_inv_of_mul_eq_one_left Qubit.H_sq).symm

theorem liInnerInitFwdLoc_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (w : List Gate1) :
    CleanDyn.CleanRealizes v (QRegister.block 0 11 (by decide)) (QRegister.block 11 5 (by decide))
      (liInnerInit11 (liInnerUniformWord w)) (liInnerInitFwdLoc v w) := by
  have hp := liInnerGroverFwdLoc_clean v w
  have hon := hp.onRegister liInnerGrov12Loc
  rw [liInnerGrov12Loc_act, liInnerGrov12Loc_scr] at hon
  have hG := hon.subregister liInner_act11_scr5_disjoint (Finset.Subset.refl _)
  have hC := liInner_coin_clean v liCoinCircuit liCoin_count_toff
  have hH := liInner_spinH_clean v
  exact (hG.seq (hH.seq hC)).congr_unitary rfl

theorem liInnerInitBwdLoc_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (w : List Gate1) :
    CleanDyn.CleanRealizes v (QRegister.block 0 11 (by decide)) (QRegister.block 11 5 (by decide))
      (liInnerInit11 (liInnerUniformWord w))⁻¹ (liInnerInitBwdLoc v w) := by
  have hp := liInnerGroverBwdLoc_clean v w
  have hon := hp.onRegister liInnerGrov12Loc
  rw [liInnerGrov12Loc_act, liInnerGrov12Loc_scr] at hon
  have hG := hon.subregister liInner_act11_scr5_disjoint (Finset.Subset.refl _)
  have hC := liInner_coin_clean v liCoinInvCircuit liCoinInv_count_toff
  rw [liCoinInv_eval] at hC
  have hH := liInner_spinH_clean v
  refine (hC.seq (hH.seq hG)).congr_unitary ?_
  rw [liInnerInit11, _root_.mul_inv_rev, _root_.mul_inv_rev, liInner_spinH_inv,
    QRegister.embedUnitary_inv, QRegister.embedUnitary_inv, _root_.mul_assoc]
  rfl

private theorem liInner_spinH_count_t :
    (Circuit.H (⟨10, by decide⟩ : Wire (11 + 5))).count PrimitiveGate.T = 0 := by
  rfl

theorem liInnerInitFwdLoc_count_t {Var : Type} (v : Var) :
    (liInnerInitFwdLoc v liInnerWord21).count PrimitiveGate.T = 115 := by
  simp only [liInnerInitFwdLoc, DynamicCircuit.count, DynamicCircuit.count_onRegister,
    Circuit.count_onRegister, liInnerGroverFwdLoc_count_t, liCoin_count_t]
  rw [liInner_spinH_count_t]

theorem liInnerInitBwdLoc_count_t {Var : Type} (v : Var) :
    (liInnerInitBwdLoc v liInnerWord21).count PrimitiveGate.T = 115 := by
  simp only [liInnerInitBwdLoc, DynamicCircuit.count, DynamicCircuit.count_onRegister,
    Circuit.count_onRegister, liInnerGroverBwdLoc_count_t, liCoinInv_count_t]
  rw [liInner_spinH_count_t]

theorem liInnerInitFwdLoc_count_toff {Var : Type} (v : Var) (w : List Gate1) :
    (liInnerInitFwdLoc v w).count PrimitiveGate.TOFF = 0 := by
  simp only [liInnerInitFwdLoc, DynamicCircuit.count, DynamicCircuit.count_onRegister,
    Circuit.count_onRegister, liInnerGroverFwdLoc_count_toff, liCoin_count_toff]
  rfl

theorem liInnerInitBwdLoc_count_toff {Var : Type} (v : Var) (w : List Gate1) :
    (liInnerInitBwdLoc v w).count PrimitiveGate.TOFF = 0 := by
  simp only [liInnerInitBwdLoc, DynamicCircuit.count, DynamicCircuit.count_onRegister,
    Circuit.count_onRegister, liInnerGroverBwdLoc_count_toff, liCoinInv_count_toff]
  rfl

/-! ## Placed legs on the mid register -/

/-- Forward initializer leg on the mid register `rMid` with five scratch wires from `rScr`. -/
def liInnerInitFwd {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N) : DynamicCircuit Var N :=
  placeWithScratchPrefix (liInnerInitFwdLoc v w) (rMid.compose liInnerInit11Loc) rScr

/-- Backward initializer leg. -/
def liInnerInitBwd {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N) : DynamicCircuit Var N :=
  placeWithScratchPrefix (liInnerInitBwdLoc v w) (rMid.compose liInnerInit11Loc) rScr

theorem liInnerInitFwd_clean {Var : Type} [Fintype Var] [DecidableEq Var] {N sScr : ℕ}
    [NeZero (2 ^ N)] (v : Var) (w : List Gate1)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N)
    (hs : 5 ≤ sScr) (hMidScr : rMid.DisjointWires rScr) :
    CleanDyn.CleanRealizes v rMid rScr
      (liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord w)))
      (liInnerInitFwd v w rMid rScr) :=
  (cleanRealizes_placeWithScratchPrefix v _ (liInnerInitFwdLoc v w)
    (rMid.compose liInnerInit11Loc) rScr hs (hMidScr.compose_left _)
      (liInnerInitFwdLoc_clean v w)).subregister hMidScr (Finset.Subset.refl _)

theorem liInnerInitBwd_clean {Var : Type} [Fintype Var] [DecidableEq Var] {N sScr : ℕ}
    [NeZero (2 ^ N)] (v : Var) (w : List Gate1)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N)
    (hs : 5 ≤ sScr) (hMidScr : rMid.DisjointWires rScr) :
    CleanDyn.CleanRealizes v rMid rScr
      (liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord w)))⁻¹
      (liInnerInitBwd v w rMid rScr) := by
  rw [← QRegister.embedUnitary_inv]
  exact (cleanRealizes_placeWithScratchPrefix v _ (liInnerInitBwdLoc v w)
    (rMid.compose liInnerInit11Loc) rScr hs (hMidScr.compose_left _)
      (liInnerInitBwdLoc_clean v w)).subregister hMidScr (Finset.Subset.refl _)

theorem liInnerInit_fwd_bwd {Var : Type} [Fintype Var] [DecidableEq Var] {N sScr : ℕ}
    [NeZero (2 ^ N)] (v : Var) (w : List Gate1)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N)
    (hs : 5 ≤ sScr) (hMidScr : rMid.DisjointWires rScr) :
    CleanDyn.CleanRealizes v rMid rScr 1
      (.seq (liInnerInitFwd v w rMid rScr) (liInnerInitBwd v w rMid rScr)) :=
  ((liInnerInitFwd_clean v w rMid rScr hs hMidScr).seq
    (liInnerInitBwd_clean v w rMid rScr hs hMidScr)).congr_unitary (inv_mul_cancel _)

theorem liInnerInitFwd_count_t {Var : Type} {N sScr : ℕ} (v : Var)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N)
    (hs : 5 ≤ sScr) (hMidScr : rMid.DisjointWires rScr) :
    (liInnerInitFwd v liInnerWord21 rMid rScr).count PrimitiveGate.T = 115 := by
  rw [liInnerInitFwd, count_placeWithScratchPrefix_t_eq _ _ _ hs (hMidScr.compose_left _),
    liInnerInitFwdLoc_count_t]

theorem liInnerInitBwd_count_t {Var : Type} {N sScr : ℕ} (v : Var)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N)
    (hs : 5 ≤ sScr) (hMidScr : rMid.DisjointWires rScr) :
    (liInnerInitBwd v liInnerWord21 rMid rScr).count PrimitiveGate.T = 115 := by
  rw [liInnerInitBwd, count_placeWithScratchPrefix_t_eq _ _ _ hs (hMidScr.compose_left _),
    liInnerInitBwdLoc_count_t]

theorem liInnerInitFwd_count_toff {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N) :
    (liInnerInitFwd v w rMid rScr).count PrimitiveGate.TOFF = 0 :=
  count_placeWithScratchPrefix_toff (liInnerInitFwdLoc_count_toff v w) _ _

theorem liInnerInitBwd_count_toff {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rMid : QRegister (mMidUB 18) N) (rScr : QRegister sScr N) :
    (liInnerInitBwd v w rMid rScr).count PrimitiveGate.TOFF = 0 :=
  count_placeWithScratchPrefix_toff (liInnerInitBwdLoc_count_toff v w) _ _

end QC14.RouteA.Prep.Inner

end

end
