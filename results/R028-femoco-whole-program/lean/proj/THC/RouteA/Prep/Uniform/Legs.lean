/-
QC14 route A, unit U5 phase B.
Copyright 2026 QC14 project. The Li outer initializer legs: Grover preparation of the 361 address
states, the 16-T packet coin and the spin `H`, placed on the 14 non-tag outer wires.
-/
module

public import THC.RouteA.Prep.Uniform.Oracles
public import THC.RouteA.Prep.Uniform.Word16
public import THC.RouteA.Prep.Packet.Prefix16
public import THC.RouteA.Prep.Layout

/-!
# The Li outer initializer legs (128 T per leg)

The outer block has `19` wires: address `0..8`, tag `9..13`, packet `14..17`, spin `18`.
`liNonTag14Loc` lists the `14` non-tag wires (local order address `0..8`, packet `9..12`,
spin `13`). The forward leg is the 1-step Grover preparation on the address plus the flag
(packet bit `0`), then the packet coin, then `H` on the spin; the backward leg is its inverse.
Each uses the rotation word three times and two 32-T oracles.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open QC14.RouteA.Prep.Coin4
open Operator Matrix
open scoped Matrix ComplexOrder MatrixOrder

/-! ## The non-tag register and the initializer unitary -/

/-- The `14` non-tag outer wires: address `0..8` then packet `14..17` and spin `18`. -/
def liNonTag14Loc : QRegister 14 (mOutUB 9) :=
  (QRegister.block 0 9 (by decide)).concat (QRegister.block 14 5 (by decide))
    (QRegister.block_disjoint_of_le 0 9 14 5 (by decide) (by decide) (by decide))

theorem liNonTag14Loc_val (i : Fin 14) :
    (liNonTag14Loc i).val = if i.val < 9 then i.val else i.val + 5 := by
  revert i; decide +kernel

/-- The initializer never touches the five tag wires `9..13`. -/
theorem liNonTag14Loc_disjoint_tag : liNonTag14Loc.DisjointWires liTag5Loc := by
  rw [QRegister.disjoint_iff]; decide +kernel

/-- Its address part is exactly the nine address wires `0..8`. -/
theorem liNonTag14Loc_addr :
    liNonTag14Loc.compose (QRegister.block 0 9 (by decide)) = QRegister.block 0 9 (by decide) := by
  ext i; revert i; decide +kernel

/-- Its packet and spin part avoids the address and tag wires `0..13` that the shift uses. -/
theorem liNonTag14Loc_pkt_disjoint_shift :
    (liNonTag14Loc.compose (QRegister.block 9 5 (by decide))).DisjointWires
      (QRegister.block 0 14 (by decide) : QRegister 14 (mOutUB 9)) := by
  rw [QRegister.disjoint_iff]; decide +kernel

/-- Every outer wire is a non-tag wire or a tag wire. -/
theorem liNonTag14Loc_tag_cover (j : Fin (mOutUB 9)) :
    (∃ i, liNonTag14Loc i = j) ∨ (∃ i, liTag5Loc i = j) := by
  revert j; decide +kernel

/-- The initializer on the non-tag wires: Grover on address plus flag, coin on the packet,
`H` on the spin (rightmost acts first). -/
noncomputable def liInit14Unitary (uUnif10 : Unitary (2 ^ 10)) : Unitary (2 ^ 14) :=
  (QRegister.singleton (13 : Fin 14)).embedUnitary Qubit.H *
    (QRegister.block 9 4 (by decide) : QRegister 4 14).embedUnitary liCoinCircuit.eval *
    (QRegister.block 0 10 (by decide) : QRegister 10 14).embedUnitary uUnif10

/-! ## Local legs on `14 + 8` wires and their placement -/

/-- Grover part placement: local wires `0..9` (address plus flag) and scratch `14..21`. -/
def liGrov18Loc : QRegister ((0 + (9 + 1)) + 8) (14 + 8) :=
  (QRegister.block 0 10 (by decide)).concat (QRegister.block 14 8 (by decide))
    (QRegister.block_disjoint_of_le 0 10 14 8 (by decide) (by decide) (by decide))

/-- Forward local leg: Grover preparation, packet coin, spin `H`. -/
def liInitFwdLoc {Var : Type} (v : Var) (w : List Gate1) : DynamicCircuit Var (14 + 8) :=
  .seq ((OuterWeights.GroverUniform.prepGroverLocDyn 0 9 8
      (groverStepFwdLocDyn 9 8 w (liRGood361LocDyn v) (liSZero10LocDyn v))).onRegister liGrov18Loc)
    (.seq (.circuit (liCoinCircuit.onRegister (QRegister.block 9 4 (by decide))))
      (.circuit (Circuit.H ⟨13, by decide⟩)))

/-- Backward local leg: spin `H`, coin inverse, Grover unpreparation. -/
def liInitBwdLoc {Var : Type} (v : Var) (w : List Gate1) : DynamicCircuit Var (14 + 8) :=
  .seq (.circuit (Circuit.H ⟨13, by decide⟩))
    (.seq (.circuit (liCoinInvCircuit.onRegister (QRegister.block 9 4 (by decide))))
      ((OuterWeights.GroverUniform.unprepGroverLocDyn 0 9 8
        (groverStepInvLocDyn 9 8 w (liRGood361LocDyn v) (liSZero10LocDyn v))).onRegister
          liGrov18Loc))

/-! ### Register bookkeeping for the local legs -/

private theorem li_act14_scr8_disjoint :
    (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8)).DisjointWires
      (QRegister.block 14 8 (by decide) : QRegister 8 (14 + 8)) :=
  QRegister.block_disjoint_of_le 0 14 14 8 (by decide) (by decide) (by decide)

private theorem liGrov18Loc_act :
    liGrov18Loc.compose (QRegister.block 0 (0 + (9 + 1)) (by omega)) =
      (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8)).compose
        (QRegister.block 0 10 (by decide) : QRegister 10 14) := by
  ext i; revert i; decide +kernel

private theorem liGrov18Loc_scr :
    liGrov18Loc.compose (QRegister.block (0 + (9 + 1)) 8 (by omega)) =
      (QRegister.block 14 8 (by decide) : QRegister 8 (14 + 8)) := by
  ext i; revert i; decide +kernel

private theorem li_block94_compose :
    (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8)).compose
        (QRegister.block 9 4 (by decide) : QRegister 4 14) =
      (QRegister.block 9 4 (by decide) : QRegister 4 (14 + 8)) := by
  ext i; revert i; decide +kernel

private theorem li_single13_compose :
    (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8)).compose
        (QRegister.singleton (13 : Fin 14)) =
      QRegister.singleton (⟨13, by decide⟩ : Wire (14 + 8)) := by
  ext i; revert i; decide +kernel

private theorem li_spinH_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8))
      (QRegister.block 14 8 (by decide) : QRegister 8 (14 + 8))
      ((QRegister.singleton (13 : Fin 14)).embedUnitary Qubit.H)
      (.circuit (Circuit.H (⟨13, by decide⟩ : Wire (14 + 8)))) := by
  have h := CleanDyn.CleanRealizes.circuit v
    (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8))
    (QRegister.block 14 8 (by decide)) li_act14_scr8_disjoint (Circuit.H (13 : Fin 14))
    (by rfl)
  have hprog : (Circuit.H (13 : Fin 14)).onRegister
      (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8)) =
        Circuit.H (⟨13, by decide⟩ : Wire (14 + 8)) := by
    simp only [Circuit.H, Circuit.single, Circuit.onRegister_relocates_gate, li_single13_compose]
  rw [hprog] at h
  exact h

private theorem li_coin_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (c : Circuit 4) (hc : c.count PrimitiveGate.TOFF = 0) :
    CleanDyn.CleanRealizes v (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8))
      (QRegister.block 14 8 (by decide) : QRegister 8 (14 + 8))
      ((QRegister.block 9 4 (by decide) : QRegister 4 14).embedUnitary c.eval)
      (.circuit (c.onRegister (QRegister.block 9 4 (by decide) : QRegister 4 (14 + 8)))) := by
  have h := CleanDyn.CleanRealizes.circuit v
    (QRegister.block 0 14 (by decide) : QRegister 14 (14 + 8))
    (QRegister.block 14 8 (by decide)) li_act14_scr8_disjoint
    (c.onRegister (QRegister.block 9 4 (by decide) : QRegister 4 14))
    (by rw [Circuit.count_onRegister]; exact hc)
  rwa [Circuit.onRegister_compose, li_block94_compose, Circuit.eval_onRegister] at h

private theorem li_spinH_inv :
    ((QRegister.singleton (13 : Fin 14)).embedUnitary Qubit.H)⁻¹ =
      (QRegister.singleton (13 : Fin 14)).embedUnitary Qubit.H := by
  rw [← QRegister.embedUnitary_inv]
  congr 1
  exact (eq_inv_of_mul_eq_one_left Qubit.H_sq).symm

theorem liInitFwdLoc_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (w : List Gate1) :
    CleanDyn.CleanRealizes v (QRegister.block 0 14 (by decide)) (QRegister.block 14 8 (by decide))
      (liInit14Unitary (liUnifWord w)) (liInitFwdLoc v w) := by
  have hg := cleanRealizes_groverStepFwdLocDyn v 9 361 8 w (liRGood361LocDyn v)
    (liSZero10LocDyn v) (liRGood361LocDyn_clean v) (liSZero10LocDyn_clean v)
  have hp := OuterWeights.GroverUniform.cleanRealizes_prepGroverLocDyn v 0 9 361 8 _ _ hg
  have hon := hp.onRegister liGrov18Loc
  rw [liGrov18Loc_act, liGrov18Loc_scr] at hon
  have hG := hon.subregister li_act14_scr8_disjoint (Finset.Subset.refl _)
  have hC := li_coin_clean v liCoinCircuit liCoin_count_toff
  have hH := li_spinH_clean v
  exact (hG.seq (hC.seq hH)).congr_unitary rfl

theorem liInitBwdLoc_clean {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var)
    (w : List Gate1) :
    CleanDyn.CleanRealizes v (QRegister.block 0 14 (by decide)) (QRegister.block 14 8 (by decide))
      (liInit14Unitary (liUnifWord w))⁻¹ (liInitBwdLoc v w) := by
  have hg := cleanRealizes_groverStepInvLocDyn v 9 361 8 w (liRGood361LocDyn v)
    (liSZero10LocDyn v) (liRGood361LocDyn_clean v) (liSZero10LocDyn_clean v)
  have hp := OuterWeights.GroverUniform.cleanRealizes_unprepGroverLocDyn v 0 9 361 8 _ _ hg
  have hon := hp.onRegister liGrov18Loc
  rw [liGrov18Loc_act, liGrov18Loc_scr] at hon
  have hG := hon.subregister li_act14_scr8_disjoint (Finset.Subset.refl _)
  have hC := li_coin_clean v liCoinInvCircuit liCoinInv_count_toff
  rw [liCoinInv_eval] at hC
  have hH := li_spinH_clean v
  refine (hH.seq (hC.seq hG)).congr_unitary ?_
  rw [liInit14Unitary, _root_.mul_inv_rev, _root_.mul_inv_rev, li_spinH_inv,
    QRegister.embedUnitary_inv, QRegister.embedUnitary_inv, _root_.mul_assoc]

/-- Forward initializer leg on the outer register `rOut` with `8` scratch wires from `rScr`. -/
def liInitFwd {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N) : DynamicCircuit Var N :=
  placeWithScratchPrefix (liInitFwdLoc v w) (rOut.compose liNonTag14Loc) rScr

/-- Backward initializer leg. -/
def liInitBwd {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N) : DynamicCircuit Var N :=
  placeWithScratchPrefix (liInitBwdLoc v w) (rOut.compose liNonTag14Loc) rScr

private theorem li_spinH_count_t :
    (Circuit.H (⟨13, by decide⟩ : Wire (14 + 8))).count PrimitiveGate.T = 0 := by
  rfl

private theorem liInitFwdLoc_count_toff {Var : Type} (v : Var) (w : List Gate1) :
    (liInitFwdLoc v w).count PrimitiveGate.TOFF = 0 := by
  have hg := OuterWeights.GroverUniform.count_prepGroverLocDyn_toff 0 9 8
    (count_groverStepFwdLocDyn_toff 9 8 w (liRGood361LocDyn_count_toff v)
      (liSZero10LocDyn_count_toff v))
  simp only [liInitFwdLoc, DynamicCircuit.count, DynamicCircuit.count_onRegister,
    Circuit.count_onRegister, hg, liCoin_count_toff]
  rfl

private theorem liInitBwdLoc_count_toff {Var : Type} (v : Var) (w : List Gate1) :
    (liInitBwdLoc v w).count PrimitiveGate.TOFF = 0 := by
  have hg := OuterWeights.GroverUniform.count_unprepGroverLocDyn_toff 0 9 8
    (count_groverStepInvLocDyn_toff 9 8 w (liRGood361LocDyn_count_toff v)
      (liSZero10LocDyn_count_toff v))
  simp only [liInitBwdLoc, DynamicCircuit.count, DynamicCircuit.count_onRegister,
    Circuit.count_onRegister, hg, liCoinInv_count_toff]
  rfl

private theorem liInitFwdLoc_count_t {Var : Type} (v : Var) (w : List Gate1) :
    (liInitFwdLoc v w).count PrimitiveGate.T = 80 + 3 * wordCountT w := by
  simp only [liInitFwdLoc, DynamicCircuit.count, DynamicCircuit.count_onRegister,
    Circuit.count_onRegister, OuterWeights.GroverUniform.count_prepGroverLocDyn_t,
    count_groverStepFwdLocDyn_t, liRGood361LocDyn_count_t, liSZero10LocDyn_count_t,
    liCoin_count_t, count_wordToCircuit1_t]
  rw [li_spinH_count_t]; omega

private theorem liInitBwdLoc_count_t {Var : Type} (v : Var) (w : List Gate1) :
    (liInitBwdLoc v w).count PrimitiveGate.T = 80 + 3 * wordCountT w := by
  simp only [liInitBwdLoc, DynamicCircuit.count, DynamicCircuit.count_onRegister,
    Circuit.count_onRegister, OuterWeights.GroverUniform.count_unprepGroverLocDyn_t,
    count_groverStepInvLocDyn_t, liRGood361LocDyn_count_t, liSZero10LocDyn_count_t,
    liCoinInv_count_t, count_wordToCircuit1_t]
  rw [li_spinH_count_t]; omega

theorem liInitFwd_count_toff {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N) :
    (liInitFwd v w rOut rScr).count PrimitiveGate.TOFF = 0 :=
  count_placeWithScratchPrefix_toff (liInitFwdLoc_count_toff v w) _ _

theorem liInitBwd_count_toff {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N) :
    (liInitBwd v w rOut rScr).count PrimitiveGate.TOFF = 0 :=
  count_placeWithScratchPrefix_toff (liInitBwdLoc_count_toff v w) _ _

theorem liInitFwd_count_t {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 8 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    (liInitFwd v w rOut rScr).count PrimitiveGate.T = 80 + 3 * wordCountT w := by
  rw [liInitFwd, count_placeWithScratchPrefix_t_eq _ _ _ hs (hOutScr.compose_left _),
    liInitFwdLoc_count_t]

theorem liInitBwd_count_t {Var : Type} {N sScr : ℕ} (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 8 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    (liInitBwd v w rOut rScr).count PrimitiveGate.T = 80 + 3 * wordCountT w := by
  rw [liInitBwd, count_placeWithScratchPrefix_t_eq _ _ _ hs (hOutScr.compose_left _),
    liInitBwdLoc_count_t]

/-- Per-leg count with the 16-T word: `3 * 16 + 2 * 32 + 16 = 128` T. -/
theorem liInitFwd_count_t_word16 {Var : Type} {N sScr : ℕ} (v : Var)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 8 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    (liInitFwd v liWord16 rOut rScr).count PrimitiveGate.T = 128 := by
  rw [liInitFwd_count_t v liWord16 rOut rScr hs hOutScr, liWord16_count]

theorem liInitBwd_count_t_word16 {Var : Type} {N sScr : ℕ} (v : Var)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 8 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    (liInitBwd v liWord16 rOut rScr).count PrimitiveGate.T = 128 := by
  rw [liInitBwd_count_t v liWord16 rOut rScr hs hOutScr, liWord16_count]

theorem liInitFwd_clean {Var : Type} [Fintype Var] [DecidableEq Var] {N sScr : ℕ}
    [NeZero (2 ^ N)] (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 8 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    CleanDyn.CleanRealizes v rOut rScr
      (liNonTag14Loc.embedUnitary (liInit14Unitary (liUnifWord w)))
      (liInitFwd v w rOut rScr) :=
  (cleanRealizes_placeWithScratchPrefix v _ (liInitFwdLoc v w) (rOut.compose liNonTag14Loc) rScr
    hs (hOutScr.compose_left _) (liInitFwdLoc_clean v w)).subregister hOutScr
      (Finset.Subset.refl _)

theorem liInitBwd_clean {Var : Type} [Fintype Var] [DecidableEq Var] {N sScr : ℕ}
    [NeZero (2 ^ N)] (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 8 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    CleanDyn.CleanRealizes v rOut rScr
      (liNonTag14Loc.embedUnitary (liInit14Unitary (liUnifWord w)))⁻¹
      (liInitBwd v w rOut rScr) := by
  rw [← QRegister.embedUnitary_inv]
  exact (cleanRealizes_placeWithScratchPrefix v _ (liInitBwdLoc v w)
    (rOut.compose liNonTag14Loc) rScr hs (hOutScr.compose_left _)
      (liInitBwdLoc_clean v w)).subregister hOutScr (Finset.Subset.refl _)

/-- The backward leg undoes the forward leg: their composition cleanly realizes the identity. -/
theorem liInit_fwd_bwd {Var : Type} [Fintype Var] [DecidableEq Var] {N sScr : ℕ}
    [NeZero (2 ^ N)] (v : Var) (w : List Gate1)
    (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 8 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    CleanDyn.CleanRealizes v rOut rScr 1
      (.seq (liInitFwd v w rOut rScr) (liInitBwd v w rOut rScr)) :=
  ((liInitFwd_clean v w rOut rScr hs hOutScr).seq
    (liInitBwd_clean v w rOut rScr hs hOutScr)).congr_unitary (inv_mul_cancel _)

end QC14.RouteA.Prep
