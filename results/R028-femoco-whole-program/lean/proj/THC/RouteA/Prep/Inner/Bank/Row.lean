/-
QC14 route A, unit U6 phase 3: Li row class bank.
-/
module

public import THC.RouteA.Prep.Inner.Bank.RowCert

/-!
# Li inner PREP, phase 3: Li row class bank

Statements frozen in `Spec_frozen.lean`; see `Bank/Tree` for the certificate format.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select.Prefix (ketPredProj ketMapOp SubspaceStepU)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

theorem liRowBank_shape : liRowBank.w = 9 ∧ liRowBank.splits.length = 294 ∧
    liRowBank.nSlots = 593 ∧ liRowBank.rails.length = 287 := by
  decide +kernel

/-- 285 singleton classes, the one-body class on 6 terminal intervals, padding on 5. -/
theorem liRowBank_classes :
    (∀ c, c < 285 → (liRowBank.lab.getD (liRowBank.rail c) []).length = 1) ∧
      (liRowBank.lab.getD (liRowBank.rail 285) []).length = 6 ∧
      (liRowBank.lab.getD (liRowBank.rail 286) []).length = 5 := by
  have h : (List.range 285).all
      (fun c ↦ decide ((liRowBank.lab.getD (liRowBank.rail c) []).length = 1)) = true := by
    decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact ⟨h, by decide +kernel, by decide +kernel⟩

/-- The common zero-data row `R*` is the last aggregate (slot 592), the XOR of the last two
class rails. -/
theorem liRowBank_zero :
    liRowBank.xs.getLast? = some [liRowBank.rail 285, liRowBank.rail 286] ∧
      liRowBank.nSlots = 592 + 1 := by
  decide +kernel

theorem liRowBank_zero_val (x : ℕ) :
    liRowBank.slotVal 592 x =
      liRowBank.slotVal (liRowBank.rail 285) x + liRowBank.slotVal (liRowBank.rail 286) x := by
  have h : liRowBank.lab.getD 592 [] =
      [liRowBank.rail 285, liRowBank.rail 286].flatMap (liRowBank.lab.getD · []) := by
    decide +kernel
  rw [ClassBank.slotVal_agg liRowBank 592 x _ h]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

/-- Li row bank compute on address `A` (9 wires) and scratch slots `S 0, ..., S 592`. -/
def liRowEnc {Var : Type} {n : ℕ} (A : Fin 9 → Wire n) (S : ℕ → Wire n) : DynamicCircuit Var n :=
  liRowBank.encDyn A S

/-- Li row bank measured erase. -/
def liRowDec {Var : Type} {n : ℕ} (v : Var) (A : Fin 9 → Wire n) (S : ℕ → Wire n) :
    DynamicCircuit Var n :=
  liRowBank.decDyn v A S

theorem liRowEnc_count {Var : Type} {n : ℕ} (A : Fin 9 → Wire n) (S : ℕ → Wire n)
    (hP : liRowBank.Placed A S) :
    (liRowEnc (Var := Var) A S).count .T = 1176 ∧ (liRowEnc (Var := Var) A S).count .TOFF = 0 := by
  have h := ClassBank.count_encDyn_t (Var := Var) liRowBank A S liRowBank_ok hP
  rw [liRowBank_shape.2.1] at h
  exact ⟨h, ClassBank.count_encDyn_toff (Var := Var) liRowBank A S⟩

theorem liRowDec_count {Var : Type} {n : ℕ} (v : Var) (A : Fin 9 → Wire n) (S : ℕ → Wire n) :
    (liRowDec v A S).count .T = 0 ∧ (liRowDec v A S).count .TOFF = 0 := by
  exact ClassBank.count_decDyn v liRowBank A S

theorem liRowEnc_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (A : Fin 9 → Wire n)
    (S : ℕ → Wire n) (hP : liRowBank.Placed A S) :
    SubspaceStepU (ketPredProj (liRowBank.clean S))
      (ketMapOp (liRowBank.clean S) (fun β ↦ XMeasCircuit.ket (liRowBank.out A S β)))
      (liRowEnc (Var := Var) A S) := by
  exact ClassBank.encDyn_step liRowBank A S liRowBank_ok hP

theorem liRowDec_step {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (A : Fin 9 → Wire n) (S : ℕ → Wire n) (hP : liRowBank.Placed A S) :
    SubspaceStepU (ketMapOp (liRowBank.clean S) (fun β ↦ XMeasCircuit.ket (liRowBank.out A S β)))
      (ketPredProj (liRowBank.clean S)) (liRowDec v A S) := by
  exact ClassBank.decDyn_step v liRowBank A S liRowBank_ok hP

/-- Each row class rail holds `[liRowClass x = c]`. -/
theorem liRow_out_rail {n : ℕ} (A : Fin 9 → Wire n) (S : ℕ → Wire n) (hP : liRowBank.Placed A S)
    (β : BitAssignment n) (c : ℕ) (hc : c < 287) :
    liRowBank.out A S β (S (liRowBank.rail c)) = if liRowClass (addrNum A β) = c then 1 else 0 := by
  exact ClassBank.out_rail liRowBank A S liRowBank_ok hP liRowClass liRowBank_covers β c
    (by rw [liRowBank_shape.2.2.2]; exact hc)

/-- `R*` (slot 592) holds the XOR of the one-body and padding rails. -/
theorem liRow_out_zero {n : ℕ} (A : Fin 9 → Wire n) (S : ℕ → Wire n) (hP : liRowBank.Placed A S)
    (β : BitAssignment n) :
    liRowBank.out A S β (S 592) =
      liRowBank.out A S β (S (liRowBank.rail 285)) + liRowBank.out A S β (S (liRowBank.rail 286)) := by
  have h285 : liRowBank.rail 285 < liRowBank.nSlots := by decide +kernel
  have h286 : liRowBank.rail 286 < liRowBank.nSlots := by decide +kernel
  have h592 : 592 < liRowBank.nSlots := by rw [liRowBank_shape.2.2.1]; omega
  rw [ClassBank.out_slot liRowBank A S hP β 592 h592, ClassBank.out_slot liRowBank A S hP β _ h285,
    ClassBank.out_slot liRowBank A S hP β _ h286]
  exact liRowBank_zero_val _

/-- Non-vacuity on rows 0, 73, 284, 285, 360, 361, 511. -/
theorem liRow_examples :
    liRowClass 0 = 0 ∧ liRowClass 73 = 73 ∧ liRowClass 284 = 284 ∧ liRowClass 285 = 285 ∧
      liRowClass 360 = 285 ∧ liRowClass 361 = 286 ∧ liRowClass 511 = 286 ∧
      liRowBank.slotVal (liRowBank.rail 0) 0 = 1 ∧ liRowBank.slotVal (liRowBank.rail 73) 73 = 1 ∧
      liRowBank.slotVal (liRowBank.rail 73) 74 = 0 ∧ liRowBank.slotVal (liRowBank.rail 284) 284 = 1 ∧
      liRowBank.slotVal (liRowBank.rail 285) 285 = 1 ∧ liRowBank.slotVal (liRowBank.rail 285) 360 = 1 ∧
      liRowBank.slotVal (liRowBank.rail 285) 361 = 0 ∧ liRowBank.slotVal (liRowBank.rail 286) 361 = 1 ∧
      liRowBank.slotVal (liRowBank.rail 286) 511 = 1 ∧ liRowBank.slotVal 592 360 = 1 ∧
      liRowBank.slotVal 592 511 = 1 ∧ liRowBank.slotVal 592 284 = 0 := by
  decide +kernel

end QC14.RouteA.Prep.Inner
