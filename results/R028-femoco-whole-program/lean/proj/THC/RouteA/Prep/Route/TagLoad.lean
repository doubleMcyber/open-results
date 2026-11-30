/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.TagLoadCert

/-!
# Li outer PREPARE, phase E: the 294-T tag XOR (QC14 route A, unit U5)

`liPreSwap` on index `0..12`, tag `13..17` and scratch `18..129`:

* banks on private bits 3..8 (46 groups and the none row, `100 T`) and 0..2 (`12 T`);
* 13 Lempel planes loading the keep bits and the code bits of `liFrame.symm z` (`130 T`);
* the eight `liMux2` stages of `liKeepSel8` as AND-XOR steps into fresh wires (`32 T`) and the
  five tag writes `tag_j ⊕= ¬sel ∧ code_j` (`20 T`);
* measured erases of the selector outputs (fixup: the `liMux2` phase), of the 13 plane outputs
  (fixup: the plane's CZ table), the plane sign table, then the measured bank inverses (`0 T`).

The exact `T` and `TOFF` counts are proved here, and the plane data is kernel-checked against the
Layout rows (`liTagPlane_keep`, `liTagPlane_code`, `liTagPlanes_table`). Gate-level behaviour on
all 8192 indices was checked by the basis-state simulation in `gen.py`; the
semantic theorem `liPreSwap_clean` is not proved yet.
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

/-! ## 1. Tag XOR (294 T) -/

/-- The hybrid tag XOR on index `0..12`, tag `13..17` and scratch `18..129` (signature frozen). -/
def liPreSwap {Var : Type} (v : Var) : DynamicCircuit Var 130 :=
  .seq (liETHiBank v)
    (.seq (liETLoBank v)
      (.seq (liEPlanesDyn v liETT liETD liETD_ne liETPlanes)
        (.seq (liEAndsDyn v liETAnds)
          (.seq (liEMeasErases v liETMuxErase)
            (.seq (liEPlaneErases v liETT liETD liETD_ne liETRows liETCols liET_ne liETPlanes)
              (.seq (.circuit (czTableC liETRows liETCols liET_ne
                  (liESignTab liETT liETD liETD_ne liETRows liETCols
                    (liETPlanes.map fun p ↦ p.2.1))))
                (.seq (liETLoUnbank v) (liETHiUnbank v))))))))

theorem liPreSwap_t {Var : Type} (v : Var) :
    (liPreSwap v).count .T = 294 := by
  have h1 := liETPlanes_t
  have h2 := liETAnds_t
  rw [liPreSwap, liETLoUnbank, liETHiUnbank]
  simp only [DynamicCircuit.count, liETHiBank_count_t, liETLoBank_count_t, liEPlanesDyn_count_t,
    liEAndsDyn_count_t, liEMeasErases_count_t, liEPlaneErases_count_t, count_czTableC_t,
    liEUnbankDyn_count_t]
  omega

theorem liPreSwap_toff {Var : Type} (v : Var) :
    (liPreSwap v).count .TOFF = 0 := by
  rw [liPreSwap, liETLoUnbank, liETHiUnbank]
  simp only [DynamicCircuit.count, liETHiBank_count_toff, liETLoBank_count_toff,
    liEPlanesDyn_count_toff, liEAndsDyn_count_toff, liEMeasErases_count_toff,
    liEPlaneErases_count_toff, count_czTableC_toff, liEUnbankDyn_count_toff]

/-! ## 4. Data against the Layout rows -/

theorem liETPlane_eq (z : ℕ) (hz : z < 512) (j : Fin 13) :
    liTagPlaneVal j z = liETExpect j z := by
  have h := liETPlaneOk_all z hz
  rw [liETPlaneOk, List.all_eq_true] at h
  exact beq_iff_eq.mp (h j (List.mem_finRange j))

theorem liTagPlane_keep (z : ℕ) (hz : z < 512) (j : Fin 8) :
    liTagPlaneVal (Fin.castLE (by decide) j) z =
      (liKeepPadded (liFrame.symm ⟨z, hz⟩)).testBit j.val := by
  have hj := j.isLt
  rw [liETPlane_eq z hz, ← liEKeepF_eq z hz, liETExpect, Fin.coe_castLE, if_pos hj]

theorem liTagPlane_code (z : ℕ) (hz : z < 512) (j : Fin 5) :
    liTagPlaneVal (Fin.natAdd 8 j) z =
      (liCodePadded (liFrame.symm ⟨z, hz⟩)).testBit j.val := by
  rw [liETPlane_eq z hz, ← liECodeF_eq z hz, liETExpect, Fin.coe_natAdd,
    if_neg (by omega), Nat.add_sub_cancel_left]

theorem liTagPlanes_table (idx : ℕ) (h : idx < 8192) (j : Fin 5) :
    ((liKeepSel8 (fun i ↦ b2z (liTagPlaneVal (Fin.castLE (by decide) i) (idx % 512)))
        (basisBits 4 ⟨idx / 512 % 16, by omega⟩) == 0) &&
      liTagPlaneVal (Fin.natAdd 8 j) (idx % 512)) = liTagTable idx j := by
  have hz : idx % 512 < 512 := Nat.mod_lt _ (by decide)
  have hk : (fun i : Fin 8 ↦ b2z (liTagPlaneVal (Fin.castLE (by decide) i) (idx % 512))) =
      basisBits 8 ⟨liKeepPadded (liFrame.symm ⟨idx % 512, hz⟩) % 256, Nat.mod_lt _ (by decide)⟩ := by
    rw [liE_basisBits]
    funext i
    rw [liTagPlane_keep _ hz, Nat.mod_eq_of_lt (liKeepPadded_lt _)]
  rw [hk, liTagPlane_code _ hz]
  rfl

/-! ## 5. Instances -/

theorem liTagTable_inst :
    (List.finRange 5).map (liTagTable 1) = [true, false, true, true, false] ∧
    (List.finRange 5).map (liTagTable 8040) = [false, false, true, true, false] ∧
    (List.finRange 5).map (liTagTable 400) = [false, false, false, false, false] := by
  rw [← liTagFast_funext]
  decide +kernel

end QC14.RouteA.Prep.Route
