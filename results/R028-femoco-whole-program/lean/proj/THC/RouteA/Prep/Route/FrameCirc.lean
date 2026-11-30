/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameShards00

/-!
# Li outer PREPARE, phase D: the 282-T decode and encode frame circuits (QC14 route A, unit U5)

Per direction the circuit is the residual load (`202 T`), then the inverse-table banks (`80 T`),
then the measured inverse-table sweep (`0 T`):

* load: bank on address bits 3..8 (46 groups and the none row, `100 T`), bank on bits 0..2
  (`12 T`), nine Lempel planes into the displacement wires (`90 T`), the plane sign table as a
  CZ table, the measured inverses of both banks (`0 T`) and `CNOT(9 + j, j)`, which moves the
  address `z` to `perm z` and leaves the residual of the new address on the displacement;
* `CorrBanks`: bank on bits 4..8 (23 groups, `52 T`) and bank on bits 0..3 (`28 T`);
* `CorrSweep`: X-measurement of the nine displacement wires, branching to the CZ table of the
  outcome's inverse-table phase, then the measured inverses of both banks (`0 T`).

The exact `T` and `TOFF` counts are proved here. Gate-level behaviour on all 512 addresses was
checked by the basis-state simulation in `gen.py`, and the plane data is
kernel-checked against `liResidTable` in `FrameShards01` (decode) and `FrameShards02` (encode).
The semantic theorems `liDecodeCirc_cleanRealizes`, `liEncodeCirc_cleanRealizes`,
`liDecodeCorr_cleanUnloads` and `liEncodeCorr_cleanUnloads` are not proved yet.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteFrameCirc (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

local instance instNeZeroLiFrameNFrameCirc : NeZero liFrameN := ⟨by decide⟩

open Solution.SelectSwapQROM (measureXResetAndBranch count_measureXResetAndBranch_toff)

/-! ## Pieces -/

/-- `CNOT(9 + j, j)` for `j < 9`: XOR the displacement into the address. -/
def liDispToAddr : List (Wire liFrameN × Wire liFrameN) :=
  [(9, 0), (10, 1), (11, 2), (12, 3), (13, 4), (14, 5), (15, 6), (16, 7), (17, 8)]

/-- Load bank, high part: address bits 3..8, 46 groups and the none row. -/
def liLdHiBank {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  liBankDyn v liLdHiTop liLdHiR0 liLdHiR1 liLdHiSteps liLdHiFin

/-- Load bank, low part: address bits 0..2. -/
def liLdLoBank {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  liBankDyn v liLdLoTop liLdLoR0 liLdLoR1 liLdLoSteps liLdLoFin

/-- Inverse-table bank, high part: address bits 4..8, 23 groups. -/
def liUlHiBank {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  liBankDyn v liUlHiTop liUlHiR0 liUlHiR1 liUlHiSteps liUlHiFin

/-- Inverse-table bank, low part: address bits 0..3. -/
def liUlLoBank {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  liBankDyn v liUlLoTop liUlLoR0 liUlLoR1 liUlLoSteps liUlLoFin

theorem liLdHiBank_count_t {Var : Type} (v : Var) : (liLdHiBank v).count .T = 100 := by
  rw [liLdHiBank, liBankDyn_count_t]; decide +kernel

theorem liLdLoBank_count_t {Var : Type} (v : Var) : (liLdLoBank v).count .T = 12 := by
  rw [liLdLoBank, liBankDyn_count_t]; decide +kernel

theorem liUlHiBank_count_t {Var : Type} (v : Var) : (liUlHiBank v).count .T = 52 := by
  rw [liUlHiBank, liBankDyn_count_t]; decide +kernel

theorem liUlLoBank_count_t {Var : Type} (v : Var) : (liUlLoBank v).count .T = 28 := by
  rw [liUlLoBank, liBankDyn_count_t]; decide +kernel

/-- Residual load of one direction from its nine planes: banks, planes, sign table, measured bank
inverses, then the displacement XOR into the address. -/
def liLoadDyn {Var : Type} (v : Var)
    (planes : List (Wire liFrameN × List (List (Wire liFrameN) × List (Wire liFrameN)) ×
      List (Wire liFrameN))) : DynamicCircuit Var liFrameN :=
  .seq (liLdHiBank v)
    (.seq (liLdLoBank v)
      (.seq (liPlanesDyn v liT liD liD_ne planes)
        (.seq (.circuit (czTableC liLdRows liLdCols liLd_ne
            (liSignTab liT liD liD_ne liLdRows liLdCols (planes.map fun p ↦ p.2.1))))
          (.seq (liUnbankDyn v liLdLoTop liLdLoR0 liLdLoR1 liLdLoUn liLdLoFin)
            (.seq (liUnbankDyn v liLdHiTop liLdHiR0 liLdHiR1 liLdHiUn liLdHiFin)
              (.circuit (liCnots liDispToAddr)))))))

theorem liLoadDyn_count_t {Var : Type} (v : Var)
    (planes : List (Wire liFrameN × List (List (Wire liFrameN) × List (Wire liFrameN)) ×
      List (Wire liFrameN))) :
    (liLoadDyn v planes).count .T =
      112 + (planes.map fun p ↦ if liT = p.1 then 0 else 2 * p.2.1.length + 2).sum := by
  rw [liLoadDyn]
  simp only [DynamicCircuit.count, liLdHiBank_count_t, liLdLoBank_count_t, liPlanesDyn_count_t,
    count_czTableC_t, liUnbankDyn_count_t, liCnots_count_t]
  omega

theorem liLoadDyn_count_toff {Var : Type} (v : Var)
    (planes : List (Wire liFrameN × List (List (Wire liFrameN) × List (Wire liFrameN)) ×
      List (Wire liFrameN))) :
    (liLoadDyn v planes).count .TOFF = 0 := by
  rw [liLoadDyn, liLdHiBank, liLdLoBank]
  simp only [DynamicCircuit.count, liBankDyn_count_toff, liPlanesDyn_count_toff,
    count_czTableC_toff, liUnbankDyn_count_toff, liCnots_count_toff]

/-- Inverse-table banks (`80 T`). -/
def liCorrBanksDyn {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  .seq (liUlHiBank v) (liUlLoBank v)

/-- Inverse-table sweep for `perm`: X-measure the displacement, CZ table of the outcome's
inverse-table phase, then the measured bank inverses (`0 T`). -/
def liCorrSweepDyn {Var : Type} (v : Var) (perm : Equiv.Perm (Fin (2 ^ 9))) :
    DynamicCircuit Var liFrameN :=
  .seq (measureXResetAndBranch v 9 liFrameDisp
      (fun m ↦ .circuit (czTableC liUlRows liUlCols liUl_ne (liUnloadTab perm m))))
    (.seq (liUnbankDyn v liUlLoTop liUlLoR0 liUlLoR1 liUlLoUn liUlLoFin)
      (liUnbankDyn v liUlHiTop liUlHiR0 liUlHiR1 liUlHiUn liUlHiFin))

theorem liCorrBanksDyn_count_t {Var : Type} (v : Var) : (liCorrBanksDyn v).count .T = 80 := by
  rw [liCorrBanksDyn]
  simp only [DynamicCircuit.count, liUlHiBank_count_t, liUlLoBank_count_t]

theorem liCorrBanksDyn_count_toff {Var : Type} (v : Var) :
    (liCorrBanksDyn v).count .TOFF = 0 := by
  rw [liCorrBanksDyn, liUlHiBank, liUlLoBank]
  simp only [DynamicCircuit.count, liBankDyn_count_toff]

theorem liCorrSweepDyn_count_t {Var : Type} (v : Var) (perm : Equiv.Perm (Fin (2 ^ 9))) :
    (liCorrSweepDyn v perm).count .T = 0 := by
  rw [liCorrSweepDyn]
  have hm := count_measureXResetAndBranch_t_le v 9 0 liFrameDisp
    (fun m ↦ .circuit (czTableC liUlRows liUlCols liUl_ne (liUnloadTab perm m)))
    (fun m ↦ (count_czTableC_t _ _ _ _).le)
  simp only [DynamicCircuit.count, liUnbankDyn_count_t]
  omega

theorem liCorrSweepDyn_count_toff {Var : Type} (v : Var) (perm : Equiv.Perm (Fin (2 ^ 9))) :
    (liCorrSweepDyn v perm).count .TOFF = 0 := by
  rw [liCorrSweepDyn]
  have hm := count_measureXResetAndBranch_toff v 9 liFrameDisp
    (fun m ↦ .circuit (czTableC liUlRows liUlCols liUl_ne (liUnloadTab perm m)))
    (fun m ↦ count_czTableC_toff _ _ _ _)
  simp only [DynamicCircuit.count, liUnbankDyn_count_toff, hm]

theorem liDecPlanes_count {Var : Type} (v : Var) : (liLoadDyn v liDecPlanes).count .T = 202 := by
  have h := liDecPlanes_t
  rw [liLoadDyn_count_t]
  omega

theorem liEncPlanes_count {Var : Type} (v : Var) : (liLoadDyn v liEncPlanes).count .T = 202 := by
  have h := liEncPlanes_t
  rw [liLoadDyn_count_t]
  omega

/-! ## The frozen declarations -/

/-- Decode circuit (signature frozen; body is the stage-2 implementation). -/
def liDecodeCirc {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  .seq (liLoadDyn v liDecPlanes) (.seq (liCorrBanksDyn v) (liCorrSweepDyn v liFrame.symm))

/-- Encode circuit (signature frozen; body is the stage-2 implementation). -/
def liEncodeCirc {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  .seq (liLoadDyn v liEncPlanes) (.seq (liCorrBanksDyn v) (liCorrSweepDyn v liFrame))

theorem liDecodeCirc_count_t {Var : Type} (v : Var) :
    (liDecodeCirc v).count PrimitiveGate.T = 282 := by
  rw [liDecodeCirc]
  simp only [DynamicCircuit.count, liDecPlanes_count, liCorrBanksDyn_count_t,
    liCorrSweepDyn_count_t]

theorem liDecodeCirc_count_toff {Var : Type} (v : Var) :
    (liDecodeCirc v).count PrimitiveGate.TOFF = 0 := by
  rw [liDecodeCirc]
  simp only [DynamicCircuit.count, liLoadDyn_count_toff, liCorrBanksDyn_count_toff,
    liCorrSweepDyn_count_toff]

theorem liEncodeCirc_count_t {Var : Type} (v : Var) :
    (liEncodeCirc v).count PrimitiveGate.T = 282 := by
  rw [liEncodeCirc]
  simp only [DynamicCircuit.count, liEncPlanes_count, liCorrBanksDyn_count_t,
    liCorrSweepDyn_count_t]

theorem liEncodeCirc_count_toff {Var : Type} (v : Var) :
    (liEncodeCirc v).count PrimitiveGate.TOFF = 0 := by
  rw [liEncodeCirc]
  simp only [DynamicCircuit.count, liLoadDyn_count_toff, liCorrBanksDyn_count_toff,
    liCorrSweepDyn_count_toff]

/-- Inverse-table banks, decode direction. -/
def liDecodeCorrBanks {Var : Type} (v : Var) : DynamicCircuit Var liFrameN := liCorrBanksDyn v

/-- Inverse-table phase sweep: nine X-measurements with CZ-table fixups and the bank
uncompute, decode direction. -/
def liDecodeCorrSweep {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  liCorrSweepDyn v liFrame.symm

/-- Inverse-table banks, encode direction. -/
def liEncodeCorrBanks {Var : Type} (v : Var) : DynamicCircuit Var liFrameN := liCorrBanksDyn v

/-- Inverse-table phase sweep, encode direction. -/
def liEncodeCorrSweep {Var : Type} (v : Var) : DynamicCircuit Var liFrameN :=
  liCorrSweepDyn v liFrame

theorem liDecodeCorrBanks_count_t {Var : Type} (v : Var) :
    (liDecodeCorrBanks v).count PrimitiveGate.T = 80 := by
  rw [liDecodeCorrBanks, liCorrBanksDyn_count_t]

theorem liDecodeCorrSweep_count_t {Var : Type} (v : Var) :
    (liDecodeCorrSweep v).count PrimitiveGate.T = 0 := by
  rw [liDecodeCorrSweep, liCorrSweepDyn_count_t]

theorem liEncodeCorrBanks_count_t {Var : Type} (v : Var) :
    (liEncodeCorrBanks v).count PrimitiveGate.T = 80 := by
  rw [liEncodeCorrBanks, liCorrBanksDyn_count_t]

theorem liEncodeCorrSweep_count_t {Var : Type} (v : Var) :
    (liEncodeCorrSweep v).count PrimitiveGate.T = 0 := by
  rw [liEncodeCorrSweep, liCorrSweepDyn_count_t]

end QC14.RouteA.Prep.Route
