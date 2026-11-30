/-
QC14 route A, unit U6 phase 4: the Li inner table load (2,248 T).
-/
module

public import THC.RouteA.Prep.Inner.Plane.Gadget

/-!
# Li inner PREP, phase 4: table load

On 797 wires (address `0..14`, payload `15..28`, scratch `29..796`): compute the row and column
class banks, run 14 planes (paired Lempel leaf on helper `ldT`, carry-sign fix, affine fix, copy
into payload bit `k`, measured erase of the helper), then erase both banks.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QC14.RouteA.Select.Prefix (ketPredProj ketMapOp SubspaceStepU)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP12U6DLoad (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Load on 797 wires: address `0..14`, payload `15..28`, scratch `29..796` -/

/-- Bank slot `k` of the load: wire `29 + k mod 712`. -/
def ldSlot (k : ℕ) : Wire 797 := ⟨29 + k % 712, by omega⟩

/-- Plane helper: scratch wire `741` (slot `712`). -/
def ldT : Wire 797 := ⟨741, by omega⟩

theorem ldSlot_ne_t (k : ℕ) : ldSlot k ≠ ldT := by
  intro h
  have h' := congrArg Fin.val h
  simp only [ldSlot, ldT] at h'
  omega

def ldCtrl (k : ℕ) : Route.CtrlWire 797 ldT := ⟨ldSlot k, ldSlot_ne_t k⟩

def ldIdx : QRegister 15 797 := QRegister.block 0 15 (by decide)

def ldPay (k : Fin 14) : Wire 797 := ⟨15 + k.val, by omega⟩

/-- Pair `i` of plane `k`: row rails with entry one at columns `2i` and `2i + 1`, and the two
column rails. -/
def ldPair (k : Fin 14) (i : ℕ) : PairData 797 ldT :=
  (((List.range 285).filter fun r ↦ liF r (2 * i) k).map fun r ↦ ldCtrl (liRowBank.rail r),
    ((List.range 285).filter fun r ↦ liF r (2 * i + 1) k).map fun r ↦ ldCtrl (liRowBank.rail r),
    ldCtrl (liColBank.rail (2 * i) + 593), ldCtrl (liColBank.rail (2 * i + 1) + 593))

def ldPairs (k : Fin 14) : List (PairData 797 ldT) := (List.range 29).map (ldPair k)

/-- Affine term of plane `k` at row class `r`. -/
def ldAff (k : Fin 14) (r : ℕ) : Bool :=
  decide ((∑ i ∈ Finset.range 29,
    if liF r (2 * i) k = true ∧ liF r (2 * i + 1) k = true then (1 : ZMod 2) else 0) = 1)

/-- Basis assignment with exactly row rail `r` and column rail `c` set. -/
def ldRailBeta (r c : ℕ) : BitAssignment 797 :=
  fun w ↦ if w = ldSlot (liRowBank.rail r) ∨ w = ldSlot (liColBank.rail c + 593) then 1 else 0

/-- Carry-sign predicate of plane `k`. -/
def ldSignP (k : Fin 14) (r c : ℕ) : Bool :=
  decide (pairSign ldT (ldPairs k) (ldRailBeta r c) = 1)

/-- Clifford-plus-T part of plane `k`: leaf, sign fix, affine fix, copy to the payload. -/
def ldPlaneC (k : Fin 14) : Circuit 797 :=
  pairLeafC ldT (ldPairs k) ;;ᶜ
    (czGridC (ldSignP k) (liRowRail ldSlot) (liColRail ldSlot) 59 287 ;;ᶜ
      (cnotRowsC (ldAff k) (liRowRail ldSlot) ldT 285 ;;ᶜ
        Circuit.CNOT ldT (ldPay k) (by simp [ldT, ldPay, Fin.ext_iff]; omega)))

/-- Plane `k`: compute, copy, then the measured erase of the helper. -/
def ldPlane {Var : Type} (v : Var) (k : Fin 14) : DynamicCircuit Var 797 :=
  .seq (.circuit (ldPlaneC k))
    (XMeasCircuit.xMeasUnloadWireDyn v ldT
      (.circuit (czGridC (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 58 285)))

def ldPlanes {Var : Type} (v : Var) : List (Fin 14) → DynamicCircuit Var 797
  | [] => .identity
  | k :: ks => .seq (ldPlane v k) (ldPlanes v ks)

/-- Li inner table load: both banks, 14 planes, both erases. -/
def liInnerLoad {Var : Type} (v : Var) : DynamicCircuit Var 797 :=
  .seq (liRowEnc (liRowA ldIdx) ldSlot)
    (.seq (liColEnc (liColA ldIdx) ldSlot)
      (.seq (ldPlanes v (List.finRange 14))
        (.seq (liColDec v (liColA ldIdx) ldSlot) (liRowDec v (liRowA ldIdx) ldSlot))))

/-- The bank slots of the load are the scratch slots of `block 29 712`. -/
def ldScr : QRegister 712 797 := QRegister.block 29 712 (by decide)

theorem ldSlot_eq : ldSlot = liSlot ldScr (by decide) := by
  funext k
  exact Fin.ext rfl

theorem ldIdx_scr_disj : ldIdx.DisjointWires ldScr :=
  QRegister.block_disjoint_of_le 0 15 29 712 (by decide) (by decide) (by decide)

theorem ld_row_placed : liRowBank.Placed (liRowA ldIdx) ldSlot := by
  rw [ldSlot_eq]
  exact liRow_placed ldIdx ldScr le_rfl ldIdx_scr_disj

theorem ld_col_placed : liColBank.Placed (liColA ldIdx) (liColS ldSlot) := by
  rw [ldSlot_eq]
  exact liCol_placed ldIdx ldScr le_rfl ldIdx_scr_disj

theorem ldPairs_length (k : Fin 14) : (ldPairs k).length = 29 := by
  simp [ldPairs]

theorem ldPlane_count {Var : Type} (v : Var) (k : Fin 14) :
    (ldPlane v k).count .T = 60 ∧ (ldPlane v k).count .TOFF = 0 := by
  have hL := pairLeafC_count ldT (ldPairs k)
  rw [ldPairs_length] at hL
  have hG := czGridC_count (ldSignP k) (liRowRail ldSlot) (liColRail ldSlot) 287 59
  have hC := cnotRowsC_count (ldAff k) (liRowRail ldSlot) ldT 285
  have hE := czGridC_count (fun r c ↦ liF r c k) (liRowRail ldSlot) (liColRail ldSlot) 285 58
  simp only [ldPlane, ldPlaneC, DynamicCircuit.count, XMeasCircuit.count_xMeasUnloadWireDyn_t,
    XMeasCircuit.count_xMeasUnloadWireDyn_toff, Circuit.count_seq, hL.1, hL.2, hG.1, hG.2, hC.1,
    hC.2, hE.1, hE.2]
  constructor <;> simp

theorem ldPlanes_count {Var : Type} (v : Var) :
    ∀ ks : List (Fin 14), (ldPlanes v ks).count .T = 60 * ks.length ∧
      (ldPlanes v ks).count .TOFF = 0
  | [] => ⟨rfl, rfl⟩
  | k :: ks => by
    have ih := ldPlanes_count v ks
    have h := ldPlane_count v k
    simp only [ldPlanes, DynamicCircuit.count, h.1, h.2, ih.1, ih.2, List.length_cons]
    first | (refine ⟨?_, ?_⟩ <;> first | ring | trivial | rfl) | ring

theorem liInnerLoad_toff {Var : Type} (v : Var) : (liInnerLoad v).count .TOFF = 0 := by
  have hR := liRowEnc_count (Var := Var) _ _ ld_row_placed
  have hC := liColEnc_count (Var := Var) _ _ ld_col_placed
  have hRd := liRowDec_count v (liRowA ldIdx) ldSlot
  have hCd := liColDec_count v (liColA ldIdx) ldSlot
  have hP := ldPlanes_count v (List.finRange 14)
  simp only [liInnerLoad, DynamicCircuit.count, hR.2, hC.2, hRd.2, hCd.2, hP.2]

theorem liInnerLoad_count {Var : Type} (v : Var) :
    (liInnerLoad v).count .T = 2248 := by
  have hR := liRowEnc_count (Var := Var) _ _ ld_row_placed
  have hC := liColEnc_count (Var := Var) _ _ ld_col_placed
  have hRd := liRowDec_count v (liRowA ldIdx) ldSlot
  have hCd := liColDec_count v (liColA ldIdx) ldSlot
  have hP := ldPlanes_count v (List.finRange 14)
  simp only [liInnerLoad, DynamicCircuit.count, hR.1, hC.1, hRd.1, hCd.1, hP.1, List.length_finRange]

end QC14.RouteA.Prep.Inner
