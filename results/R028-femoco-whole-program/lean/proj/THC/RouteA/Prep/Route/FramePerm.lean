/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.Shift

/-!
# Li outer PREPARE, phase D: frame maps, decode after shift, routing (QC14 route A, unit U5)

Direction: `liFrame` is the encode map E (physical row to internal coordinate); the decode is
`liFrame.symm`. This module gives the outer-block locations and frame unitaries used by the
phase E/F drafts (`liPrepOutUnit`, `liPostBits`), the basis form of decode after shift
(`liDecodeShiftBits`), the routing certificate (`decide +kernel`, rows of 16) and the
non-vacuity instances.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteFrame (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-! ## Outer-block locations -/

/-- The address wires `0..8` of the outer block. -/
abbrev liAddr9Loc : QRegister 9 (mOutUB 9) :=
  QRegister.block 0 9 (by dsimp [mOutUB]; omega)

/-- The address and tag wires `0..13` of the outer block. -/
abbrev liAddrTag14Loc : QRegister 14 (mOutUB 9) :=
  QRegister.block 0 14 (by dsimp [mOutUB]; omega)

/-! ## Frame unitaries -/

/-- Decode `D = liFrame.symm` on the address: `|z⟩ ↦ |liFrame.symm z⟩`. -/
noncomputable def liDecodeUnitary : Unitary (2 ^ 9) :=
  Operator.permutationUnitary liFrame.symm

/-- Encode `E = liFrame` on the address: `|x⟩ ↦ |liFrame x⟩`. -/
noncomputable def liEncodeUnitary : Unitary (2 ^ 9) :=
  Operator.permutationUnitary liFrame

theorem permutationUnitary_mulVec_ket {k : ℕ} (σ : Equiv.Perm (Fin (2 ^ k)))
    (β : BitAssignment k) :
    (Operator.permutationUnitary σ).1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (basisBits k (σ ((basisBits k).symm β))) := by
  change (Operator.permutationUnitary σ).1 *ᵥ Pi.single ((basisBits k).symm β) 1 =
    Pi.single ((basisBits k).symm (basisBits k (σ ((basisBits k).symm β)))) 1
  rw [Operator.permutationUnitary_mulVec_single, Equiv.symm_apply_apply]

theorem liDecodeUnitary_mulVec_ket (β : BitAssignment 9) :
    liDecodeUnitary.1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (basisBits 9 (liFrame.symm ((basisBits 9).symm β))) :=
  permutationUnitary_mulVec_ket _ β

theorem liEncodeUnitary_mulVec_ket (β : BitAssignment 9) :
    liEncodeUnitary.1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (basisBits 9 (liFrame ((basisBits 9).symm β))) :=
  permutationUnitary_mulVec_ket _ β

theorem liEncodeUnitary_mul_liDecodeUnitary : liEncodeUnitary * liDecodeUnitary = 1 := by
  apply Subtype.ext
  apply SelectSwapQROM.matrix_ext_ket
  intro β
  change (liEncodeUnitary.1 * liDecodeUnitary.1).mulVec _ =
    (1 : Matrix (Fin (2 ^ 9)) (Fin (2 ^ 9)) ℂ).mulVec _
  rw [← Matrix.mulVec_mulVec, liDecodeUnitary_mulVec_ket, liEncodeUnitary_mulVec_ket,
    Matrix.one_mulVec, Equiv.symm_apply_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-! ## Frame circuits: layout -/

/-- Scratch width of the frame circuits (DESIGN section 3 bound). -/
abbrev liFrameScr : ℕ := 76

/-- Local width: address plus scratch. -/
abbrev liFrameN : ℕ := 9 + liFrameScr

abbrev liFrameAddr : QRegister 9 liFrameN := QRegister.block 0 9 (by dsimp [liFrameN, liFrameScr]; omega)

abbrev liFrameScrReg : QRegister liFrameScr liFrameN := QRegister.block 9 liFrameScr (by dsimp [liFrameN, liFrameScr]; omega)

/-- The nine displacement wires (the first nine scratch wires). -/
abbrev liFrameDisp : QRegister 9 liFrameN := QRegister.block 9 9 (by dsimp [liFrameN, liFrameScr]; omega)

/-- Address followed by displacement, the index/target pair of the displacement load. -/
abbrev liFrameAddrDisp : QRegister 18 liFrameN := QRegister.block 0 18 (by dsimp [liFrameN, liFrameScr]; omega)

/-- A permutation unitary on a leading block acts on basis states by rewriting the block. -/
theorem embed_permutationUnitary_block0_mulVec_ket {n k : ℕ} (h : 0 + k ≤ n)
    (σ : Equiv.Perm (Fin (2 ^ k))) (β : BitAssignment n) :
    ((QRegister.block 0 k h).embedUnitary (Operator.permutationUnitary σ)).1.mulVec
        (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (fun w ↦ if hw : w.val < k then
        basisBits k (σ ((basisBits k).symm (fun i ↦ β (QRegister.block 0 k h i)))) ⟨w.val, hw⟩
        else β w) := by
  rw [QRegister.embedUnitary_val]
  change (QRegister.block 0 k h).embedMatrix (Equiv.Perm.permMatrix ℂ σ⁻¹) *ᵥ
    CoherentAlias.ket β = _
  rw [CoherentAlias.embedMatrix_permMatrix_mulVec_ket, writeReg_block0]
  rfl

/-- Basis form of the decode unitary on the frame layout: on every basis state the address `z`
becomes `liFrame.symm z` and every other wire is unchanged. -/
theorem liDecode_embed_mulVec_ket (β : BitAssignment liFrameN) :
    (liFrameAddr.embedUnitary liDecodeUnitary).1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (fun w ↦ if h : w.val < 9 then
        basisBits 9 (liFrame.symm ((basisBits 9).symm (fun i ↦ β (liFrameAddr i)))) ⟨w.val, h⟩
        else β w) :=
  embed_permutationUnitary_block0_mulVec_ket _ _ β

theorem liEncode_embed_mulVec_ket (β : BitAssignment liFrameN) :
    (liFrameAddr.embedUnitary liEncodeUnitary).1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (fun w ↦ if h : w.val < 9 then
        basisBits 9 (liFrame ((basisBits 9).symm (fun i ↦ β (liFrameAddr i)))) ⟨w.val, h⟩
        else β w) :=
  embed_permutationUnitary_block0_mulVec_ket _ _ β

/-! ## Statement 3: the inverse-table residual -/

/-- Residual displacement left after XORing `x ⊕ perm x` into the address: as a function of the new
address `y` it is `y ⊕ perm⁻¹ y`. -/
def liResidTable (perm : Equiv.Perm (Fin (2 ^ 9))) (y : ℕ) (j : Fin 9) : Bool :=
  if h : y < 2 ^ 9 then (y ^^^ (perm.symm ⟨y, h⟩).val).testBit j.val else false

/-! ## Decode after shift on the outer block -/

/-- The shift on the outer block: the 14 address and tag wires are shifted. -/
def liShiftOuterBits (γ : BitAssignment (mOutUB 9)) : BitAssignment (mOutUB 9) := fun w ↦
  if hw : w.val < 14 then liShiftBits14 (fun i ↦ γ (liAddrTag14Loc i)) ⟨w.val, hw⟩ else γ w

theorem liShiftOuter_mulVec_ket (γ : BitAssignment (mOutUB 9)) :
    (liAddrTag14Loc.embedUnitary liShiftUnitary).1.mulVec (SelectSwapQROM.ket γ) =
      SelectSwapQROM.ket (liShiftOuterBits γ) := by
  rw [liShiftUnitary, embed_bijToUnitary_mulVec_ket, writeReg_block0]
  rfl

theorem liShiftOuterBits_addr (γ : BitAssignment (mOutUB 9)) (i : Fin 9) :
    liShiftOuterBits γ (QRegister.block 0 9 (by dsimp [mOutUB]; omega) i) =
      liShiftBits14 (fun i ↦ γ (liAddrTag14Loc i)) ⟨i.val, by omega⟩ := by
  have hi : (QRegister.block 0 9 (by dsimp [mOutUB]; omega) i : Fin (mOutUB 9)).val = i.val := by
    rw [QRegister.block_apply_val]; omega
  unfold liShiftOuterBits
  rw [dif_pos (by rw [hi]; omega)]
  congr 1
  exact Fin.ext hi

theorem liShiftOuterBits_high (γ : BitAssignment (mOutUB 9)) (w : Fin (mOutUB 9))
    (hw : 9 ≤ w.val) : liShiftOuterBits γ w = γ w := by
  unfold liShiftOuterBits
  split_ifs with h
  · simp only [liShiftBits14, Fin.val_mk, show ¬ w.val < 9 by omega, if_false]
    congr 1
    exact Fin.ext (by simp [QRegister.block_apply_val])
  · rfl

/-- Shift the address under the tag, then decode the address (`D ∘ S`). -/
def liDecodeShiftBits (γ : BitAssignment (mOutUB 9)) : BitAssignment (mOutUB 9) :=
  let s := liShiftBits14 (fun i ↦ γ (liAddrTag14Loc i))
  let z : Fin (2 ^ 9) := (basisBits 9).symm (fun i ↦ s ⟨i.val, by omega⟩)
  fun w ↦ if h : w.val < 9 then basisBits 9 (liFrame.symm z) ⟨w.val, h⟩ else γ w

theorem liDecodeShift_mulVec_ket (γ : BitAssignment (mOutUB 9)) :
    ((liAddr9Loc.embedUnitary liDecodeUnitary).1 *
        (liAddrTag14Loc.embedUnitary liShiftUnitary).1).mulVec (SelectSwapQROM.ket γ) =
      SelectSwapQROM.ket (liDecodeShiftBits γ) := by
  rw [← Matrix.mulVec_mulVec, liShiftOuter_mulVec_ket, liDecodeUnitary,
    embed_permutationUnitary_block0_mulVec_ket]
  have hfun : (fun i : Fin 9 ↦ liShiftOuterBits γ (QRegister.block 0 9 (by dsimp [mOutUB]; omega) i)) =
      fun i ↦ liShiftBits14 (fun i ↦ γ (liAddrTag14Loc i)) ⟨i.val, by omega⟩ :=
    funext (liShiftOuterBits_addr γ)
  rw [hfun]
  congr 1
  funext w
  by_cases hw : w.val < 9
  · simp only [liDecodeShiftBits, dif_pos hw]
  · simp only [liDecodeShiftBits, dif_neg hw]
    exact liShiftOuterBits_high γ w (by omega)

theorem extractIndex_symm {n k : ℕ} (r : QRegister k n) (β : BitAssignment n) :
    r.extractIndex ((basisBits n).symm β) = (basisBits k).symm (fun i ↦ β (r i)) := by
  simp [QRegister.extractIndex]

/-- The 14 local bits of the outer block are the bits of `z + 512 g`. -/
theorem liAddrTag14_bits (γ : BitAssignment (mOutUB 9)) :
    let o := (basisBits (mOutUB 9)).symm γ
    let z := (rXoLoc 9).extractIndex o
    let g := liTag5Loc.extractIndex o
    (fun i ↦ γ (liAddrTag14Loc i)) =
      basisBits 14 ⟨z.val + 512 * g.val, by have := z.isLt; have := g.isLt; omega⟩ := by
  intro o z g
  have hz : basisBits 9 z = fun i ↦ γ (rXoLoc 9 i) := by
    simp only [z, o, extractIndex_symm, Equiv.apply_symm_apply]
  have hg : basisBits 5 g = fun i ↦ γ (liTag5Loc i) := by
    simp only [g, o, extractIndex_symm, Equiv.apply_symm_apply]
  have hz' : z.val < 512 := z.isLt
  funext i
  rw [b2z_testBit, testBit_add_512_mul hz']
  split_ifs with hi
  · have := congrFun hz ⟨i.val, hi⟩
    simp only [b2z_testBit, Fin.val_mk] at this
    rw [this]
    congr 1
  · have hi5 : i.val - 9 < 5 := by omega
    have := congrFun hg ⟨i.val - 9, hi5⟩
    simp only [b2z_testBit, Fin.val_mk] at this
    rw [this]
    congr 1
    apply Fin.ext
    rw [liTag5Loc_val]
    simp only [liAddrTag14Loc, QRegister.block_apply_val]
    omega

theorem liDecodeShiftBits_extract (γ : BitAssignment (mOutUB 9)) :
    let o := (basisBits (mOutUB 9)).symm γ
    let z := (rXoLoc 9).extractIndex o
    let g := liTag5Loc.extractIndex o
    (rXoLoc 9).extractIndex ((basisBits (mOutUB 9)).symm (liDecodeShiftBits γ)) =
        liFrame.symm ⟨liShift z.val g.val, liShift_lt z.isLt g.isLt⟩ ∧
      ∀ w : Fin (mOutUB 9), 9 ≤ w.val → liDecodeShiftBits γ w = γ w := by
  intro o z g
  refine ⟨?_, fun w hw ↦ ?_⟩
  · have hz : z.val < 512 := z.isLt
    have hg : g.val < 32 := g.isLt
    have hS := liShift_lt hz hg
    have hloc := liAddrTag14_bits γ
    have hs : liShiftBits14 (fun i ↦ γ (liAddrTag14Loc i)) =
        basisBits 14 ⟨liShift z.val g.val + 512 * g.val, by omega⟩ := by
      rw [hloc]; exact liShiftBits14_basis hz hg
    have hzz : ((basisBits 9).symm (fun i : Fin 9 ↦
        liShiftBits14 (fun i ↦ γ (liAddrTag14Loc i)) ⟨i.val, by omega⟩) : Fin (2 ^ 9)) =
        ⟨liShift z.val g.val, hS⟩ := by
      rw [hs, Equiv.symm_apply_eq]
      funext i
      rw [b2z_testBit, b2z_testBit, testBit_add_512_mul hS, if_pos i.isLt]
    rw [extractIndex_symm, Equiv.symm_apply_eq]
    funext i
    have hi : (rXoLoc 9 i).val < 9 := by simp [rXoLoc]
    simp only [liDecodeShiftBits, dif_pos hi]
    rw [hzz]
    congr 1
    apply Fin.ext
    simp [rXoLoc]
  · simp only [liDecodeShiftBits, dif_neg (show ¬ w.val < 9 by omega)]

theorem liDecodeShiftBits_injective : Function.Injective liDecodeShiftBits := by
  intro γ γ' h
  let M : Unitary (2 ^ mOutUB 9) :=
    liAddr9Loc.embedUnitary liDecodeUnitary * liAddrTag14Loc.embedUnitary liShiftUnitary
  have hM : ∀ β, M.1.mulVec (SelectSwapQROM.ket β) = SelectSwapQROM.ket (liDecodeShiftBits β) :=
    liDecodeShift_mulVec_ket
  have hinv : star M.1 * M.1 = 1 := M.2.1
  have hk : SelectSwapQROM.ket γ = SelectSwapQROM.ket γ' := by
    calc SelectSwapQROM.ket γ = (star M.1 * M.1).mulVec (SelectSwapQROM.ket γ) := by
          rw [hinv, Matrix.one_mulVec]
      _ = (star M.1).mulVec (SelectSwapQROM.ket (liDecodeShiftBits γ')) := by
          rw [← Matrix.mulVec_mulVec, hM, h]
      _ = (star M.1 * M.1).mulVec (SelectSwapQROM.ket γ') := by
          rw [← Matrix.mulVec_mulVec, hM]
      _ = SelectSwapQROM.ket γ' := by rw [hinv, Matrix.one_mulVec]
  have hidx : (basisBits (mOutUB 9)).symm γ = (basisBits (mOutUB 9)).symm γ' := by
    by_contra hne
    have := congrFun hk ((basisBits (mOutUB 9)).symm γ)
    simp [SelectSwapQROM.ket, basisState, Pi.single_apply, hne] at this
  exact (basisBits (mOutUB 9)).symm.injective hidx

/-! ## Statement 5: routing certificate -/

/-- Row check: `S(E x, 0)` decodes to `x` and `S(E x, C x)` decodes to `alt x`. -/
def liRouteOk (x : Fin 361) : Bool :=
  let e := (liFrame ⟨x.val, by omega⟩).val
  (liFrame.symm ⟨liShift e 0 % 512, Nat.mod_lt _ (by decide)⟩).val == x.val &&
    (liFrame.symm ⟨liShift e (liCode x) % 512, Nat.mod_lt _ (by decide)⟩).val ==
      (liAliasTable x).alt.val

theorem liRouteChunk00 : liChunk 0 liRouteOk = true := by decide +kernel
theorem liRouteChunk01 : liChunk 1 liRouteOk = true := by decide +kernel
theorem liRouteChunk02 : liChunk 2 liRouteOk = true := by decide +kernel
theorem liRouteChunk03 : liChunk 3 liRouteOk = true := by decide +kernel
theorem liRouteChunk04 : liChunk 4 liRouteOk = true := by decide +kernel
theorem liRouteChunk05 : liChunk 5 liRouteOk = true := by decide +kernel
theorem liRouteChunk06 : liChunk 6 liRouteOk = true := by decide +kernel
theorem liRouteChunk07 : liChunk 7 liRouteOk = true := by decide +kernel
theorem liRouteChunk08 : liChunk 8 liRouteOk = true := by decide +kernel
theorem liRouteChunk09 : liChunk 9 liRouteOk = true := by decide +kernel
theorem liRouteChunk10 : liChunk 10 liRouteOk = true := by decide +kernel
theorem liRouteChunk11 : liChunk 11 liRouteOk = true := by decide +kernel
theorem liRouteChunk12 : liChunk 12 liRouteOk = true := by decide +kernel
theorem liRouteChunk13 : liChunk 13 liRouteOk = true := by decide +kernel
theorem liRouteChunk14 : liChunk 14 liRouteOk = true := by decide +kernel
theorem liRouteChunk15 : liChunk 15 liRouteOk = true := by decide +kernel
theorem liRouteChunk16 : liChunk 16 liRouteOk = true := by decide +kernel
theorem liRouteChunk17 : liChunk 17 liRouteOk = true := by decide +kernel
theorem liRouteChunk18 : liChunk 18 liRouteOk = true := by decide +kernel
theorem liRouteChunk19 : liChunk 19 liRouteOk = true := by decide +kernel
theorem liRouteChunk20 : liChunk 20 liRouteOk = true := by decide +kernel
theorem liRouteChunk21 : liChunk 21 liRouteOk = true := by decide +kernel
theorem liRouteChunk22 : liChunk 22 liRouteOk = true := by decide +kernel

theorem liRouteOk_all (x : Fin 361) : liRouteOk x = true := by
  refine liChunk_all (fun n ↦ ?_) x
  fin_cases n
  · exact liRouteChunk00
  · exact liRouteChunk01
  · exact liRouteChunk02
  · exact liRouteChunk03
  · exact liRouteChunk04
  · exact liRouteChunk05
  · exact liRouteChunk06
  · exact liRouteChunk07
  · exact liRouteChunk08
  · exact liRouteChunk09
  · exact liRouteChunk10
  · exact liRouteChunk11
  · exact liRouteChunk12
  · exact liRouteChunk13
  · exact liRouteChunk14
  · exact liRouteChunk15
  · exact liRouteChunk16
  · exact liRouteChunk17
  · exact liRouteChunk18
  · exact liRouteChunk19
  · exact liRouteChunk20
  · exact liRouteChunk21
  · exact liRouteChunk22

theorem liRoute_keep (x : Fin 361) :
    (liFrame.symm ⟨liShift (liFrame ⟨x.val, by omega⟩).val 0,
      liShift_lt (liFrame ⟨x.val, by omega⟩).isLt (by decide)⟩).val = x.val := by
  have h := liRouteOk_all x
  have e := Nat.mod_eq_of_lt (liShift_lt (liFrame ⟨x.val, by omega⟩).isLt (by decide : 0 < 32))
  simp only [liRouteOk, Bool.and_eq_true, beq_iff_eq, e] at h
  exact h.1

theorem liRoute_alt (x : Fin 361) :
    (liFrame.symm ⟨liShift (liFrame ⟨x.val, by omega⟩).val (liCode x),
      liShift_lt (liFrame ⟨x.val, by omega⟩).isLt (liCode_lt x)⟩).val =
      (liAliasTable x).alt.val := by
  have h := liRouteOk_all x
  have e := Nat.mod_eq_of_lt (liShift_lt (liFrame ⟨x.val, by omega⟩).isLt (liCode_lt x))
  simp only [liRouteOk, Bool.and_eq_true, beq_iff_eq, e] at h
  exact h.2

/-- The exceptional edge: row 10 (alt 55) uses code 31 and escape displacement 99. -/
theorem liRoute_escape :
    liCode 10 = 31 ∧ (liAliasTable 10).alt = 55 ∧ (liFrame 10).val = 111 ∧
      (liFrame 55).val = 12 ∧ (111 ^^^ 12 : ℕ) = 99 ∧ liShift 111 31 = 12 := by
  decide +kernel

/-! ## Statement 6: non-vacuity instances -/

theorem liDecode_instances :
    (liFrame.symm 111).val = 10 ∧ (liFrame.symm 511).val = 511 ∧
      (liFrame.symm (liFrame 0)).val = 0 := by
  decide +kernel

theorem liShift_instance :
    ((basisBits 14).symm (liShiftBits14 (basisBits 14 ⟨111 + 512 * 31, by decide⟩))).val =
      12 + 512 * 31 := by
  rw [liShiftBits14_index (by decide) (by decide)]
  decide +kernel

theorem liResidTable_instance : liResidTable liFrame.symm 0 = fun j ↦ (liFrame 0).val.testBit j.val := by
  funext j
  simp [liResidTable]

end QC14.RouteA.Prep.Route
