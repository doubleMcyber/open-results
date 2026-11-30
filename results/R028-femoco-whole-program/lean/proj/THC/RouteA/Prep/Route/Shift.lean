/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.Spec
public import THC.RouteA.Prep.Layout

/-!
# Li outer PREPARE, phase D: the routing shift (QC14 route A, unit U5)

`S(z, g) = z ⊕ g ⊕ (124 if g₃ g₄)` on the address `z` (9 bits) under the tag `g` (5 bits), with
`124 = 99 ⊕ 31`. The circuit is five tag-to-address CNOTs and one 4-T temporary AND of `g₃, g₄`
whose fan-out XORs `124`, uncomputed by measurement (0 T). Exact counts `4 T`, `0 TOFF`; the
contract is proved on every basis state with a clean temporary and arbitrary spectators.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteShift (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (CleanRealizesSet CleanUnloadsSet andSandwichDyn xorLoadUnitary)

/-! ## The shift on natural numbers -/

theorem liShift_lt {z g : ℕ} (hz : z < 512) (hg : g < 32) : liShift z g < 512 := by
  have hz' : z < 2 ^ 9 := by simpa using hz
  have hg' : g < 2 ^ 9 := by have : (32 : ℕ) < 2 ^ 9 := by decide
                             omega
  have hc : (if g.testBit 3 && g.testBit 4 then 124 else 0) < 2 ^ 9 := by split <;> decide
  have := Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hz' hg') hc
  simpa [liShift] using this

/-- `S(·, g)` is an involution. -/
theorem liShift_involutive (g : ℕ) : Function.Involutive (fun z ↦ liShift z g) := by
  intro z
  simp only [liShift]
  generalize (if g.testBit 3 && g.testBit 4 then 124 else 0) = c
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases z.testBit i <;> cases g.testBit i <;> cases c.testBit i <;> rfl

/-! ## The shift on the 14 local bits -/

/-- The shift on the 14 local bits (address `0..8`, tag `9..13`), least significant bit first:
address bit `i` gains tag bit `i` (`i < 5`) and `g₃ g₄` on bits `2..6` (`124 = 99 ⊕ 31`). -/
def liShiftBits14 (γ : BitAssignment 14) : BitAssignment 14 := fun i ↦
  if i.val < 9 then
    γ i + (if h : i.val < 5 then γ ⟨i.val + 9, by omega⟩ else 0) +
      (if 2 ≤ i.val ∧ i.val ≤ 6 then γ 12 * γ 13 else 0)
  else γ i

theorem zmod2_add_add_self (x a : ZMod 2) : x + a + a = x := by
  rw [add_assoc, zmod2_add_self, add_zero]

theorem liShiftBits14_involutive : Function.Involutive liShiftBits14 := by
  intro γ
  funext i
  have h2 : (2 : ZMod 2) = 0 := by decide
  fin_cases i <;> simp [liShiftBits14] <;> ring_nf <;> simp [h2]

theorem b2z_testBit (n : ℕ) (j : Fin (2 ^ n)) (i : Fin n) :
    basisBits n j i = b2z (j.val.testBit i.val) :=
  basisBits_eq_testBit n j i

theorem testBit_add_512_mul {a b : ℕ} (hb : b < 512) (i : ℕ) :
    (b + 512 * a).testBit i = if i < 9 then b.testBit i else a.testBit (i - 9) := by
  rw [show b + 512 * a = 2 ^ 9 * a + b by ring]
  exact Nat.testBit_two_pow_mul_add a (by simpa using hb) i

theorem testBit_124 (i : ℕ) : (124 : ℕ).testBit i = decide (2 ≤ i ∧ i ≤ 6) := by
  by_cases hi : i < 7
  · interval_cases i <;> decide
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : (124 : ℕ) < 2 ^ 7)
      (Nat.pow_le_pow_right (by decide) (by omega)))]
    symm
    rw [decide_eq_false_iff_not]
    omega

theorem liShift_testBit (z g i : ℕ) : (liShift z g).testBit i =
    (z.testBit i ^^ g.testBit i ^^ (g.testBit 3 && g.testBit 4 && decide (2 ≤ i ∧ i ≤ 6))) := by
  unfold liShift
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases g.testBit 3 <;> cases g.testBit 4 <;> simp [testBit_124]

/-- Bit form of the index statement: the shift of the bits of `z + 512 g` are the bits of
`S(z, g) + 512 g`. -/
theorem liShiftBits14_basis {z g : ℕ} (hz : z < 512) (hg : g < 32) :
    liShiftBits14 (basisBits 14 ⟨z + 512 * g, by omega⟩) =
      basisBits 14 ⟨liShift z g + 512 * g, by have := liShift_lt hz hg; omega⟩ := by
  have hs := liShift_lt hz hg
  have hg5 : ∀ i, 5 ≤ i → g.testBit i = false := fun i hi ↦
    Nat.testBit_lt_two_pow (lt_of_lt_of_le (by simpa using hg) (Nat.pow_le_pow_right (by decide) hi))
  funext i
  simp only [liShiftBits14, b2z_testBit, testBit_add_512_mul hz, testBit_add_512_mul hs,
    liShift_testBit]
  fin_cases i <;> simp [hg5, b2z_xor, b2z_and, add_assoc]

/-- On index `z + 512 g` the bit shift is `(z, g) ↦ (S(z, g), g)`. -/
theorem liShiftBits14_index {z g : ℕ} (hz : z < 512) (hg : g < 32) :
    ((basisBits 14).symm (liShiftBits14 (basisBits 14 ⟨z + 512 * g, by omega⟩))).val =
      liShift z g + 512 * g := by
  rw [liShiftBits14_basis hz hg, Equiv.symm_apply_apply]

noncomputable def liShiftUnitary : Unitary (2 ^ 14) :=
  (BijectiveBitMap.ofInvolutive liShiftBits14 liShiftBits14_involutive).toUnitary

/-! ## Permutation unitaries on a block register -/

theorem embed_bijToUnitary_mulVec_ket {n k : ℕ} (r : QRegister k n) (m : BijectiveBitMap k)
    (β : BitAssignment n) :
    (r.embedUnitary m.toUnitary).1.mulVec (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (CoherentAlias.writeReg β r (m.fwd (fun i ↦ β (r i)))) := by
  rw [QRegister.embedUnitary_val]
  change r.embedMatrix (Equiv.Perm.permMatrix ℂ m.toPerm⁻¹) *ᵥ CoherentAlias.ket β = _
  rw [CoherentAlias.embedMatrix_permMatrix_mulVec_ket]
  have h : basisBits k ((m.toPerm⁻¹).symm (CoherentAlias.localIdx r β)) =
      m.fwd (fun i ↦ β (r i)) := by
    change basisBits k (m.toPerm ((basisBits k).symm (fun i ↦ β (r i)))) = _
    rw [m.toPerm_symm_apply, Equiv.apply_symm_apply]
  rw [h]

theorem writeReg_block0 {n k : ℕ} (h : 0 + k ≤ n) (β : BitAssignment n) (γ : BitAssignment k) :
    CoherentAlias.writeReg β (QRegister.block 0 k h) γ =
      fun w ↦ if hw : w.val < k then γ ⟨w.val, hw⟩ else β w := by
  funext w
  by_cases hw : w.val < k
  · rw [dif_pos hw]
    have e : (QRegister.block 0 k h) ⟨w.val, hw⟩ = w := by
      apply Fin.ext; simp [QRegister.block_apply_val]
    have := CoherentAlias.writeReg_apply_reg β (QRegister.block 0 k h) γ ⟨w.val, hw⟩
    rw [e] at this
    exact this
  · rw [dif_neg hw, CoherentAlias.writeReg_apply_of_not_mem]
    rintro ⟨i, hi⟩
    apply hw
    have h1 : ((QRegister.block 0 k h) i).val = 0 + i.val := QRegister.block_apply_val 0 k h i
    have h2 : ((QRegister.block 0 k h) i).val = w.val := congrArg Fin.val hi
    have := i.isLt
    omega

/-- Basis form on the shift layout: the 14 local bits are shifted, the temporary is untouched. -/
theorem liShift_embed_mulVec_ket (β : BitAssignment 15) :
    ((QRegister.block 0 14 (by omega) : QRegister 14 15).embedUnitary liShiftUnitary).1.mulVec
        (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (fun w ↦ if h : w.val < 14 then
        liShiftBits14 (fun i ↦ β ⟨i.val, by omega⟩) ⟨w.val, h⟩ else β w) := by
  rw [liShiftUnitary, embed_bijToUnitary_mulVec_ket, writeReg_block0]
  rfl

/-! ## The shift circuit -/

/-- Tag-to-address CNOTs `9+j → j`, `j < 5`. -/
def liShiftTagXor : Circuit 15 :=
  Circuit.CNOT 9 0 (by decide) ;;ᶜ Circuit.CNOT 10 1 (by decide) ;;ᶜ
    Circuit.CNOT 11 2 (by decide) ;;ᶜ Circuit.CNOT 12 3 (by decide) ;;ᶜ
    Circuit.CNOT 13 4 (by decide)

/-- Fan-out of the temporary `14` onto address bits `2..6`. -/
def liShiftFan : Circuit 15 :=
  Circuit.CNOT 14 2 (by decide) ;;ᶜ Circuit.CNOT 14 3 (by decide) ;;ᶜ
    Circuit.CNOT 14 4 (by decide) ;;ᶜ Circuit.CNOT 14 5 (by decide) ;;ᶜ
    Circuit.CNOT 14 6 (by decide)

/-- Shift circuit on address `0..8`, tag `9..13` and one temporary `14`. -/
def liShiftCirc {Var : Type} (v : Var) : DynamicCircuit Var 15 :=
  .seq (.circuit liShiftTagXor)
    (andSandwichDyn v 12 13 14 (by decide) (by decide) (by decide) (.circuit liShiftFan))

theorem liShiftCirc_count_t {Var : Type} (v : Var) :
    (liShiftCirc v).count PrimitiveGate.T = 4 := by
  simp [liShiftCirc, liShiftTagXor, liShiftFan]

theorem liShiftCirc_count_toff {Var : Type} (v : Var) :
    (liShiftCirc v).count PrimitiveGate.TOFF = 0 := by
  simp [liShiftCirc, liShiftTagXor, liShiftFan]

theorem ket_liShiftTagXor (β : BitAssignment 15) :
    liShiftTagXor.eval.1.mulVec (SelectSwapQROM.ket β) = SelectSwapQROM.ket (fun w ↦
      if h : w.val < 5 then β w + β ⟨w.val + 9, by omega⟩ else β w) := by
  simp only [liShiftTagXor, SelectSwapQROM.eval_seq_mulVec, SelectSwapQROM.ket_CNOT]
  congr 1
  funext w
  fin_cases w <;> simp [Function.update_apply]

theorem ket_liShiftFan (β : BitAssignment 15) :
    liShiftFan.eval.1.mulVec (SelectSwapQROM.ket β) = SelectSwapQROM.ket (fun w ↦
      if 2 ≤ w.val ∧ w.val ≤ 6 then β w + β 14 else β w) := by
  simp only [liShiftFan, SelectSwapQROM.eval_seq_mulVec, SelectSwapQROM.ket_CNOT]
  congr 1
  funext w
  fin_cases w <;> simp [Function.update_apply]

/-- The AND sandwich body on a clean temporary: address bits `2..6` gain `g₃ g₄`. -/
theorem ket_liShiftAnd (β : BitAssignment 15) (h14 : β 14 = 0) :
    ((Circuit.TOFF 12 13 14 (by decide) (by decide) (by decide)).eval * liShiftFan.eval *
        (Circuit.TOFF 12 13 14 (by decide) (by decide) (by decide)).eval).1.mulVec
        (SelectSwapQROM.ket β) =
      SelectSwapQROM.ket (fun w ↦ if 2 ≤ w.val ∧ w.val ≤ 6 then β w + β 12 * β 13 else β w) := by
  simp only [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, SelectSwapQROM.ket_TOFF, ket_liShiftFan]
  congr 1
  funext w
  fin_cases w <;> simp [Function.update_apply, h14, add_assoc, CharTwo.add_self_eq_zero]

theorem liShiftCirc_cleanRealizes {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v (QRegister.block 0 14 (by omega) : QRegister 14 15)
      (QRegister.singleton 14) liShiftUnitary (liShiftCirc v) := by
  refine (Solution.SelectSwapQROM.cleanRealizes_iff_set v _ _ _ _).mpr ?_
  rw [QRegister.image_singleton]
  have hTag : CleanRealizesSet v {14} liShiftTagXor.eval (.circuit liShiftTagXor) := by
    apply Solution.SelectSwapQROM.CleanRealizesSet.ofCircuit v _ _ (by simp [liShiftTagXor])
    intro β hβ
    rw [ket_liShiftTagXor, SelectSwapQROM.zeroProjOn_mulVec_ket, if_pos]
    intro w hw
    rw [Finset.mem_singleton.mp hw]
    simpa using hβ 14 (Finset.mem_singleton_self _)
  have hFan : CleanRealizesSet v (({14} : Finset (Wire 15)).erase 14) liShiftFan.eval
      (.circuit liShiftFan) := by
    apply Solution.SelectSwapQROM.CleanRealizesSet.ofCircuit v _ _ (by simp [liShiftFan])
    intro β _
    rw [ket_liShiftFan, SelectSwapQROM.zeroProjOn_mulVec_ket, if_pos]
    simp
  have hAnd := Solution.SelectSwapQROM.CleanRealizesSet.andSandwich (v := v)
    (S := ({14} : Finset (Wire 15))) (c₁ := 12) (c₂ := 13) (anc := 14)
    (by decide) (by decide) (by decide) (Finset.mem_singleton_self _) (by decide) (by decide) hFan
    (by
      intro β hβ
      have h14 : β 14 = 0 := hβ 14 (Finset.mem_singleton_self _)
      dsimp only
      rw [ket_liShiftAnd β h14, SelectSwapQROM.singleton_projector_zero_mulVec_ket, if_pos]
      simp [h14])
  refine (hTag.seq hAnd).congr_unitary ?_
  intro β hβ
  have h14 : β 14 = 0 := hβ 14 (Finset.mem_singleton_self _)
  rw [liShift_embed_mulVec_ket, Submonoid.coe_mul, ← Matrix.mulVec_mulVec, ket_liShiftTagXor,
    ket_liShiftAnd]
  · congr 1
    funext w
    fin_cases w <;> simp [liShiftBits14, h14]
  · simp [h14]

end QC14.RouteA.Prep.Route
