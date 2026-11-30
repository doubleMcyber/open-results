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

Modified 2026 (QC14 route A): column-0 expansion of unit U5 phase F (outer PREP export),
new helper module for the statements of OuterFSpec.lean.
-/
module

public import THC.RouteA.Prep.Column.Grover
public import THC.RouteA.Engine.AliasBase

/-!
# U5 phase F: column 0 of `liPrepOutUnit u`

`Init(u)` on `|0⟩` is a sum over the 10-bit Grover index `l`, the packet value `m` and the spin
`n`; `D · S · X` maps each resulting basis state by `liPostBits`. Grouping `l = a + 512 f`, column
0 of `liPrepOutUnit u` is `∑ t, [o = liColIdx t] · liColAmp u t` with `liColIdx` injective.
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
open QC14.RouteA.Prep.Route
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (CleanRealizesSet CleanUnloadsSet xorLoadUnitary)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder

/-! ## The three initializer registers on the outer block -/

/-- Grover register (address `0..8` and flag, outer wire `14`). -/
def liR0 : QRegister 10 (mOutUB 9) := liNonTag14Loc.compose (QRegister.block 0 10 (by decide))
/-- Coin register (packet wires `14..17`). -/
def liR1 : QRegister 4 (mOutUB 9) := liNonTag14Loc.compose (QRegister.block 9 4 (by decide))
/-- Spin register (wire `18`). -/
def liR2 : QRegister 1 (mOutUB 9) := liNonTag14Loc.compose (QRegister.singleton (13 : Fin 14))

theorem liR0_val (i : Fin 10) : (liR0 i).val = if i.val < 9 then i.val else 14 := by
  revert i; decide +kernel

theorem liR1_val (i : Fin 4) : (liR1 i).val = 14 + i.val := by
  revert i; decide +kernel

theorem liR2_val (i : Fin 1) : (liR2 i).val = 18 := by
  revert i; decide +kernel

theorem liInit_embed (u : Unitary (2 ^ 10)) :
    (liNonTag14Loc.embedUnitary (liInit14Unitary u)).1 =
      liR2.embedMatrix Qubit.H.1 * liR1.embedMatrix liCoinCircuit.eval.1 *
        liR0.embedMatrix u.1 := by
  simp only [liInit14Unitary, QRegister.embedUnitary_mul, Submonoid.coe_mul,
    QRegister.embedUnitary_val, QRegister.embedMatrix_mul, liR0, liR1, liR2,
    QRegister.embedMatrix_compose]

private theorem not_mem_range {k : ℕ} (r : QRegister k (mOutUB 9)) (w : Fin (mOutUB 9))
    (h : ∀ i, (r i).val ≠ w.val) : w ∉ Set.range r.wires := by
  rintro ⟨i, rfl⟩
  exact h i rfl

theorem liR0_idx :
    CoherentAlias.localIdx liR0 (fun _ ↦ 0) = 0 := by
  apply (basisBits 10).injective
  rw [Equiv.apply_symm_apply, basisBits_zero]
  rfl

theorem liR1_idx (l : Fin (2 ^ 10)) :
    CoherentAlias.localIdx liR1 (CoherentAlias.writeReg (fun _ ↦ 0) liR0 (basisBits 10 l)) =
      ⟨l.val / 512, by omega⟩ := by
  apply (basisBits 4).injective
  rw [Equiv.apply_symm_apply]
  funext i
  rw [b2z_testBit]
  by_cases hi : i.val = 0
  · have e : liR1 i = liR0 9 := Fin.ext (by rw [liR1_val, liR0_val]; simp; omega)
    rw [e, CoherentAlias.writeReg_apply_reg, b2z_testBit]
    congr 1
    simp only [Fin.val_mk, hi]
    rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.testBit_div_two_pow]
    rfl
  · rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ (not_mem_range _ _ fun j ↦ by
      rw [liR0_val, liR1_val]; split_ifs <;> omega)]
    simp only [Fin.val_mk]
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show l.val / 512 < 2 ^ 1 by omega)
      (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    rfl

theorem liR2_idx (l : Fin (2 ^ 10)) (m : Fin (2 ^ 4)) :
    CoherentAlias.localIdx liR2 (CoherentAlias.writeReg (CoherentAlias.writeReg (fun _ ↦ 0)
      liR0 (basisBits 10 l)) liR1 (basisBits 4 m)) = 0 := by
  apply (basisBits 1).injective
  rw [Equiv.apply_symm_apply, basisBits_zero]
  funext i
  rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ (not_mem_range _ _ fun j ↦ by
      rw [liR1_val, liR2_val]; omega),
    CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ (not_mem_range _ _ fun j ↦ by
      rw [liR0_val, liR2_val]; split_ifs <;> omega)]
  rfl

theorem liR_write (l : Fin (2 ^ 10)) (m : Fin (2 ^ 4)) (n : Fin (2 ^ 1)) :
    CoherentAlias.writeReg (CoherentAlias.writeReg (CoherentAlias.writeReg (fun _ ↦ 0) liR0
      (basisBits 10 l)) liR1 (basisBits 4 m)) liR2 (basisBits 1 n) =
      liInputBits ⟨l.val % 512, by omega⟩ n m := by
  funext w
  have hw19 : w.val < 19 := w.isLt
  by_cases h18 : w.val = 18
  · have e : w = liR2 0 := Fin.ext (by rw [liR2_val]; exact h18)
    have hr : liInputBits ⟨l.val % 512, by omega⟩ n m w = basisBits 1 n 0 := by
      simp only [liInputBits, dif_neg (show ¬ w.val < 9 by omega),
        if_neg (show ¬ w.val < 14 by omega), dif_neg (show ¬ w.val < 18 by omega)]
      rfl
    rw [hr]
    conv_lhs => rw [e]
    rw [CoherentAlias.writeReg_apply_reg]
  rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ (not_mem_range _ _ fun j ↦ by
    rw [liR2_val]; omega)]
  by_cases h14 : 14 ≤ w.val
  · have e : w = liR1 ⟨w.val - 14, by omega⟩ := Fin.ext (by rw [liR1_val]; simp; omega)
    have hr : liInputBits ⟨l.val % 512, by omega⟩ n m w = basisBits 4 m ⟨w.val - 14, by omega⟩ := by
      simp only [liInputBits, dif_neg (show ¬ w.val < 9 by omega),
        if_neg (show ¬ w.val < 14 by omega), dif_pos (show w.val < 18 by omega)]
    rw [hr]
    conv_lhs => rw [e]
    rw [CoherentAlias.writeReg_apply_reg]
  rw [CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ (not_mem_range _ _ fun j ↦ by
    rw [liR1_val]; omega)]
  by_cases h9 : w.val < 9
  · have e : w = liR0 ⟨w.val, by omega⟩ := Fin.ext (by rw [liR0_val]; simp [h9])
    have hr : liInputBits ⟨l.val % 512, by omega⟩ n m w =
        basisBits 9 ⟨l.val % 512, by omega⟩ ⟨w.val, h9⟩ := by
      simp only [liInputBits, dif_pos h9]
    rw [hr]
    conv_lhs => rw [e]
    rw [CoherentAlias.writeReg_apply_reg, b2z_testBit, b2z_testBit]
    have ht : (l.val % 512).testBit w.val = l.val.testBit w.val := by
      rw [show (512 : ℕ) = 2 ^ 9 by norm_num, Nat.testBit_mod_two_pow]
      simp [h9]
    simp only [Fin.val_mk, ht]
  · have hr : liInputBits ⟨l.val % 512, by omega⟩ n m w = 0 := by
      simp only [liInputBits, dif_neg h9, if_pos (show w.val < 14 by omega)]
    rw [hr, CoherentAlias.writeReg_apply_of_not_mem _ _ _ _ (not_mem_range _ _ fun j ↦ by
      rw [liR0_val]; split_ifs <;> omega)]

/-! ## Column 0 of the initializer and of `D · S · X` -/

theorem liKet_zero :
    (Pi.single 0 1 : Fin (2 ^ mOutUB 9) → ℂ) = CoherentAlias.ket (fun _ ↦ 0) := by
  show _ = basisState ((basisBits (mOutUB 9)).symm 0)
  rw [basisBits_symm_zero]

theorem liInit_mulVec (u : Unitary (2 ^ 10)) :
    (liNonTag14Loc.embedUnitary (liInit14Unitary u)).1 *ᵥ CoherentAlias.ket (fun _ ↦ 0) =
      ∑ l : Fin (2 ^ 10), ∑ m : Fin (2 ^ 4), ∑ n : Fin (2 ^ 1),
        (u.1 l 0 * (liCoinCircuit.eval.1 m ⟨l.val / 512, by omega⟩ * Qubit.H.1 n 0)) •
          CoherentAlias.ket (liInputBits ⟨l.val % 512, by omega⟩ n m) := by
  rw [liInit_embed, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    CoherentAlias.embedMatrix_mulVec_ket, liR0_idx]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, CoherentAlias.embedMatrix_mulVec_ket,
    liR1_idx, liR2_idx, liR_write, Finset.smul_sum, smul_smul, mul_assoc]

theorem liTagXorBits_eq_xorReg (γ : BitAssignment (mOutUB 9)) :
    SelectSwapQROM.xorRegBits γ liTag5Loc
      (fun j ↦ decide ((liTagIdx γ).val < 8192 ∧ liTagTable (liTagIdx γ).val j = true)) =
      liTagXorBits γ := by
  have h8 : (liTagIdx γ).val < 8192 := (liTagIdx γ).isLt
  funext w
  by_cases hw : 9 ≤ w.val ∧ w.val < 14
  · obtain ⟨j, rfl⟩ : ∃ j, liTag5Loc j = w := ⟨⟨w.val - 9, by omega⟩, Fin.ext (by
      show 9 + (w.val - 9) = w.val; omega)⟩
    have hv := liTag5Loc_val j
    have hj : (⟨(liTag5Loc j).val - 9, by omega⟩ : Fin 5) = j := Fin.ext (by
      show (liTag5Loc j).val - 9 = j.val; omega)
    rw [SelectSwapQROM.xorRegBits_apply_reg, liTagXorBits_apply, dif_pos hw]
    simp only [hj, h8, true_and, decide_eq_true_eq]
  · have hn : w ∉ liTag5Loc.image := by
      rw [QRegister.mem_image]
      rintro ⟨j, rfl⟩
      have hv := liTag5Loc_val j
      omega
    rw [SelectSwapQROM.xorRegBits_apply_of_not_mem _ _ _ _ hn, liTagXorBits_apply, dif_neg hw]

theorem liXor_mulVec_ket (γ : BitAssignment (mOutUB 9)) :
    (liIdxTag18Loc.embedUnitary (xorLoadUnitary 13 5 8192 liTagTable)).1 *ᵥ
      CoherentAlias.ket γ = CoherentAlias.ket (liTagXorBits γ) := by
  have h : (liIdxTag18Loc.embedUnitary (xorLoadUnitary 13 5 8192 liTagTable)).1 *ᵥ
      SelectSwapQROM.ket γ = SelectSwapQROM.ket (SelectSwapQROM.xorRegBits γ liTag5Loc
        (fun j ↦ decide ((liTagIdx γ).val < 8192 ∧ liTagTable (liTagIdx γ).val j = true))) :=
    SelectSwapQROM.embed_xorLoadUnitary_mulVec_ket liIdx13Loc liTag5Loc _ liTagTable γ
  rw [liTagXorBits_eq_xorReg] at h
  exact h

theorem liPerm_mulVec_ket (γ : BitAssignment (mOutUB 9)) :
    ((liAddr9Loc.embedUnitary liDecodeUnitary).1 * (liAddrTag14Loc.embedUnitary liShiftUnitary).1 *
      (liIdxTag18Loc.embedUnitary (xorLoadUnitary 13 5 8192 liTagTable)).1) *ᵥ
        CoherentAlias.ket γ = CoherentAlias.ket (liPostBits γ) := by
  rw [← Matrix.mulVec_mulVec, liXor_mulVec_ket]
  exact liDecodeShift_mulVec_ket (liTagXorBits γ)

/-! ## Column 0 as an injective sum -/

theorem liSum_split (g : Fin (2 ^ 10) → Fin (2 ^ 9) → Fin 2 → ℂ) :
    ∑ l : Fin (2 ^ 10), g l ⟨l.val % 512, by omega⟩ ⟨l.val / 512, by omega⟩ =
      ∑ a : Fin (2 ^ 9), ∑ f : Fin 2, g ⟨a.val + 512 * f.val, by omega⟩ a f := by
  let e : Fin (2 ^ 10) ≃ Fin (2 ^ 9) × Fin 2 :=
    { toFun := fun l ↦ (⟨l.val % 512, by omega⟩, ⟨l.val / 512, by omega⟩)
      invFun := fun p ↦ ⟨p.1.val + 512 * p.2.val, by omega⟩
      left_inv := fun l ↦ Fin.ext (by dsimp; omega)
      right_inv := fun p ↦ Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)) }
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ (fun l ↦ ?_)
  show g l _ _ = g ⟨l.val % 512 + 512 * (l.val / 512), by omega⟩ _ _
  rw [show (⟨l.val % 512 + 512 * (l.val / 512), by omega⟩ : Fin (2 ^ 10)) = l from
    Fin.ext (by dsimp; omega)]
  rfl

/-- Basis index of the column-0 term with internal address `a`, packet `c`, spin `s`. -/
noncomputable def liColIdx (t : Fin (2 ^ 9) × Fin (2 ^ 4) × Fin (2 ^ 1)) : Fin (2 ^ mOutUB 9) :=
  (basisBits (mOutUB 9)).symm (liPostBits (liInputBits t.1 t.2.2 t.2.1))

/-- Amplitude of the column-0 term `t = (a, c, s)`. -/
noncomputable def liColAmp (u : Unitary (2 ^ 10)) (t : Fin (2 ^ 9) × Fin (2 ^ 4) × Fin (2 ^ 1)) :
    ℂ :=
  ∑ f : Fin 2, u.1 ⟨t.1.val + 512 * f.val, by omega⟩ 0 *
    (liCoinCircuit.eval.1 t.2.1 ⟨f.val, by omega⟩ * Qubit.H.1 t.2.2 0)

theorem liPrepOutUnit_col (u : Unitary (2 ^ 10)) (o : Fin (2 ^ mOutUB 9)) :
    (liPrepOutUnit u).1 o 0 =
      ∑ t : Fin (2 ^ 9) × Fin (2 ^ 4) × Fin (2 ^ 1),
        if o = liColIdx t then liColAmp u t else 0 := by
  have hP : (liPrepOutUnit u).1 =
      ((liAddr9Loc.embedUnitary liDecodeUnitary).1 *
        (liAddrTag14Loc.embedUnitary liShiftUnitary).1 *
          (liIdxTag18Loc.embedUnitary (xorLoadUnitary 13 5 8192 liTagTable)).1) *
        (liNonTag14Loc.embedUnitary (liInit14Unitary u)).1 := by
    simp only [liPrepOutUnit, Submonoid.coe_mul]
  have hcol : (liPrepOutUnit u).1 o 0 = ((liPrepOutUnit u).1 *ᵥ Pi.single 0 1) o := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol, liKet_zero, hP, ← Matrix.mulVec_mulVec, liInit_mulVec]
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, liPerm_mulVec_ket, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, CoherentAlias.ket, basisState, Pi.single_apply, mul_ite, mul_one,
    mul_zero]
  rw [liSum_split (fun l a f ↦ ∑ m : Fin (2 ^ 4), ∑ n : Fin (2 ^ 1),
    if o = (basisBits (mOutUB 9)).symm (liPostBits (liInputBits a n m)) then
      u.1 l 0 * (liCoinCircuit.eval.1 m ⟨f.val, by omega⟩ * Qubit.H.1 n 0) else 0)]
  simp only [Fintype.sum_prod_type, liColIdx, liColAmp]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  split_ifs <;> simp

theorem liInputBits_injective3 :
    Function.Injective (fun t : Fin (2 ^ 9) × Fin (2 ^ 4) × Fin (2 ^ 1) ↦
      liInputBits t.1 t.2.2 t.2.1) := by
  rintro ⟨a, c, s⟩ ⟨a', c', s'⟩ h
  simp only at h
  have ha : a = a' := by
    apply (basisBits 9).injective
    funext i
    have := congrFun h ⟨i.val, by have := i.isLt; dsimp [mOutUB]; omega⟩
    simpa [liInputBits, show i.val < 9 from i.isLt] using this
  have hc : c = c' := by
    apply (basisBits 4).injective
    funext i
    have := congrFun h ⟨14 + i.val, by have := i.isLt; dsimp [mOutUB]; omega⟩
    simpa [liInputBits, show ¬ 14 + i.val < 9 by omega, show ¬ 14 + i.val < 14 by omega,
      show 14 + i.val < 18 by omega] using this
  have hs : s = s' := by
    apply (basisBits 1).injective
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have := congrFun h ⟨18, by dsimp [mOutUB]; omega⟩
    simpa [liInputBits] using this
  rw [ha, hc, hs]

theorem liColIdx_injective : Function.Injective liColIdx := by
  intro t t' h
  apply liInputBits_injective3
  exact liPostBits_injective ((basisBits (mOutUB 9)).symm.injective h)

/-- Sums of a two-argument function of two injectively indexed columns. -/
theorem liSum_col_inj {T O : Type*} [Fintype T] [Fintype O] [DecidableEq O]
    (κ : T → O) (hκ : Function.Injective κ) (A B : T → ℂ) (F : ℂ → ℂ → ℝ) (hF : F 0 0 = 0)
    (S : Finset O) :
    (∑ o ∈ S, F (∑ t, if o = κ t then A t else 0) (∑ t, if o = κ t then B t else 0)) =
      ∑ t, if κ t ∈ S then F (A t) (B t) else 0 := by
  have hpt (o : O) : F (∑ t, if o = κ t then A t else 0) (∑ t, if o = κ t then B t else 0) =
      ∑ t, if o = κ t then F (A t) (B t) else 0 := by
    classical
    by_cases hex : ∃ t₀, o = κ t₀
    · obtain ⟨t₀, rfl⟩ := hex
      have hiff : ∀ t, κ t₀ = κ t ↔ t₀ = t := fun t ↦ hκ.eq_iff
      simp only [hiff, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    · have hall : ∀ t, ¬ o = κ t := fun t h ↦ hex ⟨t, h⟩
      simp [hall, hF]
  simp_rw [hpt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Finset.sum_ite_eq']

end QC14.RouteA.Prep
