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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Outer8TwoRotWalk.lean
(`inBits17`, `jAux4`, `lo512`, `hi512`, `wouter8InitPost_col0`), generalized from `17` wires to
`P + 5` wires with a `7`-wire index/flag register (unit U6 phase 2).
-/
module

public import THC.RouteA.Prep.Inner.UniformDefs

/-!
# Li inner PREP, phase 2: column `0` of `post * (packet * H * index)` (generic)
-/

@[expose] public section

noncomputable section

namespace QC14.RouteA.Prep.Inner

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator Matrix
open scoped Matrix BigOperators

/-- Assignment on `N` wires placing `x` on `0..5`, `c` on `P..P+3`, `s` on `P+4`, else `0`. -/
def liInBits (N P : ℕ) (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin (2 ^ 4)) : BitAssignment N :=
  fun w ↦
    if hw0 : w.val < 6 then basisBits 6 x ⟨w.val, hw0⟩
    else if hwK : P ≤ w.val ∧ w.val < P + 4 then basisBits 4 c ⟨w.val - P, by omega⟩
    else if w.val = P + 4 then (s.val : ZMod 2)
    else 0

theorem liInBits_injective (N P : ℕ) (hN : P + 5 = N) (hP : 6 ≤ P) :
    Function.Injective (fun t : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4) ↦
      liInBits N P t.1 t.2.1 t.2.2) := by
  rintro ⟨x1, s1, c1⟩ ⟨x2, s2, c2⟩ h
  have hx : x1 = x2 := by
    have hb : basisBits 6 x1 = basisBits 6 x2 := funext fun i ↦ by
      have hi := congrFun h ⟨i.val, by have := i.isLt; omega⟩
      simpa [liInBits, i.isLt] using hi
    exact (basisBits 6).injective hb
  have hc : c1 = c2 := by
    have hb : basisBits 4 c1 = basisBits 4 c2 := funext fun j ↦ by
      have hj := congrFun h ⟨P + j.val, by have := j.isLt; omega⟩
      have hlt := j.isLt
      simpa [liInBits, show ¬ (P + j.val < 6) by omega,
        show P ≤ P + j.val ∧ P + j.val < P + 4 by omega] using hj
    exact (basisBits 4).injective hb
  have hs : s1 = s2 := by
    have hs0 := congrFun h ⟨P + 4, by omega⟩
    simp only [liInBits, show ¬ (P + 4 < 6) by omega, show ¬ (P ≤ P + 4 ∧ P + 4 < P + 4) by omega,
      dite_false, if_true] at hs0
    fin_cases s1 <;> fin_cases s2 <;> simp_all
  subst hx hc hs; rfl

/-- `4`-bit index with bit `0` set and bits `1..3` cleared. -/
noncomputable def liJAux4 : Fin (2 ^ 4) :=
  (basisBits 4).symm (fun j : Fin 4 ↦ if j.val = 0 then 1 else 0)

/-- `x` in the lower half `0..63` of `Fin (2 ^ 7)`. -/
def liLo (x : Fin (2 ^ 6)) : Fin (2 ^ 7) :=
  ⟨x.val, Nat.lt_trans x.isLt (by decide)⟩

/-- `x` in the upper half `64..127` of `Fin (2 ^ 7)`. -/
def liHiCol (x : Fin (2 ^ 6)) : Fin (2 ^ 7) :=
  ⟨x.val + 64, Nat.add_lt_add_right x.isLt 64⟩

theorem basisBits_liLo_six (x : Fin (2 ^ 6)) : basisBits 7 (liLo x) 6 = 0 := by
  rw [basisBits_eq_div_mod]
  have h : (liLo x).val / 2 ^ (6 : Fin 7).val = 0 := by
    change x.val / 64 = 0; have := x.isLt; omega
  rw [h]; rfl

theorem basisBits_liHi_six (x : Fin (2 ^ 6)) : basisBits 7 (liHiCol x) 6 = 1 := by
  rw [basisBits_eq_div_mod]
  have h : (liHiCol x).val / 2 ^ (6 : Fin 7).val = 1 := by
    change (x.val + 64) / 64 = 1; have := x.isLt; omega
  rw [h]; rfl

theorem liInitPost_col0 (N P : ℕ) (hN : P + 5 = N) (hP : 6 ≤ P)
    (rG7 : QRegister 7 N) (rK4 : QRegister 4 N) (wSpin : Wire N)
    (hrG7_lo : ∀ i : Fin 6, rG7 ⟨i.val, by omega⟩ = ⟨i.val, by omega⟩)
    (hrG7_6 : rG7 6 = ⟨P, by omega⟩)
    (hrK4 : ∀ j : Fin 4, rK4 j = ⟨P + j.val, by omega⟩)
    (hwSpin : wSpin = ⟨P + 4, by omega⟩)
    (C : Unitary (2 ^ 4))
    (uPost : Unitary (2 ^ N)) (fPost : BitAssignment N → BitAssignment N)
    (huPost : ∀ γ : BitAssignment N,
      uPost.1.mulVec (SelectSwapQROM.ket γ) = SelectSwapQROM.ket (fPost γ))
    (u : Unitary (2 ^ 7)) (o : Fin (2 ^ N)) :
    let U := uPost * (rK4.embedUnitary C * (Circuit.H wSpin).eval * rG7.embedUnitary u)
    let idx : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4) → Fin (2 ^ N) := fun t ↦
      (basisBits N).symm (fPost (liInBits N P t.1 t.2.1 t.2.2))
    let amp : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4) → ℂ := fun t ↦
      (u.1 (liLo t.1) 0 * C.1 t.2.2 0 +
        u.1 (liHiCol t.1) 0 * C.1 t.2.2 liJAux4) * SelectSwapQROM.sqrtHalf
    U.1 o 0 = ∑ t : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4), if idx t = o then amp t else 0 := by
  intro U idx amp
  have hb0 (w : ℕ) (i : Fin w) : basisBits w 0 i = 0 := by
    rw [basisBits_eq_testBit, Fin.val_zero, Nat.zero_testBit]; rfl
  have hk0 : (Pi.single (0 : Fin (2 ^ N)) 1 : Fin (2 ^ N) → ℂ) = SelectSwapQROM.ket 0 := by
    have h0 : basisBits N 0 = 0 := funext fun w ↦ hb0 N w
    simpa [h0] using SelectSwapQROM.single_eq_ket (0 : Fin (2 ^ N))
  have hlocG : Comparators.localIdx rG7 (0 : BitAssignment N) = 0 := by
    apply (basisBits 7).injective
    rw [Comparators.localIdx, Equiv.apply_symm_apply]
    funext i; exact (hb0 7 i).symm
  have hrG_cases (i : Fin 7) : (rG7 i).val < 6 ∨ (rG7 i).val = P := by
    by_cases hi : i.val < 6
    · left; have h := congrArg Fin.val (hrG7_lo ⟨i.val, hi⟩); simpa using h.trans_lt hi
    · right; have hid : i = 6 := Fin.ext (by omega); rw [hid, hrG7_6]
  set βG : Fin (2 ^ 7) → BitAssignment N := fun y ↦
    Comparators.writeReg (0 : BitAssignment N) rG7 (basisBits 7 y)
  have hSpin0 (y : Fin (2 ^ 7)) : βG y wSpin = 0 := by
    apply Comparators.writeReg_apply_of_not_mem
    rintro ⟨i, hi⟩
    rcases hrG_cases i with h | h <;> { rw [hi, hwSpin] at h; dsimp at h; omega }
  have hKneSpin (j : Fin 4) : rK4 j ≠ wSpin := by
    intro h; have hk := congrArg Fin.val (hrK4 j); rw [h, hwSpin] at hk; dsimp at hk; omega
  have hK0_eq : rK4 0 = rG7 6 := by
    rw [hrK4 0, hrG7_6]
    first | rfl | exact Fin.ext (by simp)
  have hK_not_mem (j : Fin 4) (hj : j.val ≠ 0) : rK4 j ∉ Set.range rG7.wires := by
    rintro ⟨i, hi⟩; have hk := congrArg Fin.val (hrK4 j)
    rcases hrG_cases i with h | h <;> { rw [hi] at h; dsimp at hk; omega }
  have hKLoc0 (x : Fin (2 ^ 6)) (s : Fin 2) :
      Comparators.localIdx rK4 (Function.update (βG (liLo x)) wSpin (s.val : ZMod 2)) = 0 := by
    apply (basisBits 4).injective
    rw [Comparators.localIdx, Equiv.apply_symm_apply]
    funext j
    change Function.update (βG (liLo x)) wSpin (s.val : ZMod 2) (rK4 j) = basisBits 4 0 j
    rw [hb0 4 j, Function.update_of_ne (hKneSpin j)]
    by_cases hj : j.val = 0
    · have hj0 : j = (0 : Fin 4) := Fin.ext hj
      rw [hj0]; dsimp only [βG]
      rw [hK0_eq, Comparators.writeReg_apply_reg, basisBits_liLo_six]
    · exact Comparators.writeReg_apply_of_not_mem _ _ _ _ (hK_not_mem j hj)
  have hKLoc1 (x : Fin (2 ^ 6)) (s : Fin 2) :
      Comparators.localIdx rK4
          (Function.update (βG (liHiCol x)) wSpin (s.val : ZMod 2)) = liJAux4 := by
    apply (basisBits 4).injective
    rw [Comparators.localIdx, liJAux4, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    funext j; rw [Function.update_of_ne (hKneSpin j)]
    by_cases hj : j.val = 0
    · have hj0 : j = (0 : Fin 4) := Fin.ext hj
      rw [hj0]; dsimp only [βG]
      rw [hK0_eq, Comparators.writeReg_apply_reg, basisBits_liHi_six]; decide
    · rw [ite_eq_right hj]
      exact Comparators.writeReg_apply_of_not_mem _ _ _ _ (hK_not_mem j hj)
  have hWriteEq (x : Fin (2 ^ 6)) (y : Fin (2 ^ 7))
      (hy6 : ∀ i : Fin 6, basisBits 7 y ⟨i.val, by omega⟩ = basisBits 6 x i)
      (s : Fin 2) (c : Fin (2 ^ 4)) :
      Comparators.writeReg (Function.update (βG y) wSpin (s.val : ZMod 2)) rK4
          (basisBits 4 c) = liInBits N P x s c := by
    funext w
    by_cases hwK : P ≤ w.val ∧ w.val < P + 4
    · have hmem : w = rK4 ⟨w.val - P, by omega⟩ :=
        Fin.ext (by have := congrArg Fin.val (hrK4 ⟨w.val - P, by omega⟩); dsimp at this; omega)
      conv_lhs => rw [hmem]
      rw [Comparators.writeReg_apply_reg]; dsimp only [liInBits]
      simp [show ¬ (w.val < 6) by omega, hwK]
    · have hnotK : w ∉ Set.range rK4.wires := by
        rintro ⟨j, rfl⟩; have hk := congrArg Fin.val (hrK4 j); dsimp at hk
        exact hwK ⟨by omega, by omega⟩
      rw [Comparators.writeReg_apply_of_not_mem _ _ _ w hnotK]
      by_cases hwS : w = wSpin
      · rw [hwS, Function.update_self, hwSpin]; dsimp only [liInBits]
        simp [show ¬ (P + 4 < 6) by omega]
      · rw [Function.update_of_ne hwS]
        by_cases hwX : w.val < 6
        · have hmemG : w = rG7 ⟨w.val, by omega⟩ :=
            Fin.ext (by have := congrArg Fin.val (hrG7_lo ⟨w.val, hwX⟩); simpa using this.symm)
          conv_lhs => rw [hmemG]
          dsimp only [βG]
          rw [Comparators.writeReg_apply_reg, hy6 ⟨w.val, hwX⟩]
          dsimp only [liInBits]; simp [hwX]
        · have hnotG : w ∉ Set.range rG7.wires := by
            rintro ⟨i, hi⟩
            rcases hrG_cases i with h | h <;> { rw [hi] at h; omega }
          dsimp only [βG]
          rw [Comparators.writeReg_apply_of_not_mem _ _ _ w hnotG]
          have hw16 : w.val ≠ P + 4 := fun h ↦ hwS (Fin.ext (by rw [hwSpin]; exact h))
          dsimp only [liInBits]; simp [hwX, hwK, hw16]
  have hy6_0 (x : Fin (2 ^ 6)) (i : Fin 6) :
      basisBits 7 (liLo x) ⟨i.val, by omega⟩ = basisBits 6 x i := by
    rw [basisBits_eq_testBit, basisBits_eq_testBit]; rfl
  have hy6_1 (x : Fin (2 ^ 6)) (i : Fin 6) :
      basisBits 7 (liHiCol x) ⟨i.val, by omega⟩ = basisBits 6 x i := by
    rw [basisBits_eq_testBit, basisBits_eq_testBit]; dsimp only [liHiCol]
    have hmod : x.val = (x.val + 64) % 2 ^ 6 := by have := x.isLt; omega
    conv_rhs => rw [hmod, Nat.testBit_mod_two_pow]
    simp [i.isLt]; rfl
  have hg_init : (rG7.embedUnitary u).1 *ᵥ Pi.single 0 1 =
      ∑ x : Fin (2 ^ 6), (u.1 (liLo x) 0 • SelectSwapQROM.ket (βG (liLo x)) +
        u.1 (liHiCol x) 0 • SelectSwapQROM.ket (βG (liHiCol x))) := by
    have hraw : (rG7.embedUnitary u).1 *ᵥ Pi.single 0 1 =
        ∑ y : Fin (2 ^ 7), u.1 y 0 • SelectSwapQROM.ket (βG y) := by
      rw [hk0, QRegister.embedUnitary_val]
      simpa only [hlocG, βG] using Comparators.embedMatrix_mulVec_ket rG7 u.1 0
    rw [hraw]
    let e128 : Fin (64 + 64) ≃ Fin (2 ^ 7) := finCongr (by decide)
    rw [← e128.sum_comp, Fin.sum_univ_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have he0 : e128 (Fin.castAdd 64 x) = liLo x := rfl
    have he1 : e128 (Fin.natAdd 64 x) = liHiCol x := Fin.ext (Nat.add_comm 64 x.val)
    rw [he0, he1]
  have hstep (x : Fin (2 ^ 6)) :
      (uPost.1 * ((rK4.embedUnitary C).1 * ((Circuit.H wSpin).eval.1))) *ᵥ
        (u.1 (liLo x) 0 • SelectSwapQROM.ket (βG (liLo x)) +
          u.1 (liHiCol x) 0 • SelectSwapQROM.ket (βG (liHiCol x))) =
      ∑ s : Fin 2, ∑ c : Fin (2 ^ 4),
        amp (x, s, c) • SelectSwapQROM.ket (fPost (liInBits N P x s c)) := by
    simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      SelectSwapQROM.ket_H, hSpin0, SelectSwapQROM.bitSign, ↓reduceIte, one_smul,
      smul_add, smul_smul, QRegister.embedUnitary_val, Comparators.embedMatrix_mulVec_ket]
    have h00 := hKLoc0 x 0; have h01 := hKLoc0 x 1
    have h10 := hKLoc1 x 0; have h11 := hKLoc1 x 1
    have hw00 := fun c ↦ hWriteEq x (liLo x) (hy6_0 x) 0 c
    have hw01 := fun c ↦ hWriteEq x (liLo x) (hy6_0 x) 1 c
    have hw10 := fun c ↦ hWriteEq x (liHiCol x) (hy6_1 x) 0 c
    have hw11 := fun c ↦ hWriteEq x (liHiCol x) (hy6_1 x) 1 c
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at h00 h01 h10 h11
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one] at hw00 hw01 hw10 hw11
    rw [h00, h01, h10, h11]
    simp_rw [hw00, hw01, hw10, hw11, Matrix.mulVec_sum, Matrix.mulVec_smul, huPost,
      Finset.smul_sum, smul_smul, Fin.sum_univ_two]
    rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ ↦ ?_)
      (Finset.sum_congr rfl fun c _ ↦ ?_) <;>
      { rw [← add_smul]; refine congrArg (· • _) ?_; dsimp only [amp]; ring }
  have hmul : U.1 o 0 = (U.1 *ᵥ Pi.single 0 1) o := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hmul]; dsimp only [U]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul]
  have hassoc : (uPost.1 * ((rK4.embedUnitary C).1 * (Circuit.H wSpin).eval.1 *
      (rG7.embedUnitary u).1)) *ᵥ Pi.single 0 1 =
    (uPost.1 * ((rK4.embedUnitary C).1 * (Circuit.H wSpin).eval.1)) *ᵥ
      ((rG7.embedUnitary u).1 *ᵥ Pi.single 0 1) := by
    simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
  rw [hassoc, hg_init, Matrix.mulVec_sum]
  simp_rw [hstep]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, SelectSwapQROM.ket, basisState,
    Pi.single_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun s _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp only [idx]
  by_cases h : (basisBits N).symm (fPost (liInBits N P x s c)) = o
  · simp [h]
  · simp [h, Ne.symm h]

end QC14.RouteA.Prep.Inner

end

end
