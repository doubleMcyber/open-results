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
Unit U6 phase 2: the generic column formula `liInitPost_col0` instantiated for the
25-wire Li inner prepare and for the 11-wire initializer.
-/
module

public import THC.RouteA.Prep.Inner.DistKetCol
public import THC.RouteA.Prep.Inner.DistKetXor
public import THC.RouteA.Prep.Inner.Distribution

/-!
# Li inner PREP, phase 2: column `0` as a sum over `(x, s, c)`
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

private theorem liReg_eqM {k n : ℕ} {r s : QRegister k n} (h : ∀ i, (r i).val = (s i).val) :
    r = s :=
  QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext (h i))

/-- The spin wire `24` of the mid register. -/
def liW24 : Wire (mMidUB 18) := ⟨24, by decide⟩

theorem liSig_eq_singleton : rSigInLoc 18 = QRegister.singleton liW24 :=
  liReg_eqM (by first | decide | decide +kernel)

theorem liPrepare_eq (u : Unitary (2 ^ 7)) (rc : Fin (2 ^ 9)) :
    liInnerPrepare u rc =
      (liSwap24Loc.embedUnitary liInnerSwap *
        liSourcePayload20Loc.embedUnitary (xorLoadUnitary 6 14 64 (liInnerRowFlat rc))) *
      ((liInnerInit11Loc.compose liInitPacket4).embedUnitary liCoinUnitary *
        (Circuit.H liW24).eval * (liInnerInit11Loc.compose liInitIndexFlag7).embedUnitary u) := by
  have hP : liInnerInit11Loc.embedUnitary (liInitPacket4.embedUnitary liCoinUnitary) =
      (liInnerInit11Loc.compose liInitPacket4).embedUnitary liCoinUnitary :=
    (QRegister.embedUnitary_compose _ _ _).symm
  have hI : liInnerInit11Loc.embedUnitary (liInitIndexFlag7.embedUnitary u) =
      (liInnerInit11Loc.compose liInitIndexFlag7).embedUnitary u :=
    (QRegister.embedUnitary_compose _ _ _).symm
  have hH : liInnerInit11Loc.embedUnitary (Circuit.H liInitSpinWire).eval =
      (Circuit.H liW24).eval := by
    rw [Circuit.eval_single, Circuit.eval_single, ← QRegister.embedUnitary_compose,
      liInitSpin_compose_eq, liSig_eq_singleton]
  rw [liInnerPrepare, liInnerInit11, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, hP,
    hH, hI]

theorem liInBits_eq_input (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin 16) :
    liInBits (mMidUB 18) 20 x s c = liInnerInput x s c := by
  funext w
  rfl

/-- The amplitude of `(x, s, c)` in the initializer column (independent of `s`). -/
def liAmp (u : Unitary (2 ^ 7)) (x : Fin (2 ^ 6)) (c : Fin (2 ^ 4)) : ℂ :=
  (u.1 (liLo x) 0 * liCoinUnitary.1 c 0 + u.1 (liHiCol x) 0 * liCoinUnitary.1 c liJAux4) *
    SelectSwapQROM.sqrtHalf

/-- The output basis index of `(x, s, c)` after the xor load and the swap. -/
def liIdx (rc : Fin (2 ^ 9)) (t : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4)) : Fin (2 ^ mMidUB 18) :=
  (basisBits (mMidUB 18)).symm (liInnerPost rc (liInnerInput t.1 t.2.1 t.2.2))

theorem liIdx_injective (rc : Fin (2 ^ 9)) : Function.Injective (liIdx rc) := by
  intro t1 t2 h
  have h1 := (basisBits (mMidUB 18)).symm.injective h
  have h2 := liInnerPost_injective rc h1
  rw [← liInBits_eq_input, ← liInBits_eq_input] at h2
  exact liInBits_injective (mMidUB 18) 20 (by decide) (by omega) h2

theorem liPrepare_col (u : Unitary (2 ^ 7)) (rc : Fin (2 ^ 9)) (o : Fin (2 ^ mMidUB 18)) :
    (liInnerPrepare u rc).1 o 0 =
      ∑ t : Fin (2 ^ 6) × Fin 2 × Fin (2 ^ 4), if liIdx rc t = o then liAmp u t.1 t.2.2 else 0 := by
  rw [liPrepare_eq]
  exact liInitPost_col0 (mMidUB 18) 20 (by decide) (by omega)
    (liInnerInit11Loc.compose liInitIndexFlag7) (liInnerInit11Loc.compose liInitPacket4) liW24
    (by first | decide | decide +kernel) (by first | decide | decide +kernel)
    (by first | decide | decide +kernel) (by first | rfl | decide) liCoinUnitary _
    (liInnerPost rc) (liPerm_ket rc) u o

theorem liInBits11_symm (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin (2 ^ 4)) :
    (basisBits 11).symm (liInBits 11 6 x s c) =
      ⟨x.val + 64 * c.val + 1024 * s.val, by
        have := x.isLt; have := c.isLt; have := s.isLt; simp only [Nat.reducePow] at *; omega⟩ := by
  rw [Equiv.symm_apply_eq]
  funext w
  obtain ⟨w, hw⟩ := w
  have hx := x.isLt
  have hc := c.isLt
  have hs := s.isLt
  simp only [Nat.reducePow] at hx hc
  rw [basisBits_eq_div_mod]
  dsimp only [liInBits]
  split_ifs with h0 hK hS
  · rw [basisBits_eq_div_mod]
    try dsimp only
    congr 1
    interval_cases w <;> simp only [Nat.reducePow] <;> omega
  · rw [basisBits_eq_div_mod]
    try dsimp only
    congr 1
    obtain ⟨h1, h2⟩ := hK
    interval_cases w <;> simp only [Nat.reducePow, Nat.reduceSub] <;> omega
  · subst hS
    try dsimp only
    congr 1
    simp only [Nat.reduceAdd, Nat.reducePow]
    omega
  · omega

/-- The 11-wire initializer column at `x + 64 c + 1024 s`. -/
theorem liInit11_col (u : Unitary (2 ^ 7)) (x : Fin (2 ^ 6)) (s : Fin 2) (c : Fin (2 ^ 4)) :
    (liInnerInit11 u).1 ⟨x.val + 64 * c.val + 1024 * s.val, by
        have := x.isLt; have := c.isLt; have := s.isLt; simp only [Nat.reducePow] at *; omega⟩ 0 =
      liAmp u x c := by
  have h1 : liInnerInit11 u = 1 * (liInitPacket4.embedUnitary liCoinUnitary *
      (Circuit.H liInitSpinWire).eval * liInitIndexFlag7.embedUnitary u) := (one_mul _).symm
  rw [h1]
  refine (liInitPost_col0 11 6 rfl (by omega) liInitIndexFlag7 liInitPacket4 liInitSpinWire
    (by first | decide | decide +kernel) (by first | decide | decide +kernel)
    (by first | decide | decide +kernel) (by first | rfl | decide) liCoinUnitary 1 id
    (fun γ ↦ Matrix.one_mulVec _) u _ : _ = _).trans ?_
  rw [← liInBits11_symm x s c]
  rw [Finset.sum_eq_single (x, s, c)]
  · simp only [id, if_true]
    rfl
  · intro t _ ht
    rw [if_neg]
    intro h
    exact ht (liInBits_injective 11 6 rfl (by omega) ((basisBits 11).symm.injective h))
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem liJAux4_eq : liJAux4 = 1 := by
  unfold liJAux4
  rw [Equiv.symm_apply_eq]
  funext j
  rw [basisBits_eq_testBit]
  fin_cases j <;> first | rfl | decide

end QC14.RouteA.Prep.Inner

end

end
