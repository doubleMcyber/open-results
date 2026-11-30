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

QC14 route A, unit U6 phase 5.
-/
module

public import THC.RouteA.Prep.Inner.Legs.FwdWires

/-!
# Li inner PREP, phase 5: basis action of the forward-leg muxes

The spin-cancel mux is the controlled `X` mux conjugated by the half word on the spin wire
(`liSpin_conj`). The ideal load mux commutes with that conjugation (`liIdeal_comm`) and acts on a
basis ket as the 14 payload XORs of the load planes (`liIdeal_ket`).
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore (muxUnitary)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias (ctrlHHalf)
open QC14.RouteA.Select (mMidUB nUB rMidUB rXo9UB rXo9Loc rOutUB rXoLoc rSigInLoc
  disjoint_rOutUB_rMidUB liSpinCancelUBMux liFragEquiv)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP13U6E2K (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

theorem liX_eval : (Circuit.X (0 : Wire 1)).eval = Qubit.X := by
  apply Subtype.ext
  simp only [Circuit.X, Circuit.eval_single, liReg1]
  try rfl

/-- The spin-cancel mux with `X` in place of `H`. -/
noncomputable def liSpinXMux (wOuter : ℕ) : Unitary (2 ^ nUB wOuter 18) :=
  muxUnitary ((rOutUB wOuter 18).compose (rXoLoc wOuter))
    ((rMidUB wOuter 18).compose (rSigInLoc 18))
    (QRegister.disjoint_iff.mpr fun _ _ h ↦ (disjoint_rOutUB_rMidUB wOuter 18).ne _ _ h)
    (fun xo ↦ if liInnerSpinCancel xo then Qubit.X else 1)

section
variable {N wOuter : ℕ} (rUB : QRegister (nUB wOuter 18) N)

theorem liSpin_ne_P14 (j : Fin 14) : liLegSpinW rUB ≠ liP14 rUB j := by
  rw [liSpinW_eq, liP14_apply]
  apply liU_ne
  dsimp only
  have := j.isLt
  omega

theorem liSpin_conj :
    rUB.embedUnitary (liSpinCancelUBMux wOuter 18) =
      (QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval⁻¹ *
        rUB.embedUnitary (liSpinXMux wOuter) *
        (QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval := by
  unfold liSpinCancelUBMux liSpinXMux
  rw [liEmbedMux, liEmbedMux, ← liSigIn_eq rUB, liMux_conj]
  refine congrArg _ (funext fun xo ↦ ?_)
  split_ifs
  · rw [liH_eval, liHalf_conj]
  · rw [mul_one, inv_mul_cancel]

theorem liIdeal_comm (V : Unitary (2 ^ 1)) :
    rUB.embedUnitary (liIdealLoadMux wOuter) *
        (QRegister.singleton (liLegSpinW rUB)).embedUnitary V =
      (QRegister.singleton (liLegSpinW rUB)).embedUnitary V *
        rUB.embedUnitary (liIdealLoadMux wOuter) := by
  have hC : (rUB.compose (rXo9UB wOuter 18)).DisjointWires
      (QRegister.singleton (liLegSpinW rUB)) :=
    QRegister.disjoint_iff.mpr fun i j e ↦ liSpin_ne_hi rUB i e.symm
  have hT : ((rUB.compose (rMidUB wOuter 18)).compose liSourcePayload20Loc).DisjointWires
      (QRegister.singleton (liLegSpinW rUB)) := by
    rw [liR20]
    refine QRegister.disjoint_iff.mpr fun i j ↦ ?_
    rw [QRegister.singleton_apply]
    refine Fin.addCases (m := 6) (n := 14)
      (motive := fun i ↦ ((liI6 rUB).concat (liP14 rUB) (liI6P14_disj rUB)) i ≠ liLegSpinW rUB)
      (fun a ↦ ?_) (fun a ↦ ?_) i
    · rw [QRegister.concat_apply_left]
      exact (liSpin_ne_I6 rUB a).symm
    · rw [QRegister.concat_apply_right]
      exact (liSpin_ne_P14 rUB a).symm
  unfold liIdealLoadMux
  rw [liEmbedMux, liMux_inner]
  exact liMux_comm_embed _ _ _ _ _ hC hT V

theorem liSpinX_ket (γ : BitAssignment N) :
    (rUB.embedUnitary (liSpinXMux wOuter)).1 *ᵥ XMeasCircuit.ket γ =
      XMeasCircuit.ket (Function.update γ (liLegSpinW rUB) (γ (liLegSpinW rUB) +
        if liInnerSpinCancel ((basisBits 9).symm fun i ↦ γ (liHi rUB i)) then 1 else 0)) := by
  unfold liSpinXMux
  rw [liEmbedMux, liMux_ket]
  simp only [liXo_apply]
  rw [liSigIn_eq]
  split_ifs with hs
  · have hX : Qubit.X.1 *ᵥ XMeasCircuit.ket
          (fun i ↦ γ ((QRegister.singleton (liLegSpinW rUB)) i)) =
        (1 : ℂ) • XMeasCircuit.ket (Function.update
          (fun i ↦ γ ((QRegister.singleton (liLegSpinW rUB)) i)) 0 (γ (liLegSpinW rUB) + 1)) := by
      rw [one_smul, ← liX_eval]
      exact SelectSwapQROM.ket_X 0 _
    rw [← QRegister.embedUnitary_val, liEmbedU_ket _ _ _ _ _ hX, one_smul, liWr_update,
      liWr_self]
    try rfl
  · simp only [Submonoid.coe_one, QRegister.embedMatrix_one, Matrix.one_mulVec, add_zero,
      Function.update_eq_self]

end

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

/-- Payload word of the address of `β`. -/
def liWord (β : BitAssignment N) (k : Fin 14) : ZMod 2 :=
  bz (liF (liRowClass (addrNum (liRowA (liLegIdx rUB)) β))
    (liColClass (addrNum (liColA (liLegIdx rUB)) β)) k)

theorem liIdeal_ket (β : BitAssignment N) :
    (rUB.embedUnitary (liIdealLoadMux wOuter)).1 *ᵥ XMeasCircuit.ket β =
      XMeasCircuit.ket (addPaysA (liLegPl rUB rScrUb h hDisj) (liWord rUB β)
        (List.finRange 14) β) := by
  unfold liIdealLoadMux
  rw [liEmbedMux, liMux_inner, liMux_ket, liR20, ← QRegister.embedUnitary_val,
    embed_xorLoadUnitary_mulVec_ket (liI6 rUB) (liP14 rUB) (liI6P14_disj rUB) _ β,
    ← addPaysA_xor (liLegPl rUB rScrUb h hDisj) (liP14 rUB) (liPl_pay rUB rScrUb h hDisj)]
  refine congrArg (fun x ↦ XMeasCircuit.ket (addPaysA _ x _ β)) (funext fun k ↦ ?_)
  unfold liWord
  refine congrArg bz ?_
  rw [liAddrRow, liAddrCol]
  unfold liHi
  generalize ((basisBits 6).symm fun i ↦ β (liI6 rUB i)) = lo
  generalize ((basisBits 9).symm fun i ↦ β ((rUB.compose (rXo9UB wOuter 18)) i)) = hi
  have h1 : lo.val < 64 := lt_of_lt_of_le lo.isLt (by norm_num)
  have h2 : hi.val < 512 := lt_of_lt_of_le hi.isLt (by norm_num)
  rw [liF_class _ _ k h2 h1]
  unfold liF liInnerRowFlat
  simp only [h1, true_and, Bool.decide_eq_true, liFragEquiv, Equiv.refl_apply]
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt h2).symm

end

end QC14.RouteA.Prep.Inner
