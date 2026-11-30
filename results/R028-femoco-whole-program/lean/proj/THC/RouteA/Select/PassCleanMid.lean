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

Modified 2026 (QC14 route A): new middle-step lemmas for the Li select pass (U7 phase H).
-/
module

public import THC.RouteA.Select.PassCleanRouter
public import THC.RouteA.Select.PassCount
public import THC.RouteA.Select.ReflectLadder

/-!
# `PassCleanMid`: subspace steps of the pass middle (QC14 route A, U7 H)

Each middle block of `liCanonicalSelectPass` (Bell `CSWAP_76`, the signed core, the two sign
gates) is a subspace step from the free-scratch clean projector `PF` to `C PF`, with `C`
commuting with `PF`. A generic chain lemma composes these with the router compute and erase
steps, reducing the first `CleanRealizesSet` conjunct to one operator identity `C K P = K U P`.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (zeroProjOn zeroProjOn_conjTranspose zeroProjOn_mul_self zeroProjOn_mul_union restrictZeroSet
    restrictZeroSet_coe basisOutcomeProjector_zero_eq_zeroProjOn)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open Operator Matrix QProg HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Generic ket and projector lemmas -/

/-- A multiplexed unitary on a basis ket applies the branch selected by the ket's control bits. -/
theorem passMux_mulVec_ket {n kc kt : ℕ} (rC : QRegister kc n) (rT : QRegister kt n)
    (h : rC.DisjointWires rT) (F : Fin (2 ^ kc) → Unitary (2 ^ kt)) (γ : BitAssignment n) :
    (muxUnitary rC rT h F).1 *ᵥ XMeasCircuit.ket γ =
      rT.embedMatrix (F (rC.extractIndex ((basisBits n).symm γ))).1 *ᵥ XMeasCircuit.ket γ :=
  muxUnitary_mulVec_of_proj rC rT h F _ _ fun g hg ↦ by
    have hne : g ≠ (basisBits n).symm γ := fun e ↦ hg (by rw [e])
    exact Pi.single_eq_of_ne hne 1

/-- A basis-diagonal operator commutes with every clean projector. -/
theorem passDiag_comm_zeroProjOn {n : ℕ} {C : Operator (2 ^ n)} (φ : BitAssignment n → ℂ)
    (hC : ∀ γ, C *ᵥ XMeasCircuit.ket γ = φ γ • XMeasCircuit.ket γ) (T : Finset (Wire n)) :
    C * zeroProjOn T = zeroProjOn T * C := by
  classical
  rw [zeroProjOn_eq_ketPredProj]
  refine XMeasCircuit.matrix_ext_ket fun γ ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ketPredProj_mulVec_ket, hC,
    Matrix.mulVec_smul, ketPredProj_mulVec_ket]
  by_cases h : ∀ w ∈ T, γ w = 0
  · rw [if_pos h]
    exact hC γ
  · rw [if_neg h, Matrix.mulVec_zero, smul_zero]

/-- An operator embedded on a register disjoint from `T` commutes with the clean projector. -/
theorem passEmbed_comm_zeroProjOn {n k : ℕ} (r : QRegister k n) (T : Finset (Wire n))
    (hT : Disjoint r.image T) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    r.embedMatrix A * zeroProjOn T = zeroProjOn T * r.embedMatrix A :=
  XMeasCircuit.embedMatrix_comm_cleanFinsetProj r T hT A

theorem zeroProjOn_mul_of_subset {N : ℕ} {S₁ S₂ : Finset (Wire N)} (h : S₁ ⊆ S₂) :
    zeroProjOn S₁ * zeroProjOn S₂ = zeroProjOn S₂ := by
  rw [zeroProjOn_mul_union, Finset.union_eq_right.mpr h]

/-- A clean-workspace realization is a subspace step on the clean workspace projector. -/
theorem subspaceStepU_of_cleanWorkspace {Var : Type} [Fintype Var] [DecidableEq Var] {n k m : ℕ}
    [NeZero (2 ^ n)] {rAct : QRegister k n} {rWork : QRegister m n} {u : Unitary (2 ^ k)}
    {d : DynamicCircuit Var n}
    (hd : DynamicCircuit.RealizesEmbeddedUnitaryWithCleanWorkspace rAct rWork u d) :
    SubspaceStepU (zeroProjOn rWork.image) ((rAct.embedUnitary u).1 * zeroProjOn rWork.image) d :=
  fun M ↦ by
    obtain ⟨M', hwp, heq⟩ := hd M
    refine ⟨M', hwp, ?_⟩
    rw [basisOutcomeProjector_zero_eq_zeroProjOn] at heq
    rw [Matrix.conjTranspose_mul, zeroProjOn_conjTranspose, heq]
    simp only [Matrix.mul_assoc]

/-! ## Generic chain -/

/-- A step on `PF` lifts to any `Y` in the range of `PF`. -/
theorem passStep_lift {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {PF C Y : Operator (2 ^ n)} {d : DynamicCircuit Var n} (h : SubspaceStepU PF (C * PF) d)
    (hY : PF * Y = Y) : SubspaceStepU Y (C * Y) d :=
  (passStep_mul_right Y h).congr hY (by rw [Matrix.mul_assoc, hY])

/-- An operator commuting with `PF` keeps the range of `PF`. -/
theorem passStep_pres {n : ℕ} {PF C Y : Operator (2 ^ n)} (hc : C * PF = PF * C)
    (hY : PF * Y = Y) : PF * (C * Y) = C * Y := by
  rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, hY]

/-- Two steps on `PF` with a commuting first control compose. -/
theorem passStep_seq {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {PF C₁ C₂ : Operator (2 ^ n)} {d₁ d₂ : DynamicCircuit Var n}
    (h₁ : SubspaceStepU PF (C₁ * PF) d₁) (h₂ : SubspaceStepU PF (C₂ * PF) d₂)
    (hc₁ : C₁ * PF = PF * C₁) (hPF : PF * PF = PF) :
    SubspaceStepU PF ((C₂ * C₁) * PF) (.seq d₁ d₂) :=
  subspaceStepU_seq_ctrl h₁ h₂ (passStep_pres hc₁ hPF)

/-- Products of controls commuting with `PF` commute with `PF`. -/
theorem passComm_mul {n : ℕ} {PF C₁ C₂ : Operator (2 ^ n)} (h₁ : C₁ * PF = PF * C₁)
    (h₂ : C₂ * PF = PF * C₂) : (C₂ * C₁) * PF = PF * (C₂ * C₁) := by
  rw [Matrix.mul_assoc, h₁, ← Matrix.mul_assoc, h₂, Matrix.mul_assoc]

/-- Compute, five middle blocks, erase. The middle blocks are subspace steps on the free clean
projector `PF` with commuting controls; `K` is the compute map. -/
theorem subspaceStepU_pass_chain {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {P PR K PF C₁ C₂ C₃ C₄ C₅ U : Operator (2 ^ n)}
    {dC d₁ d₂ d₃ d₄ d₅ dE : DynamicCircuit Var n}
    (hC : SubspaceStepU PR K dC) (hE : SubspaceStepU K PR dE)
    (h₁ : SubspaceStepU PF (C₁ * PF) d₁) (h₂ : SubspaceStepU PF (C₂ * PF) d₂)
    (h₃ : SubspaceStepU PF (C₃ * PF) d₃) (h₄ : SubspaceStepU PF (C₄ * PF) d₄)
    (h₅ : SubspaceStepU PF (C₅ * PF) d₅)
    (hc₁ : C₁ * PF = PF * C₁) (hc₂ : C₂ * PF = PF * C₂) (hc₃ : C₃ * PF = PF * C₃)
    (hc₄ : C₄ * PF = PF * C₄)
    (hRP : PR * P = P) (hKP : PF * (K * P) = K * P)
    (hCK : C₅ * (C₄ * (C₃ * (C₂ * (C₁ * (K * P))))) = K * (U * P))
    (hUP : PR * (U * P) = U * P) :
    SubspaceStepU P (U * P)
      (.seq dC (.seq d₁ (.seq d₂ (.seq d₃ (.seq d₄ (.seq d₅ dE)))))) := by
  have s0 : SubspaceStepU P (K * P) dC := (passStep_mul_right P hC).congr hRP rfl
  have y1 := passStep_pres hc₁ hKP
  have y2 := passStep_pres hc₂ y1
  have y3 := passStep_pres hc₃ y2
  have y4 := passStep_pres hc₄ y3
  have sE : SubspaceStepU (K * (U * P)) (U * P) dE :=
    (passStep_mul_right (U * P) hE).congr rfl hUP
  exact s0.seq ((passStep_lift h₁ hKP).seq ((passStep_lift h₂ y1).seq ((passStep_lift h₃ y2).seq
    ((passStep_lift h₄ y3).seq ((passStep_lift h₅ y4).seq (sE.congr hCK.symm rfl))))))

/-! ## Layout facts -/

theorem liPass_router_lt (j : Fin liRouterWidth) : (liPassRouter j).val < 1772 := by
  rw [liPassRouter_val]
  have hj := j.isLt
  dsimp only [liRouterWidth] at hj
  unfold liRouterWireNat
  split_ifs <;> omega

theorem liPass_mem_free {w : Wire liPassN} (h : 1772 ≤ w.val) : w ∈ liPassFreeScratch := by
  unfold liPassFreeScratch
  rw [Finset.mem_sdiff, QRegister.mem_image]
  have hw := w.isLt
  dsimp only [liPassN, nUB, mAncUB, mOutUB, mMidUB] at hw
  refine ⟨⟨⟨w.val - 180, by omega⟩, Fin.ext ?_⟩, fun hr ↦ ?_⟩
  · rw [liPassScratch_val]
    show 180 + (w.val - 180) = w.val
    omega
  · obtain ⟨j, hj⟩ := (QRegister.mem_image _ _).mp hr
    have := liPass_router_lt j
    rw [hj] at this
    omega

theorem liPass_free_ge {w : Wire liPassN} (h : w ∈ liPassFreeScratch) : 180 ≤ w.val := by
  unfold liPassFreeScratch at h
  obtain ⟨hs, _⟩ := Finset.mem_sdiff.mp h
  obtain ⟨i, hi⟩ := (QRegister.mem_image _ _).mp hs
  rw [← hi, liPassScratch_val]
  omega

theorem liPass_free_not_router {w : Wire liPassN} (h : w ∈ liPassFreeScratch)
    (j : Fin liRouterWidth) : liPassRouter j ≠ w := fun e ↦ by
  unfold liPassFreeScratch at h
  exact (Finset.mem_sdiff.mp h).2 ((QRegister.mem_image _ _).mpr ⟨j, e⟩)

/-- A register whose wires are main wires or router wires avoids the free scratch. -/
theorem liPass_disjoint_free {k : ℕ} (r : QRegister k liPassN)
    (hr : ∀ i, (r i).val < 180 ∨ ∃ j, liPassRouter j = r i) :
    Disjoint r.image liPassFreeScratch :=
  Finset.disjoint_left.mpr fun w hw hf ↦ by
    obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).mp hw
    rcases hr i with h | ⟨j, hj⟩
    · have := liPass_free_ge hf
      omega
    · exact liPass_free_not_router hf j hj

theorem liPass_main_scratch_disj : Disjoint liPassMain.image liPassScratch.image :=
  Finset.disjoint_left.mpr fun w hw hs ↦ by
    obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).mp hw
    obtain ⟨j, hj⟩ := (QRegister.mem_image _ _).mp hs
    have e := congrArg Fin.val hj
    rw [liPassMain_val, liPassScratch_val] at e
    have := i.isLt
    dsimp only [nUB, mAncUB, mOutUB, mMidUB] at this
    omega

theorem liPass_spinW_val : liRouterWireNat liSpinW.val = 1760 := by decide

theorem liPass_hSig1Sys : (QRegister.singleton (liPassRouter liSpinW)).DisjointWires liPassSys := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [QRegister.singleton_apply, liPassRouter_val, liPassSys_val, liPass_spinW_val] at h1
  have := j.isLt
  omega

theorem liPass_hSig2Sys : (QRegister.singleton liPassZeroCtrl).DisjointWires liPassSys := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have h1 := congrArg Fin.val h
  rw [QRegister.singleton_apply, liPassZeroCtrl_val, liPassSys_val] at h1
  have := j.isLt
  omega

theorem liPass_hZeroDst : liPassZeroCtrl ≠ liPassBellDst := by
  intro h
  have h1 := congrArg Fin.val h
  rw [liPassZeroCtrl_val, liPassBellDst_val] at h1
  omega

theorem liPass_hSigTmp : liPassRouter liSpinW ≠ liPassBellTmp := by
  intro h
  have h1 := congrArg Fin.val h
  rw [liPassRouter_val, liPassBellTmp_val, liPass_spinW_val] at h1
  omega

/-! ## Bell `CSWAP_76` -/

/-- Clean Bell wires: parity destination, Jones scratch and the zero entry control. -/
noncomputable def liPassBellSet : Finset (Wire liPassN) :=
  {liPassBellDst, liPassBellTmp, liPassZeroCtrl}

theorem liPassBellSet_free : liPassBellSet ⊆ liPassFreeScratch := by
  intro w hw
  simp only [liPassBellSet, Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact liPass_mem_free (by rw [liPassBellDst_val]; omega)
  · exact liPass_mem_free (by rw [liPassBellTmp_val]; omega)
  · exact liPass_mem_free (by rw [liPassZeroCtrl_val]; omega)

theorem liPassSys_disj_free : Disjoint liPassSys.image liPassFreeScratch :=
  liPass_disjoint_free _ fun i ↦ Or.inl (by rw [liPassSys_val]; omega)

/-- The physical control of the pass `CSWAP_76`. -/
noncomputable def liPassCs : Operator (2 ^ liPassN) :=
  (cswap76Unitary (liPassRouter liSpinW) liPassSys liPass_hSig1Sys).1

theorem liPassCs_comm_free :
    liPassCs * zeroProjOn liPassFreeScratch = zeroProjOn liPassFreeScratch * liPassCs := by
  unfold liPassCs
  rw [← cswap76Unitary_eq_embed_cswapBlockCircuit, QRegister.embedUnitary_val]
  refine passEmbed_comm_zeroProjOn _ _ ?_ _
  rw [QRegister.image_concat, Finset.disjoint_union_left, QRegister.image_singleton,
    Finset.disjoint_singleton_left]
  exact ⟨fun h ↦ liPass_free_not_router h liSpinW rfl, liPassSys_disj_free⟩

end QC14.RouteA.Select.Pass
