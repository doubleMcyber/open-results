/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.SelectRows
public import THC.BlockCircuit

/-!
# `PREPARE; SELECT; PREPARE†` with an abstract block-diagonal SELECT (QC14 milestone B, B5)

Phase one's `blockU_block` and `blockU_herm` (`THC/BlockCircuit.lean`) are stated for the Pauli
SELECT baseline. Here SELECT is any unitary `S` on system (`2N` wires) ++ index (`b` wires) of the
form `Σ_j P_j sys(W_j)`; the top-left block of `A† S A` is then `Σ_j p_j W_j` with
`p_j = |F⁻¹(j)| / 2^g`, and `A† S A` is Hermitian when every `W_j` is. The circuit is phase one's
PREPARE (`prepC`) around the catalytic SELECT program of B4, so the whole block is a `CatKet`
program on the data register with scratch `rAnc ++ rK` and catalyst `rCat`.
-/

@[expose] public section

namespace QC14.BlockLCU

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows
open QC14 (blkA blkS blkSys prepU prepC)
open QuantumComputation.Specs.PrepareImpl (clean_key count_prog mulVec_mul_unitary tblOf)
open scoped Matrix

variable {n : ℕ}

/-- `A† S A` on system (`2N`) ++ index (`b`) ++ garbage (`g`). -/
noncomputable def lcuU (N b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) (S : Unitary (2 ^ (2 * N + b))) :
    Unitary (2 ^ (2 * N + (b + g))) :=
  star ((blkA (2 * N) b g).embedUnitary (prepU b g F)) * (blkS (2 * N) b g).embedUnitary S *
    (blkA (2 * N) b g).embedUnitary (prepU b g F)

/-- The B4 form `Σ_j P_j sys(W_j)`, embedded into the data register, is phase one's form. -/
theorem embed_selectForm (N b g : ℕ) (W : Fin (2 ^ b) → Operator (2 ^ (2 * N))) :
    (blkS (2 * N) b g).embedMatrix
        (∑ j : Fin (2 ^ b), idxProj N b j.val j.2 * (sysReg N b).embedMatrix (W j)) =
      ∑ j : Fin (2 ^ b), ((blkS (2 * N) b g).slice (2 * N) b (by omega)).basisOutcomeProjector j *
        (blkSys (2 * N) b g).embedMatrix (W j) := by
  have hsys : (blkS (2 * N) b g).compose (sysReg N b) = blkSys (2 * N) b g := by
    apply QRegister.ext
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    first
      | (simp [sysReg]; done)
      | (show (0 + (0 + i.val) : ℕ) = 0 + i.val; omega)
  have h1 : ∀ j : Fin (2 ^ b), (blkS (2 * N) b g).embedMatrix (idxProj N b j.val j.2) =
      ((blkS (2 * N) b g).slice (2 * N) b (by omega)).basisOutcomeProjector j := by
    intro j
    show (blkS (2 * N) b g).embedMatrix ((idxReg N b).embedMatrix (compProj ⟨j.val, j.2⟩)) =
      ((blkS (2 * N) b g).slice (2 * N) b (by omega)).embedMatrix (compProj j)
    exact (QRegister.embedMatrix_compose _ _ _).symm
  have h2 : ∀ j : Fin (2 ^ b), (blkS (2 * N) b g).embedMatrix ((sysReg N b).embedMatrix (W j)) =
      (blkSys (2 * N) b g).embedMatrix (W j) := by
    intro j
    rw [← QRegister.embedMatrix_compose, hsys]
  rw [QRegister.embedMatrix_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [QRegister.embedMatrix_mul, h1 j, h2 j]

/-- Top-left block of `A† S A`. -/
theorem lcuU_block (N b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) (S : Unitary (2 ^ (2 * N + b)))
    (W : Fin (2 ^ b) → Operator (2 ^ (2 * N)))
    (hS : S.1 = ∑ j : Fin (2 ^ b), idxProj N b j.val j.2 * (sysReg N b).embedMatrix (W j)) :
    (blkA (2 * N) b g).basisOutcomeProjector 0 * (lcuU N b g F S).1 *
        (blkA (2 * N) b g).basisOutcomeProjector 0 =
      (blkA (2 * N) b g).basisOutcomeProjector 0 *
        (blkSys (2 * N) b g).embedMatrix (∑ j : Fin (2 ^ b),
          ((((univ.filter fun σ ↦ F σ = j).card : ℝ) / 2 ^ g : ℝ) : ℂ) • W j) *
        (blkA (2 * N) b g).basisOutcomeProjector 0 := by
  set P := (blkA (2 * N) b g).basisOutcomeProjector 0 with hP
  set A := (blkA (2 * N) b g).embedMatrix (prepU b g F).1 with hA
  set T : Fin (2 ^ b) → Matrix (Fin (2 ^ (2 * N + (b + g)))) (Fin (2 ^ (2 * N + (b + g)))) ℂ :=
    fun j ↦ (blkSys (2 * N) b g).embedMatrix (W j) with hT
  set D : Fin (2 ^ b) → Matrix (Fin (2 ^ (2 * N + (b + g)))) (Fin (2 ^ (2 * N + (b + g)))) ℂ :=
    fun j ↦ (blkA (2 * N) b g).embedMatrix (Matrix.diagonal fun y : Fin (2 ^ (b + g)) ↦
      if y.val % 2 ^ b = j.val then (1 : ℂ) else 0) with hD
  obtain ⟨p, hp⟩ : ∃ p : Fin (2 ^ b) → ℂ, ∀ j, p j =
      ((((univ.filter fun σ ↦ F σ = j).card : ℝ) / 2 ^ g : ℝ) : ℂ) :=
    ⟨fun j ↦ ((((univ.filter fun σ ↦ F σ = j).card : ℝ) / 2 ^ g : ℝ) : ℂ), fun _ ↦ rfl⟩
  have hdSA : (blkSys (2 * N) b g).DisjointWires (blkA (2 * N) b g) := by
    rw [QRegister.disjoint_iff]
    intro i j h
    have := congrArg Fin.val h
    simp at this
    omega
  have hTA : ∀ j, T j * A = A * T j := fun j ↦
    QRegister.embedMatrix_comm_of_disjoint _ _ hdSA _ _
  have hTP : ∀ j, T j * P = P * T j := fun j ↦
    QRegister.embedMatrix_comm_of_disjoint _ _ hdSA _ _
  have hPP : P * P = P := QRegister.basisOutcomeProjector_mul_self _ 0
  have hUv : (lcuU N b g F S).1 = Aᴴ * (∑ j, D j * T j) * A := by
    have hsel : (blkS (2 * N) b g).embedMatrix S.1 =
        ∑ j : Fin (2 ^ b), ((blkS (2 * N) b g).slice (2 * N) b (by omega)).basisOutcomeProjector j *
          (blkSys (2 * N) b g).embedMatrix (W j) := by
      rw [hS]
      exact embed_selectForm N b g W
    simp only [QC14.idx_diag] at hsel
    unfold lcuU
    show (star ((blkA (2 * N) b g).embedUnitary (prepU b g F))).1 *
      ((blkS (2 * N) b g).embedUnitary S).1 *
      ((blkA (2 * N) b g).embedUnitary (prepU b g F)).1 = _
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, QRegister.embedUnitary_val,
      QRegister.embedUnitary_val (blkS (2 * N) b g), hsel]
  have hcore : ∀ j, P * Aᴴ * D j * A * P = p j • P := by
    intro j
    rw [hp]
    calc P * Aᴴ * D j * A * P
        = (blkA (2 * N) b g).embedMatrix (compProj (0 : Fin (2 ^ (b + g))) * (prepU b g F).1ᴴ *
          Matrix.diagonal (fun y : Fin (2 ^ (b + g)) ↦
            if y.val % 2 ^ b = j.val then (1 : ℂ) else 0) * (prepU b g F).1 * compProj 0) := by
          simp only [QRegister.embedMatrix_mul, QRegister.embedMatrix_conjTranspose] <;> rfl
      _ = ((((univ.filter fun σ ↦ F σ = j).card : ℝ) / 2 ^ g : ℝ) : ℂ) • P := by
          rw [QC14.prep_prob_block, QC14.prepU_prob, QRegister.embedMatrix_smul] <;> rfl
  have key : ∀ j, P * (Aᴴ * (D j * T j) * A) * P = p j • (P * T j) := by
    intro j
    calc P * (Aᴴ * (D j * T j) * A) * P
        = P * Aᴴ * D j * (T j * A) * P := by simp only [Matrix.mul_assoc]
      _ = P * Aᴴ * D j * (A * T j) * P := by rw [hTA j]
      _ = (P * Aᴴ * D j * A) * (T j * P) := by simp only [Matrix.mul_assoc]
      _ = (P * Aᴴ * D j * A) * (P * T j) := by rw [hTP j]
      _ = (P * Aᴴ * D j * A * P) * T j := by simp only [Matrix.mul_assoc]
      _ = p j • (P * T j) := by rw [hcore j, Matrix.smul_mul]
  have hsum_eq : (∑ j : Fin (2 ^ b),
      ((((univ.filter fun σ ↦ F σ = j).card : ℝ) / 2 ^ g : ℝ) : ℂ) • W j) =
      ∑ j : Fin (2 ^ b), p j • W j :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hp]
  have hrhs : P * (blkSys (2 * N) b g).embedMatrix (∑ j : Fin (2 ^ b), p j • W j) * P =
      ∑ j, p j • (P * T j) := by
    simp only [QRegister.embedMatrix_sum, QRegister.embedMatrix_smul, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    show p j • (P * T j * P) = p j • (P * T j)
    rw [Matrix.mul_assoc, hTP j, ← Matrix.mul_assoc, hPP]
  rw [hsum_eq, hrhs, hUv]
  simp only [Finset.mul_sum, Finset.sum_mul, key]

/-- `A† S A` is Hermitian when every block is. -/
theorem lcuU_herm (N b g : ℕ) (F : Fin (2 ^ g) → Fin (2 ^ b)) (S : Unitary (2 ^ (2 * N + b)))
    (W : Fin (2 ^ b) → Operator (2 ^ (2 * N)))
    (hS : S.1 = ∑ j : Fin (2 ^ b), idxProj N b j.val j.2 * (sysReg N b).embedMatrix (W j))
    (hW : ∀ j, (W j)ᴴ = W j) :
    (lcuU N b g F S).1ᴴ = (lcuU N b g F S).1 := by
  have hdis : (sysReg N b).DisjointWires (idxReg N b) :=
    QRegister.block_disjoint_of_le 0 (2 * N) (2 * N) b (by omega) le_rfl (by omega)
  have hPh : ∀ j : Fin (2 ^ b), (idxProj N b j.val j.2)ᴴ = idxProj N b j.val j.2 := fun j ↦ by
    unfold idxProj
    exact QRegister.basisOutcomeProjector_conjTranspose _ _
  have hSh : S.1ᴴ = S.1 := by
    rw [hS, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.conjTranspose_mul, hPh j, ← QRegister.embedMatrix_conjTranspose, hW j]
    unfold idxProj QRegister.basisOutcomeProjector
    exact (QRegister.embedMatrix_comm_of_disjoint _ _ hdis _ _)
  have hSu : star S = S := Subtype.ext (by
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose]; exact hSh)
  have hsS : star ((blkS (2 * N) b g).embedUnitary S) = (blkS (2 * N) b g).embedUnitary S := by
    rw [← QC14.embedUnitary_star', hSu]
  have h : star (lcuU N b g F S) = lcuU N b g F S := by
    unfold lcuU
    rw [star_mul, star_mul, star_star, hsS]
    exact (mul_assoc _ _ _).symm
  have := congrArg Subtype.val h
  rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose] at this

/-! ## PREPARE on clean scratch, ket by ket -/

/-- Exact action of `prepC` on every basis ket with clean scratch. -/
theorem prepC_ket {N b g : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ b)) (rData : QRegister (N + (b + g)) n)
    (rAnc : QRegister (b + g + 1) n) (hd : ∀ i j, rData i ≠ rAnc j) (β : BitAssignment n)
    (h0 : localIdx rAnc β = 0) :
    (prepC F rData rAnc hd).eval.1 *ᵥ ket β =
      (rData.embedUnitary ((blkA N b g).embedUnitary (prepU b g F))).1 *ᵥ ket β := by
  have h0' := QC14.localIdx_slice_zero rAnc 0 (g + 1) (by omega) β h0
  have hdP : (rData.slice N (b + g) le_rfl).DisjointWires (rAnc.slice 0 (g + 1) (by omega)) :=
    QRegister.disjoint_iff.2 (fun i j ↦ hd _ _)
  rw [← QRegister.embedUnitary_compose, prepU, QRegister.embedUnitary_mul]
  unfold prepC
  rw [Circuit.eval_seq, Circuit.eval_onRegister, mulVec_mul_unitary, mulVec_mul_unitary]
  exact clean_key b g _ (rData.slice N (b + g) le_rfl) (rAnc.slice 0 (g + 1) (by omega)) hdP _ β h0'

/-- Exact action of `prepC⁻¹` on every basis ket with clean scratch. -/
theorem prepCinv_ket {N b g : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ b)) (rData : QRegister (N + (b + g)) n)
    (rAnc : QRegister (b + g + 1) n) (hd : ∀ i j, rData i ≠ rAnc j) (β : BitAssignment n)
    (h0 : localIdx rAnc β = 0) :
    (prepC F rData rAnc hd).inverse.eval.1 *ᵥ ket β =
      (rData.embedUnitary (star ((blkA N b g).embedUnitary (prepU b g F)))).1 *ᵥ ket β := by
  have hdD : rData.DisjointWires rAnc := QRegister.disjoint_iff.2 hd
  rw [QC14.embedUnitary_star']
  set Q := rAnc.basisOutcomeProjector 0 with hQ
  set A' : Unitary (2 ^ n) := rData.embedUnitary ((blkA N b g).embedUnitary (prepU b g F)) with hA'
  have hCQ : (prepC F rData rAnc hd).eval.1 * Q = A'.1 * Q :=
    QC14.clean_ext rAnc _ _ (fun β h0 ↦ prepC_ket F rData rAnc hd β h0)
  have hcAi : (star A').1 * Q = Q * (star A').1 := by
    rw [hA', ← QC14.embedUnitary_star']
    exact (CleanSubroutineBridge.embed_comm_proj rData rAnc hdD _).symm
  have hCi : (prepC F rData rAnc hd).inverse.eval.1 * (prepC F rData rAnc hd).eval.1 = 1 := by
    rw [Circuit.eval_inverse]
    exact congrArg Subtype.val (inv_mul_cancel (prepC F rData rAnc hd).eval)
  have hAu : A'.1 * (star A').1 = 1 := by
    have : A' * star A' = 1 := by rw [Unitary.star_eq_inv, mul_inv_cancel A']
    exact congrArg Subtype.val this
  have hInv : (prepC F rData rAnc hd).inverse.eval.1 * Q = (star A').1 * Q :=
    QC14.inv_clean hCQ hcAi.symm hAu hCi
  have hQk : Q *ᵥ ket β = ket β := by
    rw [hQ, basisOutcomeProjector_mulVec_ket]
    exact if_pos h0
  have h1 := congrArg (fun M ↦ M *ᵥ ket β) hInv
  simp only [← Matrix.mulVec_mulVec, hQk] at h1
  exact h1

/-! ## Scratch sub-registers -/

private theorem concat_sub2 {b g beth : ℕ} (rAnc : QRegister (b + g + 1) n)
    (rK : QRegister (2 * beth) n) (hb : 0 + (b + 1) ≤ b + g + 1) (hAK : rAnc.DisjointWires rK)
    (hAK' : (rAnc.slice 0 (b + 1) hb).DisjointWires rK) (i : Fin (b + 1 + 2 * beth)) :
    ∃ i' : Fin (b + g + 1 + 2 * beth),
      ((rAnc.slice 0 (b + 1) hb).concat rK hAK') i = (rAnc.concat rK hAK) i' := by
  induction i using Fin.addCases with
  | left i2 =>
    refine ⟨Fin.castAdd (2 * beth) ⟨i2.val, by omega⟩, ?_⟩
    simp only [QRegister.concat_apply_left]
    first
      | done
      | (simp [QRegister.slice_apply]; done)
      | (rw [QRegister.slice_apply]; congr 1; exact Fin.ext (Nat.zero_add _))
  | right i2 =>
    refine ⟨Fin.natAdd (b + g + 1) i2, ?_⟩
    simp only [QRegister.concat_apply_right]

private theorem concat_sub3 {b g beth : ℕ} (rAnc : QRegister (b + g + 1) n)
    (rK : QRegister (2 * beth) n) (rCat : QRegister beth n) (hb : 0 + (b + 1) ≤ b + g + 1)
    (hAK : rAnc.DisjointWires rK) (hAK' : (rAnc.slice 0 (b + 1) hb).DisjointWires rK)
    (hsc : (rAnc.concat rK hAK).DisjointWires rCat)
    (hsc' : ((rAnc.slice 0 (b + 1) hb).concat rK hAK').DisjointWires rCat)
    (i : Fin (b + 1 + 2 * beth + beth)) :
    ∃ i' : Fin (b + g + 1 + 2 * beth + beth),
      (((rAnc.slice 0 (b + 1) hb).concat rK hAK').concat rCat hsc') i =
        ((rAnc.concat rK hAK).concat rCat hsc) i' := by
  induction i using Fin.addCases with
  | left i1 =>
    obtain ⟨i1', h⟩ := concat_sub2 rAnc rK hb hAK hAK' i1
    exact ⟨Fin.castAdd beth i1', by simp only [QRegister.concat_apply_left]; exact h⟩
  | right i1 =>
    exact ⟨Fin.natAdd (b + g + 1 + 2 * beth) i1, by simp only [QRegister.concat_apply_right]⟩

/-! ## The program -/

/-- `PREPARE; SELECT; PREPARE†`; SELECT targets system ++ index and uses the first `b + 1`
scratch wires as its chain. -/
noncomputable def lcuProgram {Var : Type} (v : Var) (beth : ℕ) {N b g : ℕ}
    (F : Fin (2 ^ g) → Fin (2 ^ b)) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (rData : QRegister (2 * N + (b + g)) n) (rAnc : QRegister (b + g + 1) n)
    (rK : QRegister (2 * beth) n) (rCat : QRegister beth n) (hd : ∀ i j, rData i ≠ rAnc j)
    (hcD : rCat.DisjointWires rData) : DynamicCircuit Var n :=
  .seq (.circuit (prepC F rData rAnc hd))
    (.seq (selectProgram v beth k s (rData.compose (blkS (2 * N) b g)) (rAnc.slice 0 (b + 1) (by omega))
        rK rCat (fun i j ↦ hd _ _) (hcD.compose_right _))
      (.circuit (prepC F rData rAnc hd).inverse))

theorem lcu_catKet {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N b g : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ b)) (k : Fin N → Fin N → ℤ)
    (s : Fin N → Bool) (h2N : 2 * N ≤ 2 ^ b) (rData : QRegister (2 * N + (b + g)) n)
    (rAnc : QRegister (b + g + 1) n) (rK : QRegister (2 * beth) n) (rCat : QRegister beth n)
    (hd : ∀ i j, rData i ≠ rAnc j) (hcD : rCat.DisjointWires rData)
    (hAK : rAnc.DisjointWires rK) (hsc : (rAnc.concat rK hAK).DisjointWires rCat)
    (hdisj : rData.DisjointWires ((rAnc.concat rK hAK).concat rCat hsc)) :
    ∃ S : Unitary (2 ^ (2 * N + b)),
      S.1 = selectOp N b beth k s h2N ∧
      CatKet rData (rAnc.concat rK hAK) rCat hsc
        (lcuProgram v beth F k s rData rAnc rK rCat hd hcD).compile (lcuU N b g F S) := by
  have hb : 0 + (b + 1) ≤ b + g + 1 := by omega
  have hAK' : (rAnc.slice 0 (b + 1) hb).DisjointWires rK := hAK.compose_left _
  have hsc' : ((rAnc.slice 0 (b + 1) hb).concat rK hAK').DisjointWires rCat := by
    rw [QRegister.disjoint_iff]
    intro i j h
    obtain ⟨i', hi'⟩ := concat_sub2 rAnc rK hb hAK hAK' i
    exact (QRegister.disjoint_iff.1 hsc i' j) (hi'.symm.trans h)
  have hdisj' : (rData.compose (blkS (2 * N) b g)).DisjointWires
      (((rAnc.slice 0 (b + 1) hb).concat rK hAK').concat rCat hsc') := by
    rw [QRegister.disjoint_iff]
    intro i j h
    obtain ⟨j', hj'⟩ := concat_sub3 rAnc rK rCat hb hAK hAK' hsc hsc' j
    exact (QRegister.disjoint_iff.1 hdisj (blkS (2 * N) b g i) j') (h.trans hj')
  obtain ⟨S, hSval, hSel⟩ := select_catKet v beth k s h2N (rData.compose (blkS (2 * N) b g))
    (rAnc.slice 0 (b + 1) hb) rK rCat (fun i j ↦ hd _ _) (hcD.compose_right _) hAK' hsc' hdisj'
  have hSel2 := CatKet.compose (blkS (2 * N) b g) hSel
  have hsub : ∀ β : BitAssignment n,
      localIdx ((rAnc.concat rK hAK).concat rCat hsc) β = 0 →
      localIdx (((rAnc.slice 0 (b + 1) hb).concat rK hAK').concat rCat hsc') β = 0 := by
    intro β h0
    apply localIdx_eq_zero_of_forall
    intro i
    obtain ⟨i', hi'⟩ := concat_sub3 rAnc rK rCat hb hAK hAK' hsc hsc' i
    rw [hi']
    exact eq_zero_of_localIdx_eq_zero _ β h0 i'
  have hSel3 := catKet_mono_scratch hsub hSel2
  have hPrep := catKet_circuit_ket (Var := Var) rData (rAnc.concat rK hAK) rCat hsc
    (prepC F rData rAnc hd) ((blkA (2 * N) b g).embedUnitary (prepU b g F))
    (fun β h0 ↦ prepC_ket F rData rAnc hd β (localIdx_concat_zero rAnc rK hAK β h0).1)
  have hInvK := catKet_circuit_ket (Var := Var) rData (rAnc.concat rK hAK) rCat hsc
    (prepC F rData rAnc hd).inverse (star ((blkA (2 * N) b g).embedUnitary (prepU b g F)))
    (fun β h0 ↦ prepCinv_ket F rData rAnc hd β (localIdx_concat_zero rAnc rK hAK β h0).1)
  refine ⟨S, hSval, ?_⟩
  unfold lcuU
  simp only [lcuProgram, DynamicCircuit.compile_seq]
  exact CatKet.seq hdisj hPrep (CatKet.seq hdisj hSel3 hInvK)

theorem lcu_count {Var : Type} (v : Var) (beth : ℕ) {N b g : ℕ}
    (F : Fin (2 ^ g) → Fin (2 ^ b)) (k : Fin N → Fin N → ℤ) (s : Fin N → Bool)
    (rData : QRegister (2 * N + (b + g)) n) (rAnc : QRegister (b + g + 1) n)
    (rK : QRegister (2 * beth) n) (rCat : QRegister beth n) (hd : ∀ i j, rData i ≠ rAnc j)
    (hcD : rCat.DisjointWires rData) :
    (lcuProgram v beth F k s rData rAnc rK rCat hd hcD).count PrimitiveGate.TOFF = 0 ∧
      (lcuProgram v beth F k s rData rAnc rK rCat hd hcD).count PrimitiveGate.T ≤
        2 * (8 * g * 2 ^ g) + 2 * N * (16 * (N - 1) * (beth - 1) + 8 * b) := by
  have hp : (prepC F rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
      (prepC F rData rAnc hd).count PrimitiveGate.T ≤ 8 * g * 2 ^ g :=
    count_prog b g (tblOf b g F) (rData.slice (2 * N) (b + g) le_rfl)
      (rAnc.slice 0 (g + 1) (by omega)) (fun i j ↦ hd _ _)
  have hs := select_count v beth k s (rData.compose (blkS (2 * N) b g))
    (rAnc.slice 0 (b + 1) (by omega)) rK rCat (fun i j ↦ hd _ _) (hcD.compose_right _)
  have hiT : ∀ c : Circuit n, c.inverse.count PrimitiveGate.T = c.count PrimitiveGate.T :=
    fun c ↦ Circuit.count_inverse_of_ne _ (by simp) (by simp) c
  have hiO : ∀ c : Circuit n, c.inverse.count PrimitiveGate.TOFF = c.count PrimitiveGate.TOFF :=
    fun c ↦ Circuit.count_inverse_of_ne _ (by simp) (by simp) c
  simp only [lcuProgram, DynamicCircuit.count, hiT, hiO]
  omega


end QC14.BlockLCU
