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


Modified 2026 (QC14 route A): generic mux algebra for the pass witness (U7 phase H).
-/
module

public import THC.RouteA.Select.PassCleanCore

/-!
# `PassWitMux`: products, register changes and basis-state action of `muxUnitary`

Generic in the width `n`; no concrete register is unfolded here.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
open QC14.RouteA.Select.CircuitModular.UnsignedGivens
open Operator Matrix
open scoped Matrix

variable {n kC kT : ℕ}

theorem passWit_proj_mul_ne (rC : QRegister kC n) {c d : Fin (2 ^ kC)} (h : c ≠ d) :
    rC.basisOutcomeProjector c * rC.basisOutcomeProjector d = 0 := by
  rw [QRegister.basisOutcomeProjector_eq_diagonal, QRegister.basisOutcomeProjector_eq_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  congr 1
  funext g
  by_cases hc : rC.extractIndex g = c <;> simp [hc, h]

theorem passWit_mux_term (rC : QRegister kC n) (rT : QRegister kT n) (h : rC.DisjointWires rT)
    (c d : Fin (2 ^ kC)) (A B : Matrix (Fin (2 ^ kT)) (Fin (2 ^ kT)) ℂ) :
    rC.basisOutcomeProjector c * rT.embedMatrix A * (rC.basisOutcomeProjector d * rT.embedMatrix B) =
      rC.basisOutcomeProjector c * rC.basisOutcomeProjector d * rT.embedMatrix (A * B) := by
  have hcomm : rC.basisOutcomeProjector d * rT.embedMatrix A =
      rT.embedMatrix A * rC.basisOutcomeProjector d :=
    rC.embedMatrix_comm_of_disjoint rT h (compProj d) A
  rw [QRegister.embedMatrix_mul, Matrix.mul_assoc (rC.basisOutcomeProjector c) (rT.embedMatrix A),
    ← Matrix.mul_assoc (rT.embedMatrix A) (rC.basisOutcomeProjector d), ← hcomm,
    Matrix.mul_assoc (rC.basisOutcomeProjector d) (rT.embedMatrix A),
    ← Matrix.mul_assoc (rC.basisOutcomeProjector c) (rC.basisOutcomeProjector d)]

theorem passWit_mux_mul (rC : QRegister kC n) (rT : QRegister kT n) (h : rC.DisjointWires rT)
    (F G : Fin (2 ^ kC) → Unitary (2 ^ kT)) :
    muxUnitary rC rT h F * muxUnitary rC rT h G = muxUnitary rC rT h (fun c ↦ F c * G c) := by
  apply Subtype.ext
  change (∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F c).1) *
      (∑ d, rC.basisOutcomeProjector d * rT.embedMatrix (G d).1) =
    ∑ c, rC.basisOutcomeProjector c * rT.embedMatrix ((F c).1 * (G c).1)
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single c]
  · rw [passWit_mux_term rC rT h, QRegister.basisOutcomeProjector_mul_self]
  · intro d _ hd
    rw [passWit_mux_term rC rT h, passWit_proj_mul_ne rC (Ne.symm hd), Matrix.zero_mul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

theorem passWit_mux_reg_congr (rC : QRegister kC n) {rT rT' : QRegister kT n} (e : rT = rT')
    (h : rC.DisjointWires rT) (h' : rC.DisjointWires rT') (F : Fin (2 ^ kC) → Unitary (2 ^ kT)) :
    muxUnitary rC rT h F = muxUnitary rC rT' h' F := by
  subst e; rfl

theorem passWit_mux_ctrl_congr {rC rC' : QRegister kC n} (e : rC = rC') (rT : QRegister kT n)
    (h : rC.DisjointWires rT) (h' : rC'.DisjointWires rT) (F : Fin (2 ^ kC) → Unitary (2 ^ kT)) :
    muxUnitary rC rT h F = muxUnitary rC' rT h' F := by
  subst e; rfl

theorem passWit_mux_tgt {m : ℕ} (rC : QRegister kC n) (rT : QRegister kT n) (s : QRegister m kT)
    (h : rC.DisjointWires (rT.compose s)) (h' : rC.DisjointWires rT)
    (F : Fin (2 ^ kC) → Unitary (2 ^ m)) :
    muxUnitary rC (rT.compose s) h F = muxUnitary rC rT h' (fun c ↦ s.embedUnitary (F c)) := by
  apply Subtype.ext
  change ∑ c, rC.basisOutcomeProjector c * (rT.compose s).embedMatrix (F c).1 =
    ∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (s.embedUnitary (F c)).1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [QRegister.embedMatrix_compose, QRegister.embedUnitary_val]

theorem passWit_extract_ket {k : ℕ} (r : QRegister k n) (β : BitAssignment n) :
    r.extractIndex ((basisBits n).symm β) = localIdx r β := by
  apply (basisBits k).injective
  funext i
  rw [r.basisBits_extractIndex]
  simp only [localIdx, basisBits_symm_eq]

theorem passWit_mux_ket (rC : QRegister kC n) (rT : QRegister kT n) (h : rC.DisjointWires rT)
    (F : Fin (2 ^ kC) → Unitary (2 ^ kT)) (β : BitAssignment n) :
    (muxUnitary rC rT h F).1 *ᵥ ket β = rT.embedMatrix (F (localIdx rC β)).1 *ᵥ ket β := by
  refine muxUnitary_mulVec_of_proj rC rT h F _ _ fun g hg ↦ ?_
  change (Pi.single ((basisBits n).symm β) (1 : ℂ) : Fin (2 ^ n) → ℂ) g = 0
  refine Pi.single_eq_of_ne (fun he ↦ hg ?_) _
  rw [he, passWit_extract_ket]

theorem passWit_mux_of_ket (rC : QRegister kC n) (rT : QRegister kT n) (h : rC.DisjointWires rT)
    (F : Fin (2 ^ kC) → Unitary (2 ^ kT)) (A : Operator (2 ^ n))
    (hA : ∀ β, A *ᵥ ket β = rT.embedMatrix (F (localIdx rC β)).1 *ᵥ ket β) :
    A = (muxUnitary rC rT h F).1 :=
  matrix_ext_ket fun β ↦ (hA β).trans (passWit_mux_ket rC rT h F β).symm

theorem passWit_embed_diag_ket {k : ℕ} (r : QRegister k n) (d : Fin (2 ^ k) → ℂ)
    (β : BitAssignment n) :
    r.embedMatrix (Matrix.diagonal d) *ᵥ ket β = d (localIdx r β) • ket β := by
  rw [r.embedMatrix_diagonal]
  change Matrix.diagonal _ *ᵥ Pi.single ((basisBits n).symm β) (1 : ℂ) =
    d (localIdx r β) • Pi.single ((basisBits n).symm β) (1 : ℂ)
  simp only [Matrix.diagonal_mulVec_single, passWit_extract_ket, mul_one]
  funext g
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The diagonal sign unitary `t ↦ (-1)^(e t)`. -/
noncomputable def passWitSignU {k : ℕ} (e : Fin (2 ^ k) → ZMod 2) : Unitary (2 ^ k) :=
  ⟨Matrix.diagonal fun t ↦ (-1 : ℂ) ^ (e t).val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext t
    simp only [Pi.star_apply, star_pow, star_neg, star_one]
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]⟩

theorem passWitSignU_val {k : ℕ} (e : Fin (2 ^ k) → ZMod 2) :
    (passWitSignU e).1 = Matrix.diagonal fun t ↦ (-1 : ℂ) ^ (e t).val := rfl

theorem passWit_embed_sign_ket {k : ℕ} (r : QRegister k n) (e : Fin (2 ^ k) → ZMod 2)
    (β : BitAssignment n) :
    r.embedMatrix (passWitSignU e).1 *ᵥ ket β = (-1 : ℂ) ^ (e (localIdx r β)).val • ket β := by
  rw [passWitSignU_val, passWit_embed_diag_ket]

theorem passWit_localIdx_bit {k : ℕ} (r : QRegister k n) (β : BitAssignment n) (i : Fin k) :
    basisBits k (localIdx r β) i = β (r i) := by
  simp only [localIdx, basisBits_symm_eq]

/-- The embedding of a mux along an outer register is the mux of the composed registers. -/
theorem passWit_embed_mux {m : ℕ} (outer : QRegister m n) (rC : QRegister kC m)
    (rT : QRegister kT m) (h : rC.DisjointWires rT)
    (h' : (outer.compose rC).DisjointWires (outer.compose rT))
    (F : Fin (2 ^ kC) → Unitary (2 ^ kT)) :
    (outer.embedUnitary (muxUnitary rC rT h F)).1 =
      (muxUnitary (outer.compose rC) (outer.compose rT) h' F).1 := by
  rw [QRegister.embedUnitary_val]
  change outer.embedMatrix (∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F c).1) =
    ∑ c, (outer.compose rC).basisOutcomeProjector c * (outer.compose rT).embedMatrix (F c).1
  rw [QRegister.embedMatrix_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [QRegister.embedMatrix_mul]
  simp only [QRegister.basisOutcomeProjector, QRegister.embedMatrix_compose]

end QC14.RouteA.Select.Pass
