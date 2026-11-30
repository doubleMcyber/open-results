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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, SumOfSquares.lean, for liDfthc.
-/
module

public import THC.RouteA.Engine.FermionPerm
public import THC.RouteA.LiSosTables

/-!
# Li sum-of-squares, part 2: generic operator and norm lemmas

DeepMind's table-free lemmas, with `(29, 30, 15360)` replaced by `(57, 58, 14848)` in the fragment LCU
lemmas and `(58, 9, 14)` by `(76, 15, 19)` in the two global SOS lemmas.
-/

@[expose] public section

namespace QC14.RouteA

open QuantumComputation.Specs

open Operator Matrix
open scoped Matrix

theorem sum_smul_mul_sum_smul {ι : Type*} [Fintype ι] {d : ℕ}
    (u : ι → ℝ) (A B : ι → Operator d) :
    (∑ p : ι, (u p : ℂ) • A p) * (∑ q : ι, (u q : ℂ) • B q) =
      ∑ p : ι, ∑ q : ι, ((u p * u q : ℝ) : ℂ) • (A p * B q) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [smul_mul_smul_comm, Complex.ofReal_mul]

theorem abstract_lcu_contraction {d : ℕ}
    (nOp : Fin 57 → Fin 2 → Operator d) (m : Fin 58 → ℝ) (S : ℝ) :
    let w : Fin 58 → ℝ := fun b ↦ m b * S / 14848
    let W : ℝ := w 57 - ∑ b : Fin 57, w b.castSucc
    let R : Fin 57 → Fin 2 → Operator d := fun b σ ↦ 1 - (2 : ℂ) • nOp b σ
    let A : Operator d := ((14848 : ℂ)⁻¹) •
      ((m 57 : ℂ) • (1 : Operator d) -
        ∑ b : Fin 57, ∑ σ : Fin 2, ((m b.castSucc : ℂ) / 2) • R b σ)
    (W : ℂ) • (1 : Operator d) +
      ∑ b : Fin 57, (w b.castSucc : ℂ) • (nOp b 0 + nOp b 1) = (S : ℂ) • A := by
  intro w W R A
  have hn (b : Fin 57) :
      nOp b 0 + nOp b 1 = (1 : Operator d) - ∑ σ : Fin 2, (2 : ℂ)⁻¹ • R b σ := by
    rw [Fin.sum_univ_two]
    simp only [R]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  simp only [hn, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
  have hwW :
      (W : ℂ) + ∑ b : Fin 57, (w b.castSucc : ℂ) =
        (S : ℂ) * ((14848 : ℂ)⁻¹ * (m 57 : ℂ)) := by
    simp only [W, w, Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have hsum :
      (∑ b : Fin 57, (w b.castSucc : ℂ) • ∑ σ : Fin 2, (2 : ℂ)⁻¹ • R b σ) =
        (S : ℂ) • ((14848 : ℂ)⁻¹ •
          ∑ b : Fin 57, ∑ σ : Fin 2, ((m b.castSucc : ℂ) / 2) • R b σ) := by
    simp only [Finset.smul_sum, smul_smul, w, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    congr 1
    ring
  calc (W : ℂ) • (1 : Operator d) +
          ((∑ b : Fin 57, (w b.castSucc : ℂ)) • (1 : Operator d) -
            ∑ b : Fin 57, (w b.castSucc : ℂ) • ∑ σ : Fin 2, (2 : ℂ)⁻¹ • R b σ)
      = ((W : ℂ) + ∑ b : Fin 57, (w b.castSucc : ℂ)) • (1 : Operator d) -
          ∑ b : Fin 57, (w b.castSucc : ℂ) • ∑ σ : Fin 2, (2 : ℂ)⁻¹ • R b σ := by
        rw [← add_sub_assoc, ← add_smul]
    _ = (S : ℂ) • A := by
        rw [hwW, hsum]
        simp only [A, smul_sub, smul_smul]

theorem abstract_oneBody_sos_term {d : ℕ}
    (Nop : Operator d) (hH : Nopᴴ = Nop) (hIdem : Nop * Nop = Nop) (t : ℝ) :
    let s : ℝ := if t < 0 then -1 else 1
    let R : Operator d := 1 - (2 : ℂ) • Nop
    let P : Operator d := (2 : ℂ)⁻¹ • (1 - (s : ℂ) • R)
    ((|t| : ℝ) : ℂ) • (Pᴴ * P) =
      (t : ℂ) • Nop - ((if t < 0 then t else 0 : ℝ) : ℂ) • (1 : Operator d) := by
  intro s R P
  by_cases ht : t < 0
  · have hs : s = -1 := by simp only [s, ht, ↓reduceIte]
    have hP : P = 1 - Nop := by
      simp only [P, R, hs, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul,
        sub_neg_eq_add]
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hPh : Pᴴ = 1 - Nop := by rw [hP, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hH]
    have hPP : (1 - Nop) * (1 - Nop) = 1 - Nop := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hIdem]
      abel
    simp only [ht, ↓reduceIte]
    rw [abs_of_neg ht, hPh, hP, hPP, Complex.ofReal_neg, neg_smul, smul_sub, neg_sub]
  · have hnn : 0 ≤ t := not_lt.mp ht
    have hs : s = 1 := by simp only [s, ht, ↓reduceIte]
    have hP : P = Nop := by
      simp only [P, R, hs, Complex.ofReal_one, one_smul, sub_sub_cancel, smul_smul]
      norm_num
    simp only [ht, ↓reduceIte]
    rw [abs_of_nonneg hnn, hP, hH, hIdem, Complex.ofReal_zero, zero_smul, sub_zero]

theorem abstract_fragment_square_identity {d : ℕ}
    (K A : Operator d) (hA : Aᴴ = A) (W S : ℝ)
    (hL : (W : ℂ) • (1 : Operator d) + K = (S : ℂ) • A) :
    (W : ℂ) • K + (2 : ℂ)⁻¹ • (K * K) + ((2⁻¹ * W ^ 2 : ℝ) : ℂ) • (1 : Operator d) =
      ((2⁻¹ * S ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
  have hsq : ((W : ℂ) • (1 : Operator d) + K) * ((W : ℂ) • (1 : Operator d) + K) =
      ((W ^ 2 : ℝ) : ℂ) • (1 : Operator d) + ((2 * W : ℝ) : ℂ) • K + K * K := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Complex.ofReal_pow, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hSA : ((S : ℂ) • A) * ((S : ℂ) • A) = ((S ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [hA, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_pow, sq]
  have heq : ((W ^ 2 : ℝ) : ℂ) • (1 : Operator d) + ((2 * W : ℝ) : ℂ) • K + K * K =
      ((S ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [← hsq, hL, hSA]
  have hmul := congrArg (fun M : Operator d ↦ (2 : ℂ)⁻¹ • M) heq
  have hrhs : ((2⁻¹ * S ^ 2 : ℝ) : ℂ) • (Aᴴ * A) =
      (2 : ℂ)⁻¹ • ((S ^ 2 : ℝ) : ℂ) • (Aᴴ * A) := by
    rw [smul_smul]
    push_cast
    rfl
  rw [hrhs, ← hmul]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv, Complex.ofReal_ofNat, Complex.ofReal_pow]
  ring

theorem fin2_add_mul_add {d : ℕ} (B C : Fin 2 → Operator d) :
    (B 0 + B 1) * (C 0 + C 1) = ∑ σ : Fin 2, ∑ τ : Fin 2, B σ * C τ := by
  simp only [Fin.sum_univ_two, Matrix.add_mul, Matrix.mul_add]
  abel

theorem sum4_swap {I J K L M : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
    [AddCommMonoid M] (f : I → J → K → L → M) :
    (∑ i : I, ∑ j : J, ∑ k : K, ∑ l : L, f i j k l) =
      ∑ k : K, ∑ l : L, ∑ i : I, ∑ j : J, f i j k l := by
  have h1 (i : I) : (∑ j : J, ∑ k : K, ∑ l : L, f i j k l) =
      ∑ k : K, ∑ j : J, ∑ l : L, f i j k l := Finset.sum_comm
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2 (i : I) : (∑ j : J, ∑ l : L, f i j k l) =
      ∑ l : L, ∑ j : J, f i j k l := Finset.sum_comm
  simp only [h2]
  exact Finset.sum_comm

theorem sum6_swap {A B C D E F M : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F]
    [AddCommMonoid M] (g : A → B → C → D → E → F → M) :
    (∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, ∑ e : E, ∑ f : F, g a b c d e f) =
      ∑ e : E, ∑ f : F, ∑ a : A, ∑ b : B, ∑ c : C, ∑ d : D, g a b c d e f := by
  have h1 (a : A) (b : B) :
      (∑ c : C, ∑ d : D, ∑ e : E, ∑ f : F, g a b c d e f) =
        ∑ e : E, ∑ f : F, ∑ c : C, ∑ d : D, g a b c d e f :=
    sum4_swap _
  simp only [h1]
  exact sum4_swap _

theorem smul_add_sub_two_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (t c : ℂ) (N0 N1 one : M) :
    t • (N0 + N1) - ((2 : ℂ) * c) • one = (t • N0 - c • one) + (t • N1 - c • one) := by
  rw [smul_add, two_mul, add_smul]
  abel

theorem add_three_sub_sub {M : Type*} [AddCommGroup M] (H1 F1 H2 E1 E2 : M) :
    (H1 + F1) + H2 - (E1 - E2) = (H1 - E1) + (F1 + H2 + E2) := by
  abel

/-! ## Section 5: Rayleigh Quotient & Eigenvalue Spectrum Bounds -/

theorem weighted_sq_sum_le {ι : Type*} (s : Finset ι) (p x : ι → ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    (∑ i ∈ s, p i * x i) ^ 2 ≤ (∑ j ∈ s, p j) * (∑ i ∈ s, p i * x i ^ 2) := by
  have hlagrange :
      2 * ((∑ j ∈ s, p j) * (∑ i ∈ s, p i * x i ^ 2) - (∑ i ∈ s, p i * x i) ^ 2) =
        ∑ j ∈ s, ∑ i ∈ s, p j * p i * (x j - x i) ^ 2 := by
    have hterm (j i : ι) :
        p j * p i * (x j - x i) ^ 2 =
          p j * (p i * x i ^ 2) + (p j * x j ^ 2) * p i - 2 * ((p j * x j) * (p i * x i)) := by
      ring
    simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul]
    ring
  have hnn : 0 ≤ ∑ j ∈ s, ∑ i ∈ s, p j * p i * (x j - x i) ^ 2 :=
    Finset.sum_nonneg fun j hj ↦ Finset.sum_nonneg fun i hi ↦
      mul_nonneg (mul_nonneg (hp j hj) (hp i hi)) (sq_nonneg _)
  linarith

theorem complex_normSq_weighted_sum_le {ι : Type*} (s : Finset ι) (p : ι → ℝ) (z : ι → ℂ)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    Complex.normSq (∑ i ∈ s, (p i : ℂ) * z i) ≤
      (∑ j ∈ s, p j) * (∑ i ∈ s, p i * Complex.normSq (z i)) := by
  have hre : (∑ i ∈ s, (p i : ℂ) * z i).re = ∑ i ∈ s, p i * (z i).re := by
    simp [Complex.re_sum]
  have him : (∑ i ∈ s, (p i : ℂ) * z i).im = ∑ i ∈ s, p i * (z i).im := by
    simp [Complex.im_sum]
  have h1 := weighted_sq_sum_le s p (fun i ↦ (z i).re) hp
  have h2 := weighted_sq_sum_le s p (fun i ↦ (z i).im) hp
  have hns (w : ℂ) : Complex.normSq w = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.normSq_apply]
    ring
  rw [hns, hre, him]
  calc (∑ i ∈ s, p i * (z i).re) ^ 2 + (∑ i ∈ s, p i * (z i).im) ^ 2
      ≤ (∑ j ∈ s, p j) * (∑ i ∈ s, p i * (z i).re ^ 2) +
          (∑ j ∈ s, p j) * (∑ i ∈ s, p i * (z i).im ^ 2) := add_le_add h1 h2
    _ = (∑ j ∈ s, p j) * (∑ i ∈ s, p i * Complex.normSq (z i)) := by
        simp only [hns, mul_add, Finset.sum_add_distrib]

theorem dotProduct_star_self_re {d : ℕ} (v : Fin d → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i, Complex.normSq (v i) := by
  simp [dotProduct, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum]

theorem dotProduct_star_conjTranspose_mul_self_re {d : ℕ} (M : Operator d)
    (ψ : Fin d → ℂ) :
    (star ψ ⬝ᵥ ((Mᴴ * M) *ᵥ ψ)).re = ∑ i, Complex.normSq ((M *ᵥ ψ) i) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec,
    dotProduct_star_self_re]

theorem sum_normSq_isometry_mulVec {d : ℕ} (U : Operator d) (hU : Uᴴ * U = 1)
    (ψ : Fin d → ℂ) :
    ∑ i, Complex.normSq ((U *ᵥ ψ) i) = ∑ i, Complex.normSq (ψ i) := by
  rw [← dotProduct_star_conjTranspose_mul_self_re, hU, Matrix.one_mulVec, dotProduct_star_self_re]

theorem smul_mulVec_eq {d : ℕ} (a : ℂ) (M : Operator d) (ψ : Fin d → ℂ) :
    (a • M) *ᵥ ψ = a • (M *ᵥ ψ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
    mul_assoc, Finset.mul_sum]

theorem sum_mulVec_eq {ι : Type*} {d : ℕ} (s : Finset ι) (M : ι → Operator d)
    (ψ : Fin d → ℂ) :
    (∑ k ∈ s, M k) *ᵥ ψ = ∑ k ∈ s, (M k *ᵥ ψ) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

theorem normSq_half_add_le (z₀ z₁ : ℂ) :
    Complex.normSq ((z₀ + z₁) / 2) ≤ (Complex.normSq z₀ + Complex.normSq z₁) / 2 := by
  have hdiv : (z₀ + z₁) / 2 = ((2⁻¹ : ℝ) : ℂ) * (z₀ + z₁) := by
    push_cast
    ring
  rw [hdiv, map_mul, Complex.normSq_ofReal, Complex.normSq_apply (z₀ + z₁),
    Complex.normSq_apply z₀, Complex.normSq_apply z₁, Complex.add_re, Complex.add_im]
  have hre : 0 ≤ (z₀.re - z₁.re) ^ 2 := sq_nonneg _
  have him : 0 ≤ (z₀.im - z₁.im) ^ 2 := sq_nonneg _
  linarith

theorem sum_normSq_lcu_vec_le {ι : Type*} {d : ℕ} (s : Finset ι)
    (c : ι → ℝ) (w : ι → Fin d → ℂ) (S : ℝ) (hS : 0 ≤ S)
    (hw : ∀ i ∈ s, ∑ x, Complex.normSq (w i x) ≤ S)
    (hl1 : ∑ i ∈ s, |c i| ≤ 1) :
    ∑ x : Fin d, Complex.normSq (∑ i ∈ s, (c i : ℂ) * w i x) ≤ S := by
  let p : ι → ℝ := fun i ↦ |c i|
  let z : ι → Fin d → ℂ := fun i x ↦ (if 0 ≤ c i then (1 : ℂ) else -1) * w i x
  have hcz (i : ι) (x : Fin d) : (c i : ℂ) * w i x = (p i : ℂ) * z i x := by
    simp only [p, z, ← mul_assoc]
    by_cases h : 0 ≤ c i
    · simp only [h, ↓reduceIte, abs_of_nonneg h, mul_one]
    · have hn : c i < 0 := not_le.mp h
      simp only [h, ↓reduceIte, abs_of_neg hn, Complex.ofReal_neg, mul_neg, mul_one, neg_neg]
  have hznorm (i : ι) (x : Fin d) : Complex.normSq (z i x) = Complex.normSq (w i x) := by
    simp only [z, map_mul]
    split_ifs <;> simp only [Complex.normSq_neg, map_one, one_mul]
  have hp : ∀ i ∈ s, 0 ≤ p i := fun i _ ↦ abs_nonneg (c i)
  have hpt (x : Fin d) :
      Complex.normSq (∑ i ∈ s, (c i : ℂ) * w i x) ≤
        (∑ j ∈ s, p j) * (∑ i ∈ s, p i * Complex.normSq (w i x)) := by
    simp only [hcz]
    simpa only [hznorm] using complex_normSq_weighted_sum_le s p (fun i ↦ z i x) hp
  calc ∑ x : Fin d, Complex.normSq (∑ i ∈ s, (c i : ℂ) * w i x)
      ≤ ∑ x : Fin d, (∑ j ∈ s, p j) * (∑ i ∈ s, p i * Complex.normSq (w i x)) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = (∑ j ∈ s, p j) * ∑ i ∈ s, p i * (∑ x, Complex.normSq (w i x)) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [← Finset.mul_sum]
    _ ≤ (∑ j ∈ s, p j) * ∑ i ∈ s, p i * S := by
        refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg hp)
        exact Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hw i hi) (hp i hi)
    _ = (∑ j ∈ s, p j) ^ 2 * S := by
        rw [← Finset.sum_mul, sq, mul_assoc]
    _ ≤ 1 * S := by
        refine mul_le_mul_of_nonneg_right ?_ hS
        have hsum_nn : 0 ≤ ∑ j ∈ s, p j := Finset.sum_nonneg hp
        nlinarith [hl1]
    _ = S := one_mul S

theorem abstract_oneBodyProjector_normSq_le {d : ℕ} (R : Operator d)
    (hR_conj : Rᴴ = R) (hR_mul : R * R = 1) (s : ℝ) (hs : s ^ 2 = 1)
    (ψ : Fin d → ℂ) :
    let P : Operator d := (2 : ℂ)⁻¹ • (1 - (s : ℂ) • R)
    ∑ i, Complex.normSq ((P *ᵥ ψ) i) ≤ ∑ i, Complex.normSq (ψ i) := by
  intro P
  have hR_iso : Rᴴ * R = 1 := by rw [hR_conj, hR_mul]
  have hpt (x : Fin d) :
      Complex.normSq ((P *ᵥ ψ) x) ≤
        (Complex.normSq (ψ x) + Complex.normSq ((R *ᵥ ψ) x)) / 2 := by
    have hpx : (P *ᵥ ψ) x = (ψ x + (-(s : ℂ) * (R *ᵥ ψ) x)) / 2 := by
      simp only [P, smul_mulVec_eq, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.smul_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
    rw [hpx]
    have h1 := normSq_half_add_le (ψ x) (-(s : ℂ) * (R *ᵥ ψ) x)
    have hns : Complex.normSq (-(s : ℂ) * (R *ᵥ ψ) x) = Complex.normSq ((R *ᵥ ψ) x) := by
      rw [map_mul, Complex.normSq_neg, Complex.normSq_ofReal, ← sq, hs, one_mul]
    rw [hns] at h1
    exact h1
  calc ∑ x, Complex.normSq ((P *ᵥ ψ) x)
      ≤ ∑ x, (Complex.normSq (ψ x) + Complex.normSq ((R *ᵥ ψ) x)) / 2 :=
        Finset.sum_le_sum fun x _ ↦ hpt x
    _ = ((∑ x, Complex.normSq (ψ x)) + ∑ x, Complex.normSq ((R *ᵥ ψ) x)) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ = ∑ x, Complex.normSq (ψ x) := by
        rw [sum_normSq_isometry_mulVec R hR_iso ψ]
        ring

theorem abstract_fragmentLCU_normSq_le {d : ℕ}
    (R : Fin 57 → Fin 2 → Operator d)
    (hR_conj : ∀ b σ, (R b σ)ᴴ = R b σ)
    (hR_mul : ∀ b σ, R b σ * R b σ = 1)
    (m : Fin 58 → ℤ) (hm : ∑ b : Fin 58, (m b).natAbs = 14848)
    (ψ : Fin d → ℂ) :
    let A : Operator d := ((14848 : ℂ)⁻¹) •
      ((m 57 : ℂ) • (1 : Operator d) -
        ∑ b : Fin 57, ∑ σ : Fin 2, ((m b.castSucc : ℂ) / 2) • R b σ)
    ∑ i, Complex.normSq ((A *ᵥ ψ) i) ≤ ∑ i, Complex.normSq (ψ i) := by
  intro A
  let S : ℝ := ∑ x, Complex.normSq (ψ x)
  have hS : 0 ≤ S := Finset.sum_nonneg fun x _ ↦ Complex.normSq_nonneg (ψ x)
  let c : Fin 58 → ℝ := fun b ↦ (m b : ℝ) / 14848
  let w : Fin 58 → Fin d → ℂ := fun b x ↦
    if h : b.val < 57 then
      -(((R ⟨b.val, h⟩ 0 *ᵥ ψ) x + (R ⟨b.val, h⟩ 1 *ᵥ ψ) x) / 2)
    else
      ψ x
  have hAx (x : Fin d) : (A *ᵥ ψ) x = ∑ b : Fin 58, (c b : ℂ) * w b x := by
    rw [Fin.sum_univ_castSucc]
    have h57_lt : ¬ (57 : Fin 58).val < 57 := by decide
    have hlast_eq : (Fin.last 57 : Fin 58) = 57 := rfl
    have hlast : (c (Fin.last 57) : ℂ) * w (Fin.last 57) x =
        (14848 : ℂ)⁻¹ * ((m 57 : ℂ) * ψ x) := by
      simp only [w, c, hlast_eq, h57_lt, ↓reduceDIte]
      push_cast
      ring
    have hb (b : Fin 57) :
        (c b.castSucc : ℂ) * w b.castSucc x =
          -((14848 : ℂ)⁻¹ *
            (((m b.castSucc : ℂ) / 2) * (R b 0 *ᵥ ψ) x +
              ((m b.castSucc : ℂ) / 2) * (R b 1 *ᵥ ψ) x)) := by
      have hblt : b.castSucc.val < 57 := b.isLt
      have hbeq : (⟨b.castSucc.val, hblt⟩ : Fin 57) = b := Fin.ext rfl
      simp only [w, hblt, ↓reduceDIte, hbeq, c]
      push_cast
      ring
    simp only [A, smul_mulVec_eq, Matrix.sub_mulVec, Matrix.one_mulVec, sum_mulVec_eq,
      Fin.sum_univ_two, Matrix.add_mulVec, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
      Pi.add_apply, smul_eq_mul, hlast, hb, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  have hw : ∀ b ∈ (Finset.univ : Finset (Fin 58)), ∑ x, Complex.normSq (w b x) ≤ S := by
    intro b _
    by_cases h : b.val < 57
    · simp only [w, h, ↓reduceDIte, Complex.normSq_neg]
      let b' : Fin 57 := ⟨b.val, h⟩
      have hiso0 : (R b' 0)ᴴ * R b' 0 = 1 := by rw [hR_conj, hR_mul]
      have hiso1 : (R b' 1)ᴴ * R b' 1 = 1 := by rw [hR_conj, hR_mul]
      calc ∑ x, Complex.normSq (((R b' 0 *ᵥ ψ) x + (R b' 1 *ᵥ ψ) x) / 2)
          ≤ ∑ x, (Complex.normSq ((R b' 0 *ᵥ ψ) x) + Complex.normSq ((R b' 1 *ᵥ ψ) x)) / 2 :=
            Finset.sum_le_sum fun x _ ↦ normSq_half_add_le _ _
        _ = ((∑ x, Complex.normSq ((R b' 0 *ᵥ ψ) x)) +
              ∑ x, Complex.normSq ((R b' 1 *ᵥ ψ) x)) / 2 := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
        _ = S := by
            rw [sum_normSq_isometry_mulVec (R b' 0) hiso0 ψ,
              sum_normSq_isometry_mulVec (R b' 1) hiso1 ψ]
            dsimp only [S]
            ring
    · simp only [w, h, ↓reduceDIte]
      exact le_rfl
  have hl1 : ∑ b : Fin 58, |c b| ≤ 1 := by
    have hcb (b : Fin 58) : |c b| = ((m b).natAbs : ℝ) / 14848 := by
      simp only [c, abs_div, ← natAbs_cast_real]
      norm_num
    simp only [hcb, ← Finset.sum_div, ← Nat.cast_sum, hm]
    norm_num
  simp only [hAx]
  exact sum_normSq_lcu_vec_le Finset.univ c w S hS hw hl1

theorem abstract_sos_conjTranspose {d : ℕ} (H : Operator d) (E₀ : ℝ)
    (w₁ : Fin 76 → Fin 2 → ℝ) (P : Fin 76 → Fin 2 → Operator d)
    (w₂ : Fin 15 → Fin 19 → ℝ) (A : Fin 15 → Fin 19 → Operator d)
    (hSOS : H - (E₀ : ℂ) • 1 =
      (∑ ℓ : Fin 76, ∑ σ : Fin 2, (w₁ ℓ σ : ℂ) • ((P ℓ σ)ᴴ * P ℓ σ)) +
      (∑ r : Fin 15, ∑ c : Fin 19, (w₂ r c : ℂ) • ((A r c)ᴴ * A r c))) :
    Hᴴ = H := by
  have heq : H = (E₀ : ℂ) • 1 +
      ((∑ ℓ : Fin 76, ∑ σ : Fin 2, (w₁ ℓ σ : ℂ) • ((P ℓ σ)ᴴ * P ℓ σ)) +
      (∑ r : Fin 15, ∑ c : Fin 19, (w₂ r c : ℂ) • ((A r c)ᴴ * A r c))) := by
    rw [← hSOS, add_sub_cancel]
  rw [heq]
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Complex.star_def, Complex.conj_ofReal]

theorem abstract_sos_quadratic_diff {d : ℕ} (H : Operator d) (E₀ : ℝ)
    (w₁ : Fin 76 → Fin 2 → ℝ) (P : Fin 76 → Fin 2 → Operator d)
    (w₂ : Fin 15 → Fin 19 → ℝ) (A : Fin 15 → Fin 19 → Operator d)
    (hSOS : H - (E₀ : ℂ) • 1 =
      (∑ ℓ : Fin 76, ∑ σ : Fin 2, (w₁ ℓ σ : ℂ) • ((P ℓ σ)ᴴ * P ℓ σ)) +
      (∑ r : Fin 15, ∑ c : Fin 19, (w₂ r c : ℂ) • ((A r c)ᴴ * A r c)))
    (ψ : Fin d → ℂ) :
    (star ψ ⬝ᵥ (H *ᵥ ψ)).re - E₀ * (∑ i, Complex.normSq (ψ i)) =
      (∑ ℓ : Fin 76, ∑ σ : Fin 2, w₁ ℓ σ * (∑ i, Complex.normSq ((P ℓ σ *ᵥ ψ) i))) +
      (∑ r : Fin 15, ∑ c : Fin 19, w₂ r c * (∑ i, Complex.normSq ((A r c *ᵥ ψ) i))) := by
  have hsub :
      (star ψ ⬝ᵥ ((H - (E₀ : ℂ) • 1) *ᵥ ψ)).re =
        (star ψ ⬝ᵥ (H *ᵥ ψ)).re - E₀ * (∑ i, Complex.normSq (ψ i)) := by
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, smul_mulVec_eq,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, dotProduct_star_self_re]
  rw [← hsub, hSOS, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
  congr 1
  · simp only [sum_mulVec_eq, smul_mulVec_eq, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, dotProduct_star_conjTranspose_mul_self_re]
  · simp only [sum_mulVec_eq, smul_mulVec_eq, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, dotProduct_star_conjTranspose_mul_self_re]

end QC14.RouteA
