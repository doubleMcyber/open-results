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

public import THC.RouteA.LiDataArrays

/-!
# Li sum-of-squares, part 1: integer tables, kernel checks and the exact lower bound

DeepMind's Sections 1 and 2 at `liDfthc`. Their shape, inner L1 and outer sum checks are replaced by the
`LiDataArrays` lemmas (`inner_bin_total`, `outer_bin_total`).
-/

@[expose] public section

namespace QC14.RouteA

open QuantumComputation.Specs QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays

open Operator Matrix
open scoped Matrix

/-! ## Section 1: Integer Weight Accessors & Verified Table Theorems -/

/-- Signed integer weight `m_k` from `outerZArr` for one-body eigenpair `k`. -/
def oneBodyWeightInt (k : Fin 76) : ℤ :=
  fromOffset 17 (outerZArr.getD k.val (2 ^ 17))

/-- Outer natural-number weight `m_{rc}` from `outerFArr` for fragment `(r, c)`. -/
def fragmentWeightNat (r : Fin 15) (c : Fin 19) : ℕ :=
  (outerFArr.getD r.val #[]).getD c.val 0

/-- Signed integer mantissa `m^{(rc)}_b` from `innerWArr` for fragment `(r, c)` and
column `b < 58` (`b = 57` stores the mantissa of `v'`). -/
def innerMantissa (r : Fin 15) (c : Fin 19) (b : Fin 58) : ℤ :=
  fromOffset 14 ((innerWArr.getD (19 * r.val + c.val) #[]).getD b.val (2 ^ 14))

/-- Combined leaf index `57 * r + b < 855` for outer group `r` and inner leaf `b`. -/
abbrev leafIndex (r : Fin 15) (b : Fin 57) : Fin 855 :=
  ⟨57 * r.val + b.val, by omega⟩

/-- Summand of the negative one-body sum for a stored (offset) weight. -/
def oneBodyNegTerm (x : ℕ) : ℤ :=
  if fromOffset 17 x < 0 then 2 * fromOffset 17 x else 0

/-- `m_{rc} (m_{57} - ∑_{b<57} m_b)²` from the outer weight and the inner row of one fragment. -/
def fragSqTerm (n : ℕ) (row : Array ℕ) : ℤ :=
  (n : ℤ) * (fromOffset 14 (row.getD 57 (2 ^ 14)) - ((row.toList.take 57).map (fromOffset 14)).sum) ^ 2

/-- One pass over the outer rows (19 fragments each) and the flat list of inner rows. -/
def fragSqSum : List (Array ℕ) → List (Array ℕ) → ℤ
  | [], _ => 0
  | m :: ms, rows => (List.zipWith fragSqTerm m.toList (rows.take 19)).sum + fragSqSum ms (rows.drop 19)

theorem oneBody_neg_list_sum_eq :
    (outerZArr.toList.map oneBodyNegTerm).sum = -11840 := by
  decide +kernel

theorem fragSqSum_eq_lit :
    fragSqSum outerFArr.toList innerWArr.toList = 10811669328800 := by
  decide +kernel

theorem sInnerMant_eq_sOuterMant : sInnerMant = sOuterMant := by
  decide +kernel

theorem sInnerExp_eq_sOuterExp : sInnerExp = sOuterExp := by
  decide +kernel

theorem sOuterMantArr_all_ne_zero : (sOuterMantArr.toList.all fun m ↦ m != 0) = true := by
  decide +kernel

-- Seal all large literal bitvectors and unpacked arrays so downstream tactics never unfold them.
attribute [local irreducible] leafAngles1 leafAngles2 leafAngles3 oneBodyAngles outerZ outerF innerW
  sOuterMant sOuterExp sInnerMant sInnerExp leafAngleTableArr oneBodyAngleTableArr outerZArr
  outerFArr innerWArr sOuterMantArr sOuterExpArr sInnerMantArr sInnerExpArr

theorem array_getD_mem_toList {α : Type*} (a : Array α) (d : α) (i : ℕ) (hi : i < a.size) :
    a.getD i d ∈ a.toList := by
  simp only [Array.getD, hi, ↓reduceDIte]
  exact Array.getElem_mem_toList hi

theorem array_fin_sum_eq_toList_map_sum {α M : Type*} [AddCommMonoid M]
    (a : Array α) (d : α) {n : ℕ} (f : α → M) (hsize : a.size = n) :
    (∑ i : Fin n, f (a.getD i.val d)) = (a.toList.map f).sum := by
  subst hsize
  have hlist : a.toList.map f = List.ofFn (fun i : Fin a.size ↦ f (a.getD i.val d)) := by
    apply List.ext_getElem
    · simp only [List.length_map, Array.length_toList, List.length_ofFn]
    · intro i h1 _h2
      simp only [List.getElem_map, Array.getElem_toList, List.getElem_ofFn]
      have hi : i < a.size := by simpa using h1
      simp only [Array.getD, hi, ↓reduceDIte]
      rfl
  rw [hlist, List.sum_ofFn]

theorem list_zipWith_sum_eq_fin_sum {α β : Type*} (g : α → β → ℤ) (d : α) (e : β) :
    ∀ (n : ℕ) (a : List α) (b : List β), a.length = n → b.length = n →
      (List.zipWith g a b).sum = ∑ i : Fin n, g (a.getD i.val d) (b.getD i.val e)
  | 0, a, b, ha, _ => by
      rw [List.length_eq_zero_iff.mp ha]
      simp
  | n + 1, [], _, ha, _ => by simp at ha
  | n + 1, _ :: _, [], _, hb => by simp at hb
  | n + 1, x :: a, y :: b, ha, hb => by
      rw [List.zipWith_cons_cons, List.sum_cons, Fin.sum_univ_succ,
        list_zipWith_sum_eq_fin_sum g d e n a b (by simpa using ha) (by simpa using hb)]
      simp

theorem fragSqSum_eq_fin_sum :
    ∀ (ms rows : List (Array ℕ)) (n : ℕ), ms.length = n → (∀ m ∈ ms, m.size = 19) →
      rows.length = 19 * n →
      fragSqSum ms rows =
        ∑ r : Fin n, ∑ c : Fin 19,
          fragSqTerm ((ms.getD r.val #[]).getD c.val 0) (rows.getD (19 * r.val + c.val) #[])
  | [], _, n, hn, _, _ => by
      subst hn
      simp [fragSqSum]
  | m :: ms, rows, 0, hn, _, _ => by simp at hn
  | m :: ms, rows, n + 1, hn, hm, hrows => by
      have hm0 : m.size = 19 := hm m List.mem_cons_self
      have htake : (rows.take 19).length = 19 := by rw [List.length_take]; omega
      have hdrop : (rows.drop 19).length = 19 * n := by rw [List.length_drop]; omega
      rw [fragSqSum, Fin.sum_univ_succ,
        fragSqSum_eq_fin_sum ms (rows.drop 19) n (by simpa using hn)
          (fun x hx ↦ hm x (List.mem_cons_of_mem _ hx)) hdrop,
        list_zipWith_sum_eq_fin_sum fragSqTerm 0 #[] 19 m.toList (rows.take 19)
          (by simpa using hm0) htake]
      congr 1
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        have hc : c.val < m.size := by omega
        have h1 : m.toList.getD c.val 0 = m.getD c.val 0 := by
          simp [List.getD, Array.getD, hc]
        have h2 : (rows.take 19).getD c.val #[] = rows.getD c.val #[] := by
          simp [List.getD, c.isLt]
        simp only [Fin.val_zero, List.getD_cons_zero, Nat.mul_zero, Nat.zero_add, h1, h2]
      · refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        have h3 : (rows.drop 19).getD (19 * r.val + c.val) #[] =
            rows.getD (19 * r.succ.val + c.val) #[] := by
          have hadd : 19 + (19 * r.val + c.val) = 19 * r.succ.val + c.val := by
            rw [Fin.val_succ]; omega
          simp only [List.getD, List.getElem?_drop, hadd]
        rw [h3, Fin.val_succ, List.getD_cons_succ]

theorem oneBody_neg_sum_eq :
    (∑ k : Fin 76, if oneBodyWeightInt k < 0 then 2 * oneBodyWeightInt k else 0) = -11840 := by
  have h := array_fin_sum_eq_toList_map_sum outerZArr (2 ^ 17) oneBodyNegTerm outerZArr_size
  exact h.trans oneBody_neg_list_sum_eq

theorem fragSqTerm_eq (r : Fin 15) (c : Fin 19) :
    fragSqTerm (fragmentWeightNat r c) (innerWArr.getD (19 * r.val + c.val) #[]) =
      (fragmentWeightNat r c : ℤ) *
        (innerMantissa r c 57 - ∑ b : Fin 57, innerMantissa r c b.castSucc) ^ 2 := by
  have hrc : 19 * r.val + c.val < 285 := by omega
  have hsize : (innerWArr.getD (19 * r.val + c.val) #[]).size = 58 :=
    innerWArr_row_size ⟨_, hrc⟩
  have hsum : (((innerWArr.getD (19 * r.val + c.val) #[]).toList.take 57).map (fromOffset 14)).sum =
      ∑ b : Fin 57, innerMantissa r c b.castSucc := by
    unfold innerMantissa
    generalize innerWArr.getD (19 * r.val + c.val) #[] = row at hsize ⊢
    have hlist : (row.toList.take 57).map (fromOffset 14) =
        List.ofFn (fun b : Fin 57 ↦ fromOffset 14 (row.getD b.castSucc.val (2 ^ 14))) := by
      apply List.ext_getElem
      · simp [hsize]
      · intro i h1 h2
        have hi : i < row.size := by
          simp only [List.length_ofFn] at h2
          omega
        simp only [List.getElem_map, List.getElem_take, Array.getElem_toList, List.getElem_ofFn,
          Fin.val_castSucc, Array.getD, hi, ↓reduceDIte]
        rfl
    rw [hlist, List.sum_ofFn]
  unfold fragSqTerm
  rw [hsum]
  rfl

theorem fragmentShift_sq_sum_eq :
    (∑ r : Fin 15, ∑ c : Fin 19,
      (fragmentWeightNat r c : ℤ) *
        (innerMantissa r c 57 - ∑ b : Fin 57, innerMantissa r c b.castSucc) ^ 2) =
      10811669328800 := by
  have hrows : ∀ m ∈ outerFArr.toList, m.size = 19 := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi15 : i < 15 := by simpa using hi
    have h := outerFArr_row_size ⟨i, hi15⟩
    have hi' : i < outerFArr.size := by simpa using hi
    change (outerFArr.getD i #[]).size = 19 at h
    rw [Array.getElem_toList]
    simp only [Array.getD, hi', ↓reduceDIte] at h
    exact h
  rw [← fragSqSum_eq_lit, fragSqSum_eq_fin_sum outerFArr.toList innerWArr.toList 15
    (by rw [Array.length_toList, outerFArr_size]) hrows
    (by rw [Array.length_toList, innerWArr_size])]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  have h1 : outerFArr.toList.getD r.val #[] = outerFArr.getD r.val #[] := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  have h2 : innerWArr.toList.getD (19 * r.val + c.val) #[] =
      innerWArr.getD (19 * r.val + c.val) #[] := by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  rw [h1, h2]
  exact (fragSqTerm_eq r c).symm

/-- For every fragment `(r, c)`, the inner integer mantissas sum in absolute value to `14848`. -/
theorem innerWeights_l1_eq (r : Fin 15) (c : Fin 19) :
    ∑ b : Fin 58, (innerMantissa r c b).natAbs = 14848 :=
  inner_bin_total ⟨19 * r.val + c.val, by omega⟩

/-- The outer integer weights sum to `92416` (`= 361 * 256`). -/
theorem outerWeights_sum_eq :
    (∑ k : Fin 76, (oneBodyWeightInt k).natAbs) +
      (∑ r : Fin 15, ∑ c : Fin 19, fragmentWeightNat r c) = 92416 :=
  outer_bin_total

theorem sInner_eq_sOuter (r : Fin 15) (c : Fin 19) : sInner r c = sOuter r c := by
  unfold sInner sOuter
  rw [sInnerMant_eq_sOuterMant, sInnerExp_eq_sOuterExp]

theorem sOuter_pos (r : Fin 15) (c : Fin 19) : 0 < sOuter r c := by
  have hrc : 19 * r.val + c.val < 285 := by omega
  have hsize : 19 * r.val + c.val < sOuterMantArr.size := by rw [sOuterMantArr_size]; exact hrc
  have hmem := array_getD_mem_toList sOuterMantArr 0 (19 * r.val + c.val) hsize
  have hne := List.all_eq_true.mp sOuterMantArr_all_ne_zero _ hmem
  rw [sOuter_eq_arr]
  unfold binVal
  refine div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero ?_)) (by positivity)
  simpa using hne

theorem zTilde_eq_weightInt (k : Fin 76) :
    zTilde k = (oneBodyWeightInt k : ℚ) * lamOuter / 92416 :=
  zTilde_eq_arr k

theorem fOuter_eq_weightNat (r : Fin 15) (c : Fin 19) :
    fOuter r c = (fragmentWeightNat r c : ℚ) * lamOuter / 92416 / (sOuter r c ^ 2 / 4) := by
  unfold fOuter fragmentWeightNat
  rw [outerFArr_getD]

theorem wTilde_eq_innerMantissa (r : Fin 15) (c : Fin 19) (b : Fin 58) :
    wTilde r c b = (innerMantissa r c b : ℚ) * sInner r c / 14848 := by
  rw [wTilde_eq_arr, ← sInner_eq_arr]
  rfl

attribute [local irreducible] oneBodyWeightInt fragmentWeightNat innerMantissa

theorem natAbs_cast_real (z : ℤ) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  have hnn : (0 : ℝ) ≤ ((z.natAbs : ℕ) : ℝ) := Nat.cast_nonneg z.natAbs
  rcases Int.natAbs_eq z with h | h
  · conv_rhs => rw [h]
    rw [Int.cast_natCast, abs_of_nonneg hnn]
  · conv_rhs => rw [h]
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg hnn]

/-! ## Section 2: Exact SOS Lower Bound `liLowerBound` -/

/-- Exact sum-of-squares lower bound on `thcHamiltonian liDfthc`. -/
noncomputable def liLowerBound : ℝ :=
  (∑ k : Fin 76, if (zTilde k : ℝ) < 0 then 2 * (zTilde k : ℝ) else 0) -
    2⁻¹ * ∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) * (WTilde r c : ℝ) ^ 2

/-- The outer alias 1-norm as a real number (`≈ 179.729577` Ha). -/
noncomputable def liLambda : ℝ := (lamOuter : ℝ)

theorem lamOuter_pos : (0 : ℝ) < (lamOuter : ℝ) := by
  have h : (0 : ℚ) < lamOuter := by
    unfold lamOuter
    norm_num
  exact_mod_cast h

theorem WTilde_eq_innerMantissa (r : Fin 15) (c : Fin 19) :
    WTilde r c =
      ((innerMantissa r c 57 : ℚ) - ∑ b : Fin 57, (innerMantissa r c b.castSucc : ℚ)) *
        sInner r c / 14848 := by
  unfold WTilde
  rw [wTilde_eq_innerMantissa]
  simp only [wTilde_eq_innerMantissa, ← Finset.sum_div, ← Finset.sum_mul]
  ring

/-- `liLowerBound` is an exact rational number (`≈ -213.773956` Ha). -/
theorem liLowerBound_eq_rat :
    liLowerBound = ((-598615169420346562283052195 / 2800224973761146790084608 : ℚ) : ℝ) := by
  unfold liLowerBound
  have hq : (0 : ℝ) < (lamOuter : ℝ) / 92416 := div_pos lamOuter_pos (by norm_num)
  have hz (k : Fin 76) : (zTilde k : ℝ) = (oneBodyWeightInt k : ℝ) * ((lamOuter : ℝ) / 92416) := by
    rw [zTilde_eq_weightInt]
    push_cast
    ring
  have hob_term (k : Fin 76) :
      (if (zTilde k : ℝ) < 0 then 2 * (zTilde k : ℝ) else 0) =
        ((if oneBodyWeightInt k < 0 then 2 * oneBodyWeightInt k else 0 : ℤ) : ℝ) *
          ((lamOuter : ℝ) / 92416) := by
    rw [hz]
    have hiff : (oneBodyWeightInt k : ℝ) * ((lamOuter : ℝ) / 92416) < 0 ↔ oneBodyWeightInt k < 0 := by
      rw [mul_neg_iff]
      constructor
      · rintro (⟨_, hlt⟩ | ⟨hlt, _⟩)
        · linarith
        · exact Int.cast_lt_zero.mp hlt
      · intro hlt
        exact Or.inr ⟨Int.cast_lt_zero.mpr hlt, hq⟩
    rw [if_congr hiff rfl rfl]
    split_ifs <;> push_cast <;> ring
  have hob_sum :
      (∑ k : Fin 76, if (zTilde k : ℝ) < 0 then 2 * (zTilde k : ℝ) else 0) =
        (-11840 : ℝ) * ((lamOuter : ℝ) / 92416) := by
    simp only [hob_term, ← Finset.sum_mul]
    congr 1
    rw [← Int.cast_sum, oneBody_neg_sum_eq]
    norm_num
  have hshift_sq (r : Fin 15) (c : Fin 19) :
      (fOuter r c : ℝ) * (WTilde r c : ℝ) ^ 2 =
        (((fragmentWeightNat r c : ℤ) *
            (innerMantissa r c 57 - ∑ b : Fin 57, innerMantissa r c b.castSucc) ^ 2 : ℤ) : ℝ) *
          (4 * ((lamOuter : ℝ) / 92416) / 14848 ^ 2) := by
    have hs : (sOuter r c : ℝ) ≠ 0 := by
      exact_mod_cast (sOuter_pos r c).ne'
    rw [fOuter_eq_weightNat, WTilde_eq_innerMantissa, sInner_eq_sOuter]
    push_cast
    field_simp
  have hshift_sum :
      (∑ r : Fin 15, ∑ c : Fin 19, (fOuter r c : ℝ) * (WTilde r c : ℝ) ^ 2) =
        (10811669328800 : ℝ) * (4 * ((lamOuter : ℝ) / 92416) / 14848 ^ 2) := by
    simp only [hshift_sq, ← Finset.sum_mul]
    congr 1
    simp only [← Int.cast_sum]
    rw [fragmentShift_sq_sum_eq]
    norm_num
  rw [hob_sum, hshift_sum]
  unfold lamOuter
  push_cast
  norm_num

end QC14.RouteA
