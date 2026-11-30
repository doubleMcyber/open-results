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
-/

/-
Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, DataArrays.lean, for the Li tables of THC.E8.LiSpec.
-/
module

public import THC.E8.LiSpec

/-!
# Fast Unpacked Array Compatibility Views for the Bit-Packed Li DFTHC Tables

Unpacks the eleven bit-packed tables of `QC14.E8.LiData` read by `QC14.E8.LiSpec` in `O(N log N)` GMP bit-shifts via
structural recursion on `fuel`, and gives bridge lemmas to `leafVec`, `oneBodyVec`, `zTilde`, `sOuter`, `sInner`,
`fOuter` and `wTilde`, and the outer and inner alias bin totals.
-/

@[expose] public section

namespace QC14.RouteA.LiDataArrays
open QuantumComputation.Specs QC14.E8.LiData QC14.E8.LiSpec

/-- Extract `len` consecutive `w`-bit words from the low `len * w` bits of `x` in `O(len log len)`
GMP bit-shifts using structural recursion on `fuel` (`len ≤ 2 ^ fuel`). -/
def unpackWordsAux (w : ℕ) : ℕ → ℕ → ℕ → List ℕ
  | _, 0, _ => []
  | _, 1, x => [x % (2 ^ w)]
  | 0, _, _ => []
  | fuel + 1, len, x =>
      let half := len / 2
      let k := half * w
      let hi := x >>> k
      let lo := x - (hi <<< k)
      unpackWordsAux w fuel half lo ++ unpackWordsAux w fuel (len - half) hi

/-- Slice a flat list into `m` rows of length `n` via structural recursion on `m`. -/
def chunkRows (n : ℕ) : ℕ → List ℕ → List (Array ℕ)
  | 0, _ => []
  | m + 1, xs => (xs.take n).toArray :: chunkRows n m (xs.drop n)

/-- Kernel-computable `1D` unpacker for `BitVec (n * w)` (`n ≤ 2 ^ 16`). -/
def unpack1D {n w : ℕ} (bv : BitVec (n * w)) : Array ℕ :=
  (unpackWordsAux w 16 n bv.toNat).toArray

/-- Kernel-computable `2D` unpacker for `BitVec (m * n * w)` (`m * n ≤ 2 ^ 16`). -/
def unpack2D {m n w : ℕ} (bv : BitVec (m * n * w)) : Array (Array ℕ) :=
  (chunkRows n m (unpackWordsAux w 16 (m * n) bv.toNat)).toArray

/-- Unpacked `285 × 75` array view of `leafAngles1` (leaves `0..284`). -/
def leafAngles1TableArr : Array (Array ℕ) :=
  unpack2D leafAngles1

/-- Unpacked `285 × 75` array view of `leafAngles2` (leaves `285..569`). -/
def leafAngles2TableArr : Array (Array ℕ) :=
  unpack2D leafAngles2

/-- Unpacked `285 × 75` array view of `leafAngles3` (leaves `570..854`). -/
def leafAngles3TableArr : Array (Array ℕ) :=
  unpack2D leafAngles3

/-- Unpacked `855 × 75` array view of the three leaf angle blocks. -/
def leafAngleTableArr : Array (Array ℕ) :=
  leafAngles1TableArr ++ leafAngles2TableArr ++ leafAngles3TableArr

/-- Unpacked `76 × 75` array view of `oneBodyAngles`. -/
def oneBodyAngleTableArr : Array (Array ℕ) :=
  unpack2D oneBodyAngles

/-- Unpacked `76`-entry array view of `outerZ`. -/
def outerZArr : Array ℕ :=
  unpack1D outerZ

/-- Unpacked `15 × 19` array view of `outerF`. -/
def outerFArr : Array (Array ℕ) :=
  unpack2D outerF

/-- Unpacked `285 × 58` array view of `innerW`. -/
def innerWArr : Array (Array ℕ) :=
  unpack2D innerW

/-- Unpacked `285`-entry array view of `sOuterMant`. -/
def sOuterMantArr : Array ℕ :=
  unpack1D sOuterMant

/-- Unpacked `285`-entry array view of `sOuterExp`. -/
def sOuterExpArr : Array ℕ :=
  unpack1D sOuterExp

/-- Unpacked `285`-entry array view of `sInnerMant`. -/
def sInnerMantArr : Array ℕ :=
  unpack1D sInnerMant

/-- Unpacked `285`-entry array view of `sInnerExp`. -/
def sInnerExpArr : Array ℕ :=
  unpack1D sInnerExp

section UnpackProofs

private theorem shift_sub_eq_mod (x k : ℕ) : x - ((x >>> k) <<< k) = x % (2 ^ k) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mul_comm (x / 2 ^ k), Nat.mod_def]

private theorem mod_high_div_mod (x w half i : ℕ) (hi : i < half) :
    (x % (2 ^ (half * w))) / (2 ^ (i * w)) % (2 ^ w) = x / (2 ^ (i * w)) % (2 ^ w) := by
  have hsplit : half * w = i * w + (w + (half - 1 - i) * w) := by
    have h1 : half = i + 1 + (half - 1 - i) := by omega
    calc half * w = (i + 1 + (half - 1 - i)) * w := by rw [← h1]
      _ = i * w + (w + (half - 1 - i) * w) := by ring
  have hpow : 2 ^ (half * w) = 2 ^ (i * w) * (2 ^ w * 2 ^ ((half - 1 - i) * w)) := by
    rw [hsplit, Nat.pow_add, Nat.pow_add]
  have hdiv_eq : x / 2 ^ (i * w) =
      x % 2 ^ (half * w) / 2 ^ (i * w) +
        (2 ^ w * 2 ^ ((half - 1 - i) * w)) * (x / 2 ^ (half * w)) := by
    conv_lhs => rw [← Nat.div_add_mod x (2 ^ (half * w)), hpow]
    rw [Nat.mul_assoc (2 ^ (i * w)), Nat.add_comm _ (x % _),
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos (i * w)), ← hpow]
  rw [hdiv_eq, Nat.mul_assoc (2 ^ w), Nat.add_mul_mod_self_left]

private theorem unpackWordsAux_eq (w : ℕ) :
    ∀ (fuel len x : ℕ), len ≤ 2 ^ fuel →
      unpackWordsAux w fuel len x =
        (List.range len).map (fun i ↦ (x / 2 ^ (i * w)) % 2 ^ w)
  | 0, 0, _, _ => rfl
  | fuel + 1, 0, _, _ => rfl
  | 0, 1, x, _ => by simp [unpackWordsAux]
  | fuel + 1, 1, x, _ => by simp [unpackWordsAux]
  | 0, len + 2, _, hle => by simp at hle
  | fuel + 1, len + 2, x, hle => by
      have hpow : 2 ^ (fuel + 1) = 2 ^ fuel + 2 ^ fuel := by ring
      simp only [unpackWordsAux, shift_sub_eq_mod]
      set n := len + 2
      have hhalf : n / 2 ≤ 2 ^ fuel := by omega
      have hrem : n - n / 2 ≤ 2 ^ fuel := by omega
      rw [unpackWordsAux_eq w fuel (n / 2) _ hhalf,
        unpackWordsAux_eq w fuel (n - n / 2) _ hrem]
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        by_cases hi : i < n / 2
        · rw [List.getElem_append_left (by simp [hi])]
          simp only [List.getElem_map, List.getElem_range]
          exact mod_high_div_mod x w (n / 2) i hi
        · have hge : ((List.range (n / 2)).map
              (fun j ↦ (x % 2 ^ (n / 2 * w)) / 2 ^ (j * w) % 2 ^ w)).length ≤ i := by
            simp only [List.length_map, List.length_range]; omega
          rw [List.getElem_append_right hge]
          simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
            Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add]
          have hadd : n / 2 * w + (i - n / 2) * w = i * w := by
            calc n / 2 * w + (i - n / 2) * w = (n / 2 + (i - n / 2)) * w := by ring
              _ = i * w := by rw [Nat.add_sub_of_le (by omega)]
          rw [hadd]

private theorem chunkRows_length (n : ℕ) :
    ∀ (m : ℕ) (xs : List ℕ), (chunkRows n m xs).length = m
  | 0, _ => rfl
  | m + 1, xs => by simp [chunkRows, chunkRows_length n m]

private theorem chunkRows_getElem (n : ℕ) :
    ∀ (m : ℕ) (xs : List ℕ) (i : ℕ) (hi : i < m),
      (chunkRows n m xs)[i]'(by rw [chunkRows_length]; exact hi) =
        ((xs.drop (i * n)).take n).toArray
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, xs, 0, _ => by simp [chunkRows]
  | m + 1, xs, i + 1, hi => by
      simp only [chunkRows, List.getElem_cons_succ]
      rw [chunkRows_getElem n m (xs.drop n) i (by omega), List.drop_drop]
      have hmul : n + i * n = (i + 1) * n := by ring
      rw [hmul]

private theorem unpack1D_size {n w : ℕ} (bv : BitVec (n * w)) (hle : n ≤ 2 ^ 16) :
    (unpack1D bv).size = n := by
  simp [unpack1D, unpackWordsAux_eq w 16 n bv.toNat hle]

private theorem array_getD_of_lt {α : Type*} (a : Array α) (i : ℕ) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

private theorem array_getD_of_not_lt {α : Type*} (a : Array α) (i : ℕ) (d : α)
    (h : ¬ i < a.size) : a.getD i d = d := by
  simp [Array.getD, h]

private theorem unpack1D_getD {n w : ℕ} (bv : BitVec (n * w)) (hle : n ≤ 2 ^ 16)
    (i : Fin n) (d : ℕ) :
    (unpack1D bv).getD i.val d = (bv.getChunk i).toNat := by
  have hi : i.val < (unpack1D bv).size := (unpack1D_size bv hle).symm ▸ i.isLt
  rw [array_getD_of_lt _ _ _ hi]
  simp only [unpack1D, unpackWordsAux_eq w 16 n bv.toNat hle, List.getElem_toArray,
    List.getElem_map, List.getElem_range, BitVec.getChunk, BitVec.extractLsb',
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

private theorem unpack2D_size {m n w : ℕ} (bv : BitVec (m * n * w)) :
    (unpack2D bv).size = m := by
  simp [unpack2D, chunkRows_length]

private theorem unpack2D_row_size {m n w : ℕ} (bv : BitVec (m * n * w))
    (hle : m * n ≤ 2 ^ 16) (i : Fin m) :
    ((unpack2D bv).getD i.val #[]).size = n := by
  have hi : i.val < (unpack2D bv).size := (unpack2D_size bv).symm ▸ i.isLt
  rw [array_getD_of_lt _ _ _ hi]
  simp only [unpack2D, List.getElem_toArray, chunkRows_getElem _ _ _ _ i.isLt,
    List.size_toArray, List.length_take, List.length_drop,
    unpackWordsAux_eq w 16 (m * n) bv.toNat hle, List.length_map, List.length_range]
  have hbound : n ≤ m * n - i.val * n := by
    have h1 : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    have h2 : (i.val + 1) * n = i.val * n + n := by ring
    omega
  exact Nat.min_eq_left hbound

private theorem unpack2D_getD {m n w : ℕ} (bv : BitVec (m * n * w))
    (hle : m * n ≤ 2 ^ 16) (i : Fin m) (j : Fin n) (d : ℕ) :
    ((unpack2D bv).getD i.val #[]).getD j.val d = (bv.getChunk₂ i j).toNat := by
  have hi : i.val < (unpack2D bv).size := (unpack2D_size bv).symm ▸ i.isLt
  have hj : j.val < ((unpack2D bv).getD i.val #[]).size :=
    (unpack2D_row_size bv hle i).symm ▸ j.isLt
  rw [array_getD_of_lt _ _ _ hj]
  have hrow : (unpack2D bv).getD i.val #[] =
      (((unpackWordsAux w 16 (m * n) bv.toNat).drop (i.val * n)).take n).toArray := by
    rw [array_getD_of_lt _ _ _ hi]
    simp [unpack2D, chunkRows_getElem _ _ _ _ i.isLt]
  simp only [hrow, List.getElem_toArray, List.getElem_take, List.getElem_drop,
    unpackWordsAux_eq w 16 (m * n) bv.toNat hle, List.getElem_map, List.getElem_range,
    BitVec.getChunk₂, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

end UnpackProofs

section BridgeLemmas

attribute [local irreducible]
  leafAngles1 leafAngles2 leafAngles3 oneBodyAngles outerZ outerF innerW
  sOuterMant sOuterExp sInnerMant sInnerExp

@[simp]
theorem leafAngles1TableArr_size : leafAngles1TableArr.size = 285 :=
  unpack2D_size _

theorem leafAngles1TableArr_row_size (μ : Fin 285) :
    (leafAngles1TableArr.getD μ.val #[]).size = 75 :=
  unpack2D_row_size _ (by decide) μ

theorem leafAngles1TableArr_getD (μ : Fin 285) (j : Fin 75) (d : ℕ) :
    (leafAngles1TableArr.getD μ.val #[]).getD j.val d =
      (leafAngles1.getChunk₂ μ j).toNat :=
  unpack2D_getD _ (by decide) μ j d

theorem leafAngles1TableArr_entry_lt (μ : Fin 285) (j : Fin 75) (d : ℕ) :
    (leafAngles1TableArr.getD μ.val #[]).getD j.val d < 16384 := by
  rw [leafAngles1TableArr_getD]
  exact (leafAngles1.getChunk₂ μ j).isLt

@[simp]
theorem leafAngles2TableArr_size : leafAngles2TableArr.size = 285 :=
  unpack2D_size _

theorem leafAngles2TableArr_row_size (μ : Fin 285) :
    (leafAngles2TableArr.getD μ.val #[]).size = 75 :=
  unpack2D_row_size _ (by decide) μ

theorem leafAngles2TableArr_getD (μ : Fin 285) (j : Fin 75) (d : ℕ) :
    (leafAngles2TableArr.getD μ.val #[]).getD j.val d =
      (leafAngles2.getChunk₂ μ j).toNat :=
  unpack2D_getD _ (by decide) μ j d

theorem leafAngles2TableArr_entry_lt (μ : Fin 285) (j : Fin 75) (d : ℕ) :
    (leafAngles2TableArr.getD μ.val #[]).getD j.val d < 16384 := by
  rw [leafAngles2TableArr_getD]
  exact (leafAngles2.getChunk₂ μ j).isLt

@[simp]
theorem leafAngles3TableArr_size : leafAngles3TableArr.size = 285 :=
  unpack2D_size _

theorem leafAngles3TableArr_row_size (μ : Fin 285) :
    (leafAngles3TableArr.getD μ.val #[]).size = 75 :=
  unpack2D_row_size _ (by decide) μ

theorem leafAngles3TableArr_getD (μ : Fin 285) (j : Fin 75) (d : ℕ) :
    (leafAngles3TableArr.getD μ.val #[]).getD j.val d =
      (leafAngles3.getChunk₂ μ j).toNat :=
  unpack2D_getD _ (by decide) μ j d

theorem leafAngles3TableArr_entry_lt (μ : Fin 285) (j : Fin 75) (d : ℕ) :
    (leafAngles3TableArr.getD μ.val #[]).getD j.val d < 16384 := by
  rw [leafAngles3TableArr_getD]
  exact (leafAngles3.getChunk₂ μ j).isLt

private theorem array_getD_append_left {α : Type*} (a b : Array α) (i : ℕ) (d : α) (h : i < a.size) :
    (a ++ b).getD i d = a.getD i d := by
  have h' : i < (a ++ b).size := by rw [Array.size_append]; omega
  rw [array_getD_of_lt _ _ _ h', array_getD_of_lt _ _ _ h, Array.getElem_append_left h]

private theorem array_getD_append_right {α : Type*} (a b : Array α) (i : ℕ) (d : α) (h : a.size ≤ i)
    (hb : i - a.size < b.size) : (a ++ b).getD i d = b.getD (i - a.size) d := by
  have h' : i < (a ++ b).size := by rw [Array.size_append]; omega
  rw [array_getD_of_lt _ _ _ h', array_getD_of_lt _ _ _ hb, Array.getElem_append_right h]

private theorem leafAngleTableArr_row1 (i : ℕ) (h : i < 285) :
    leafAngleTableArr.getD i #[] = leafAngles1TableArr.getD i #[] := by
  have s1 := leafAngles1TableArr_size
  have s2 := leafAngles2TableArr_size
  unfold leafAngleTableArr
  rw [array_getD_append_left _ _ _ _ (by rw [Array.size_append]; omega),
    array_getD_append_left _ _ _ _ (by omega)]

private theorem leafAngleTableArr_row2 (i : ℕ) (h1 : ¬ i < 285) (h2 : i < 570) :
    leafAngleTableArr.getD i #[] = leafAngles2TableArr.getD (i - 285) #[] := by
  have s1 := leafAngles1TableArr_size
  have s2 := leafAngles2TableArr_size
  unfold leafAngleTableArr
  rw [array_getD_append_left _ _ _ _ (by rw [Array.size_append]; omega),
    array_getD_append_right _ _ _ _ (by omega) (by omega), s1]

private theorem leafAngleTableArr_row3 (i : ℕ) (h2 : ¬ i < 570) (h3 : i < 855) :
    leafAngleTableArr.getD i #[] = leafAngles3TableArr.getD (i - 570) #[] := by
  have s1 := leafAngles1TableArr_size
  have s2 := leafAngles2TableArr_size
  have s3 := leafAngles3TableArr_size
  have s12 : (leafAngles1TableArr ++ leafAngles2TableArr).size = 570 := by
    rw [Array.size_append, s1, s2]
  unfold leafAngleTableArr
  rw [array_getD_append_right _ _ _ _ (by omega) (by omega), s12]

@[simp]
theorem leafAngleTableArr_size : leafAngleTableArr.size = 855 := by
  simp only [leafAngleTableArr, Array.size_append, leafAngles1TableArr_size,
    leafAngles2TableArr_size, leafAngles3TableArr_size]

theorem leafAngleTableArr_row_size (μ : Fin 855) :
    (leafAngleTableArr.getD μ.val #[]).size = 75 := by
  by_cases h1 : μ.val < 285
  · rw [leafAngleTableArr_row1 _ h1]
    exact leafAngles1TableArr_row_size ⟨μ.val, h1⟩
  · by_cases h2 : μ.val < 570
    · rw [leafAngleTableArr_row2 _ h1 h2]
      exact leafAngles2TableArr_row_size ⟨μ.val - 285, by omega⟩
    · rw [leafAngleTableArr_row3 _ h2 μ.isLt]
      exact leafAngles3TableArr_row_size ⟨μ.val - 570, by omega⟩

theorem leafAngleTableArr_getD (μ : Fin 855) (j : Fin 75) (d : ℕ) :
    (leafAngleTableArr.getD μ.val #[]).getD j.val d = leafAngle μ j := by
  unfold leafAngle
  by_cases h1 : μ.val < 285
  · rw [dite_eq_left h1, leafAngleTableArr_row1 _ h1]
    exact leafAngles1TableArr_getD ⟨μ.val, h1⟩ j d
  · by_cases h2 : μ.val < 570
    · rw [dite_eq_right h1, dite_eq_left h2, leafAngleTableArr_row2 _ h1 h2]
      exact leafAngles2TableArr_getD ⟨μ.val - 285, by omega⟩ j d
    · rw [dite_eq_right h1, dite_eq_right h2, leafAngleTableArr_row3 _ h2 μ.isLt]
      exact leafAngles3TableArr_getD ⟨μ.val - 570, by omega⟩ j d

theorem leafAngleTableArr_entry_lt (μ : Fin 855) (j : Fin 75) (d : ℕ) :
    (leafAngleTableArr.getD μ.val #[]).getD j.val d < 16384 := by
  by_cases h1 : μ.val < 285
  · rw [leafAngleTableArr_row1 _ h1]
    exact leafAngles1TableArr_entry_lt ⟨μ.val, h1⟩ j d
  · by_cases h2 : μ.val < 570
    · rw [leafAngleTableArr_row2 _ h1 h2]
      exact leafAngles2TableArr_entry_lt ⟨μ.val - 285, by omega⟩ j d
    · rw [leafAngleTableArr_row3 _ h2 μ.isLt]
      exact leafAngles3TableArr_entry_lt ⟨μ.val - 570, by omega⟩ j d

@[simp]
theorem oneBodyAngleTableArr_size : oneBodyAngleTableArr.size = 76 :=
  unpack2D_size _

theorem oneBodyAngleTableArr_row_size (k : Fin 76) :
    (oneBodyAngleTableArr.getD k.val #[]).size = 75 :=
  unpack2D_row_size _ (by decide) k

theorem oneBodyAngleTableArr_getD (k : Fin 76) (j : Fin 75) (d : ℕ) :
    (oneBodyAngleTableArr.getD k.val #[]).getD j.val d =
      oneBodyAngle k j :=
  unpack2D_getD _ (by decide) k j d

theorem oneBodyAngleTableArr_entry_lt (k : Fin 76) (j : Fin 75) (d : ℕ) :
    (oneBodyAngleTableArr.getD k.val #[]).getD j.val d < 16384 := by
  rw [oneBodyAngleTableArr_getD]
  exact (oneBodyAngles.getChunk₂ k j).isLt

@[simp]
theorem outerZArr_size : outerZArr.size = 76 :=
  unpack1D_size _ (by decide)

theorem outerZArr_getD (k : Fin 76) (d : ℕ) :
    outerZArr.getD k.val d = (outerZ.getChunk k).toNat :=
  unpack1D_getD _ (by decide) k d

theorem outerZArr_entry_lt (k : Fin 76) (d : ℕ) :
    outerZArr.getD k.val d < 262144 := by
  rw [outerZArr_getD]
  exact (outerZ.getChunk k).isLt

@[simp]
theorem outerFArr_size : outerFArr.size = 15 :=
  unpack2D_size _

theorem outerFArr_row_size (r : Fin 15) :
    (outerFArr.getD r.val #[]).size = 19 :=
  unpack2D_row_size _ (by decide) r

theorem outerFArr_getD (r : Fin 15) (c : Fin 19) (d : ℕ) :
    (outerFArr.getD r.val #[]).getD c.val d =
      (outerF.getChunk₂ r c).toNat :=
  unpack2D_getD _ (by decide) r c d

theorem outerFArr_entry_lt (r : Fin 15) (c : Fin 19) (d : ℕ) :
    (outerFArr.getD r.val #[]).getD c.val d < 131072 := by
  rw [outerFArr_getD]
  exact (outerF.getChunk₂ r c).isLt

@[simp]
theorem innerWArr_size : innerWArr.size = 285 :=
  unpack2D_size _

theorem innerWArr_row_size (rc : Fin 285) :
    (innerWArr.getD rc.val #[]).size = 58 :=
  unpack2D_row_size _ (by decide) rc

theorem innerWArr_getD (rc : Fin 285) (b : Fin 58) (d : ℕ) :
    (innerWArr.getD rc.val #[]).getD b.val d =
      (innerW.getChunk₂ rc b).toNat :=
  unpack2D_getD _ (by decide) rc b d

theorem innerWArr_entry_lt (rc : Fin 285) (b : Fin 58) (d : ℕ) :
    (innerWArr.getD rc.val #[]).getD b.val d < 32768 := by
  rw [innerWArr_getD]
  exact (innerW.getChunk₂ rc b).isLt

@[simp]
theorem sOuterMantArr_size : sOuterMantArr.size = 285 :=
  unpack1D_size _ (by decide)

theorem sOuterMantArr_getD (rc : Fin 285) (d : ℕ) :
    sOuterMantArr.getD rc.val d = (sOuterMant.getChunk rc).toNat :=
  unpack1D_getD _ (by decide) rc d

theorem sOuterMantArr_entry_lt (rc : Fin 285) (d : ℕ) :
    sOuterMantArr.getD rc.val d < 2 ^ 53 := by
  rw [sOuterMantArr_getD]
  exact (sOuterMant.getChunk rc).isLt

@[simp]
theorem sOuterExpArr_size : sOuterExpArr.size = 285 :=
  unpack1D_size _ (by decide)

theorem sOuterExpArr_getD (rc : Fin 285) (d : ℕ) :
    sOuterExpArr.getD rc.val d = (sOuterExp.getChunk rc).toNat :=
  unpack1D_getD _ (by decide) rc d

theorem sOuterExpArr_entry_lt (rc : Fin 285) (d : ℕ) :
    sOuterExpArr.getD rc.val d < 128 := by
  rw [sOuterExpArr_getD]
  exact (sOuterExp.getChunk rc).isLt

@[simp]
theorem sInnerMantArr_size : sInnerMantArr.size = 285 :=
  unpack1D_size _ (by decide)

theorem sInnerMantArr_getD (rc : Fin 285) (d : ℕ) :
    sInnerMantArr.getD rc.val d = (sInnerMant.getChunk rc).toNat :=
  unpack1D_getD _ (by decide) rc d

theorem sInnerMantArr_entry_lt (rc : Fin 285) (d : ℕ) :
    sInnerMantArr.getD rc.val d < 2 ^ 53 := by
  rw [sInnerMantArr_getD]
  exact (sInnerMant.getChunk rc).isLt

@[simp]
theorem sInnerExpArr_size : sInnerExpArr.size = 285 :=
  unpack1D_size _ (by decide)

theorem sInnerExpArr_getD (rc : Fin 285) (d : ℕ) :
    sInnerExpArr.getD rc.val d = (sInnerExp.getChunk rc).toNat :=
  unpack1D_getD _ (by decide) rc d

theorem sInnerExpArr_entry_lt (rc : Fin 285) (d : ℕ) :
    sInnerExpArr.getD rc.val d < 128 := by
  rw [sInnerExpArr_getD]
  exact (sInnerExp.getChunk rc).isLt

theorem leafVec_eq_arr (μ : Fin 855) :
    leafVec μ =
      liGivensLeaf (fun j ↦ (leafAngleTableArr.getD μ.val #[]).getD j.val 0) := by
  exact congrArg liGivensLeaf (funext fun j ↦ (leafAngleTableArr_getD μ j 0).symm)

theorem oneBodyVec_eq_arr (k : Fin 76) :
    oneBodyVec k =
      liGivensLeaf (fun j ↦ (oneBodyAngleTableArr.getD k.val #[]).getD j.val 0) := by
  exact congrArg liGivensLeaf (funext fun j ↦ (oneBodyAngleTableArr_getD k j 0).symm)

theorem zTilde_eq_arr (k : Fin 76) :
    zTilde k = (fromOffset 17 (outerZArr.getD k.val (2 ^ 17)) : ℚ) * lamOuter / 92416 := by
  unfold zTilde
  rw [outerZArr_getD]

theorem sOuter_eq_arr (r : Fin 15) (c : Fin 19) :
    sOuter r c =
      binVal (sOuterMantArr.getD (19 * r.val + c.val) 0)
        (sOuterExpArr.getD (19 * r.val + c.val) 0) := by
  unfold sOuter
  have hrc : 19 * r.val + c.val < 285 := by omega
  have hm := sOuterMantArr_getD ⟨19 * r.val + c.val, hrc⟩ 0
  have he := sOuterExpArr_getD ⟨19 * r.val + c.val, hrc⟩ 0
  simp only at hm he
  rw [hm, he]

theorem sInner_eq_arr (r : Fin 15) (c : Fin 19) :
    sInner r c =
      binVal (sInnerMantArr.getD (19 * r.val + c.val) 0)
        (sInnerExpArr.getD (19 * r.val + c.val) 0) := by
  unfold sInner
  have hrc : 19 * r.val + c.val < 285 := by omega
  have hm := sInnerMantArr_getD ⟨19 * r.val + c.val, hrc⟩ 0
  have he := sInnerExpArr_getD ⟨19 * r.val + c.val, hrc⟩ 0
  simp only at hm he
  rw [hm, he]

theorem fOuter_eq_arr (r : Fin 15) (c : Fin 19) :
    fOuter r c =
      (((outerFArr.getD r.val #[]).getD c.val 0 : ℕ) : ℚ) * lamOuter / 92416 /
        (binVal (sOuterMantArr.getD (19 * r.val + c.val) 0)
          (sOuterExpArr.getD (19 * r.val + c.val) 0) ^ 2 / 4) := by
  unfold fOuter
  rw [outerFArr_getD, sOuter_eq_arr]

theorem wTilde_eq_arr (r : Fin 15) (c : Fin 19) (b : Fin 58) :
    wTilde r c b =
      (fromOffset 14 ((innerWArr.getD (19 * r.val + c.val) #[]).getD b.val (2 ^ 14)) : ℚ) *
        binVal (sInnerMantArr.getD (19 * r.val + c.val) 0)
          (sInnerExpArr.getD (19 * r.val + c.val) 0) / 14848 := by
  unfold wTilde
  have hrc : 19 * r.val + c.val < 285 := by omega
  have hw := innerWArr_getD ⟨19 * r.val + c.val, hrc⟩ b (2 ^ 14)
  simp only at hw
  rw [hw, sInner_eq_arr]

end BridgeLemmas

section BinTotals

/-- Outer alias bin total: `Σ_k |m_k| + Σ_rc m_rc = 92416 = 361 · 256`. -/
theorem outer_bin_total :
    ∑ k : Fin 76, (fromOffset 17 (outerZArr.getD k.val (2 ^ 17))).natAbs +
      ∑ r : Fin 15, ∑ c : Fin 19, (outerFArr.getD r.val #[]).getD c.val 0 = 92416 := by
  decide +kernel

/-- Bin total of one row of `innerWArr`. -/
def innerRowTotal (row : Array ℕ) : ℕ :=
  (row.toList.map fun x ↦ (fromOffset 14 x).natAbs).sum

/-- Every one of the rows of `innerWArr` has bin total `14848 = 58 · 256` (one pass over the table). -/
theorem innerWArr_all_rowTotal :
    (innerWArr.toList.all fun row ↦ innerRowTotal row == 14848) = true := by
  decide +kernel

private theorem sum_fin_getD_eq (row : Array ℕ) (n d : ℕ) (hn : row.size = n) (f : ℕ → ℕ) :
    ∑ b : Fin n, f (row.getD b.val d) = (row.toList.map f).sum := by
  subst hn
  rw [← Fin.sum_univ_fun_getElem row.toList f]
  exact Fintype.sum_equiv (finCongr (by simp)) _ _ (fun b ↦ by
    simp [Array.getD, b.isLt])

/-- Inner alias bin total of every fragment: `Σ_b |m_rcb| = 14848`. -/
theorem inner_bin_total (rc : Fin 285) :
    ∑ b : Fin 58, (fromOffset 14 ((innerWArr.getD rc.val #[]).getD b.val (2 ^ 14))).natAbs =
      14848 := by
  have hi : rc.val < innerWArr.size := innerWArr_size.symm ▸ rc.isLt
  have hmem : innerWArr.getD rc.val #[] ∈ innerWArr.toList := by
    rw [array_getD_of_lt _ _ _ hi]
    exact Array.getElem_mem_toList hi
  have h := List.all_eq_true.mp innerWArr_all_rowTotal _ hmem
  rw [sum_fin_getD_eq _ 58 (2 ^ 14) (innerWArr_row_size rc) fun x ↦ (fromOffset 14 x).natAbs]
  exact beq_iff_eq.mp h

end BinTotals

end QC14.RouteA.LiDataArrays
