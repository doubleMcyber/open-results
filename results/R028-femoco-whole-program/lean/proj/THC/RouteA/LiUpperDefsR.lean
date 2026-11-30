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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, SpectralUpperBound.lean, for liDfthc.
-/
module

public import THC.RouteA.LiUpperDefsM

/-! Fast row view for the leaf slices: each row reads its 75 angles straight from the packed leaf
tables through `leafAngle`, instead of through `leafAngleTableArr.toList`, whose kernel cost grows
with the row index. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays

/-- Angle row of leaf `μ` read from the packed tables. -/
def leafRowFast (μ : ℕ) : Array ℕ :=
  if h : μ < 855 then ((List.finRange 75).map fun j ↦ leafAngle ⟨μ, h⟩ j).toArray else #[]

/-- Rows of the leaf slice `r + 1` through `leafRowFast`. -/
def sliceRowsFast (r : ℕ) : List (Array ℕ) :=
  (List.range 57).map fun b ↦ leafRowFast (57 * r + b)

theorem arr_getD_of_lt {α : Type*} (a : Array α) (i : ℕ) (d : α) (h : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, h]

theorem leafRowFast_eq (μ : ℕ) (h : μ < 855) :
    leafRowFast μ = leafAngleTableArr.getD μ #[] := by
  have hs := leafAngleTableArr_row_size ⟨μ, h⟩
  apply Array.ext
  · simp only [leafRowFast, h, dite_true, List.size_toArray, List.length_map,
      List.length_finRange]
    exact hs.symm
  · intro j h1 h2
    have hj : j < 75 := by
      simpa only [leafRowFast, h, dite_true, List.size_toArray, List.length_map,
        List.length_finRange] using h1
    have e := leafAngleTableArr_getD ⟨μ, h⟩ ⟨j, hj⟩ 0
    rw [← arr_getD_of_lt _ j 0 h2, e]
    simp only [leafRowFast, h, dite_true, List.getElem_toArray, List.getElem_map,
      List.getElem_finRange]
    rfl

theorem sliceRows_eq_fast (r : ℕ) (hr : r < 15) : sliceRows (r + 1) = sliceRowsFast r := by
  apply List.ext_getElem
  · simp only [sliceRows, sliceRowsFast, List.length_take, List.length_drop, Array.length_toList,
      leafAngleTableArr_size, List.length_map, List.length_range]
    omega
  · intro b h1 h2
    have hb : b < 57 := by
      simpa only [sliceRowsFast, List.length_map, List.length_range] using h2
    have hlt : 57 * r + b < leafAngleTableArr.size := by rw [leafAngleTableArr_size]; omega
    simp only [sliceRows, sliceRowsFast, List.getElem_take, List.getElem_drop, Array.getElem_toList,
      List.getElem_map, List.getElem_range]
    rw [leafRowFast_eq _ (by omega), arr_getD_of_lt _ _ _ hlt]

end QC14.RouteA.LiUpper
