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

/-! Per-fragment two-body integer sums. -/

@[expose] public section

namespace QC14.RouteA.LiUpper

/-- Two-body integer sum of fragment `r`. -/
def twoBodyRowInt (r : ℕ) : ℤ :=
  withMatInt fragIntMat fun fw ↦ withMatInt innerIntMat fun iw ↦
    fastIntSum ((List.range 19).map fun c ↦ twoBodyTermIntAux fw iw r c)

lemma twoBodyRowInt_eq (r : ℕ) : twoBodyRowInt r =
    ((List.range 19).map fun c ↦ twoBodyTermIntAux fragIntMat innerIntMat r c).sum := by
  simp only [twoBodyRowInt, withMatInt_eq, fastIntSum_eq]

lemma twoBodyTotalInt_eq_rows : twoBodyTotalInt = ((List.range 15).map twoBodyRowInt).sum := by
  have h : twoBodyRowInt = fun r ↦
      ((List.range 19).map fun c ↦ twoBodyTermIntAux fragIntMat innerIntMat r c).sum :=
    funext twoBodyRowInt_eq
  rw [h]
  simp only [twoBodyTotalInt, withMatInt_eq, fastIntSum_eq]

end QC14.RouteA.LiUpper
