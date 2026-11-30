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

public import THC.RouteA.LiUpperDefs
public import THC.RouteA.LiUpperDataM
public import THC.RouteA.LiUpperDataC

/-!
# Li upper bound: stored midpoint vectors and the row checks (QC14 route A, unit U4)

The Gram checks read the integer midpoint vectors from generated data instead of recomputing the Givens
enclosures; the row checks prove, in small chunks, that the stored vectors are the midpoints of
`givensLeafIv` and that every enclosure has midpoint radius `≤ 88`.
-/

@[expose] public section

namespace QC14.RouteA.LiUpper

open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays

/-- Decode a flat list of packed words, four per vector. -/
def decodeMids : List ℕ → List (List ℤ)
  | w0 :: w1 :: w2 :: w3 :: ws => decodeWitCol [w0, w1, w2, w3] :: decodeMids ws
  | _ => []

/-- Stored midpoint vectors of Gram slice `0`. -/
def midS0 : List (List ℤ) := decodeMids midRaw0

/-- Stored midpoint vectors of Gram slice `1`. -/
def midS1 : List (List ℤ) := decodeMids midRaw1

/-- Stored midpoint vectors of Gram slice `2`. -/
def midS2 : List (List ℤ) := decodeMids midRaw2

/-- Stored midpoint vectors of Gram slice `3`. -/
def midS3 : List (List ℤ) := decodeMids midRaw3

/-- Stored midpoint vectors of Gram slice `4`. -/
def midS4 : List (List ℤ) := decodeMids midRaw4

/-- Stored midpoint vectors of Gram slice `5`. -/
def midS5 : List (List ℤ) := decodeMids midRaw5

/-- Stored midpoint vectors of Gram slice `6`. -/
def midS6 : List (List ℤ) := decodeMids midRaw6

/-- Stored midpoint vectors of Gram slice `7`. -/
def midS7 : List (List ℤ) := decodeMids midRaw7

/-- Stored midpoint vectors of Gram slice `8`. -/
def midS8 : List (List ℤ) := decodeMids midRaw8

/-- Stored midpoint vectors of Gram slice `9`. -/
def midS9 : List (List ℤ) := decodeMids midRaw9

/-- Stored midpoint vectors of Gram slice `10`. -/
def midS10 : List (List ℤ) := decodeMids midRaw10

/-- Stored midpoint vectors of Gram slice `11`. -/
def midS11 : List (List ℤ) := decodeMids midRaw11

/-- Stored midpoint vectors of Gram slice `12`. -/
def midS12 : List (List ℤ) := decodeMids midRaw12

/-- Stored midpoint vectors of Gram slice `13`. -/
def midS13 : List (List ℤ) := decodeMids midRaw13

/-- Stored midpoint vectors of Gram slice `14`. -/
def midS14 : List (List ℤ) := decodeMids midRaw14

/-- Stored midpoint vectors of Gram slice `15`. -/
def midS15 : List (List ℤ) := decodeMids midRaw15


/-- Angle rows of Gram slice `s`: the `76` one-body rows for `s = 0`, the leaves `57 r .. 57 r + 56`
for `s = r + 1`. -/
def sliceRows : ℕ → List (Array ℕ)
  | 0 => oneBodyAngleTableArr.toList
  | r + 1 => (leafAngleTableArr.toList.drop (57 * r)).take 57

/-- Coefficients of Gram slice `s`. -/
def coeffsSl : ℕ → List ℤ
  | 0 => coeffsSlice0
  | r + 1 => coeffsLeafSlice r

/-- Stored midpoint vectors of Gram slice `s`. -/
def midSl : ℕ → List (List ℤ)
  | 0 => midS0
  | 1 => midS1
  | 2 => midS2
  | 3 => midS3
  | 4 => midS4
  | 5 => midS5
  | 6 => midS6
  | 7 => midS7
  | 8 => midS8
  | 9 => midS9
  | 10 => midS10
  | 11 => midS11
  | 12 => midS12
  | 13 => midS13
  | 14 => midS14
  | 15 => midS15
  | _ => []

/-- Partial Gram matrix of slice `s`. -/
def gramSl : ℕ → List (List ℤ)
  | 0 => gramSlice0
  | 1 => gramSlice1
  | 2 => gramSlice2
  | 3 => gramSlice3
  | 4 => gramSlice4
  | 5 => gramSlice5
  | 6 => gramSlice6
  | 7 => gramSlice7
  | 8 => gramSlice8
  | 9 => gramSlice9
  | 10 => gramSlice10
  | 11 => gramSlice11
  | 12 => gramSlice12
  | 13 => gramSlice13
  | 14 => gramSlice14
  | 15 => gramSlice15
  | _ => []

/-- Stored coefficients of slice `s`. -/
def coefSl : ℕ → List ℤ
  | 0 => coefSt0
  | 1 => coefSt1
  | 2 => coefSt2
  | 3 => coefSt3
  | 4 => coefSt4
  | 5 => coefSt5
  | 6 => coefSt6
  | 7 => coefSt7
  | 8 => coefSt8
  | 9 => coefSt9
  | 10 => coefSt10
  | 11 => coefSt11
  | 12 => coefSt12
  | 13 => coefSt13
  | 14 => coefSt14
  | 15 => coefSt15
  | _ => []

/-- The stored coefficients of slice `s` equal the decoded ones. -/
def coefOk (s : ℕ) : Bool := listIntBeq (coeffsSl s) (coefSl s)

/-- Gram check of slice `s` against the stored coefficients and midpoints. -/
def gramSliceOk (s : ℕ) : Bool := checkGramSlice (coefSl s) (midSl s) (gramSl s)

/-- Sum of a list of integer matrices. -/
def gramSumList : List (List (List ℤ)) → List (List ℤ)
  | [] => []
  | g :: gs => addMatInt g (gramSumList gs)

/-- The sixteen partial Gram matrices add up to `gramTotal`. -/
def gramTotalOk : Bool := matIntBeq (gramSumList ((List.range 16).map gramSl)) gramTotal

/-- Midpoint radius `≤ 88` of one enclosure. -/
def radiusOk (iv : ℤ × ℤ) : Bool :=
  decide (iv.2 - (iv.1 + iv.2) / 2 ≤ 88 ∧ (iv.1 + iv.2) / 2 - iv.1 ≤ 88)

/-- One pass over a row of enclosures: stored midpoint matches and radius bound. -/
def rowCheck : List (ℤ × ℤ) → List ℤ → Bool
  | [], [] => true
  | iv :: ivs, m :: ms => intBeq (fastMidpoint iv) m && radiusOk iv && rowCheck ivs ms
  | _, _ => false

/-- Row checks over a list of angle rows and stored midpoint vectors. -/
def checkRows : List (Array ℕ) → List (List ℤ) → Bool
  | [], [] => true
  | r :: rs, m :: ms => rowCheck (givensLeafIv r.toList) m && checkRows rs ms
  | _, _ => false

lemma rowCheck_sound : ∀ {ivs : List (ℤ × ℤ)} {ms : List ℤ}, rowCheck ivs ms = true →
    ivs.map fastMidpoint = ms ∧ ∀ iv ∈ ivs, radiusOk iv = true
  | [], [], _ => by simp
  | iv :: ivs, m :: ms, h => by
      simp only [rowCheck, Bool.and_eq_true, intBeq_eq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      obtain ⟨h4, h5⟩ := rowCheck_sound h3
      refine ⟨by rw [List.map_cons, h1, h4], ?_⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h2
      · exact h5 x hx
  | [], _ :: _, h => by simp [rowCheck] at h
  | _ :: _, [], h => by simp [rowCheck] at h

lemma checkRows_sound : ∀ {rows : List (Array ℕ)} {ms : List (List ℤ)}, checkRows rows ms = true →
    rows.length = ms.length ∧ ∀ i < rows.length,
      (givensLeafIv (rows.getD i #[]).toList).map fastMidpoint = ms.getD i [] ∧
        ∀ iv ∈ givensLeafIv (rows.getD i #[]).toList, radiusOk iv = true
  | [], [], _ => by simp
  | r :: rs, m :: ms, h => by
      simp only [checkRows, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨h3, h4⟩ := checkRows_sound h2
      refine ⟨by simp [h3], ?_⟩
      intro i hi
      cases i with
      | zero => simpa using rowCheck_sound h1
      | succ i =>
          have := h4 i (by simpa using hi)
          simpa using this
  | [], _ :: _, h => by simp [checkRows] at h
  | _ :: _, [], h => by simp [checkRows] at h

/-- Row check of rows `[a, a + n)` of slice `s` against the stored midpoint vectors. -/
def rowChunkOk (s a n : ℕ) : Bool :=
  checkRows (((sliceRows s).drop a).take n) (((midSl s).drop a).take n)

/-- Row check of rows `[a, ∞)` of slice `s`. -/
def rowTailOk (s a : ℕ) : Bool :=
  checkRows ((sliceRows s).drop a) ((midSl s).drop a)

end QC14.RouteA.LiUpper
