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

public import THC.RouteA.LiUpperCore
public import THC.RouteA.LiSosTables
public import THC.RouteA.LiUpperDataW
public import THC.RouteA.LiUpperDataG0
public import THC.RouteA.LiUpperDataG1
public import THC.RouteA.LiUpperDataG2
public import THC.RouteA.LiUpperDataG3

/-!
# Li upper bound: integer certificate definitions (QC14 route A, unit U4)

Section 6 of DeepMind's file (lines 1818-4960) for `liDfthc`: decoders of the packed witness and Gram data, integer
coefficients at the unit `u = 4 lamOuter / (92416 · 14848²)`, integer midpoint vectors at scale `2^20`, and the
boolean checks.  Gram slice `0` holds the `76` one-body vectors, slice `r + 1` the `57` leaves of group `r`.
-/

@[expose] public section

namespace QC14.RouteA.LiUpper

open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays

/-- Unpacks a `76`-entry witness column from four radix-`2^24` words (`19` lanes each, offset `2^23`). -/
def decodeWitCol : List ℕ → List ℤ
  | [w0, w1, w2, w3] =>
      (unpackBase 16777216 19 w0 ++ unpackBase 16777216 19 w1 ++
        unpackBase 16777216 19 w2 ++ unpackBase 16777216 19 w3).map
          fun u ↦ Int.subNatNat u 8388608
  | _ => []

/-- Packed words of the `2` positive witness columns. -/
def lPosRaw : List (List ℕ) := [witRaw0, witRaw1]

/-- Packed words of the `74` negative witness columns. -/
def lNegRaw : List (List ℕ) := [witRaw2, witRaw3, witRaw4, witRaw5, witRaw6, witRaw7, witRaw8, witRaw9, witRaw10, witRaw11, witRaw12, witRaw13, witRaw14, witRaw15, witRaw16, witRaw17, witRaw18, witRaw19, witRaw20, witRaw21, witRaw22, witRaw23, witRaw24, witRaw25, witRaw26, witRaw27, witRaw28, witRaw29, witRaw30, witRaw31, witRaw32, witRaw33, witRaw34, witRaw35, witRaw36, witRaw37, witRaw38, witRaw39, witRaw40, witRaw41, witRaw42, witRaw43, witRaw44, witRaw45, witRaw46, witRaw47, witRaw48, witRaw49, witRaw50, witRaw51, witRaw52, witRaw53, witRaw54, witRaw55, witRaw56, witRaw57, witRaw58, witRaw59, witRaw60, witRaw61, witRaw62, witRaw63, witRaw64, witRaw65, witRaw66, witRaw67, witRaw68, witRaw69, witRaw70, witRaw71, witRaw72, witRaw73, witRaw74, witRaw75]

/-- `2` integer witness columns at scale `2^20` for the positive part of `h1Hat`. -/
def lPosCols : List (List ℤ) := lPosRaw.map decodeWitCol

/-- `74` integer witness columns at scale `2^20` for the negative part of `h1Hat`. -/
def lNegCols : List (List ℤ) := lNegRaw.map decodeWitCol

/-- Fast `x - 2^17`. -/
def fastFromOffset17 (x : ℕ) : ℤ :=
  Int.subNatNat x 131072

@[simp]
lemma fastFromOffset17_eq (x : ℕ) : fastFromOffset17 x = fromOffset 17 x := by
  change Int.subNatNat x 131072 = (x : ℤ) - 2 ^ 17
  rw [Int.subNatNat_eq_coe]
  norm_num

/-- Fast `x - 2^14`. -/
def fastFromOffset14 (x : ℕ) : ℤ :=
  Int.subNatNat x 16384

@[simp]
lemma fastFromOffset14_eq (x : ℕ) : fastFromOffset14 x = fromOffset 14 x := by
  change Int.subNatNat x 16384 = (x : ℤ) - 2 ^ 14
  rw [Int.subNatNat_eq_coe]
  norm_num

/-- Decoded one-body weights `m_k`. -/
def oneBodyIntList : List ℤ :=
  outerZArr.toList.map fastFromOffset17

/-- Decoded outer fragment weights `m_rc` (`15 × 19`). -/
def fragIntMat : List (List ℤ) :=
  outerFArr.toList.map fun row ↦ row.toList.map Int.ofNat

/-- Decoded inner mantissas (`285 × 58`, row `19 r + c`). -/
def innerIntMat : List (List ℤ) :=
  innerWArr.toList.map fun row ↦ row.toList.map fastFromOffset14

/-- Scaled one-body coefficient `55115776 · m_ℓ` on a decoded list. -/
def cOneIntAux (ob : List ℤ) (ℓ : ℕ) : ℤ :=
  Int.mul 55115776 (ob.getD ℓ 0)

/-- Scaled one-body coefficient: `zTilde ℓ = cOneInt ℓ · u`. -/
def cOneInt (ℓ : ℕ) : ℤ :=
  cOneIntAux oneBodyIntList ℓ

/-- Scaled leaf coefficient `Σ_c m_rc m_rc57 m_rcb` at `μ = 57 r + b` on decoded matrices. -/
def cLeafIntAux (fw iw : List (List ℤ)) (μ : ℕ) : ℤ :=
  let r := μ / 57
  let b := μ % 57
  let frow := fw.getD r []
  fastIntSum ((List.range 19).map fun c ↦
    let mrow := iw.getD (19 * r + c) []
    Int.mul (Int.mul (frow.getD c 0) (mrow.getD 57 0)) (mrow.getD b 0))

/-- Scaled leaf coefficient at leaf `μ`. -/
def cLeafInt (μ : ℕ) : ℤ :=
  cLeafIntAux fragIntMat innerIntMat μ

/-- Slice `0` of the coefficients: the `76` one-body weights. -/
def coeffsSlice0 : List ℤ :=
  withListInt oneBodyIntList fun ob ↦ (List.range 76).map (cOneIntAux ob)

/-- Slice `r + 1` of the coefficients: the `57` leaves of group `r`. -/
def coeffsLeafSlice (r : ℕ) : List ℤ :=
  withMatInt fragIntMat fun fw ↦
  withMatInt innerIntMat fun iw ↦
    (List.range 57).map fun b ↦ cLeafIntAux fw iw (57 * r + b)

/-- Fast integer interval midpoint `(lo + hi) / 2`. -/
def fastMidpoint : ℤ × ℤ → ℤ
  | (lo, hi) => Int.ediv (Int.add lo hi) 2

@[simp]
lemma fastMidpoint_eq (iv : ℤ × ℤ) : fastMidpoint iv = (iv.1 + iv.2) / 2 := by
  rcases iv with ⟨lo, hi⟩
  rfl

/-- Integer midpoint vector at scale `2^20` of an angle-table row. -/
def midVecOfRow (row : Array ℕ) : List ℤ :=
  (givensLeafIv row.toList).map fastMidpoint

/-- Slice `0` of the midpoint vectors (`76` one-body vectors). -/
def midVecsSlice0 : List (List ℤ) :=
  oneBodyAngleTableArr.toList.map midVecOfRow

/-- Slice `r + 1` of the midpoint vectors (leaves `57 r .. 57 r + 56`). -/
def midVecsLeafSlice (r : ℕ) : List (List ℤ) :=
  ((leafAngleTableArr.toList.drop (57 * r)).take 57).map midVecOfRow

/-- Scaled two-body scalar `m_rc ((Σ_b |m_b|)² - (Σ_b m_b)²)` of fragment `(r, c)`. -/
def twoBodyTermIntAux (fw iw : List (List ℤ)) (r c : ℕ) : ℤ :=
  let nrc := (fw.getD r []).getD c 0
  let mrow := iw.getD (19 * r + c) []
  forceInt (fastIntSum ((List.range 57).map fun b ↦ Int.ofNat (mrow.getD b 0).natAbs)) fun sAbs ↦
  forceInt (fastIntSum ((List.range 57).map fun b ↦ mrow.getD b 0)) fun sSig ↦
    nrc * (sAbs * sAbs - sSig * sSig)

/-- Scaled two-body scalar of fragment `(r, c)`. -/
def twoBodyTermInt (r c : ℕ) : ℤ :=
  twoBodyTermIntAux fragIntMat innerIntMat r c

/-- Sum of `twoBodyTermInt r c` over the `15 × 19` fragments. -/
def twoBodyTotalInt : ℤ :=
  withMatInt fragIntMat fun fw ↦
  withMatInt innerIntMat fun iw ↦
    fastIntSum ((List.range 15).map fun r ↦
      fastIntSum ((List.range 19).map fun c ↦ twoBodyTermIntAux fw iw r c))

/-- All `76 + 855 = 931` scaled coefficients. -/
def allCoeffsList : List ℤ :=
  withListInt oneBodyIntList fun ob ↦
  withMatInt fragIntMat fun fw ↦
  withMatInt innerIntMat fun iw ↦
    (List.range 76).map (cOneIntAux ob) ++ (List.range 855).map (cLeafIntAux fw iw)

/-- `ℓ¹` sum of all scaled coefficients. -/
def sumAbsC : ℤ :=
  withListInt allCoeffsList fun cs ↦ fastIntSum (cs.map fun x ↦ Int.ofNat x.natAbs)

/-- Squared Frobenius sum of the positive witness columns at scale `2^20`. -/
def sumSqPos : ℤ :=
  withMatInt lPosCols fun cols ↦
    fastIntSum (cols.map fun col ↦ fastIntSum (col.map fun x ↦ Int.mul x x))

/-- Signed weights `+1` (`2` columns) and `-1` (`74` columns). -/
def witnessWeights : List ℤ :=
  List.replicate 2 (1 : ℤ) ++ List.replicate 74 (-1 : ℤ)

/-- Radix `2^96` for SIMD Gram packing. -/
def base96 : ℕ := 79228162514264337593543950336

/-- Weight bias `2^58` for SIMD Gram packing. -/
def bias58 : ℕ := 288230376151711744

/-- Radix `2^80` for the packed symmetric Gram entries. -/
def base80 : ℕ := 1208925819614629174706176

/-- Offset `2^79` for the packed signed Gram entries. -/
def offset79 : ℕ := 604462909807314587353088

/-- Unpacks `4` signed Gram entries per radix-`B` word with offset `off`. -/
def unpackGramWords (B off : ℕ) : List ℕ → List ℤ
  | [] => []
  | w :: ws =>
      forceNat (w % B) fun u0 ↦
      forceNat (w / B) fun w1 ↦
      forceNat (w1 % B) fun u1 ↦
      forceNat (w1 / B) fun w2 ↦
      forceNat (w2 % B) fun u2 ↦
      forceNat (w2 / B) fun u3 ↦
        Int.subNatNat u0 off :: Int.subNatNat u1 off ::
          Int.subNatNat u2 off :: Int.subNatNat u3 off :: unpackGramWords B off ws

/-- Single-pass `List.splitAt` for `List ℤ`. -/
def splitAtNat : ℕ → List ℤ → List ℤ × List ℤ
  | 0, xs => ([], xs)
  | _ + 1, [] => ([], [])
  | k + 1, x :: xs =>
      match splitAtNat k xs with
      | (pre, suf) => (x :: pre, suf)

/-- Splits upper-triangle entries into rows of lengths `k, k - 1, ..., 1`. -/
def splitTriRows : ℕ → List ℤ → List (List ℤ)
  | 0, _ => []
  | k + 1, xs =>
      match splitAtNat (k + 1) xs with
      | (row, rest) => row :: splitTriRows k rest

/-- Reconstructs a symmetric matrix from its upper-triangle rows. -/
def buildSymFromUpper : List (List ℤ) → List (List ℤ)
  | [] => []
  | [] :: us => buildSymFromUpper us
  | (d :: rest) :: us =>
      (d :: rest) :: List.zipWith List.cons rest (buildSymFromUpper us)

/-- Unpacks `732` radix-`2^80` words into a strictly evaluated `76 × 76` symmetric matrix. -/
def decodeSymGram (words : List ℕ) : List (List ℤ) :=
  forceNat base80 fun B ↦
  forceNat offset79 fun off ↦
  withListInt ((unpackGramWords B off words).take 2926) fun flat ↦
  withMatInt (buildSymFromUpper (splitTriRows 76 flat)) fun M ↦ M

/-- Decoded `76 × 76` partial Gram matrix for slice `0`. -/
def gramSlice0 : List (List ℤ) := decodeSymGram gramSlice0Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `1`. -/
def gramSlice1 : List (List ℤ) := decodeSymGram gramSlice1Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `2`. -/
def gramSlice2 : List (List ℤ) := decodeSymGram gramSlice2Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `3`. -/
def gramSlice3 : List (List ℤ) := decodeSymGram gramSlice3Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `4`. -/
def gramSlice4 : List (List ℤ) := decodeSymGram gramSlice4Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `5`. -/
def gramSlice5 : List (List ℤ) := decodeSymGram gramSlice5Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `6`. -/
def gramSlice6 : List (List ℤ) := decodeSymGram gramSlice6Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `7`. -/
def gramSlice7 : List (List ℤ) := decodeSymGram gramSlice7Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `8`. -/
def gramSlice8 : List (List ℤ) := decodeSymGram gramSlice8Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `9`. -/
def gramSlice9 : List (List ℤ) := decodeSymGram gramSlice9Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `10`. -/
def gramSlice10 : List (List ℤ) := decodeSymGram gramSlice10Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `11`. -/
def gramSlice11 : List (List ℤ) := decodeSymGram gramSlice11Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `12`. -/
def gramSlice12 : List (List ℤ) := decodeSymGram gramSlice12Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `13`. -/
def gramSlice13 : List (List ℤ) := decodeSymGram gramSlice13Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `14`. -/
def gramSlice14 : List (List ℤ) := decodeSymGram gramSlice14Raw

/-- Decoded `76 × 76` partial Gram matrix for slice `15`. -/
def gramSlice15 : List (List ℤ) := decodeSymGram gramSlice15Raw

/-- Decoded `76 × 76` total Gram matrix. -/
def gramTotal : List (List ℤ) := decodeSymGram gramTotalRaw

/-- Fast boolean equality on `ℤ`. -/
def intBeq : ℤ → ℤ → Bool
  | Int.ofNat a, Int.ofNat b => Nat.beq a b
  | Int.negSucc a, Int.negSucc b => Nat.beq a b
  | _, _ => false

lemma intBeq_eq {x y : ℤ} : intBeq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [intBeq, Nat.beq_eq]

/-- Fast boolean equality on `List ℤ`. -/
def listIntBeq : List ℤ → List ℤ → Bool
  | [], [] => true
  | x :: xs, y :: ys => intBeq x y && listIntBeq xs ys
  | _, _ => false

lemma listIntBeq_eq : ∀ {xs ys : List ℤ}, listIntBeq xs ys = true ↔ xs = ys
  | [], [] => by simp [listIntBeq]
  | [], _ :: _ => by simp [listIntBeq]
  | _ :: _, [] => by simp [listIntBeq]
  | x :: xs, y :: ys => by simp [listIntBeq, intBeq_eq, listIntBeq_eq]

/-- Fast boolean equality on `List (List ℤ)`. -/
def matIntBeq : List (List ℤ) → List (List ℤ) → Bool
  | [], [] => true
  | r :: rs, s :: ss => listIntBeq r s && matIntBeq rs ss
  | _, _ => false

lemma matIntBeq_eq : ∀ {A B : List (List ℤ)}, matIntBeq A B = true ↔ A = B
  | [], [] => by simp [matIntBeq]
  | [], _ :: _ => by simp [matIntBeq]
  | _ :: _, [] => by simp [matIntBeq]
  | r :: rs, s :: ss => by simp [matIntBeq, listIntBeq_eq, matIntBeq_eq]

/-- Checks that `evalWeightedGram` on `(cs, vs)` equals `target`. -/
def checkGramSlice (cs : List ℤ) (vs target : List (List ℤ)) : Bool :=
  match evalWeightedGram base96 76 1048576 bias58 cs vs with
  | none => false
  | some rows => matIntBeq rows target

/-- Entrywise integer row addition. -/
def addRowInt : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => forceInt (Int.add x y) fun z ↦ z :: addRowInt xs ys

/-- Entrywise integer matrix addition. -/
def addMatInt : List (List ℤ) → List (List ℤ) → List (List ℤ)
  | [], Bs => Bs
  | As, [] => As
  | r :: rs, s :: ss => withListInt (addRowInt r s) fun u ↦ u :: addMatInt rs ss

/-- Checks `n` entries of two rows against the scaled residual bound. -/
def checkRowDiff : ℕ → List ℤ → List ℤ → ℤ → ℤ → ℕ → Bool
  | 0, _, _, _, _, _ => true
  | n + 1, h :: hs, l :: ls, cH, cL, bnd =>
      Nat.ble (Int.sub (Int.mul h cH) (Int.mul l cL)).natAbs bnd &&
        checkRowDiff n hs ls cH cL bnd
  | _ + 1, _, _, _, _, _ => false

/-- Checks `m × n` entries of two matrices against the scaled residual bound. -/
def checkRowsDiff : ℕ → ℕ → List (List ℤ) → List (List ℤ) → ℤ → ℤ → ℕ → Bool
  | 0, _, _, _, _, _, _ => true
  | m + 1, n, hr :: hrs, lr :: lrs, cH, cL, bnd =>
      checkRowDiff n hr lr cH cL bnd && checkRowsDiff m n hrs lrs cH cL bnd
  | _ + 1, _, _, _, _, _, _ => false

/-- Residual check constants: `cH = lamOuter · 2^43`, `cL = 2^43 · 92416 · 55115776`. -/
def checkGramDiffAux (oH oL : Option (List (List ℤ))) : Bool :=
  forceInt 1580918079225663 fun cH ↦
  forceInt 44803599580178348641353728 fun cL ↦
  forceNat 79473030935264914968530031962525 fun bnd ↦
  match oH with
  | none => false
  | some hRows =>
      match oL with
      | none => false
      | some lRows => checkRowsDiff 76 76 hRows lRows cH cL bnd

/-- Kernel check of the uniform residual bound between `gramTotal` and the witness Gram. -/
def checkGramWitDiff : Bool :=
  withMatInt gramTotal fun hRows ↦
    checkGramDiffAux (some hRows)
      (evalWeightedGram base96 76 2097152 bias58 witnessWeights (lPosCols ++ lNegCols))

/-- Kernel check of the scalar totals and witness dimensions. -/
def checkScalarTotals : Bool :=
  intBeq twoBodyTotalInt 7586870031124 &&
    intBeq sumAbsC 2500834705805 &&
    intBeq sumSqPos 32408900658 &&
    Nat.beq lPosCols.length 2 &&
    Nat.beq lNegCols.length 74 &&
    (lPosCols ++ lNegCols).all fun col ↦ Nat.beq col.length 76

/-- Kernel check of table shapes: `75` angles per row, each `< 2^14`. -/
def checkShapes : Bool :=
  Nat.beq oneBodyAngleTableArr.size 76 && Nat.beq leafAngleTableArr.size 855 &&
    (oneBodyAngleTableArr.toList ++ leafAngleTableArr.toList).all fun row ↦
      Nat.beq row.size 75 && row.toList.all fun k ↦ Nat.blt k 16384

/-- Kernel check that every Givens-leaf interval in `rows` has midpoint radius `≤ 88`. -/
def checkRadiiOn (rows : List (Array ℕ)) : Bool :=
  rows.all fun row ↦
    (givensLeafIv row.toList).all fun iv ↦
      decide (iv.2 - (iv.1 + iv.2) / 2 ≤ 88 ∧ (iv.1 + iv.2) / 2 - iv.1 ≤ 88)

end QC14.RouteA.LiUpper
