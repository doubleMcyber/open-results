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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Outer8TwoRotWalk.lean, ParamDyadicOuter13.lean, for the Li instance.
-/
module

public import THC.RouteA.Prep.Alias.Index
public import QuantumComputation.Maths.Basis

/-!
# The Li keep selector and packet weights

The four-bit packet `c` selects one bit of the eight-bit keep threshold, or none. A swap happens
exactly when the selected bit is `0`. With the packet weights `liCoinWeight` the keep branch has
mass `keep` and the swap branch mass `256 - keep`. These are integer facts about the selector; the
coin circuit that realizes the weights belongs to a later phase.
-/

@[expose] public section

namespace QC14.RouteA.Prep

/-- Multiplexer over `GF(2)`: `a` if `sel = 0`, `b` if `sel = 1`. -/
def liMux2 (sel a b : ZMod 2) : ZMod 2 := a + sel * (a + b)

theorem liMux2_zero (a b : ZMod 2) : liMux2 0 a b = a := by simp [liMux2]

theorem liMux2_one (a b : ZMod 2) : liMux2 1 a b = b := by
  revert a b
  decide

/-- Eight-product keep selector on the threshold bits `k` and the packet bits `q`. -/
def liKeepSel8 (k : Fin 8 → ZMod 2) (q : Fin 4 → ZMod 2) : ZMod 2 :=
  let a := liMux2 (q 1) (k 0) (k 5)
  let b := liMux2 (q 1) (k 4) (k 1)
  let c := liMux2 (q 1) (k 6) (k 2)
  let d := liMux2 (q 0) b c
  let e := liMux2 (q 1) (k 3) (k 7)
  let f := liMux2 (q 2) a d
  let h := liMux2 (q 2) e 0
  liMux2 (q 3) f h

/-- Swap-indicator bit (`0` on keep, `1` on swap) for `keep : Fin 256` and `c : Fin 16`. -/
def liSwap8 (keep : Fin 256) (c : Fin 16) : ZMod 2 :=
  1 + liKeepSel8 (basisBits 8 keep) (basisBits 4 c)

/-- Threshold bit read by each packet value; `8` stands for "none" (always swap). -/
def liFib : Fin 16 → ℕ := ![0, 0, 5, 5, 4, 6, 1, 2, 3, 3, 7, 7, 8, 8, 8, 8]

theorem liKeepSel8_basis (k : Fin 8 → ZMod 2) (c : Fin 16) :
    liKeepSel8 k (basisBits 4 c) = if h : liFib c < 8 then k ⟨liFib c, h⟩ else 0 := by
  have hb : ∀ c : Fin 16, basisBits 4 c =
      ![((c.val % 2 : ℕ) : ZMod 2), ((c.val / 2 % 2 : ℕ) : ZMod 2),
        ((c.val / 4 % 2 : ℕ) : ZMod 2), ((c.val / 8 % 2 : ℕ) : ZMod 2)] := by
    intro c
    funext i
    rw [basisBits_eq_div_mod]
    fin_cases i <;> simp
  have h0 : ((0 : ℕ) : ZMod 2) = 0 := Nat.cast_zero
  have h1 : ((1 : ℕ) : ZMod 2) = 1 := Nat.cast_one
  rw [hb c]
  fin_cases c <;>
    simp [liKeepSel8, liFib, h0, h1, liMux2_zero, liMux2_one]

/-- Keep happens exactly when the selected threshold bit is set. -/
theorem liSwap8_eq_zero_iff (keep : Fin 256) (c : Fin 16) :
    liSwap8 keep c = 0 ↔ keep.val.testBit (liFib c) = true := by
  have hz : ∀ b : ZMod 2, 1 + b = 0 ↔ b = 1 := by decide
  unfold liSwap8
  rw [hz, liKeepSel8_basis]
  split_ifs with h
  · rw [basisBits_eq_testBit]
    cases keep.val.testBit (liFib c) <;> decide
  · have h8 : 8 ≤ liFib c := by omega
    have hk : keep.val < 2 ^ liFib c :=
      lt_of_lt_of_le keep.isLt (show 2 ^ 8 ≤ 2 ^ liFib c from Nat.pow_le_pow_right (by decide) h8)
    simp [Nat.testBit_lt_two_pow hk]

def liRoutedIdx (x : Fin 361) (c : Fin 16) : Fin 361 :=
  let kv : Fin 256 := ⟨(liAliasTable x).keep, liAliasKeepLt x⟩
  if liSwap8 kv c = 0 then x else (liAliasTable x).alt

def liCoinWeight : Fin (2 ^ 4) → ℕ :=
  ![0, 1, 0, 32, 16, 64, 2, 4, 4, 4, 64, 64, 0, 0, 0, 1]

theorem liCoinSum : ∑ c : Fin (2 ^ 4), liCoinWeight c = 256 := by decide +kernel

theorem liCoinKeep_testBit :
    ∀ keep : Fin 256,
      (∑ c : Fin 16, if keep.val.testBit (liFib c) = true then liCoinWeight c else 0) =
        keep.val := by
  decide +kernel

theorem liCoinKeep (keep : Fin 256) :
    (∑ c : Fin 16, if liSwap8 keep c = 0 then liCoinWeight c else 0) = keep.val := by
  simp only [liSwap8_eq_zero_iff]
  exact liCoinKeep_testBit keep

theorem liCoinReject (keep : Fin 256) :
    (∑ c : Fin 16, if liSwap8 keep c ≠ 0 then liCoinWeight c else 0) =
      256 - keep.val := by
  have hsplit :
      (∑ c : Fin 16, if liSwap8 keep c = 0 then liCoinWeight c else 0) +
        (∑ c : Fin 16, if liSwap8 keep c ≠ 0 then liCoinWeight c else 0) =
          ∑ c : Fin 16, liCoinWeight c := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    by_cases h : liSwap8 keep c = 0 <;> simp [h]
  have htot : ∑ c : Fin 16, liCoinWeight c = 256 := liCoinSum
  rw [liCoinKeep, htot] at hsplit
  omega

end QC14.RouteA.Prep
