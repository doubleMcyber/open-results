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

Modified 2026 (QC14 route A): router high table equals the core high mask (U7 phase H).
-/
module

public import THC.RouteA.Select.PassRay

/-!
# `PassWitHigh`: the router high-bit table is the core's high mask

`liHiTab g.succ s = Angle.highMask s g.succ` for every group: both read bit `13` of angle word
`74` of the reference row (`0` on the unused leaf half).  The angle words have `14` bits, so
`w / 8192 = 1 ↔ 8192 ≤ w`.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QC14.RouteA.Select.Router

theorem passWit_dec_aux (w w' : ℕ) (h : w = w') (hb : w' / 8192 < 2) :
    decide (8192 ≤ w) = decide (w' / 8192 = 1) := by
  subst h
  exact decide_eq_decide.mpr (by omega)

theorem liHiTab_succ_eq_highMask (g : Fin 473) (s : Bool) :
    liHiTab g.succ s = Angle.highMask s g.succ := by
  have hw := Angle.high_mask_correct g s
  have hlt : Angle.highPart g s 74 < 2 :=
    (Angle.selected g s 74).data.high_lt_two (Angle.areaAt g s 74) (Angle.localSlot g s) (74 % 16)
  have hb : Angle.u1Word (Angle.referenceRow g s) 74 / 8192 < 2 := hw.1 ▸ hlt
  rw [hw.2]
  have hs : s.toNat = Angle.half s := by cases s <;> rfl
  have hg0 : ¬ (g.succ.val = 0) := by simp
  unfold liHiTab
  rw [if_neg hg0]
  have hsv : g.succ.val - 1 = g.val := by simp
  simp only [hsv, hs]
  by_cases hg : g.val < 435
  · rw [if_pos hg]
    by_cases hb2 : 2 * (g.val % 29) + Angle.half s < 57
    · rw [if_pos hb2]
      rw [referenceRow_leaf g s hg hb2, Angle.u1Word_eq_packed _ 74 (by norm_num)] at hb ⊢
      unfold liLeafHigh
      rw [dif_pos (by omega)]
      exact passWit_dec_aux _ _ rfl hb
    · rw [if_neg hb2]
      have hnone : Angle.referenceRow g s = none := by
        unfold Angle.referenceRow
        rw [dif_pos hg]
        exact dif_neg hb2
      rw [hnone]
      rfl
  · rw [if_neg hg]
    rw [referenceRow_one g s (by omega), Angle.u1Word_eq_packed _ 74 (by norm_num)] at hb ⊢
    unfold liOneHigh
    have hk : 2 * (g.val - 435) + Angle.half s < 76 := by
      have := Angle.half_lt_two s
      have := g.isLt
      omega
    rw [dif_pos hk]
    exact passWit_dec_aux _ _ rfl hb

end QC14.RouteA.Select.Pass
