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

Modified 2026 (QC14 route A): catalytic action of the select witness (U7 phase H).
-/
module

public import THC.RouteA.Select.PassWitCat
public import THC.RouteA.Select.PassWitHigh

/-!
# `PassWitSel`: the select witness acts as the pure pass next to the catalyst

For every control value `d` the branch `liSelG d` acts on `ζ ⊗ φ` as `liBranch17 d` on `ζ`.
The router outputs at `d` are the oracle values, so the branch is the signed reflection core
on the two-body and one-body active rows and the identity elsewhere.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
open QuantumComputation.Specs
open QC14.RouteA.Select.Prefix QC14.RouteA.Select.Router
open QC14.RouteA.Select.CircuitModular.UnsignedGivens
open Operator Matrix
open scoped Matrix

/-! ## Small facts -/

theorem passWit_extract1_val {n : ℕ} (r : QRegister 1 n) (i : Fin (2 ^ n)) :
    (r.extractIndex i).val = (basisBits n i (r 0)).val := by
  have hb := QRegister.basisBits_extractIndex r i 0
  have hlt : (r.extractIndex i).val < 2 := (r.extractIndex i).isLt
  have h0 : basisBits 1 (r.extractIndex i) 0 = ((r.extractIndex i).val : ZMod 2) := by
    rw [basisBits_eq_div_mod]
    simp [Nat.mod_eq_of_lt hlt]
  have hval := congrArg ZMod.val (h0.symm.trans hb)
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] using hval

theorem passWit_extract1_zero {n : ℕ} (r : QRegister 1 n) (i : Fin (2 ^ n)) :
    r.extractIndex i = 0 ↔ basisBits n i (r 0) = 0 := by
  have h0 : ((0 : Fin (2 ^ 1)).val) = 0 := rfl
  rw [Fin.ext_iff, passWit_extract1_val, h0, ZMod.val_eq_zero]

theorem passWit_zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

theorem passWit_zmod2_cases (z : ZMod 2) : z = if decide (z = 1) = true then 1 else 0 := by
  revert z
  decide

theorem liSmallSel_hot (g : Fin 473) : liSmallSel (liSmallHot g) = liGroupW g.succ := by
  apply Fin.ext
  have h0 : (liSmallHot g).val = g.val := by simp [liSmallHot]
  rw [liSmallSel_val, h0, if_pos g.isLt]
  show 1117 + g.val = 1116 + g.succ.val
  rw [Fin.val_succ]
  omega

theorem liSmallSel_sub : liSmallSel liSmallSub = liSubW :=
  Fin.ext (by rw [liSmallSel_val]; exact if_neg (by decide))

theorem liSmallIdx_bit (c : Fin (2 ^ liRouterWidth)) (i : Fin 474) :
    basisBits 474 (liSmallIdx c) i = basisBits liRouterWidth c (liSmallSel i) := by
  unfold liSmallIdx
  rw [Equiv.apply_symm_apply]

theorem passWit_inactive_op (σ : Fin 2) (hi : Bool) (a0 a1 : Fin 75 → ℝ) :
    Reflect.spinEmbed σ (Reflect.hz hi * (Reflect.negLadder a0 a1).1 * Reflect.zMid false *
      (Reflect.posLadder a0 a1).1 * Reflect.hz hi) = 1 := by
  rw [Reflect.mul5_assoc, Reflect.reflectLadder_conj, if_neg (by simp), mul_one,
    Reflect.hz_mul_self, Reflect.spinEmbed]
  split_ifs <;> simp

/-! ## Oracle high bit -/

theorem liOracleHigh_twoBody (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (hx : x.val < 285)
    (hb : b.val < 57) :
    liOracleHigh x b = Angle.highMask (decide (b.val % 2 = 1))
      (Fin.succ ⟨29 * (x.val / 19) + b.val / 2, by omega⟩) := by
  rw [← liHiTab_succ_eq_highMask]
  unfold liOracleHigh liHiTab
  have e1 : (Fin.succ (⟨29 * (x.val / 19) + b.val / 2, by omega⟩ : Fin 473)).val =
      29 * (x.val / 19) + b.val / 2 + 1 := rfl
  have hs : (decide (b.val % 2 = 1)).toNat = b.val % 2 := by
    rcases Nat.mod_two_eq_zero_or_one b.val with h | h <;> simp [h]
  rw [e1, if_pos hx, if_neg (by omega), Nat.add_sub_cancel, if_pos (by omega), hs,
    if_pos (by omega), decide_eq_true hb, Bool.true_and]
  congr 1
  omega

theorem liOracleHigh_oneBody (x : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (h285 : 285 ≤ x.val)
    (h361 : x.val < 361) :
    liOracleHigh x b = Angle.highMask (decide ((x.val - 285) % 2 = 1))
      (Fin.succ ⟨435 + (x.val - 285) / 2, by omega⟩) := by
  rw [← liHiTab_succ_eq_highMask]
  unfold liOracleHigh liHiTab
  have e1 : (Fin.succ (⟨435 + (x.val - 285) / 2, by omega⟩ : Fin 473)).val =
      435 + (x.val - 285) / 2 + 1 := rfl
  have hs : (decide ((x.val - 285) % 2 = 1)).toNat = (x.val - 285) % 2 := by
    rcases Nat.mod_two_eq_zero_or_one (x.val - 285) with h | h <;> simp [h]
  rw [e1, if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel, if_neg (by omega), hs,
    decide_eq_true h361, Bool.true_and]
  exact congrArg liOneHigh (by omega)

/-! ## Branch of the select witness at an oracle output -/

/-- Router outputs of the basis index `c` equal the oracle values `y`. -/
def LiOutEq (c : Fin (2 ^ liRouterWidth)) (y : LiRouterBits) : Prop :=
  (∀ g, basisBits liRouterWidth c (liGroupW g) = y.group g) ∧
    basisBits liRouterWidth c liSubW = y.sub ∧ basisBits liRouterWidth c liSpinW = y.spin ∧
    basisBits liRouterWidth c liTTbW = y.tbAct ∧ basisBits liRouterWidth c liTObW = y.obAct ∧
    basisBits liRouterWidth c liActiveW = y.active ∧ basisBits liRouterWidth c liHighW = y.high ∧
    basisBits liRouterWidth c liNonnegW = y.nonneg

theorem liFMid_branch (oddPass : Bool) (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11)))
    (hpF : ∀ (c : Fin (2 ^ 474)) (ψ : Fin (2 ^ 76) → ℂ),
      (Wp' c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((Reflect.posLadder
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 0 c)
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 1 c)).1 *ᵥ ψ)
          (phaseGradientFineLow 11 3))
    (hnF : ∀ (c : Fin (2 ^ 474)) (ψ : Fin (2 ^ 76) → ℂ),
      (Wn' c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((Reflect.negLadder
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 0 c)
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 1 c)).1 *ᵥ ψ)
          (phaseGradientFineLow 11 3))
    (x : Fin (2 ^ 9)) (so si : Fin 2) (b : Fin (2 ^ 6)) (so' si' : ZMod 2)
    (hso : so = 0 ↔ so' = 0) (hsi : si = 0 ↔ si' = 0)
    (c : Fin (2 ^ liRouterWidth)) (hc : LiOutEq c (liRouterOracle x b so' si' oddPass))
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    (liFMid (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) c).1 *ᵥ
        prodState ψ (phaseGradientFineLow 11 3) =
      prodState ((liPassBranch oddPass x so b si).1 *ᵥ ψ) (phaseGradientFineLow 11 3) := by
  obtain ⟨hg, hs, hsp, ht, ho, ha, hh, hnn⟩ := hc
  set y := liRouterOracle x b so' si' oddPass with hy
  have hσ : ∀ σ : Fin 2, (σ = 0 ↔ y.spin = 0) →
      ((QRegister.singleton liSpinW).extractIndex c = 0 ↔ σ = 0) := fun σ h ↦ by
    rw [passWit_extract1_zero]
    show basisBits liRouterWidth c liSpinW = 0 ↔ σ = 0
    rw [hsp]
    exact h.symm
  have hAct : y.active = y.tbAct + y.obAct := rfl
  -- inactive rows: the branch is the identity on both sides
  have inact : y.tbAct = 0 → y.obAct = 0 → (liPassBranch oddPass x so b si).1 = 1 →
      (liFMid (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) c).1 *ᵥ
          prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((liPassBranch oddPass x so b si).1 *ᵥ ψ) (phaseGradientFineLow 11 3) := by
    intro h1 h2 h3
    have hS0 : (if y.spin = 0 then (0 : Fin 2) else 1) = 0 ↔ y.spin = 0 := by
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
      · exact ⟨fun e ↦ absurd e (by decide), fun e ↦ absurd e h⟩
    rw [liFMid_prodState (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) c _ _ _
      (hpF (liSmallIdx c)) (hnF (liSmallIdx c)) _ (hσ _ hS0) false (decide (y.high = 1))
      (by rw [ha, hAct, h1, h2, add_zero]; rfl) (by rw [hh]; exact passWit_zmod2_cases _) ψ,
      ht, ho, h1, h2, h3, zero_mul, ZMod.val_zero, pow_zero, mul_one, one_smul,
      passWit_inactive_op]
  -- active rows: the branch is the signed reflection core
  have act : ∀ (g : Fin 473) (s : Bool) (σ : Fin 2), liOracleGroup x b = g.succ →
      y.sub = (if s then 1 else 0) → (σ = 0 ↔ y.spin = 0) → y.active = 1 →
      y.high = (if Angle.highMask s g.succ then 1 else 0) →
      ((-1 : ℂ) ^ (y.obAct * y.nonneg).val * (-1 : ℂ) ^ y.tbAct.val) •
          Reflect.spinEmbed σ (Reflect.liCoreOp g s true) = (liPassBranch oddPass x so b si).1 →
      (liFMid (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) c).1 *ᵥ
          prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((liPassBranch oddPass x so b si).1 *ᵥ ψ) (phaseGradientFineLow 11 3) := by
    intro g s σ hG hS hσ' hA hH hE
    have hhot : QC14.RouteA.Select.CircuitModular.UnsignedGivens.ctrlHotBits liSmallHot
        (liSmallIdx c) = Pi.single g 1 := funext fun g' ↦ by
      show basisBits 474 (liSmallIdx c) (liSmallHot g') = (Pi.single g 1 : Fin 473 → ZMod 2) g'
      rw [liSmallIdx_bit, liSmallSel_hot, hg]
      show liBit (g'.succ = liOracleGroup x b) = _
      rw [hG, Pi.single_apply]
      exact if_congr Fin.succ_inj rfl rfl
    have hsub : basisBits 474 (liSmallIdx c) liSmallSub = if s then 1 else 0 := by
      rw [liSmallIdx_bit, liSmallSel_sub, hs, hS]
    obtain ⟨hA0, hA1⟩ :=
      Reflect.liPlaneAngle_oneHot liSmallHot liSmallSub (liSmallIdx c) g s hhot hsub
    rw [liFMid_prodState (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) c _ _ _
      (hpF (liSmallIdx c)) (hnF (liSmallIdx c)) σ (hσ σ hσ') true (Angle.highMask s g.succ)
      (by rw [ha, hA]; rfl) (by rw [hh]; exact hH) ψ, ht, ho, hnn, hA0, hA1, ← hE]
    rfl
  by_cases hx : x.val < 285
  · have hsx : y.spin = si' := by
      show (if 285 ≤ x.val ∧ x.val < 361 then so' else si') = si'
      exact if_neg (fun h ↦ absurd h.1 (by omega))
    have hob : y.obAct = 0 := by
      show liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = oddPass ∧
        si' = 0) = 0
      exact if_neg (fun h ↦ absurd h.1.1 (by omega))
    by_cases hb : b.val < 57
    · -- two-body active
      have htb : y.tbAct = 1 := by
        show liBit (x.val < 285 ∧ b.val < 57) = 1
        exact if_pos ⟨hx, hb⟩
      have hG : liOracleGroup x b = Fin.succ ⟨29 * (x.val / 19) + b.val / 2, by omega⟩ := by
        unfold liOracleGroup
        rw [dif_pos ⟨hx, by omega⟩]
        apply Fin.ext
        rw [Fin.val_succ]
        show 1 + 29 * (x.val / 19) + b.val / 2 = 29 * (x.val / 19) + b.val / 2 + 1
        omega
      refine act ⟨29 * (x.val / 19) + b.val / 2, by omega⟩ (decide (b.val % 2 = 1)) si hG ?_
        (by rw [hsx]; exact hsi) (by rw [hAct, htb, hob, add_zero]) ?_ ?_
      · show liOracleSub x b = _
        unfold liOracleSub
        rw [if_pos hx]
        exact if_congr decide_eq_true_iff.symm rfl rfl
      · show liBit (liOracleHigh x b = true) = _
        rw [liOracleHigh_twoBody x b hx hb]
        rfl
      · obtain ⟨hT1, hT2⟩ := liPassBranch_twoBody_reflect oddPass x so si b hx hb
        rw [hT1, hT2, htb, hob, zero_mul, ZMod.val_zero, pow_zero, one_mul, passWit_zmod2_val_one,
          pow_one, neg_one_smul]
    · -- two-body scalar column: identity
      refine inact (by show liBit (x.val < 285 ∧ b.val < 57) = 0; exact if_neg fun h ↦ hb h.2)
        hob ?_
      have hxe : (liXoEquiv x).val = x.val + 76 := by
        rw [QC14.RouteA.Select.liXoEquiv_val, if_pos hx]
      have hone : liIsOneBody (liXoEquiv x) = false := by
        unfold liIsOneBody
        simp only [decide_eq_false_iff_not]
        omega
      unfold liPassBranch
      rw [if_pos hx]
      by_cases hn : liNegInPadded (liRcBits (liXoEquiv x)) b = true
      · rw [if_pos hn, unitary_neg_val, liBranchUnitary_val]
        simp [liNegPhase, liEnabled, hone, hn, hb]
      · rw [if_neg hn, liBranchUnitary_val]
        simp [liNegPhase, liEnabled, hone, hn, hb]
  · have h285 : 285 ≤ x.val := by omega
    have htb : y.tbAct = 0 := by
      show liBit (x.val < 285 ∧ b.val < 57) = 0
      exact if_neg fun h ↦ hx h.1
    by_cases h361 : x.val < 361
    · have hsx : y.spin = so' := by
        show (if 285 ≤ x.val ∧ x.val < 361 then so' else si') = so'
        exact if_pos ⟨h285, h361⟩
      have hxor_iff : xor (liInFirstPass x) oddPass = true ↔
          decide ((x.val - 285) % 2 = 1) = oddPass := by
        unfold liInFirstPass
        rcases Nat.mod_two_eq_zero_or_one (x.val - 285) with h | h <;> cases oddPass <;>
          simp [h, h285, h361]
      by_cases hsi0 : si = 0
      · by_cases hpar : decide ((x.val - 285) % 2 = 1) = oddPass
        · -- one-body active
          have hob : y.obAct = 1 := by
            show liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = oddPass ∧
              si' = 0) = 1
            exact if_pos ⟨⟨h285, h361⟩, hpar, hsi.mp hsi0⟩
          have hG : liOracleGroup x b = Fin.succ ⟨435 + (x.val - 285) / 2, by omega⟩ := by
            unfold liOracleGroup
            rw [dif_neg (fun h ↦ hx h.1), dif_pos ⟨h285, h361⟩]
            apply Fin.ext
            rw [Fin.val_succ]
            show 436 + (x.val - 285) / 2 = 435 + (x.val - 285) / 2 + 1
            omega
          have hxe : (liXoEquiv x).val = x.val - 285 := by
            rw [QC14.RouteA.Select.liXoEquiv_val, if_neg hx, if_pos h361]
          have hneg : liNeg1bPadded (liXoEquiv x) = !(liNonnegAt (x.val - 285)) := by
            have h1 : (liXoEquiv x).val < 76 := by omega
            have h2 : x.val - 285 < 76 := by omega
            have e : (⟨(liXoEquiv x).val, h1⟩ : Fin 76) = ⟨x.val - 285, h2⟩ := Fin.ext hxe
            unfold liNeg1bPadded liNonnegAt liNeg1b
            rw [dif_pos h1, dif_pos h2, e]
            rcases le_or_gt 0 (oneBodyWeightInt ⟨x.val - 285, h2⟩) with h | h
            · simp [h, not_lt.mpr h]
            · simp [h, not_le.mpr h]
          have hsign : (-1 : ℂ) ^ y.nonneg.val =
              if liNeg1bPadded (liXoEquiv x) then 1 else -1 := by
            rw [hneg]
            show (-1 : ℂ) ^ (liBit ((285 ≤ x.val ∧ x.val < 361) ∧
              liNonnegAt (x.val - 285) = true)).val = _
            cases liNonnegAt (x.val - 285) <;> simp [liBit, h285, h361, passWit_zmod2_val_one]
          subst hsi0
          refine act ⟨435 + (x.val - 285) / 2, by omega⟩ (decide ((x.val - 285) % 2 = 1)) so hG
            ?_ (by rw [hsx]; exact hso) (by rw [hAct, htb, hob, zero_add]) ?_ ?_
          · show liOracleSub x b = _
            unfold liOracleSub
            rw [if_neg hx, if_pos h361]
            exact if_congr decide_eq_true_iff.symm rfl rfl
          · show liBit (liOracleHigh x b = true) = _
            rw [liOracleHigh_oneBody x b h285 h361]
            rfl
          · obtain ⟨hT1, hT2⟩ := liPassBranch_oneBody_reflect oddPass x so b h285 h361
            rw [hT1, if_pos (hxor_iff.mpr hpar), hT2, htb, hob, one_mul, ZMod.val_zero, pow_zero,
              mul_one, hsign]
        · -- one-body row of the other parity: identity
          refine inact htb ?_ ?_
          · show liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = oddPass ∧
              si' = 0) = 0
            exact if_neg fun h ↦ hpar h.2.1
          · subst hsi0
            rw [(liPassBranch_oneBody_reflect oddPass x so b h285 h361).1,
              if_neg fun h ↦ hpar (hxor_iff.mp h)]
      · -- one-body row with `σ_in = 1`: identity
        refine inact htb ?_ ?_
        · show liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = oddPass ∧
            si' = 0) = 0
          exact if_neg fun h ↦ hsi0 (hsi.mpr h.2.2)
        · unfold liPassBranch
          rw [if_neg hx]
          simp [hsi0]
    · -- unused outer index: identity
      refine inact htb ?_ ?_
      · show liBit ((285 ≤ x.val ∧ x.val < 361) ∧ decide ((x.val - 285) % 2 = 1) = oddPass ∧
          si' = 0) = 0
        exact if_neg fun h ↦ h361 h.1.2
      · have hf : liInFirstPass x = false := by
          unfold liInFirstPass
          simp only [decide_eq_false_iff_not]
          omega
        unfold liPassBranch
        rw [if_neg hx, hf]
        simp [h361]

/-! ## Router outputs at a control value -/

theorem liCtrlAssign_router (d : Fin (2 ^ 17)) (k : Fin liRouterWidth) (hk : k.val < 17)
    (j : Fin 17) (hj : j.val = liRouterWireNat k.val - 152) :
    liCtrlAssign d (liPassRouter k) = basisBits 17 d j := by
  unfold liCtrlAssign
  rw [dif_pos (liRouterWire_lt17 k hk)]
  refine congrArg (basisBits 17 d) (Fin.ext ?_)
  show (liPassRouter k).val - 152 = j.val
  rw [liPassRouter_val, hj]

theorem liCtrlAssign_inX (d : Fin (2 ^ 17)) :
    liInX liPassRouter (liCtrlAssign d) = (QRegister.block 0 9 (by omega)).extractIndex d := by
  apply (basisBits 9).injective
  unfold liInX
  rw [Equiv.apply_symm_apply]
  funext i
  rw [QRegister.basisBits_extractIndex]
  refine liCtrlAssign_router d _ (by show i.val < 17; omega) _ ?_
  rw [QRegister.block_apply_val]
  show 0 + i.val = liRouterWireNat i.val - 152
  unfold liRouterWireNat
  rw [if_pos i.isLt]
  omega

theorem liCtrlAssign_inB (d : Fin (2 ^ 17)) :
    liInB liPassRouter (liCtrlAssign d) = (QRegister.block 10 6 (by omega)).extractIndex d := by
  apply (basisBits 6).injective
  unfold liInB
  rw [Equiv.apply_symm_apply]
  funext i
  rw [QRegister.basisBits_extractIndex]
  refine liCtrlAssign_router d _ (by show 9 + i.val < 17; omega) _ ?_
  rw [QRegister.block_apply_val]
  show 10 + i.val = liRouterWireNat (9 + i.val) - 152
  unfold liRouterWireNat
  rw [if_neg (by omega), if_pos (by omega)]
  omega

theorem liCtrlAssign_so (d : Fin (2 ^ 17)) :
    liCtrlAssign d (liPassRouter liSigOutW) =
      basisBits 17 d ((QRegister.block 9 1 (by omega) : QRegister 1 17) 0) :=
  liCtrlAssign_router d _ (by decide) _ (by rw [QRegister.block_apply_val]; rfl)

theorem liCtrlAssign_si (d : Fin (2 ^ 17)) :
    liCtrlAssign d (liPassRouter liSigInW) =
      basisBits 17 d ((QRegister.block 16 1 (by omega) : QRegister 1 17) 0) :=
  liCtrlAssign_router d _ (by decide) _ (by rw [QRegister.block_apply_val]; rfl)

theorem liRIdx_outEq (oddPass : Bool) (d : Fin (2 ^ 17)) :
    LiOutEq (liRIdx oddPass d) (liRouterOracle ((QRegister.block 0 9 (by omega)).extractIndex d)
      ((QRegister.block 10 6 (by omega)).extractIndex d)
      (basisBits 17 d ((QRegister.block 9 1 (by omega) : QRegister 1 17) 0))
      (basisBits 17 d ((QRegister.block 16 1 (by omega) : QRegister 1 17) 0)) oddPass) := by
  obtain ⟨g1, s1, p1, t1, o1, a1, h1, n1⟩ :=
    liRouterAssign_oracle liPassRouter oddPass (liCtrlAssign d) (liCtrlAssign_clean d)
  rw [liCtrlAssign_inX, liCtrlAssign_inB, liCtrlAssign_so, liCtrlAssign_si] at g1 s1 p1 t1 o1 a1 h1 n1
  unfold liRIdx LiOutEq
  simp only [passWit_localIdx_bit]
  exact ⟨g1, s1, p1, t1, o1, a1, h1, n1⟩

/-! ## The select conjunct -/

theorem liSelG_prodState (oddPass : Bool) (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11)))
    (hpF : ∀ (c : Fin (2 ^ 474)) (ψ : Fin (2 ^ 76) → ℂ),
      (Wp' c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((Reflect.posLadder
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 0 c)
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 1 c)).1 *ᵥ ψ)
          (phaseGradientFineLow 11 3))
    (hnF : ∀ (c : Fin (2 ^ 474)) (ψ : Fin (2 ^ 76) → ℂ),
      (Wn' c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((Reflect.negLadder
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 0 c)
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 1 c)).1 *ᵥ ψ)
          (phaseGradientFineLow 11 3))
    (d : Fin (2 ^ 17)) (ζ : Fin (2 ^ (2 * 76)) → ℂ) :
    (liSelG oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) d).1 *ᵥ
        prodState ζ (phaseGradientFineLow 11 3) =
      prodState ((liBranch17 oddPass d).1 *ᵥ ζ) (phaseGradientFineLow 11 3) :=
  liFMid_branch oddPass Wp' Wn' hpF hnF _ _ _ _ _ _
    (passWit_extract1_zero (QRegister.block 9 1 (by omega)) d)
    (passWit_extract1_zero (QRegister.block 16 1 (by omega)) d)
    (liRIdx oddPass d) (liRIdx_outEq oddPass d) ζ

/-- The catalytic select conjunct for the select witness. -/
theorem liSelWit_hSel (oddPass : Bool) (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11)))
    (hpF : ∀ (c : Fin (2 ^ 474)) (ψ : Fin (2 ^ 76) → ℂ),
      (Wp' c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((Reflect.posLadder
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 0 c)
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 1 c)).1 *ᵥ ψ)
          (phaseGradientFineLow 11 3))
    (hnF : ∀ (c : Fin (2 ^ 474)) (ψ : Fin (2 ^ 76) → ℂ),
      (Wn' c).1 *ᵥ prodState ψ (phaseGradientFineLow 11 3) =
        prodState ((Reflect.negLadder
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 0 c)
          (Reflect.planeAngle Reflect.liPlaneRow liSmallHot liSmallSub 1 c)).1 *ᵥ ψ)
          (phaseGradientFineLow 11 3)) :
    LiSelCatEqOuterInner 0 0
      (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)))
      (liPassPure oddPass 0 0) := by
  intro u
  rw [liPassPure_eq_mux17]
  exact passWit_mux_prodState ((rAllUB 0 0).compose (liCtrlInAnc 0 0)) (rSysUB 0 0)
    (disjoint_rCtrl17_rSysUB 0 0) liSelCtrl_disj _ (liBranch17 oddPass)
    (phaseGradientFineLow 11 3) (liSelG_prodState oddPass Wp' Wn' hpF hnF) u

end QC14.RouteA.Select.Pass

end
