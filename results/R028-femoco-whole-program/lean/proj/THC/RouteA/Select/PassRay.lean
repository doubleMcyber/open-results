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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, BlockEncoding.lean, LowBitPi145Select.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.IdealBranch
public import THC.RouteA.Select.RouterCount
public import THC.RouteA.Select.RouterTruth
public import THC.RouteA.Select.ReflectCount
public import THC.RouteA.Engine.PhaseGradRaySliceBridge

/-!
# `PassRay`: the pure Li pass, its branch actions and the catalyst action (QC14 route A, U7 H)

Ports from DeepMind `BlockEncoding.lean` (`rUBInCat`, `rCatInCat`,
`disjoint_rUBInCat_rCatInCat`, `tensorUBCat`, `embedMatrix_rUBInCat_mulVec_tensorUBCat` and its
private helper, verbatim) and `LowBitPi145Select.lean` (`SelCatEqOuterInner` as
`LiSelCatEqOuterInner`, `2 * 58 => 2 * 76`).  The A3 branch actions of the pure pass and their
ties to the phase-F core `Reflect.spinEmbed (Reflect.liCoreOp g s true)` are new.
-/

@[expose] public section

namespace QC14.RouteA.Select.Pass

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
  (phaseGradientLowFactor)
open QC14.RouteA.Qpe.BlockEncodingCore (splitBlockEquiv splitBlockEquiv_fst splitBlockEquiv_snd)
open QC14.RouteA.Select.Router
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-! ## Catalyst registers (DeepMind ports) -/

/-- The `nUB w_go w_gi` block inside `(nUB w_go w_gi) + k_cat` wires. -/
abbrev rUBInCat (w_go w_gi k_cat : ℕ) : QRegister (nUB w_go w_gi) (nUB w_go w_gi + k_cat) :=
  QRegister.block 0 (nUB w_go w_gi) (by omega)

/-- `k_cat`-qubit catalyst subregister inside `(nUB w_go w_gi) + k_cat` wires. -/
abbrev rCatInCat (w_go w_gi k_cat : ℕ) : QRegister k_cat (nUB w_go w_gi + k_cat) :=
  QRegister.block (nUB w_go w_gi) k_cat (by omega)

theorem disjoint_rUBInCat_rCatInCat (w_go w_gi k_cat : ℕ) :
    (rUBInCat w_go w_gi k_cat).DisjointWires (rCatInCat w_go w_gi k_cat) :=
  QRegister.block_disjoint_of_le 0 (nUB w_go w_gi) (nUB w_go w_gi) k_cat
    (by omega) (by omega) (by omega)

/-- Product state `v ⊗ cat` on `(nUB w_go w_gi) + k_cat` wires. -/
noncomputable def tensorUBCat {w_go w_gi k_cat : ℕ}
    (v : Fin (2 ^ nUB w_go w_gi) → ℂ) (cat : Fin (2 ^ k_cat) → ℂ) :
    Fin (2 ^ (nUB w_go w_gi + k_cat)) → ℂ :=
  fun g ↦ v ((rUBInCat w_go w_gi k_cat).extractIndex g) *
    cat ((rCatInCat w_go w_gi k_cat).extractIndex g)

private theorem embedMatrix_mulVec_apply_replaceIndex {n m : ℕ} (r : QRegister m n)
    (A : Operator (2 ^ m)) (v : Fin (2 ^ n) → ℂ) (g : Fin (2 ^ n)) :
    (r.embedMatrix A *ᵥ v) g =
      ∑ j : Fin (2 ^ m), A (r.extractIndex g) j * v (r.replaceIndex g j) :=
  r.embedMatrix_mulVec_apply A v g

theorem embedMatrix_rUBInCat_mulVec_tensorUBCat {w_go w_gi k_cat : ℕ}
    (A : Operator (2 ^ nUB w_go w_gi))
    (v : Fin (2 ^ nUB w_go w_gi) → ℂ) (cat : Fin (2 ^ k_cat) → ℂ) :
    ((rUBInCat w_go w_gi k_cat).embedMatrix A) *ᵥ tensorUBCat v cat =
      tensorUBCat (A *ᵥ v) cat := by
  funext g
  rw [embedMatrix_mulVec_apply_replaceIndex]
  have hstep :
      (∑ u : Fin (2 ^ nUB w_go w_gi),
        A ((rUBInCat w_go w_gi k_cat).extractIndex g) u *
          tensorUBCat v cat ((rUBInCat w_go w_gi k_cat).replaceIndex g u)) =
      ∑ u : Fin (2 ^ nUB w_go w_gi),
        (A ((rUBInCat w_go w_gi k_cat).extractIndex g) u * v u) *
          cat ((rCatInCat w_go w_gi k_cat).extractIndex g) := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [tensorUBCat]
    have hcat :
        (rCatInCat w_go w_gi k_cat).extractIndex ((rUBInCat w_go w_gi k_cat).replaceIndex g u) =
          (rCatInCat w_go w_gi k_cat).extractIndex g :=
      (rCatInCat w_go w_gi k_cat).extractIndex_replaceIndex_of_disjoint _
        (QRegister.disjoint_comm.mp (disjoint_rUBInCat_rCatInCat w_go w_gi k_cat)) g u
    rw [hcat, QRegister.extractIndex_replaceIndex, mul_assoc]
  rw [hstep, ← Finset.sum_mul]
  rfl

/-- Exact (`0`-error) `11`-qubit phase-gradient catalyst action of `sel` at `(wOuter, wInner2)`. -/
noncomputable abbrev LiSelCatEqOuterInner (wOuter wInner2 : ℕ) (sel :
    Unitary (2 ^ (nUB wOuter wInner2 + 11))) (uP :
    Unitary (2 ^ nUB wOuter wInner2)) : Prop :=
      ∀ u : Fin (2 ^ nUB wOuter wInner2) → ℂ, sel.1 *ᵥ tensorUBCat u
    (phaseGradientLowFactor 11 3) = tensorUBCat (uP.1 *ᵥ u) (phaseGradientLowFactor 11 3)

/-! ## The pure pass -/

/-- Branch of one physical pass at physical `(x, σ_out, b, σ_in)`: two-body fragments without the
inner negation sign, one-body rows of the pass's parity at `σ_in = 0` with the `σ_in = 1` branch,
identity elsewhere. -/
noncomputable def liPassBranch (oddPass : Bool) (xo' : Fin (2 ^ 9)) (so : Fin 2)
    (b : Fin (2 ^ 6)) (si : Fin 2) : Unitary (2 ^ (2 * 76)) :=
  if xo'.val < 285 then
    (if liNegInPadded (liRcBits (liXoEquiv xo')) b then -liBranchUnitary (liXoEquiv xo') so b si
      else liBranchUnitary (liXoEquiv xo') so b si)
  else if (si == 0) && xor (liInFirstPass xo') (decide (xo'.val < 361) && oddPass) then
    liBranchUnitary (liXoEquiv xo') so b 1
  else 1

/-- Pure unitary of one physical pass on `nUB wOuter wInner2` wires. -/
noncomputable def liPassPure (oddPass : Bool) (wOuter wInner2 : ℕ) :
    Unitary (2 ^ nUB wOuter wInner2) :=
  muxUnitary (rAllUB wOuter wInner2) (rSysUB wOuter wInner2) (disjoint_rAllUB_rSysUB wOuter wInner2)
    fun a ↦
    let ⟨xo', so, b, si⟩ := decodeSelectCtrl a
    liPassBranch oddPass xo' so b si

/-- Forward pass (even one-body `k`). -/
noncomputable abbrev liPassFwd (wOuter wInner2 : ℕ) : Unitary (2 ^ nUB wOuter wInner2) :=
  liPassPure false wOuter wInner2

/-- Backward pass (odd one-body `k`). -/
noncomputable abbrev liPassBwd (wOuter wInner2 : ℕ) : Unitary (2 ^ nUB wOuter wInner2) :=
  liPassPure true wOuter wInner2

/-- The pure pass with the `11`-qubit catalyst register left idle. -/
noncomputable def liPassCat (oddPass : Bool) (wOuter wInner2 : ℕ) :
    Unitary (2 ^ (nUB wOuter wInner2 + 11)) :=
  (rUBInCat wOuter wInner2 11).embedUnitary (liPassPure oddPass wOuter wInner2)

/-! ## Helpers (new) -/

theorem unitary_neg_val {N : ℕ} (U : Unitary (2 ^ N)) : (-U).1 = -U.1 := rfl

theorem embedKet_smul {wOuter wInner2 : ℕ} (c : ℂ) (ψ : Fin (2 ^ (2 * 76)) → ℂ)
    (o : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    (embedKet (c • ψ) o m : Fin (2 ^ nUB wOuter wInner2) → ℂ) = c • embedKet ψ o m := by
  funext g
  simp only [embedKet, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem liBranchUnitary_val (xo : Fin (2 ^ 9)) (so : Fin 2) (b : Fin (2 ^ 6)) (si : Fin 2) :
    (liBranchUnitary xo so b si).1 =
      (if liNegPhase xo b si then (-1 : ℂ) else 1) •
        (if liEnabled xo b si then (liBlockedRowReflection (liRowIdx xo b) (liSpin xo so si)).1
          else 1) := rfl

theorem referenceRow_leaf (g : Fin 473) (s : Bool) (hg : g.val < 435)
    (hb : 2 * (g.val % 29) + Angle.half s < 57) :
    Angle.referenceRow g s =
      some (.leaf ⟨57 * (g.val / 29) + (2 * (g.val % 29) + Angle.half s), by omega⟩) := by
  unfold Angle.referenceRow
  rw [dif_pos hg]
  exact dif_pos hb

theorem referenceRow_one (g : Fin 473) (s : Bool) (hg : 435 ≤ g.val) :
    Angle.referenceRow g s = some (.one ⟨Angle.oneIndex g s, by
      have := Angle.half_lt_two s
      have := g.isLt
      unfold Angle.oneIndex
      omega⟩) := by
  unfold Angle.referenceRow
  exact dif_neg (show ¬ g.val < 435 by omega)

theorem half_decide_mod_two (n : ℕ) : Angle.half (decide (n % 2 = 1)) = n % 2 := by
  unfold Angle.half
  by_cases h : n % 2 = 1
  · rw [if_pos (decide_eq_true h)]
    omega
  · rw [if_neg (show ¬ decide (n % 2 = 1) = true by simpa using h)]
    omega

/-! ## Branch actions (A3) -/

theorem liPassPure_mulVec_embedKet {wOuter wInner2 : ℕ} (oddPass : Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    (liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet ψ o' m =
      embedKet ((liPassBranch oddPass ((rXoLoc wOuter).extractIndex o')
        ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m)
        ((rSigInLoc wInner2).extractIndex m)).1 *ᵥ ψ) o' m := by
  let a₀ : Fin (2 ^ mAncUB wOuter wInner2) :=
      (splitBlockEquiv (mOutUB wOuter) (mMidUB wInner2)).symm (o', m)
  have ha₀ (g : Fin (2 ^ nUB wOuter wInner2)) (h : (rAllUB wOuter wInner2).extractIndex g ≠ a₀) :
      embedKet ψ o' m g = 0 := by
    dsimp [embedKet]
    by_contra hnz
    have hc : (rOutUB wOuter wInner2).extractIndex g = o' ∧ (rMidUB wOuter wInner2).extractIndex g =
        m := by
      by_contra hc
      rw [ite_eq_right hc] at hnz
      exact hnz rfl
    apply h
    apply (splitBlockEquiv (mOutUB wOuter) (mMidUB wInner2)).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rw [splitBlockEquiv_fst, ← QRegister.extractIndex_compose,
        show (rAllUB wOuter wInner2).compose
          (QRegister.block 0 (mOutUB wOuter) (by
            dsimp [mAncUB]
            omega)) = rOutUB wOuter wInner2 from
          CoherentAlias.qreg_ext fun i ↦ by simp [rAllUB, rOutUB], hc.1]
    · rw [splitBlockEquiv_snd, ← QRegister.extractIndex_compose,
        show (rAllUB wOuter wInner2).compose
          (QRegister.block (mOutUB wOuter) (mMidUB wInner2) (by
            dsimp [mAncUB]
            omega)) = rMidUB wOuter wInner2 from
          CoherentAlias.qreg_ext fun j ↦ by
            dsimp [rAllUB, rMidUB]
            omega, hc.2]
  unfold liPassPure
  rw [muxUnitary_mulVec_of_proj _ _ _ _ a₀ _ ha₀, embedMatrix_rSysUB_mulVec_embedKet,
    show decodeSelectCtrl a₀ =
      ((rXoLoc wOuter).extractIndex o', (rSigOutLoc wOuter).extractIndex o',
       (rBLoc wInner2).extractIndex m, (rSigInLoc wInner2).extractIndex m) by simp
         [decodeSelectCtrl, a₀]]

theorem liPass_mulVec_twoBody_noNeg {wOuter wInner2 : ℕ} (oddPass : Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (hxo' : ((rXoLoc wOuter).extractIndex o').val < 285) (hb : ((rBLoc wInner2).extractIndex m).val
      < 58) :
    let br := liBranchUnitary (liXoEquiv ((rXoLoc wOuter).extractIndex o'))
      ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m)
      ((rSigInLoc wInner2).extractIndex m)
    (liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet ψ o' m =
      if liNegInPadded (liRcBits (liXoEquiv ((rXoLoc wOuter).extractIndex o')))
          ((rBLoc wInner2).extractIndex m) then (-1 : ℂ) • embedKet (br.1 *ᵥ ψ) o' m
      else embedKet (br.1 *ᵥ ψ) o' m := by
  dsimp only
  rw [liPassPure_mulVec_embedKet]
  unfold liPassBranch
  rw [if_pos hxo']
  split_ifs with hn
  · rw [unitary_neg_val, Matrix.neg_mulVec, ← embedKet_smul, neg_one_smul]
  · rfl

theorem liPass_mulVec_ge285 {wOuter wInner2 : ℕ} (oddPass : Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h285 : 285 ≤ ((rXoLoc wOuter).extractIndex o').val) :
    let xo' := (rXoLoc wOuter).extractIndex o'
    let si := (rSigInLoc wInner2).extractIndex m
    let br1 := liBranchUnitary (liXoEquiv xo') ((rSigOutLoc wOuter).extractIndex o')
      ((rBLoc wInner2).extractIndex m) 1
    (liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet ψ o' m =
      if (si == 0) && xor (liInFirstPass xo') (decide (xo'.val < 361) && oddPass) then
        embedKet (br1.1 *ᵥ ψ) o' m else embedKet ψ o' m := by
  dsimp only
  rw [liPassPure_mulVec_embedKet]
  unfold liPassBranch
  rw [if_neg (show ¬ ((rXoLoc wOuter).extractIndex o').val < 285 by omega)]
  split_ifs
  · rfl
  · simp only [Submonoid.coe_one, Matrix.one_mulVec]

theorem liPass_mulVec_oneBodyZero {wOuter wInner2 : ℕ} (ψ : Fin (2 ^ (2 * 76)) →
    ℂ)
    (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h285 : 285 ≤ ((rXoLoc wOuter).extractIndex o').val)
    (h361 : ((rXoLoc wOuter).extractIndex o').val < 361) (hSi : (rSigInLoc wInner2).extractIndex m =
      0) :
    let xo' := (rXoLoc wOuter).extractIndex o'
    let br1 := liBranchUnitary (liXoEquiv xo') ((rSigOutLoc wOuter).extractIndex o')
      ((rBLoc wInner2).extractIndex m) 1
    (liPassFwd wOuter wInner2).1 *ᵥ embedKet ψ o' m =
        (if liInFirstPass xo' then embedKet (br1.1 *ᵥ ψ) o' m else embedKet ψ o' m) ∧
      (liPassBwd wOuter wInner2).1 *ᵥ embedKet ψ o' m =
        (if !liInFirstPass xo' then embedKet (br1.1 *ᵥ ψ) o' m else embedKet ψ o' m) := by
  dsimp only [liPassFwd, liPassBwd]
  constructor
  · rw [liPassPure_mulVec_embedKet]
    unfold liPassBranch
    rw [if_neg (show ¬ ((rXoLoc wOuter).extractIndex o').val < 285 by omega), hSi]
    by_cases hp : liInFirstPass ((rXoLoc wOuter).extractIndex o') = true <;> simp [hp, h361]
  · rw [liPassPure_mulVec_embedKet]
    unfold liPassBranch
    rw [if_neg (show ¬ ((rXoLoc wOuter).extractIndex o').val < 285 by omega), hSi]
    by_cases hp : liInFirstPass ((rXoLoc wOuter).extractIndex o') = true <;> simp [hp, h361]

theorem liPass_mulVec_ge361 {wOuter wInner2 : ℕ} (oddPass : Bool) (ψ : Fin (2 ^
    (2 *
    76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) (h361 : 361 ≤ ((rXoLoc
    wOuter).extractIndex o').val) : (liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet
      ψ o' m
    = embedKet ψ o' m := by
  rw [liPassPure_mulVec_embedKet]
  unfold liPassBranch
  have hf : liInFirstPass ((rXoLoc wOuter).extractIndex o') = false := by
    unfold liInFirstPass
    simp only [decide_eq_false_iff_not]
    omega
  rw [if_neg (show ¬ ((rXoLoc wOuter).extractIndex o').val < 285 by omega), hf]
  simp [show ¬ ((rXoLoc wOuter).extractIndex o').val < 361 by omega]

/-! ## Ties to the phase-F signed core -/

theorem liPassBranch_twoBody_reflect (oddPass : Bool) (xo' : Fin (2 ^ 9)) (so si : Fin 2)
    (b : Fin (2 ^ 6)) (hx : xo'.val < 285) (hb : b.val < 57) :
    (liPassBranch oddPass xo' so b si).1 =
        -(liBlockedRowReflection (liRowIdx (liXoEquiv xo') b) si).1 ∧
      (liBlockedRowReflection (liRowIdx (liXoEquiv xo') b) si).1 =
        Reflect.spinEmbed si (Reflect.liCoreOp ⟨29 * (xo'.val / 19) + b.val / 2, by omega⟩
          (decide (b.val % 2 = 1)) true) := by
  have hob : (liXoEquiv xo').val = xo'.val + 76 := by
    rw [QC14.RouteA.Select.liXoEquiv_val, if_pos hx]
  have hone : liIsOneBody (liXoEquiv xo') = false := by
    unfold liIsOneBody
    simp only [decide_eq_false_iff_not]
    omega
  constructor
  · unfold liPassBranch
    rw [if_pos hx]
    by_cases hn : liNegInPadded (liRcBits (liXoEquiv xo')) b = true
    · rw [if_pos hn, unitary_neg_val, liBranchUnitary_val]
      simp [liNegPhase, liEnabled, liSpin, hone, hn, hb]
    · rw [if_neg hn, liBranchUnitary_val]
      simp [liNegPhase, liEnabled, liSpin, hone, hn, hb]
  · obtain ⟨rid, hid, hrow⟩ : ∃ rid : Angle.RowId,
        Angle.referenceRow ⟨29 * (xo'.val / 19) + b.val / 2, by omega⟩
          (decide (b.val % 2 = 1)) = some rid ∧
        (Reflect.rowIdx rid).val = 76 + (57 * (xo'.val / 19) + b.val) := by
      have hh := half_decide_mod_two b.val
      refine ⟨_, referenceRow_leaf _ _ (show 29 * (xo'.val / 19) + b.val / 2 < 435 by omega)
        (show 2 * ((29 * (xo'.val / 19) + b.val / 2) % 29) + Angle.half (decide (b.val % 2 = 1))
          < 57 by omega), ?_⟩
      show 76 + (57 * ((29 * (xo'.val / 19) + b.val / 2) / 29) +
        (2 * ((29 * (xo'.val / 19) + b.val / 2) % 29) + Angle.half (decide (b.val % 2 = 1)))) =
          76 + (57 * (xo'.val / 19) + b.val)
      omega
    rw [Reflect.reflectCore_row _ _ si rid hid,
      show liRowIdx (liXoEquiv xo') b = Reflect.rowIdx rid from
        Fin.ext (by rw [liRouter_rowIdx xo' b (Or.inl ⟨hx, hb⟩), if_pos hx, hrow])]

theorem liPassBranch_oneBody_reflect (oddPass : Bool) (xo' : Fin (2 ^ 9)) (so : Fin 2)
    (b : Fin (2 ^ 6)) (h285 : 285 ≤ xo'.val) (h361 : xo'.val < 361) :
    (liPassBranch oddPass xo' so b 0).1 =
        (if xor (liInFirstPass xo') oddPass then
          (if liNeg1bPadded (liXoEquiv xo') then (1 : ℂ) else -1) •
            (liBlockedRowReflection (liRowIdx (liXoEquiv xo') b) so).1
        else 1) ∧
      (liBlockedRowReflection (liRowIdx (liXoEquiv xo') b) so).1 =
        Reflect.spinEmbed so (Reflect.liCoreOp ⟨435 + (xo'.val - 285) / 2, by omega⟩
          (decide ((xo'.val - 285) % 2 = 1)) true) := by
  have hob : (liXoEquiv xo').val = xo'.val - 285 := by
    rw [QC14.RouteA.Select.liXoEquiv_val, if_neg (show ¬ xo'.val < 285 by omega), if_pos h361]
  have hone : liIsOneBody (liXoEquiv xo') = true := by
    unfold liIsOneBody
    simp only [decide_eq_true_eq]
    omega
  constructor
  · unfold liPassBranch
    rw [if_neg (show ¬ xo'.val < 285 by omega)]
    by_cases hc : xor (liInFirstPass xo') oddPass = true
    · rw [if_pos (show (((0 : Fin 2) == 0) && xor (liInFirstPass xo')
          (decide (xo'.val < 361) && oddPass)) = true by simp [h361, hc]), if_pos hc,
        liBranchUnitary_val]
      by_cases hn : liNeg1bPadded (liXoEquiv xo') = true <;>
        simp [liNegPhase, liEnabled, liSpin, hone, hn]
    · rw [if_neg (show ¬ ((((0 : Fin 2) == 0) && xor (liInFirstPass xo')
          (decide (xo'.val < 361) && oddPass)) = true) by simp [h361, hc]), if_neg hc]
      rfl
  · obtain ⟨rid, hid, hrow⟩ : ∃ rid : Angle.RowId,
        Angle.referenceRow ⟨435 + (xo'.val - 285) / 2, by omega⟩
          (decide ((xo'.val - 285) % 2 = 1)) = some rid ∧
        (Reflect.rowIdx rid).val = xo'.val - 285 := by
      have hh := half_decide_mod_two (xo'.val - 285)
      refine ⟨_, referenceRow_one _ _ (show 435 ≤ 435 + (xo'.val - 285) / 2 by omega), ?_⟩
      show 2 * (435 + (xo'.val - 285) / 2 - 435) +
        Angle.half (decide ((xo'.val - 285) % 2 = 1)) = xo'.val - 285
      omega
    rw [Reflect.reflectCore_row _ _ so rid hid,
      show liRowIdx (liXoEquiv xo') b = Reflect.rowIdx rid from
        Fin.ext (by rw [liRouter_rowIdx xo' b (Or.inr ⟨h285, h361⟩), if_neg (show ¬ xo'.val < 285 by omega), hrow])]

/-! ## Catalyst action -/

theorem liPassCat_selCatEq (oddPass : Bool) (wOuter wInner2 : ℕ) :
    LiSelCatEqOuterInner wOuter wInner2 (liPassCat oddPass wOuter wInner2)
      (liPassPure oddPass wOuter wInner2) := by
  intro u
  unfold liPassCat
  rw [QRegister.embedUnitary_val, embedMatrix_rUBInCat_mulVec_tensorUBCat]

theorem liPassCat_selCatEq_inv (oddPass : Bool) (wOuter wInner2 : ℕ) :
    LiSelCatEqOuterInner wOuter wInner2 (liPassCat oddPass wOuter wInner2)⁻¹
      (liPassPure oddPass wOuter wInner2)⁻¹ := by
  intro u
  unfold liPassCat
  rw [← QRegister.embedUnitary_inv, QRegister.embedUnitary_val,
    embedMatrix_rUBInCat_mulVec_tensorUBCat]

end QC14.RouteA.Select.Pass
