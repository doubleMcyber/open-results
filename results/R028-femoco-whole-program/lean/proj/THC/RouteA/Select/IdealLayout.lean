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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, BlockEncoding.lean, ZeroRcHotPrepMid21Fast.lean, MobiusSubcubeWalk.lean, Outer8TwoRotWalk.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.BellPrelim
public import THC.RouteA.Qpe.Layout

/-!
# Li block-encoding register layout (QC14 route A, unit U7 phase A)

`rSys` (152 wires), `rOut = (x_o : 9, g_out, sigma_out)` and `rMid = (b : 6, g_in, sigma_in)`,
the product states `embedKet`, and the multiplexed `PREP_mid` of the four-step `U_B`.
`splitBlockEquiv` comes from `THC.RouteA.Qpe.Layout`; `muxUnitary` comes from
`THC.RouteA.Select.BellPrelim`.
-/

@[expose] public section

namespace QC14.RouteA.Select

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QC14.RouteA.Qpe.BlockEncodingCore (splitBlockEquiv splitBlockEquiv_fst splitBlockEquiv_snd)

open Operator Matrix Circuit QProg Solution.CleanDyn
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-- High-priority parametric `NeZero (2 ^ k)` instance avoiding unary `Nat.succ` unfolding. -/
instance (priority := 100000) instNeZeroTwoPowUB (k : ℕ) : NeZero (2 ^ k) :=
  ⟨Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos k)⟩

/-! ## Registers -/

/-- Width `9 + w_go + 1` of the outer state-preparation register `rOut = (x_o, g_out, σ_out)`. -/
abbrev mOutUB (w_go : ℕ) : ℕ := 9 + w_go + 1

/-- Width `6 + w_gi + 1` of the inner state-preparation register `rMid = (b, g_in, σ_in)`. -/
abbrev mMidUB (w_gi : ℕ) : ℕ := 6 + w_gi + 1

/-- Combined block-encoding ancilla width `mOutUB w_go + mMidUB w_gi`. -/
abbrev mAncUB (w_go w_gi : ℕ) : ℕ := mOutUB w_go + mMidUB w_gi

/-- Total active qubit count `152 + mAncUB w_go w_gi` of `U_B`. -/
abbrev nUB (w_go w_gi : ℕ) : ℕ := 2 * 76 + mAncUB w_go w_gi

/-- `152`-wire system register `0..151` inside `nUB w_go w_gi`. -/
abbrev rSysUB (w_go w_gi : ℕ) : QRegister (2 * 76) (nUB w_go w_gi) :=
  QRegister.block 0 (2 * 76) (by dsimp [nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- Outer ancilla register `rOut` (`9 + w_go + 1` wires) inside `nUB w_go w_gi`. -/
abbrev rOutUB (w_go w_gi : ℕ) : QRegister (mOutUB w_go) (nUB w_go w_gi) :=
  QRegister.block (2 * 76) (mOutUB w_go) (by dsimp [nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- Inner ancilla register `rMid` (`6 + w_gi + 1` wires) inside `nUB w_go w_gi`. -/
abbrev rMidUB (w_go w_gi : ℕ) : QRegister (mMidUB w_gi) (nUB w_go w_gi) :=
  QRegister.block (2 * 76 + mOutUB w_go) (mMidUB w_gi)
    (by dsimp [nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- Full ancilla register `rAll = rOut ++ rMid` inside `nUB w_go w_gi`. -/
abbrev rAllUB (w_go w_gi : ℕ) : QRegister (mAncUB w_go w_gi) (nUB w_go w_gi) :=
  QRegister.block (2 * 76) (mAncUB w_go w_gi) (by dsimp [nUB, mAncUB, mOutUB, mMidUB]; omega)

/-- Local `x_o` (`9` bits) sub-register of `rOut`. -/
abbrev rXoLoc (w_go : ℕ) : QRegister 9 (mOutUB w_go) :=
  QRegister.block 0 9 (by dsimp [mOutUB]; omega)

/-- Local `σ_out` (`1` bit) sub-register of `rOut`. -/
abbrev rSigOutLoc (w_go : ℕ) : QRegister 1 (mOutUB w_go) :=
  QRegister.block (9 + w_go) 1 (by dsimp [mOutUB]; omega)

/-- Local `b` (`6` bits) sub-register of `rMid`. -/
abbrev rBLoc (w_gi : ℕ) : QRegister 6 (mMidUB w_gi) :=
  QRegister.block 0 6 (by dsimp [mMidUB]; omega)

/-- Local `g_in` (`w_gi` bits) sub-register of `rMid`. -/
abbrev rGInLoc (w_gi : ℕ) : QRegister w_gi (mMidUB w_gi) :=
  QRegister.block 6 w_gi (by dsimp [mMidUB]; omega)

/-- Local `σ_in` (`1` bit) sub-register of `rMid`. -/
abbrev rSigInLoc (w_gi : ℕ) : QRegister 1 (mMidUB w_gi) :=
  QRegister.block (6 + w_gi) 1 (by dsimp [mMidUB]; omega)

/-- Ambient `x_o` (`9` bits) register inside `nUB w_go w_gi`. -/
abbrev rXoUB (w_go w_gi : ℕ) : QRegister 9 (nUB w_go w_gi) :=
  (rOutUB w_go w_gi).compose (rXoLoc w_go)

theorem disjoint_rSysUB_rOutUB (w_go w_gi : ℕ) :
    (rSysUB w_go w_gi).DisjointWires (rOutUB w_go w_gi) := by
  rw [QRegister.disjoint_iff]
  intro i j heq
  have h := congrArg Fin.val heq
  simp [rSysUB, rOutUB] at h
  omega

theorem disjoint_rSysUB_rMidUB (w_go w_gi : ℕ) :
    (rSysUB w_go w_gi).DisjointWires (rMidUB w_go w_gi) := by
  rw [QRegister.disjoint_iff]
  intro i j heq
  have h := congrArg Fin.val heq
  simp [rSysUB, rMidUB] at h
  omega

theorem disjoint_rOutUB_rMidUB (w_go w_gi : ℕ) :
    (rOutUB w_go w_gi).DisjointWires (rMidUB w_go w_gi) := by
  rw [QRegister.disjoint_iff]
  intro i j heq
  have h := congrArg Fin.val heq
  simp [rOutUB, rMidUB] at h
  omega

theorem disjoint_rAllUB_rSysUB (w_go w_gi : ℕ) :
    (rAllUB w_go w_gi).DisjointWires (rSysUB w_go w_gi) := by
  rw [QRegister.disjoint_iff]
  intro i j heq
  have h := congrArg Fin.val heq
  simp [rAllUB, rSysUB] at h
  omega

theorem rAllUB_eq_concat (w_go w_gi : ℕ) :
    rAllUB w_go w_gi =
      (rOutUB w_go w_gi).concat (rMidUB w_go w_gi) (disjoint_rOutUB_rMidUB w_go w_gi) := by
  ext idx
  obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective idx
  · simp [rAllUB, rOutUB]
  · simp [rAllUB, rMidUB]
    omega

/-! ### Computational-basis block splitting and `embedKet` -/

/-- Three-factor computational-basis equivalence `(sys, out, mid)` on `nUB w_go w_gi`. -/
def ubSplitEquiv (w_go w_gi : ℕ) :
    Fin (2 ^ nUB w_go w_gi) ≃
      Fin (2 ^ (2 * 76)) × Fin (2 ^ mOutUB w_go) × Fin (2 ^ mMidUB w_gi) :=
  (splitBlockEquiv (2 * 76) (mAncUB w_go w_gi)).trans
    (Equiv.prodCongr (Equiv.refl _) (splitBlockEquiv (mOutUB w_go) (mMidUB w_gi)))

theorem ubSplitEquiv_apply (w_go w_gi : ℕ) (g : Fin (2 ^ nUB w_go w_gi)) :
    ubSplitEquiv w_go w_gi g =
      ((rSysUB w_go w_gi).extractIndex g,
       (rOutUB w_go w_gi).extractIndex g,
       (rMidUB w_go w_gi).extractIndex g) := by
  have hout : (QRegister.block 0 (mOutUB w_go) (by dsimp [mAncUB]; omega)).extractIndex
      ((rAllUB w_go w_gi).extractIndex g) = (rOutUB w_go w_gi).extractIndex g := by
    rw [← QRegister.extractIndex_compose]
    congr 1; ext i; simp [rAllUB, rOutUB]
  have hmid : (QRegister.block (mOutUB w_go) (mMidUB w_gi) (by dsimp [mAncUB]; omega)).extractIndex
      ((rAllUB w_go w_gi).extractIndex g) = (rMidUB w_go w_gi).extractIndex g := by
    rw [← QRegister.extractIndex_compose]
    congr 1; ext j; simp [rAllUB, rMidUB]; omega
  apply Prod.ext
  · simp only [ubSplitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst,
      Equiv.refl_apply, splitBlockEquiv_fst]
  · apply Prod.ext
    · simp only [ubSplitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
        splitBlockEquiv_fst, splitBlockEquiv_snd]
      exact hout
    · simp only [ubSplitEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_snd,
        splitBlockEquiv_snd]
      exact hmid

/-- Product state `|ψ⟩_sys ⊗ |o⟩_out ⊗ |m⟩_mid` inside `Fin (2 ^ nUB w_go w_gi) → ℂ`. -/
noncomputable def embedKet {w_go w_gi : ℕ}
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    Fin (2 ^ nUB w_go w_gi) → ℂ :=
  fun g ↦
    if (rOutUB w_go w_gi).extractIndex g = o ∧ (rMidUB w_go w_gi).extractIndex g = m then
      ψ ((rSysUB w_go w_gi).extractIndex g)
    else 0

theorem embedKet_zero_zero_eq_tensorState {w_go w_gi : ℕ} (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    embedKet (w_go := w_go) (w_gi := w_gi) ψ 0 0 =
      (rSysUB w_go w_gi).tensorState ψ (Pi.single 0 1) := by
  funext g
  have hiff : ((rOutUB w_go w_gi).extractIndex g = 0 ∧ (rMidUB w_go w_gi).extractIndex g = 0) ↔
      ((rSysUB w_go w_gi).basisSplitEquiv g).2 = 0 := by
    rw [Solution.CleanDyn.extractIndex_eq_zero_iff_basisBits_eq_zero,
      Solution.CleanDyn.extractIndex_eq_zero_iff_basisBits_eq_zero]
    constructor
    · rintro ⟨ho, hm⟩
      funext ⟨w, hw⟩
      change basisBits (nUB w_go w_gi) g w = 0
      have hge : 2 * 76 ≤ w.val := by
        by_contra hlt
        exact hw ⟨⟨w.val, by omega⟩, by ext; simp [rSysUB]⟩
      by_cases hlt : w.val < 2 * 76 + mOutUB w_go
      · have hw_eq : w = (rOutUB w_go w_gi) ⟨w.val - 2 * 76, by omega⟩ := by
          ext; simp [rOutUB]; omega
        rw [hw_eq]
        exact ho _
      · have hw_lt : w.val < nUB w_go w_gi := w.isLt
        have hw_eq : w = (rMidUB w_go w_gi)
            ⟨w.val - (2 * 76 + mOutUB w_go),
              by dsimp [nUB, mAncUB, mOutUB, mMidUB] at hw_lt ⊢; omega⟩ := by
          ext; simp [rMidUB]; omega
        rw [hw_eq]
        exact hm _
    · intro henv
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hnot : (rOutUB w_go w_gi) i ∉ Set.range (rSysUB w_go w_gi).wires := by
          rintro ⟨x, hx⟩; have hv := congrArg Fin.val hx; simp [rSysUB, rOutUB] at hv; omega
        exact congrFun henv ⟨_, hnot⟩
      · have hnot : (rMidUB w_go w_gi) j ∉ Set.range (rSysUB w_go w_gi).wires := by
          rintro ⟨x, hx⟩; have hv := congrArg Fin.val hx; simp [rSysUB, rMidUB] at hv; omega
        exact congrFun henv ⟨_, hnot⟩
  dsimp [embedKet, QRegister.tensorState]
  by_cases h : ((rSysUB w_go w_gi).basisSplitEquiv g).2 = 0
  · simp [hiff.mpr h, h]
  · have hn := mt hiff.mp h
    rcases not_and_or.mp hn with h1 | h2
    · simp [h, h1]
    · simp [h, h2]

@[simp]
theorem embedKet_zero {w_go w_gi : ℕ} (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    embedKet (w_go := w_go) (w_gi := w_gi) 0 o m = 0 := by
  funext g; simp [embedKet]

theorem embedKet_smul {w_go w_gi : ℕ} (c : ℂ) (ψ : Fin (2 ^ (2 * 76)) → ℂ)
    (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    embedKet (c • ψ) o m = c • embedKet ψ o m := by
  funext g; dsimp [embedKet]; split_ifs <;> simp

theorem embedKet_add {w_go w_gi : ℕ} (ψ₁ ψ₂ : Fin (2 ^ (2 * 76)) → ℂ)
    (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    embedKet (ψ₁ + ψ₂) o m = embedKet ψ₁ o m + embedKet ψ₂ o m := by
  funext g; dsimp [embedKet]; split_ifs <;> simp

theorem embedKet_sum {w_go w_gi : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Fin (2 ^ (2 * 76)) → ℂ)
    (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    embedKet (∑ i ∈ s, f i) o m = ∑ i ∈ s, embedKet (f i) o m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih => rw [Finset.sum_cons, Finset.sum_cons, embedKet_add, ih]

private theorem embedMatrix_mulVec_apply_replaceIndex {n m : ℕ} (r : QRegister m n)
    (A : Operator (2 ^ m)) (v : Fin (2 ^ n) → ℂ) (g : Fin (2 ^ n)) :
    (r.embedMatrix A *ᵥ v) g =
      ∑ j : Fin (2 ^ m), A (r.extractIndex g) j * v (r.replaceIndex g j) :=
  r.embedMatrix_mulVec_apply A v g

theorem embedMatrix_rSysUB_mulVec_embedKet {w_go w_gi : ℕ}
    (A : Operator (2 ^ (2 * 76))) (ψ : Fin (2 ^ (2 * 76)) → ℂ)
    (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    ((rSysUB w_go w_gi).embedMatrix A) *ᵥ embedKet ψ o m = embedKet (A *ᵥ ψ) o m := by
  funext g
  rw [embedMatrix_mulVec_apply_replaceIndex]
  have ho (s' : Fin (2 ^ (2 * 76))) :
      (rOutUB w_go w_gi).extractIndex ((rSysUB w_go w_gi).replaceIndex g s') =
        (rOutUB w_go w_gi).extractIndex g :=
    (rOutUB w_go w_gi).extractIndex_replaceIndex_of_disjoint _
      (QRegister.disjoint_comm.mp (disjoint_rSysUB_rOutUB w_go w_gi)) g s'
  have hm (s' : Fin (2 ^ (2 * 76))) :
      (rMidUB w_go w_gi).extractIndex ((rSysUB w_go w_gi).replaceIndex g s') =
        (rMidUB w_go w_gi).extractIndex g :=
    (rMidUB w_go w_gi).extractIndex_replaceIndex_of_disjoint _
      (QRegister.disjoint_comm.mp (disjoint_rSysUB_rMidUB w_go w_gi)) g s'
  have hsum :
      (∑ s' : Fin (2 ^ (2 * 76)),
        A ((rSysUB w_go w_gi).extractIndex g) s' *
          embedKet ψ o m ((rSysUB w_go w_gi).replaceIndex g s')) =
      ∑ s' : Fin (2 ^ (2 * 76)),
        A ((rSysUB w_go w_gi).extractIndex g) s' *
          if (rOutUB w_go w_gi).extractIndex g = o ∧ (rMidUB w_go w_gi).extractIndex g = m then
            ψ s'
          else 0 := by
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    dsimp [embedKet]
    rw [ho, hm, QRegister.extractIndex_replaceIndex]
  rw [hsum]
  dsimp [embedKet]
  by_cases h : (rOutUB w_go w_gi).extractIndex g = o ∧ (rMidUB w_go w_gi).extractIndex g = m
  · simp [h, Matrix.mulVec, dotProduct]
  · simp [h]

theorem embedMatrix_rOutUB_mulVec_embedKet {w_go w_gi : ℕ}
    (B : Operator (2 ^ mOutUB w_go)) (ψ : Fin (2 ^ (2 * 76)) → ℂ)
    (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    ((rOutUB w_go w_gi).embedMatrix B) *ᵥ embedKet ψ o m =
      ∑ o' : Fin (2 ^ mOutUB w_go), (B o' o) • embedKet ψ o' m := by
  funext g
  rw [embedMatrix_mulVec_apply_replaceIndex, Finset.sum_apply]
  have hs (o' : Fin (2 ^ mOutUB w_go)) :
      (rSysUB w_go w_gi).extractIndex ((rOutUB w_go w_gi).replaceIndex g o') =
        (rSysUB w_go w_gi).extractIndex g :=
    (rSysUB w_go w_gi).extractIndex_replaceIndex_of_disjoint _
      (disjoint_rSysUB_rOutUB w_go w_gi) g o'
  have hm (o' : Fin (2 ^ mOutUB w_go)) :
      (rMidUB w_go w_gi).extractIndex ((rOutUB w_go w_gi).replaceIndex g o') =
        (rMidUB w_go w_gi).extractIndex g :=
    (rMidUB w_go w_gi).extractIndex_replaceIndex_of_disjoint _
      (QRegister.disjoint_comm.mp (disjoint_rOutUB_rMidUB w_go w_gi)) g o'
  have hsum :
      (∑ o' : Fin (2 ^ mOutUB w_go),
        B ((rOutUB w_go w_gi).extractIndex g) o' *
          embedKet ψ o m ((rOutUB w_go w_gi).replaceIndex g o')) =
      ∑ o' : Fin (2 ^ mOutUB w_go),
        B ((rOutUB w_go w_gi).extractIndex g) o' *
          if o' = o ∧ (rMidUB w_go w_gi).extractIndex g = m then
            ψ ((rSysUB w_go w_gi).extractIndex g)
          else 0 := by
    refine Finset.sum_congr rfl fun o' _ ↦ ?_
    dsimp [embedKet]
    rw [hs, hm, QRegister.extractIndex_replaceIndex]
  rw [hsum]
  dsimp [embedKet]
  by_cases hmg : (rMidUB w_go w_gi).extractIndex g = m
  · rw [Finset.sum_eq_single o, Finset.sum_eq_single ((rOutUB w_go w_gi).extractIndex g)]
    · simp [hmg]
    · intro o' _ ho'; simp [ho'.symm]
    · simp
    · intro o' _ ho'; simp [ho']
    · simp
  · simp [hmg]

theorem embedMatrix_rMidUB_mulVec_embedKet {w_go w_gi : ℕ}
    (C : Operator (2 ^ mMidUB w_gi)) (ψ : Fin (2 ^ (2 * 76)) → ℂ)
    (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    ((rMidUB w_go w_gi).embedMatrix C) *ᵥ embedKet ψ o m =
      ∑ m' : Fin (2 ^ mMidUB w_gi), (C m' m) • embedKet ψ o m' := by
  funext g
  rw [embedMatrix_mulVec_apply_replaceIndex, Finset.sum_apply]
  have hs (m' : Fin (2 ^ mMidUB w_gi)) :
      (rSysUB w_go w_gi).extractIndex ((rMidUB w_go w_gi).replaceIndex g m') =
        (rSysUB w_go w_gi).extractIndex g :=
    (rSysUB w_go w_gi).extractIndex_replaceIndex_of_disjoint _
      (disjoint_rSysUB_rMidUB w_go w_gi) g m'
  have ho (m' : Fin (2 ^ mMidUB w_gi)) :
      (rOutUB w_go w_gi).extractIndex ((rMidUB w_go w_gi).replaceIndex g m') =
        (rOutUB w_go w_gi).extractIndex g :=
    (rOutUB w_go w_gi).extractIndex_replaceIndex_of_disjoint _
      (disjoint_rOutUB_rMidUB w_go w_gi) g m'
  have hsum :
      (∑ m' : Fin (2 ^ mMidUB w_gi),
        C ((rMidUB w_go w_gi).extractIndex g) m' *
          embedKet ψ o m ((rMidUB w_go w_gi).replaceIndex g m')) =
      ∑ m' : Fin (2 ^ mMidUB w_gi),
        C ((rMidUB w_go w_gi).extractIndex g) m' *
          if (rOutUB w_go w_gi).extractIndex g = o ∧ m' = m then
            ψ ((rSysUB w_go w_gi).extractIndex g)
          else 0 := by
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    dsimp [embedKet]
    rw [hs, ho, QRegister.extractIndex_replaceIndex]
  rw [hsum]
  dsimp [embedKet]
  by_cases hog : (rOutUB w_go w_gi).extractIndex g = o
  · rw [Finset.sum_eq_single m, Finset.sum_eq_single ((rMidUB w_go w_gi).extractIndex g)]
    · simp [hog]
    · intro m' _ hm'; simp [hm'.symm]
    · simp
    · intro m' _ hm'; simp [hm']
    · simp
  · simp [hog]

theorem projMid_mulVec_embedKet {w_go w_gi : ℕ}
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    ((rMidUB w_go w_gi).basisOutcomeProjector 0) *ᵥ embedKet ψ o m =
      if m = 0 then embedKet ψ o 0 else 0 := by
  funext g
  rw [(rMidUB w_go w_gi).basisOutcomeProjector_mulVec]
  by_cases hm0 : m = 0
  · subst hm0
    dsimp [embedKet]
    by_cases hg : (rMidUB w_go w_gi).extractIndex g = 0 <;> simp [hg]
  · simp only [hm0, ↓reduceIte, Pi.zero_apply]
    dsimp [embedKet]
    by_cases hg : (rMidUB w_go w_gi).extractIndex g = 0 <;> simp [hg, Ne.symm hm0]

theorem projAll_mulVec_embedKet {w_go w_gi : ℕ}
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o : Fin (2 ^ mOutUB w_go)) (m : Fin (2 ^ mMidUB w_gi)) :
    ((rAllUB w_go w_gi).basisOutcomeProjector 0) *ᵥ embedKet ψ o m =
      if o = 0 ∧ m = 0 then embedKet ψ 0 0 else 0 := by
  have hall0 (g : Fin (2 ^ nUB w_go w_gi)) :
      (rAllUB w_go w_gi).extractIndex g = 0 ↔
        (rOutUB w_go w_gi).extractIndex g = 0 ∧ (rMidUB w_go w_gi).extractIndex g = 0 := by
    rw [rAllUB_eq_concat, Solution.CleanDyn.extractIndex_eq_zero_iff_basisBits_eq_zero,
      Solution.CleanDyn.extractIndex_eq_zero_iff_basisBits_eq_zero,
      Solution.CleanDyn.extractIndex_eq_zero_iff_basisBits_eq_zero]
    constructor
    · intro h
      exact ⟨fun i ↦ by simpa using h (Fin.castAdd _ i),
        fun j ↦ by simpa using h (Fin.natAdd _ j)⟩
    · rintro ⟨ho, hm⟩ idx
      obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective idx
      · simpa using ho i
      · simpa using hm j
  funext g
  rw [(rAllUB w_go w_gi).basisOutcomeProjector_mulVec]
  by_cases hom : o = 0 ∧ m = 0
  · rcases hom with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    dsimp [embedKet]
    by_cases hg : (rAllUB w_go w_gi).extractIndex g = 0
    · obtain ⟨ho0, hm0⟩ := (hall0 g).mp hg
      simp [hg, ho0, hm0]
    · have hn := mt (hall0 g).mpr hg
      rcases not_and_or.mp hn with ho0 | hm0
      · simp [hg, ho0]
      · simp [hg, hm0]
  · simp only [hom, ↓reduceIte, Pi.zero_apply]
    dsimp [embedKet]
    by_cases hg : (rAllUB w_go w_gi).extractIndex g = 0
    · obtain ⟨ho0, hm0⟩ := (hall0 g).mp hg
      rcases not_and_or.mp hom with ho | hm
      · simp [hg, ho0, hm0, Ne.symm ho]
      · simp [hg, ho0, hm0, Ne.symm hm]
    · simp [hg]

/-! ### Multiplexers -/

@[simp]
theorem muxUnitary_inv {n k_c k_t : ℕ}
    (rCtrl : QRegister k_c n) (rTgt : QRegister k_t n)
    (hdisj : rCtrl.DisjointWires rTgt)
    (F : Fin (2 ^ k_c) → Unitary (2 ^ k_t)) :
    (muxUnitary rCtrl rTgt hdisj F)⁻¹ =
      muxUnitary rCtrl rTgt hdisj (fun c ↦ (F c)⁻¹) := by
  apply Subtype.ext
  change (muxUnitary rCtrl rTgt hdisj F).1ᴴ = _
  dsimp only [muxUnitary]
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hcomm : rCtrl.basisOutcomeProjector c * rTgt.embedMatrix (F c).1ᴴ =
      rTgt.embedMatrix (F c).1ᴴ * rCtrl.basisOutcomeProjector c :=
    rCtrl.embedMatrix_comm_of_disjoint rTgt hdisj (compProj c) (F c).1ᴴ
  rw [Matrix.conjTranspose_mul, rCtrl.basisOutcomeProjector_conjTranspose,
    ← rTgt.embedMatrix_conjTranspose, ← hcomm]
  rfl


/-- Extract `(xo, so, b, si)` from a combined ancilla basis index
`a : Fin (2 ^ mAncUB w_go w_gi)`. -/
def decodeSelectCtrl {w_go w_gi : ℕ} (a : Fin (2 ^ mAncUB w_go w_gi)) :
    Fin (2 ^ 9) × Fin 2 × Fin (2 ^ 6) × Fin 2 :=
  let om := splitBlockEquiv (mOutUB w_go) (mMidUB w_gi) a
  ((rXoLoc w_go).extractIndex om.1,
   (rSigOutLoc w_go).extractIndex om.1,
   (rBLoc w_gi).extractIndex om.2,
   (rSigInLoc w_gi).extractIndex om.2)

/-- The `9` bits (`0..8`) of `rXoLoc wOuter` inside `mOutUB wOuter`
(direct routing). -/
def rXo9Loc (wOuter : ℕ) : QRegister 9 (mOutUB wOuter) :=
  (rXoLoc wOuter).compose (QRegister.block 0 9 (by decide))

/-- The `9` bits (`0..8`) of `rXoUB wOuter wInner2` inside `nUB wOuter wInner2`. -/
def rXo9UB (wOuter wInner2 : ℕ) : QRegister 9 (nUB wOuter wInner2) :=
  (rOutUB wOuter wInner2).compose (rXo9Loc wOuter)

theorem disjoint_rXo9UB_rMidUB (wOuter wInner2 : ℕ) :
    (rXo9UB wOuter wInner2).DisjointWires (rMidUB wOuter wInner2) := by
  rw [QRegister.disjoint_iff]; intro i j hij
  exact (disjoint_rOutUB_rMidUB wOuter wInner2).ne (rXo9Loc wOuter i) j hij

/-- Direct-routing `PREP_mid` multiplexer on the 9-bit outer index. -/
noncomputable abbrev prepMidDirectXo9MuxUnitary (wOuter wInner2 : ℕ)
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)) : Unitary (2 ^ nUB wOuter wInner2) :=
  muxUnitary (rXo9UB wOuter wInner2) (rMidUB wOuter wInner2) (disjoint_rXo9UB_rMidUB wOuter wInner2)
    prepMid

/-- Pure 4-step `U_B` unitary built from a pure `selectPure` unitary. -/
noncomputable def liUbDirectXo9PureUnitary {wOuter wInner2 : ℕ} (prepOutPerm : Unitary
    (2 ^ mOutUB wOuter))
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2)) (selectPure : Unitary (2 ^ nUB wOuter
      wInner2)) :
    Unitary (2 ^ nUB wOuter wInner2) :=
  (prepMidDirectXo9MuxUnitary wOuter wInner2 prepMid)⁻¹ * selectPure *
    prepMidDirectXo9MuxUnitary wOuter wInner2 prepMid * (rOutUB wOuter wInner2).embedUnitary
      prepOutPerm

theorem prepMidDirectXo9MuxUnitary_mulVec_embedKet {wOuter wInner2 : ℕ}
    (prepMid : Fin (2 ^ 9) → Unitary (2 ^ mMidUB wInner2))
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    (prepMidDirectXo9MuxUnitary wOuter wInner2 prepMid).1 *ᵥ embedKet ψ o' m =
      ∑ m' : Fin (2 ^ mMidUB wInner2),
        ((prepMid ((rXo9Loc wOuter).extractIndex o')).1 m' m) • embedKet ψ o' m' := by
  have hxo (g : Fin (2 ^ nUB wOuter wInner2))
      (hne : (rXo9UB wOuter wInner2).extractIndex g ≠ (rXo9Loc wOuter).extractIndex o') :
      embedKet ψ o' m g = 0 := by
    dsimp [embedKet]
    by_cases hc : (rOutUB wOuter wInner2).extractIndex g = o' ∧
      (rMidUB wOuter wInner2).extractIndex g = m
    · exact absurd (by rw [show rXo9UB wOuter wInner2 =
        (rOutUB wOuter wInner2).compose (rXo9Loc wOuter) from rfl,
        QRegister.extractIndex_compose, hc.1]) hne
    · simp [hc]
  unfold prepMidDirectXo9MuxUnitary
  rw [muxUnitary_mulVec_of_proj _ _ _ _ ((rXo9Loc wOuter).extractIndex o') _ hxo,
    embedMatrix_rMidUB_mulVec_embedKet]

end QC14.RouteA.Select
