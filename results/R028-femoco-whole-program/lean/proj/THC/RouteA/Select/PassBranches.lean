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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, NoNegSOSWalkAux.lean and NoNegSOSAndSuperWalk.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.PassRay
public import THC.RouteA.Select.PassCount
public import THC.RouteA.Select.PassComm
public import THC.RouteA.Select.IdealMux

/-!
# `PassBranches`: branch behaviour and counts of the Li `SELECT` pass (QC14 route A, U7 phase I)

Ray-level behaviour of `liPassPure` on each branch class (two-body, one-body at `σ_in = 0`,
idle one-body, padding), the involution and electron-sector facts, and the A4 `T` counts.
-/

@[expose] public section

namespace QC14.RouteA.Select

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QC14.RouteA.Select.Pass
open QC14.RouteA.Select.Router (liInFirstPass)
open Operator Matrix Circuit QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

/-- T count of one Li `SELECT` step (two passes and the four Bell `CSWAP_76` blocks). -/
def liSelectStepTCount : ℕ := 39664

/-- T count of one pass without its two Bell `CSWAP_76` blocks. -/
def liCoreTCount : ℕ := 4 * 981 + 2 * 75 * 102

theorem liCoreTCount_eq_pass (oddPass : Bool) :
    liCoreTCount = (liCanonicalSelectPass oddPass).count .T - 2 * liPassCswap.count .T := by
  rw [count_liCanonicalSelectPass_t, liPassCswap_count_t]
  rfl

theorem liSelectStepTCount_eq_core : liCoreTCount + liCoreTCount +
    4 * 304 = liSelectStepTCount := by
  rfl

/-- Two-body branch: the pass is the ideal `SELECT` up to the inner negation sign. -/
theorem liPass_mulVec_twoBody {wOuter wInner2 : ℕ} (oddPass : Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (hxo' : ((rXoLoc wOuter).extractIndex o').val < 285) :
    (liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet ψ o' m =
      (if liNegInPadded (liRcBits (liXoEquiv ((rXoLoc wOuter).extractIndex o')))
          ((rBLoc wInner2).extractIndex m) then (-1 : ℂ) else 1) •
        ((liIdealSelect wOuter wInner2).1 *ᵥ embedKet ψ o' m) := by
  have h361 : ((rXoLoc wOuter).extractIndex o').val < 361 := by omega
  rw [liPassPure_mulVec_embedKet, liIdealSelect_mulVec_embedKet]
  unfold liPassBranch liSelectBranch
  rw [ite_eq_left hxo', ite_eq_left h361]
  split_ifs with hn
  · rw [unitary_neg_val, Matrix.neg_mulVec, ← Select.embedKet_smul, neg_one_smul]
  · rw [one_smul]

/-- One-body branch at `σ_in = 0`: the pass of matching parity applies the `σ_in = 1` branch. -/
theorem liPass_mulVec_oneBody_sigZero {wOuter wInner2 : ℕ} (oddPass : Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h285 : 285 ≤ ((rXoLoc wOuter).extractIndex o').val)
    (h361 : ((rXoLoc wOuter).extractIndex o').val < 361)
    (hSi : (rSigInLoc wInner2).extractIndex m = 0) :
    let br1 := liBranchUnitary (liXoEquiv ((rXoLoc wOuter).extractIndex o'))
      ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m) 1
    (liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet ψ o' m =
      if xor (liInFirstPass ((rXoLoc wOuter).extractIndex o')) oddPass then
        embedKet (br1.1 *ᵥ ψ) o' m else embedKet ψ o' m := by
  dsimp only
  rw [liPassPure_mulVec_embedKet]
  unfold liPassBranch
  rw [ite_eq_right (Nat.not_lt.mpr h285), hSi, decide_eq_true h361]
  by_cases hp : liInFirstPass ((rXoLoc wOuter).extractIndex o') = true <;>
    cases oddPass <;> simp [hp]

/-- One-body branch at `σ_in = 0`: the two passes together apply the `σ_in = 1` branch once. -/
theorem liPassBwd_mul_liPassFwd_oneBody_sigZero {wOuter wInner2 : ℕ}
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h285 : 285 ≤ ((rXoLoc wOuter).extractIndex o').val)
    (h361 : ((rXoLoc wOuter).extractIndex o').val < 361)
    (hSi : (rSigInLoc wInner2).extractIndex m = 0) :
    let br1 := liBranchUnitary (liXoEquiv ((rXoLoc wOuter).extractIndex o'))
      ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m) 1
    (liPassBwd wOuter wInner2 * liPassFwd wOuter wInner2).1 *ᵥ embedKet ψ o' m =
      embedKet (br1.1 *ᵥ ψ) o' m := by
  dsimp only [liPassFwd, liPassBwd]
  rw [Submonoid.coe_mul, ← Matrix.mulVec_mulVec, liPassPure_mulVec_embedKet,
    liPassPure_mulVec_embedKet, Matrix.mulVec_mulVec, ← Submonoid.coe_mul]
  unfold liPassBranch
  simp only [ite_eq_right (Nat.not_lt.mpr h285), hSi, decide_eq_true h361]
  by_cases hp : liInFirstPass ((rXoLoc wOuter).extractIndex o') = true <;> simp [hp]

/-- Idle one-body branch: `σ_in = 1`, or `σ_in = 0` in the pass of the other parity. -/
theorem liPass_mulVec_oneBody_idle {wOuter wInner2 : ℕ} (oddPass : Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h285 : 285 ≤ ((rXoLoc wOuter).extractIndex o').val)
    (h361 : ((rXoLoc wOuter).extractIndex o').val < 361)
    (hIdle : (rSigInLoc wInner2).extractIndex m = 1 ∨
      xor (liInFirstPass ((rXoLoc wOuter).extractIndex o')) oddPass = false) :
    (liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet ψ o' m = embedKet ψ o' m := by
  rw [liPassPure_mulVec_embedKet]
  unfold liPassBranch
  rw [ite_eq_right (Nat.not_lt.mpr h285)]
  have hc : ((((rSigInLoc wInner2).extractIndex m) == 0) &&
      xor (liInFirstPass ((rXoLoc wOuter).extractIndex o'))
        (decide (((rXoLoc wOuter).extractIndex o').val < 361) && oddPass)) = false := by
    rcases hIdle with h1 | h2
    · rw [h1]
      rfl
    · rw [decide_eq_true h361, Bool.true_and, h2, Bool.and_false]
  rw [hc, ite_eq_right Bool.false_ne_true, Submonoid.coe_one, Matrix.one_mulVec]

/-- Padding branch `x ≥ 361`: the pass and the ideal `SELECT` are both the identity. -/
theorem liPass_mulVec_padding {wOuter wInner2 : ℕ} (oddPass : Bool)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2))
    (h361 : 361 ≤ ((rXoLoc wOuter).extractIndex o').val) :
    (liPassPure oddPass wOuter wInner2).1 *ᵥ embedKet ψ o' m = embedKet ψ o' m ∧
      (liIdealSelect wOuter wInner2).1 *ᵥ embedKet ψ o' m = embedKet ψ o' m := by
  refine ⟨liPass_mulVec_ge361 oddPass ψ o' m h361, ?_⟩
  rw [liIdealSelect_mulVec_embedKet]
  unfold liSelectBranch
  rw [ite_eq_right (Nat.not_lt.mpr h361), Submonoid.coe_one, Matrix.one_mulVec]

/-- The one-body branch at `σ_in = 0` is the identity. -/
theorem liBranchUnitary_oneBody_sigZero (xo : Fin (2 ^ 9)) (so : Fin 2) (b : Fin (2 ^ 6))
    (h76 : xo.val < 76) : liBranchUnitary xo so b 0 = 1 := by
  apply Subtype.ext
  have hob : liIsOneBody xo = true := by
    simp [liIsOneBody, h76]
  have hph : liNegPhase xo b 0 = false := by
    simp [liNegPhase, hob]
  have hen : liEnabled xo b 0 = false := by
    simp [liEnabled, hob]
  rw [liBranchUnitary_val, hph, hen]
  simp

@[simp] theorem liPassBranch_mul_self (oddPass : Bool) (xo' : Fin (2 ^ 9)) (so : Fin 2)
    (b : Fin (2 ^ 6)) (si : Fin 2) :
    liPassBranch oddPass xo' so b si * liPassBranch oddPass xo' so b si = 1 := by
  unfold liPassBranch
  split_ifs
  · rw [neg_mul_neg]
    exact liBranchUnitary_mul_self _ _ _ _
  · exact liBranchUnitary_mul_self _ _ _ _
  · exact liBranchUnitary_mul_self _ _ _ _
  · exact mul_one 1

@[simp] theorem liPassPure_mul_self (oddPass : Bool) (wOuter wInner2 : ℕ) :
    liPassPure oddPass wOuter wInner2 * liPassPure oddPass wOuter wInner2 = 1 :=
  Subtype.ext <| matrix_eq_of_mulVec_single fun g ↦ by
    rw [single_eq_embedKet g, Submonoid.coe_mul, ← Matrix.mulVec_mulVec,
      liPassPure_mulVec_embedKet, liPassPure_mulVec_embedKet,
      Matrix.mulVec_mulVec, ← Submonoid.coe_mul, liPassBranch_mul_self]
    simp only [Submonoid.coe_one, Matrix.one_mulVec]

theorem liPassBranch_comm_electronSectorProjector (oddPass : Bool) (xo' : Fin (2 ^ 9))
    (so : Fin 2) (b : Fin (2 ^ 6)) (si : Fin 2) (η : ℕ) :
    (liPassBranch oddPass xo' so b si).1 * electronSectorProjector (2 * 76) η =
      electronSectorProjector (2 * 76) η * (liPassBranch oddPass xo' so b si).1 := by
  unfold liPassBranch
  split_ifs
  · rw [unitary_neg_val, neg_mul, mul_neg, liBranchUnitary_comm_electronSectorProjector]
  · exact liBranchUnitary_comm_electronSectorProjector _ _ _ _ η
  · exact liBranchUnitary_comm_electronSectorProjector _ _ _ _ η
  · rw [Submonoid.coe_one, one_mul, mul_one]

end QC14.RouteA.Select
