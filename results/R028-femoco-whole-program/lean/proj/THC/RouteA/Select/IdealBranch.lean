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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, BlockEncoding.lean, NoNegSOSWalkAux.lean, Outer8TwoRotWalk.lean, for the Li instance.
-/
module

public import THC.RouteA.Select.IdealLayout
public import THC.RouteA.Select.OrderPerm
public import THC.RouteA.LiSos
public import THC.RouteA.Engine.JordanWignerOrbitalAlgebra
public import THC.RouteA.Engine.AliasComparator

/-!
# Li ideal branches and ideal SELECT (QC14 route A, unit U7 phase A)

Sign and index accessors of the rounded Li DFTHC tables, the `931`-row orbital vector table, the
spin-blocked reflections on `152` system qubits, the signed branch unitaries
`liBranchUnitary (xo, so, b, si)` and the ideal multiplexed `SELECT` `liIdealSelect`.

Mathematical order: one-body rows `0..75`, fragments `76 + rc` with `rc = 19 r + c`. For `b < 57`
the inner column is the two-body leaf `57 r + b`; `b = 57` is the scalar column (identity, its sign
lives in the separate negative-sign phase table); `b = 58..63` carry no weight.
-/

@[expose] public section

namespace QC14.RouteA.Select

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.E8.LiSpec QC14.E8.LiData QC14.RouteA.LiDataArrays

open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore
  (muxUnitary muxUnitary_mulVec_of_proj)
open QC14.RouteA.Qpe.BlockEncodingCore (splitBlockEquiv splitBlockEquiv_fst splitBlockEquiv_snd)

open Operator Matrix Circuit QProg Solution.CleanDyn
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

-- Seal all large literal tables so downstream proofs never unfold them.
attribute [local irreducible] leafAngles1 leafAngles2 leafAngles3 oneBodyAngles outerZ outerF innerW
  sOuterMant sOuterExp sInnerMant sInnerExp leafAngleTableArr oneBodyAngleTableArr outerZArr
  outerFArr innerWArr sOuterMantArr sOuterExpArr sInnerMantArr sInnerExpArr
  oneBodyWeightInt fragmentWeightNat innerMantissa

/-! ## Sign accessors -/

/-- Flat `(rc, b)` view of the inner mantissa, `rc = 19 r + c`. -/
def liInnerMantissaFlat (rc : Fin 285) (b : Fin 58) : ℤ :=
  innerMantissa ⟨rc.val / 19, by omega⟩ ⟨rc.val % 19, by omega⟩ b

/-- Sign bit of the one-body weight (`true` iff negative). -/
def liNeg1b (ℓ : Fin 76) : Bool :=
  decide (oneBodyWeightInt ℓ < 0)

/-- Sign bit of the inner mantissa (`true` iff negative). -/
def liNegIn (rc : Fin 285) (b : Fin 58) : Bool :=
  decide (liInnerMantissaFlat rc b < 0)

/-- Zero-padded `9`-bit extension of `liNeg1b` to `Fin (2 ^ 9)`. -/
def liNeg1bPadded (xo : Fin (2 ^ 9)) : Bool :=
  if h : xo.val < 76 then liNeg1b ⟨xo.val, h⟩ else false

/-- Zero-padded `(9, 6)`-bit extension of `liNegIn` to `Fin (2 ^ 9) → Fin (2 ^ 6) → Bool`. -/
def liNegInPadded (rc : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : Bool :=
  if h : rc.val < 285 ∧ b.val < 58 then liNegIn ⟨rc.val, h.1⟩ ⟨b.val, h.2⟩ else false

/-! ## Row table and spin-blocked reflections -/

/-- Unified `931`-row orbital vector table (`0..75` = `oneBodyVec`, `76..930` = `leafVec`). -/
noncomputable def liRowVector (idx : Fin 931) : Fin 76 → ℝ :=
  if h : idx.val < 76 then
    oneBodyVec ⟨idx.val, h⟩
  else
    leafVec ⟨idx.val - 76, by omega⟩

theorem liRowVector_sum_sq (idx : Fin 931) :
    ∑ p : Fin 76, liRowVector idx p ^ 2 = 1 := by
  unfold liRowVector
  split_ifs with h
  · exact liGivensLeaf_sum_sq (oneBodyAngle ⟨idx.val, h⟩)
  · exact liGivensLeaf_sum_sq (leafAngle ⟨idx.val - 76, by omega⟩)

/-- Spin-`0` system block `0..75` inside the `152`-qubit spin-blocked system space. -/
abbrev rSpin0 : QRegister 76 (2 * 76) := QRegister.block 0 76 (by omega)

/-- Spin-`1` system block `76..151` inside the `152`-qubit spin-blocked system space. -/
abbrev rSpin1 : QRegister 76 (2 * 76) := QRegister.block 76 76 (by omega)

/-- Spin-blocked orbital reflection on `2 * 76` qubits (`singleSpinReflection u` on `rSpin0` or
`rSpin1`). -/
noncomputable def blockedOrbitalReflection (u : Fin 76 → ℝ) (σ : Fin 2) :
    Operator (2 ^ (2 * 76)) :=
  if σ = 0 then
    rSpin0.embedMatrix (singleSpinReflection u)
  else
    rSpin1.embedMatrix (singleSpinReflection u)

@[simp]
theorem blockedOrbitalReflection_conjTranspose (u : Fin 76 → ℝ) (σ : Fin 2) :
    (blockedOrbitalReflection u σ)ᴴ = blockedOrbitalReflection u σ := by
  unfold blockedOrbitalReflection
  split_ifs
  · rw [← rSpin0.embedMatrix_conjTranspose, singleSpinReflection_conjTranspose]
  · rw [← rSpin1.embedMatrix_conjTranspose, singleSpinReflection_conjTranspose]

theorem blockedOrbitalReflection_mul_self {u : Fin 76 → ℝ} (hu : ∑ p, u p ^ 2 = 1) (σ : Fin 2) :
    blockedOrbitalReflection u σ * blockedOrbitalReflection u σ = 1 := by
  unfold blockedOrbitalReflection
  split_ifs
  · rw [← rSpin0.embedMatrix_mul, singleSpinReflection_mul_self hu, rSpin0.embedMatrix_one]
  · rw [← rSpin1.embedMatrix_mul, singleSpinReflection_mul_self hu, rSpin1.embedMatrix_one]

theorem fswapUninterleave_conj_orbitalReflection (u : Fin 76 → ℝ) (σ : Fin 2) :
    (fswapUninterleave 76).eval.1 * orbitalReflection 76 u σ * (fswapUninterleave 76).eval.1ᴴ =
      blockedOrbitalReflection u σ := by
  fin_cases σ
  · exact fswapUninterleave_conj_orbitalReflection_zero 76 u
  · exact fswapUninterleave_conj_orbitalReflection_one 76 u

theorem blockedOrbitalReflection_comm_electronSectorProjector2
    (u : Fin 76 → ℝ) (σ : Fin 2) (η : ℕ) :
    blockedOrbitalReflection u σ * electronSectorProjector (2 * 76) η =
      electronSectorProjector (2 * 76) η * blockedOrbitalReflection u σ := by
  let U := (fswapUninterleave 76).eval
  have hU1 : U.1ᴴ * U.1 = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact U.2.1
  have hsec : U.1 * electronSectorProjector (2 * 76) η * U.1ᴴ =
      electronSectorProjector (2 * 76) η :=
    fswapUninterleave_conj_electronSectorProjector 76 η
  rw [← fswapUninterleave_conj_orbitalReflection u σ]
  calc (U.1 * orbitalReflection 76 u σ * U.1ᴴ) * electronSectorProjector (2 * 76) η
      = (U.1 * orbitalReflection 76 u σ * U.1ᴴ) *
          (U.1 * electronSectorProjector (2 * 76) η * U.1ᴴ) := by rw [hsec]
    _ = U.1 * (orbitalReflection 76 u σ * (U.1ᴴ * U.1) *
          electronSectorProjector (2 * 76) η) * U.1ᴴ := by simp only [Matrix.mul_assoc]
    _ = U.1 * (electronSectorProjector (2 * 76) η * (U.1ᴴ * U.1) *
          orbitalReflection 76 u σ) * U.1ᴴ := by
        have horb : orbitalReflection 76 u σ = OrbitalBridge.orbitalReflection 76 u σ := rfl
        rw [hU1, mul_one, mul_one, horb,
          OrbitalBridge.orbitalReflection_comm_electronSectorProjector 76 η u σ]
    _ = (U.1 * electronSectorProjector (2 * 76) η * U.1ᴴ) *
          (U.1 * orbitalReflection 76 u σ * U.1ᴴ) := by simp only [Matrix.mul_assoc]
    _ = electronSectorProjector (2 * 76) η *
          (U.1 * orbitalReflection 76 u σ * U.1ᴴ) := by rw [hsec]

/-! ## `SELECT` index logic and branch unitary -/

/-- One-body branch flag `x_o < 76` (mathematical order). -/
def liIsOneBody (xo : Fin (2 ^ 9)) : Bool :=
  decide (xo.val < 76)

/-- `9`-bit inner fragment index `rc(x_o)` (`0` when `x_o < 76`, `(x_o - 76) % 512` otherwise). -/
def liRcBits (xo : Fin (2 ^ 9)) : Fin (2 ^ 9) :=
  ⟨if xo.val < 76 then 0 else (xo.val - 76) % 512, by split_ifs <;> omega⟩

/-- Outer group `r = rc / 19`, clamped to `0` on the unsupported values `rc ≥ 285`. -/
def liRDivOfRc (rc : Fin (2 ^ 9)) : Fin 15 :=
  if h : rc.val / 19 < 15 then ⟨rc.val / 19, h⟩ else 0

theorem liRDivOfRc_eq_div (rc : Fin (2 ^ 9)) (h : rc.val < 285) :
    (liRDivOfRc rc).val = rc.val / 19 := by
  unfold liRDivOfRc
  rw [dite_eq_left (show rc.val / 19 < 15 by omega)]

/-- `931`-row table index `rowIdx(x_o, b)` (`x_o` for one-body, `76 + 57 r + min(b, 56)` for
two-body). -/
def liRowIdx (xo : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) : Fin 931 :=
  if h : xo.val < 76 then
    ⟨xo.val, by omega⟩
  else
    ⟨76 + 57 * (liRDivOfRc (liRcBits xo)).val + min b.val 56, by omega⟩

/-- Reflection enable bit `en_R` (`σ_in == 1` for one-body, `b < 57` for two-body). -/
def liEnabled (xo : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (si : Fin 2) : Bool :=
  if liIsOneBody xo then decide (si = 1) else decide (b.val < 57)

/-- Spin-swap control `σ_sel` (`σ_out` for one-body, `σ_in` for two-body). -/
def liSpin (xo : Fin (2 ^ 9)) (so si : Fin 2) : Fin 2 :=
  if liIsOneBody xo then so else si

/-- Phase negation bit `negPhase` (`(σ_in == 1) && !neg1b(x_o)` for one-body,
`negIn(rc, b)` for the scalar column and `!negIn(rc, b)` for `b < 57`). -/
def liNegPhase (xo : Fin (2 ^ 9)) (b : Fin (2 ^ 6)) (si : Fin 2) : Bool :=
  if liIsOneBody xo then
    decide (si = 1) && !(liNeg1bPadded xo)
  else
    xor (liNegInPadded (liRcBits xo) b) (decide (b.val < 57))

/-- Bundled involutory Hermitian `Unitary (2 ^ (2 * 76))` for `blockedOrbitalReflection` on
`liRowVector idx`. -/
noncomputable def liBlockedRowReflection (idx : Fin 931) (σ : Fin 2) :
    Unitary (2 ^ (2 * 76)) :=
  ⟨blockedOrbitalReflection (liRowVector idx) σ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      blockedOrbitalReflection_conjTranspose]
    exact blockedOrbitalReflection_mul_self (liRowVector_sum_sq idx) σ⟩

/-- Signed branch unitary on `2 * 76` system qubits for `(xo, so, b, si)`. -/
noncomputable def liBranchUnitary (xo : Fin (2 ^ 9)) (so : Fin 2)
    (b : Fin (2 ^ 6)) (si : Fin 2) : Unitary (2 ^ (2 * 76)) :=
  let phase : ℂ := if liNegPhase xo b si then -1 else 1
  let base : Operator (2 ^ (2 * 76)) :=
    if liEnabled xo b si then
      (liBlockedRowReflection (liRowIdx xo b) (liSpin xo so si)).1
    else 1
  ⟨phase • base, by
    have hp : star phase * phase = 1 := by
      dsimp [phase]; split_ifs <;> norm_num
    have hb : base * baseᴴ = 1 := by
      dsimp [base]
      split_ifs
      · rw [← Matrix.star_eq_conjTranspose]
        exact (liBlockedRowReflection _ _).2.2
      · simp
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      smul_mul_smul_comm, mul_comm phase (star phase), hp, one_smul, hb]⟩

@[simp]
theorem liBranchUnitary_conjTranspose (xo : Fin (2 ^ 9)) (so : Fin 2)
    (b : Fin (2 ^ 6)) (si : Fin 2) :
    (liBranchUnitary xo so b si).1ᴴ = (liBranchUnitary xo so b si).1 := by
  dsimp only [liBranchUnitary, liBlockedRowReflection]
  rw [Matrix.conjTranspose_smul]
  have hp : star (if liNegPhase xo b si then (-1 : ℂ) else 1) =
      if liNegPhase xo b si then (-1 : ℂ) else 1 := by
    split_ifs <;> norm_num
  have hb : (if liEnabled xo b si then
        blockedOrbitalReflection (liRowVector (liRowIdx xo b)) (liSpin xo so si)
      else (1 : Operator (2 ^ (2 * 76))))ᴴ =
      if liEnabled xo b si then
        blockedOrbitalReflection (liRowVector (liRowIdx xo b)) (liSpin xo so si)
      else 1 := by
    split_ifs
    · exact blockedOrbitalReflection_conjTranspose _ _
    · exact Matrix.conjTranspose_one
  rw [hp, hb]

theorem liBranchUnitary_mul_self (xo : Fin (2 ^ 9)) (so : Fin 2)
    (b : Fin (2 ^ 6)) (si : Fin 2) :
    liBranchUnitary xo so b si * liBranchUnitary xo so b si = 1 := by
  apply Subtype.ext
  have hInv : (liBranchUnitary xo so b si).1 * (liBranchUnitary xo so b si).1ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (liBranchUnitary xo so b si).2.2
  simpa only [Submonoid.coe_mul, Submonoid.coe_one, liBranchUnitary_conjTranspose] using hInv

theorem liBranchUnitary_comm_electronSectorProjector (xo : Fin (2 ^ 9)) (so : Fin 2)
    (b : Fin (2 ^ 6)) (si : Fin 2) (η : ℕ) :
    (liBranchUnitary xo so b si).1 * electronSectorProjector (2 * 76) η =
      electronSectorProjector (2 * 76) η * (liBranchUnitary xo so b si).1 := by
  dsimp only [liBranchUnitary, liBlockedRowReflection]
  rw [smul_mul_assoc, mul_smul_comm]
  refine congrArg (_ • ·) ?_
  split_ifs
  · exact blockedOrbitalReflection_comm_electronSectorProjector2 _ _ η
  · rw [one_mul, mul_one]

/-! ## Sign handoff, ideal branches and ideal `SELECT` -/

/-- Contract on the separately loaded negative-sign bit table, indexed by the physical outer
index. -/
def LiValidDNegBit (dBit : Fin (2 ^ 9) → Fin (2 ^ 6) → Bool) : Prop :=
  (∀ (xo' : Fin (2 ^ 9)) (b : Fin (2 ^ 6)), xo'.val < 285 → b.val < 58 →
    dBit xo' b = liNegInPadded (liRcBits (liXoEquiv xo')) b) ∧
  (∀ (xo' : Fin (2 ^ 9)) (b : Fin (2 ^ 6)), 285 ≤ xo'.val → dBit xo' b = false)

/-- `< 361`-supported system branch unitary at the physical outer index (`1` on `361 ≤ x`). -/
noncomputable def liSelectBranch (wOuter wInner2 : ℕ) (o' : Fin (2 ^ mOutUB wOuter))
    (m : Fin (2 ^ mMidUB wInner2)) : Unitary (2 ^ (2 * 76)) :=
  if ((rXoLoc wOuter).extractIndex o').val < 361 then
    liBranchUnitary (liXoEquiv ((rXoLoc wOuter).extractIndex o'))
      ((rSigOutLoc wOuter).extractIndex o') ((rBLoc wInner2).extractIndex m)
      ((rSigInLoc wInner2).extractIndex m)
  else 1

/-- `< 361`-supported reference `SELECT` unitary on `nUB wOuter wInner2` (`1` on `361 ≤ x`). -/
noncomputable def liIdealSelect (wOuter wInner2 : ℕ) : Unitary (2 ^ nUB wOuter wInner2) :=
  muxUnitary (rAllUB wOuter wInner2) (rSysUB wOuter wInner2) (disjoint_rAllUB_rSysUB wOuter wInner2)
    fun a ↦
    let ⟨xo', so, b, si⟩ := decodeSelectCtrl a
    if xo'.val < 361 then liBranchUnitary (liXoEquiv xo') so b si else 1

@[simp] theorem liSelectBranch_mul_self (wOuter wInner2 : ℕ) (o' : Fin (2 ^ mOutUB wOuter))
    (m : Fin (2 ^ mMidUB wInner2)) :
    liSelectBranch wOuter wInner2 o' m * liSelectBranch wOuter wInner2 o' m = 1 := by
  dsimp only [liSelectBranch]
  split_ifs
  · exact liBranchUnitary_mul_self _ _ _ _
  · exact mul_one 1

theorem liIdealSelect_mulVec_embedKet {wOuter wInner2 : ℕ}
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) :
    (liIdealSelect wOuter wInner2).1 *ᵥ embedKet ψ o' m =
      embedKet ((liSelectBranch wOuter wInner2 o' m).1 *ᵥ ψ) o' m := by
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
  unfold liIdealSelect
  rw [muxUnitary_mulVec_of_proj _ _ _ _ a₀ _ ha₀, embedMatrix_rSysUB_mulVec_embedKet,
    show decodeSelectCtrl a₀ =
      ((rXoLoc wOuter).extractIndex o', (rSigOutLoc wOuter).extractIndex o',
       (rBLoc wInner2).extractIndex m, (rSigInLoc wInner2).extractIndex m) by simp
         [decodeSelectCtrl, a₀]]
  rfl

theorem liSelectBranch_comm_electronSectorProjector (wOuter wInner2 : ℕ)
    (o' : Fin (2 ^ mOutUB wOuter)) (m : Fin (2 ^ mMidUB wInner2)) (η : ℕ) :
    (liSelectBranch wOuter wInner2 o' m).1 * electronSectorProjector (2 * 76) η =
      electronSectorProjector (2 * 76) η * (liSelectBranch wOuter wInner2 o' m).1 := by
  dsimp only [liSelectBranch]
  split_ifs
  · exact liBranchUnitary_comm_electronSectorProjector _ _ _ _ η
  · simp only [Submonoid.coe_one, one_mul, mul_one]

end QC14.RouteA.Select
