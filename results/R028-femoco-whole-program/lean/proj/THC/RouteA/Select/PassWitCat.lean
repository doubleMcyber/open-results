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

Modified 2026 (QC14 route A): catalytic action of the middle branch of the Li pass (U7 phase H).
`passWit_swapConj_block0` is copied from `spinSwapUnitary_conj_block0` (qc_common
BlockEncoding.lean) and `passWit_swap_mul_self` from `spinSwapPermUnitary_mul_self_bal145`
(qc_common Balanced160Core145.lean).
-/
module

public import THC.RouteA.Select.PassWitDefs

/-!
# `PassWitCat`: the middle branch on a product state with the catalyst

On `ψ ⊗ φ` (system `152` wires, catalyst `11` wires) the middle branch `liFMid` acts as
`sgn • spinEmbed σ (hz h * N * zMid act * P * hz h)` on `ψ`, when the two plane unitaries act as
`P` and `N` on the spin block next to `φ`.  A mux whose control lies in the left block and whose
branches act this way on `· ⊗ φ` acts on `u ⊗ φ` as the mux of the system actions.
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

/-! ## Generic catalytic lemmas -/

theorem passWit_prodState_sum {k b : ℕ} {ι : Type*} (s : Finset ι) (v : ι → Fin (2 ^ k) → ℂ)
    (φ : Fin (2 ^ b) → ℂ) :
    ∑ i ∈ s, prodState (v i) φ = prodState (∑ i ∈ s, v i) φ := by
  funext g
  simp only [Finset.sum_apply, prodState, prodStateOf, Finset.sum_mul]

/-- A mux with control in the left block and catalytic branches acts as the mux of the system
actions. -/
theorem passWit_mux_prodState {k b kC kT : ℕ} (rC : QRegister kC k) (rT : QRegister kT k)
    (h : rC.DisjointWires rT)
    (h' : ((locLeft k b).compose rC).DisjointWires (muxLiftReg k b rT))
    (G : Fin (2 ^ kC) → Unitary (2 ^ (kT + b))) (F : Fin (2 ^ kC) → Unitary (2 ^ kT))
    (φ : Fin (2 ^ b) → ℂ)
    (hG : ∀ c (ζ : Fin (2 ^ kT) → ℂ), (G c).1 *ᵥ prodState ζ φ = prodState ((F c).1 *ᵥ ζ) φ)
    (u : Fin (2 ^ k) → ℂ) :
    (muxUnitary ((locLeft k b).compose rC) (muxLiftReg k b rT) h' G).1 *ᵥ prodState u φ =
      prodState ((muxUnitary rC rT h F).1 *ᵥ u) φ := by
  change (∑ c, ((locLeft k b).compose rC).basisOutcomeProjector c *
      (muxLiftReg k b rT).embedMatrix (G c).1) *ᵥ prodState u φ =
    prodState ((∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F c).1) *ᵥ u) φ
  rw [Matrix.sum_mulVec, Matrix.sum_mulVec, ← passWit_prodState_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    show (muxLiftReg k b rT).embedMatrix (G c).1 = ((muxLiftReg k b rT).embedUnitary (G c)).1
      from rfl,
    QC14.RouteA.Select.CircuitModular.OneHotMux.passWit_muxLift_mulVec_prodState rT (G c) (F c) φ
      (hG c) u, QRegister.embedUnitary_val]
  simp only [QRegister.basisOutcomeProjector]
  rw [QRegister.embedMatrix_compose, embedMatrix_locLeft_mulVec_prodState]

theorem passWit_sign_prodState {k b : ℕ} (e : Fin (2 ^ (k + b)) → ZMod 2)
    (e' : Fin (2 ^ k) → ZMod 2) (he : ∀ t, e t = e' ((locLeft k b).extractIndex t))
    (ψ : Fin (2 ^ k) → ℂ) (φ : Fin (2 ^ b) → ℂ) :
    (passWitSignU e).1 *ᵥ prodState ψ φ = prodState ((passWitSignU e').1 *ᵥ ψ) φ := by
  have hd : (passWitSignU e).1 = (locLeft k b).embedMatrix (passWitSignU e').1 := by
    rw [passWitSignU_val, passWitSignU_val, QRegister.embedMatrix_diagonal]
    congr 1
    funext t
    rw [he]
  rw [hd, embedMatrix_locLeft_mulVec_prodState]

theorem passWit_locLeft_bit {k b : ℕ} (t : Fin (2 ^ (k + b))) (j : ℕ) (hj : j < k)
    (hj' : j < k + b) :
    basisBits k ((locLeft k b).extractIndex t) ⟨j, hj⟩ = basisBits (k + b) t ⟨j, hj'⟩ := by
  rw [QRegister.basisBits_extractIndex]
  refine congrArg (basisBits (k + b) t) (Fin.ext ?_)
  change 0 + j = j
  omega

theorem passWitSignU_const {k : ℕ} (z : ZMod 2) :
    (passWitSignU (k := k) fun _ ↦ z).1 = ((-1 : ℂ) ^ z.val) • (1 : Operator (2 ^ k)) := by
  rw [passWitSignU_val, Matrix.smul_one_eq_diagonal]

theorem passWit_neg_one_pow_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

/-! ## Registers inside system plus catalyst -/

theorem liSysLoc_eq : liSysLoc = locLeft (2 * 76) 11 := by
  refine QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext ?_)
  change i.val = 0 + i.val
  omega

theorem liSpinCatLoc_eq : liSpinCatLoc = muxLiftReg (2 * 76) 11 rSpin0 := by
  refine QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext ?_)
  change (liSpinCatLoc i).val = (muxLiftReg (2 * 76) 11 rSpin0 i).val
  refine Fin.addCases (motive := fun i ↦
      (liSpinCatLoc i).val = (muxLiftReg (2 * 76) 11 rSpin0 i).val) (fun a ↦ ?_) (fun a ↦ ?_) i
  · have e : (muxLiftReg (2 * 76) 11 rSpin0 (Fin.castAdd 11 a)).val = 0 + (0 + a.val) := by
      unfold muxLiftReg
      rw [QRegister.concat_apply_left]
      rfl
    rw [e, liSpinCatLoc_val, Fin.coe_castAdd, if_pos a.isLt]
    omega
  · have e : (muxLiftReg (2 * 76) 11 rSpin0 (Fin.natAdd 76 a)).val = 2 * 76 + a.val := by
      unfold muxLiftReg
      rw [QRegister.concat_apply_right]
      rfl
    rw [e, liSpinCatLoc_val, Fin.coe_natAdd, if_neg (by omega)]
    omega

/-! ## System sign operators -/

theorem passWit_hzSign (h : Bool) :
    (passWitSignU (k := 2 * 76) fun u ↦ (if h then 1 else 0) *
      (basisBits (2 * 76) u ⟨74, by norm_num⟩ + basisBits (2 * 76) u ⟨75, by norm_num⟩)).1 =
      rSpin0.embedMatrix (Reflect.hz h) := by
  rw [passWitSignU_val]
  cases h
  · rw [Reflect.hz, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
      QRegister.embedMatrix_one]
    simp only [zero_mul, ZMod.val_zero, pow_zero, Matrix.diagonal_one]
  · rw [Reflect.hz, if_pos rfl, if_pos rfl, GivensOps.embedPauliZ_eq_diagonal,
      GivensOps.embedPauliZ_eq_diagonal, Matrix.diagonal_mul_diagonal,
      QRegister.embedMatrix_diagonal]
    congr 1
    funext u
    have e74 : rSpin0 (74 : Fin 76) = (⟨74, by norm_num⟩ : Fin (2 * 76)) := Fin.ext rfl
    have e75 : rSpin0 (75 : Fin 76) = (⟨75, by norm_num⟩ : Fin (2 * 76)) := Fin.ext rfl
    rw [one_mul, passWit_neg_one_pow_add, QRegister.basisBits_extractIndex,
      QRegister.basisBits_extractIndex, e74, e75]

theorem passWit_zMidSign (act : Bool) :
    (passWitSignU (k := 2 * 76) fun u ↦ (if act then 1 else 0) *
      basisBits (2 * 76) u ⟨0, by norm_num⟩).1 = rSpin0.embedMatrix (Reflect.zMid act) := by
  rw [passWitSignU_val]
  cases act
  · rw [Reflect.zMid, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true,
      QRegister.embedMatrix_one]
    simp only [zero_mul, ZMod.val_zero, pow_zero, Matrix.diagonal_one]
  · rw [Reflect.zMid, if_pos rfl, if_pos rfl, GivensOps.embedPauliZ_eq_diagonal,
      QRegister.embedMatrix_diagonal]
    congr 1
    funext u
    have e0 : rSpin0 (0 : Fin 76) = (⟨0, by norm_num⟩ : Fin (2 * 76)) := Fin.ext rfl
    rw [one_mul, QRegister.basisBits_extractIndex, e0]

/-! ## The block swap -/

theorem passWit_swapConj_block0 (N : ℕ) (A : Operator (2 ^ N))
    (h0 : 0 + N ≤ 2 * N := by omega) (h1 : N + N ≤ 2 * N := by omega) :
    (Operator.permutationUnitary (spinSwapEquiv N)).1 *
        (QRegister.block 0 N h0).embedMatrix A *
        (Operator.permutationUnitary (spinSwapEquiv N)).1ᴴ =
      (QRegister.block N N h1).embedMatrix A := by
  have hU_apply (a b : Fin (2 ^ (2 * N))) :
      (Operator.permutationUnitary (spinSwapEquiv N)).1 a b =
        if spinSwapEquiv N b = a then 1 else 0 := by
    have h := congrFun (Operator.permutationUnitary_mulVec_single (spinSwapEquiv N) b (1 : ℂ)) a
    rw [Matrix.mulVec_single_one] at h
    change (Operator.permutationUnitary (spinSwapEquiv N)).1 a b = _ at h
    rw [h, Pi.single_apply]
    by_cases hab : a = spinSwapEquiv N b <;> simp [hab, eq_comm]
  have hinv (a b : Fin (2 ^ (2 * N))) :
      (spinSwapEquiv N b = a) ↔ (b = spinSwapEquiv N a) := by
    rw [← (spinSwapEquiv N).eq_symm_apply, spinSwapEquiv_symm, eq_comm]
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (spinSwapEquiv N j)]
  · rw [Matrix.conjTranspose_apply, hU_apply, ite_eq_left (spinSwapEquiv_involutive N j),
      star_one, mul_one, Matrix.mul_apply, Finset.sum_eq_single (spinSwapEquiv N i)]
    · rw [hU_apply, ite_eq_left (spinSwapEquiv_involutive N i), one_mul,
        QRegister.embedMatrix_apply_of_agreeOutside,
        QRegister.embedMatrix_apply_of_agreeOutside]
      have hex (z : Fin (2 ^ (2 * N))) :
          (QRegister.block 0 N h0).extractIndex (spinSwapEquiv N z) =
            (QRegister.block N N h1).extractIndex z := by
        apply (basisBits N).injective
        funext p
        rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex,
          basisBits_spinSwapEquiv]
        refine congrArg (basisBits (2 * N) z) ?_
        change spinSwapPrefixWireMap N N le_rfl ((QRegister.block 0 N h0).wires p) =
          (QRegister.block N N h1).wires p
        unfold spinSwapPrefixWireMap
        have hp0 : ((QRegister.block 0 N h0).wires p).val < N := by simp
        rw [dite_eq_left hp0]
        ext; simp
      have hagr : (QRegister.block 0 N h0).AgreeOutside (spinSwapEquiv N i) (spinSwapEquiv N j) ↔
          (QRegister.block N N h1).AgreeOutside i j := by
        constructor
        · intro ha w hw
          have hwlt : w.val < N := by
            by_contra hge
            exact hw ⟨⟨w.val - N, by omega⟩, by ext; simp; omega⟩
          let w' : Fin (2 * N) := ⟨N + w.val, by omega⟩
          have hw' : w' ∉ Set.range (QRegister.block 0 N h0).wires := by
            rintro ⟨q, hq⟩; have hv := congrArg Fin.val hq; simp [w'] at hv; omega
          have hstep := ha w' hw'
          rw [basisBits_spinSwapEquiv, basisBits_spinSwapEquiv] at hstep
          have hmap : spinSwapPrefixWirePerm N N le_rfl w' = w := by
            change spinSwapPrefixWireMap N N le_rfl w' = w
            unfold spinSwapPrefixWireMap
            have hn1 : ¬ (w'.val < N) := by dsimp [w']; omega
            have hn2 : N ≤ w'.val ∧ w'.val < N + N := by dsimp [w']; omega
            rw [dite_eq_right hn1, dite_eq_left hn2]
            ext; dsimp [w']; omega
          rwa [hmap] at hstep
        · intro ha w hw
          have hwge : N ≤ w.val := by
            by_contra hlt
            exact hw ⟨⟨w.val, by omega⟩, by ext; simp⟩
          let w' : Fin (2 * N) := ⟨w.val - N, by omega⟩
          have hw' : w' ∉ Set.range (QRegister.block N N h1).wires := by
            rintro ⟨q, hq⟩; have hv := congrArg Fin.val hq; simp [w'] at hv; omega
          have hstep := ha w' hw'
          rw [basisBits_spinSwapEquiv, basisBits_spinSwapEquiv]
          have hmap : spinSwapPrefixWirePerm N N le_rfl w = w' := by
            change spinSwapPrefixWireMap N N le_rfl w = w'
            unfold spinSwapPrefixWireMap
            have hn1 : ¬ (w.val < N) := by omega
            have hn2 : N ≤ w.val ∧ w.val < N + N := by omega
            rw [dite_eq_right hn1, dite_eq_left hn2]
          rwa [hmap]
      rw [hex i, hex j]
      by_cases h : (QRegister.block N N h1).AgreeOutside i j <;> simp [hagr, h]
    · intro k _ hk
      rw [hU_apply, ite_eq_right (mt (hinv i k).mp hk), zero_mul]
    · simp
  · intro l _ hl
    rw [Matrix.conjTranspose_apply, hU_apply, ite_eq_right (mt (hinv j l).mp hl),
      star_zero, mul_zero]
  · simp

theorem passWit_swap_mul_self :
    Operator.permutationUnitary (spinSwapEquiv 76) *
      Operator.permutationUnitary (spinSwapEquiv 76) = 1 := by
  apply Subtype.ext; ext i j
  have h := congrFun (Matrix.mulVec_mulVec (Pi.single j (1 : ℂ))
    (Operator.permutationUnitary (spinSwapEquiv 76)).1
    (Operator.permutationUnitary (spinSwapEquiv 76)).1) i
  rw [Operator.permutationUnitary_mulVec_single, Operator.permutationUnitary_mulVec_single,
    spinSwapEquiv_involutive, Matrix.mulVec_single_one, Matrix.col_apply] at h
  rw [Submonoid.coe_mul, OneMemClass.coe_one, ← h]
  simp only [Matrix.one_apply, Pi.single_apply]

theorem passWit_swap_conjTranspose :
    (Operator.permutationUnitary (spinSwapEquiv 76)).1ᴴ =
      (Operator.permutationUnitary (spinSwapEquiv 76)).1 := by
  have hinv : (Operator.permutationUnitary (spinSwapEquiv 76))⁻¹ =
      Operator.permutationUnitary (spinSwapEquiv 76) :=
    inv_eq_of_mul_eq_one_right passWit_swap_mul_self
  calc (Operator.permutationUnitary (spinSwapEquiv 76)).1ᴴ =
        ((Operator.permutationUnitary (spinSwapEquiv 76))⁻¹).1 := rfl
    _ = _ := by rw [hinv]

theorem passWit_swap76_conj (A : Operator (2 ^ 76)) :
    (Operator.permutationUnitary (spinSwapEquiv 76)).1 * rSpin0.embedMatrix A *
        (Operator.permutationUnitary (spinSwapEquiv 76)).1 = rSpin1.embedMatrix A := by
  have h := passWit_swapConj_block0 76 A
  rw [passWit_swap_conjTranspose] at h
  exact h

/-- Conjugation of a spin-`0` operator by the Bell cswap branch. -/
theorem passWit_cs_conj (S : Operator (2 ^ (2 * 76))) (A : Operator (2 ^ 76)) (σ : Fin 2)
    (hS : (σ = 0 ∧ S = 1) ∨
      (σ ≠ 0 ∧ S = (Operator.permutationUnitary (spinSwapEquiv 76)).1)) :
    S * (rSpin0.embedMatrix A * S) = Reflect.spinEmbed σ A := by
  rcases hS with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [h1, one_mul, mul_one, Reflect.spinEmbed, if_pos h0]
  · rw [h1, ← Matrix.mul_assoc, passWit_swap76_conj, Reflect.spinEmbed, if_neg h0]

/-! ## The middle branch on `ψ ⊗ φ` -/

/-- Action of the middle branch on a product state, in terms of the plane actions `Up`, `Un`. -/
theorem liFMid_prodState (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (c : Fin (2 ^ liRouterWidth)) (φ : Fin (2 ^ 11) → ℂ) (Up Un : Unitary (2 ^ 76))
    (hp : ∀ ζ, (Wp c).1 *ᵥ prodState ζ φ = prodState (Up.1 *ᵥ ζ) φ)
    (hn : ∀ ζ, (Wn c).1 *ᵥ prodState ζ φ = prodState (Un.1 *ᵥ ζ) φ)
    (σ : Fin 2) (hσ : (QRegister.singleton liSpinW).extractIndex c = 0 ↔ σ = 0)
    (act hi : Bool) (hact : basisBits liRouterWidth c liActiveW = if act then 1 else 0)
    (hhi : basisBits liRouterWidth c liHighW = if hi then 1 else 0)
    (ψ : Fin (2 ^ (2 * 76)) → ℂ) :
    (liFMid Wp Wn c).1 *ᵥ prodState ψ φ =
      prodState ((((-1 : ℂ) ^ (basisBits liRouterWidth c liTObW *
          basisBits liRouterWidth c liNonnegW).val *
        (-1 : ℂ) ^ (basisBits liRouterWidth c liTTbW).val) •
        Reflect.spinEmbed σ (Reflect.hz hi * Un.1 * Reflect.zMid act * Up.1 * Reflect.hz hi)) *ᵥ
          ψ) φ := by
  have hCs : ∀ ζ, (liFCs c).1 *ᵥ prodState ζ φ =
      prodState ((if (QRegister.singleton liSpinW).extractIndex c = 0 then 1 else
        Operator.permutationUnitary (spinSwapEquiv 76) : Unitary (2 ^ (2 * 76))).1 *ᵥ ζ) φ :=
    fun ζ ↦ by
      unfold liFCs
      rw [liSysLoc_eq, QRegister.embedUnitary_val, embedMatrix_locLeft_mulVec_prodState]
  have hZ : ∀ ζ, (liFZ c).1 *ᵥ prodState ζ φ =
      prodState (((-1 : ℂ) ^ (basisBits liRouterWidth c liTTbW).val •
        (1 : Operator (2 ^ (2 * 76)))) *ᵥ ζ) φ := fun ζ ↦ by
    unfold liFZ
    rw [passWit_sign_prodState (k := 2 * 76) (b := 11)
      (fun _ ↦ basisBits liRouterWidth c liTTbW) (fun _ ↦ basisBits liRouterWidth c liTTbW)
      (fun _ ↦ rfl), passWitSignU_const]
  have hCZ : ∀ ζ, (liFCZ c).1 *ᵥ prodState ζ φ =
      prodState (((-1 : ℂ) ^ (basisBits liRouterWidth c liTObW *
        basisBits liRouterWidth c liNonnegW).val • (1 : Operator (2 ^ (2 * 76)))) *ᵥ ζ) φ :=
    fun ζ ↦ by
      unfold liFCZ
      rw [passWit_sign_prodState (k := 2 * 76) (b := 11)
        (fun _ ↦ basisBits liRouterWidth c liTObW * basisBits liRouterWidth c liNonnegW)
        (fun _ ↦ basisBits liRouterWidth c liTObW * basisBits liRouterWidth c liNonnegW)
        (fun _ ↦ rfl), passWitSignU_const]
  have hH : ∀ ζ, (liFCzH c).1 *ᵥ prodState ζ φ =
      prodState (rSpin0.embedMatrix (Reflect.hz hi) *ᵥ ζ) φ := fun ζ ↦ by
    unfold liFCzH
    refine (passWit_sign_prodState (k := 2 * 76) (b := 11) _
      (fun u ↦ (if hi then 1 else 0) *
        (basisBits (2 * 76) u ⟨74, by norm_num⟩ + basisBits (2 * 76) u ⟨75, by norm_num⟩))
      (fun t ↦ ?_) ζ φ).trans ?_
    · try dsimp only
      rw [hhi, passWit_locLeft_bit t 74 (by norm_num) (by norm_num),
        passWit_locLeft_bit t 75 (by norm_num) (by norm_num)]
    · rw [passWit_hzSign]
  have hM : ∀ ζ, (liFCzM c).1 *ᵥ prodState ζ φ =
      prodState (rSpin0.embedMatrix (Reflect.zMid act) *ᵥ ζ) φ := fun ζ ↦ by
    unfold liFCzM
    refine (passWit_sign_prodState (k := 2 * 76) (b := 11) _
      (fun u ↦ (if act then 1 else 0) * basisBits (2 * 76) u ⟨0, by norm_num⟩)
      (fun t ↦ ?_) ζ φ).trans ?_
    · try dsimp only
      rw [hact, passWit_locLeft_bit t 0 (by norm_num) (by norm_num)]
    · rw [passWit_zMidSign]
  have hP : ∀ ζ, (liFPlane Wp c).1 *ᵥ prodState ζ φ =
      prodState (rSpin0.embedMatrix Up.1 *ᵥ ζ) φ := fun ζ ↦ by
    unfold liFPlane
    rw [liSpinCatLoc_eq]
    exact QC14.RouteA.Select.CircuitModular.OneHotMux.passWit_muxLift_mulVec_prodState rSpin0
      (Wp c) Up φ hp ζ
  have hN : ∀ ζ, (liFPlane Wn c).1 *ᵥ prodState ζ φ =
      prodState (rSpin0.embedMatrix Un.1 *ᵥ ζ) φ := fun ζ ↦ by
    unfold liFPlane
    rw [liSpinCatLoc_eq]
    exact QC14.RouteA.Select.CircuitModular.OneHotMux.passWit_muxLift_mulVec_prodState rSpin0
      (Wn c) Un φ hn ζ
  have hS : (σ = 0 ∧ (if (QRegister.singleton liSpinW).extractIndex c = 0 then 1 else
        Operator.permutationUnitary (spinSwapEquiv 76) : Unitary (2 ^ (2 * 76))).1 = 1) ∨
      (σ ≠ 0 ∧ (if (QRegister.singleton liSpinW).extractIndex c = 0 then 1 else
        Operator.permutationUnitary (spinSwapEquiv 76) : Unitary (2 ^ (2 * 76))).1 =
          (Operator.permutationUnitary (spinSwapEquiv 76)).1) := by
    by_cases hs : (QRegister.singleton liSpinW).extractIndex c = 0
    · exact Or.inl ⟨hσ.mp hs, by rw [if_pos hs, OneMemClass.coe_one]⟩
    · exact Or.inr ⟨fun h0 ↦ hs (hσ.mpr h0), by rw [if_neg hs]⟩
  have ev : (liFMid Wp Wn c).1 = (liFCs c).1 * ((liFCZ c).1 * ((liFZ c).1 *
      (((((liFCzH c).1 * (liFPlane Wn c).1) * (liFCzM c).1) * (liFPlane Wp c).1) *
        (liFCzH c).1 * (liFCs c).1))) := rfl
  rw [ev]
  simp only [← Matrix.mulVec_mulVec]
  rw [hCs, hH, hP, hM, hN, hH, hZ, hCZ, hCs]
  refine congrArg (fun v ↦ prodState v φ) ?_
  simp only [Matrix.mulVec_mulVec]
  refine congrArg (· *ᵥ ψ) ?_
  rw [← passWit_cs_conj _ _ σ hS]
  simp only [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, QRegister.embedMatrix_mul,
    Matrix.mul_assoc]
  rw [mul_comm ((-1 : ℂ) ^ (basisBits liRouterWidth c liTTbW).val)]

end QC14.RouteA.Select.Pass

end
