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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, HGadgetSympQromAux.lean, for the Li instance.
-/
module

public import THC.RouteA.Engine.SelectSwapQROM
public import THC.RouteA.Engine.XMeasCircuit
public import THC.RouteA.Engine.GroupUnary

/-!
# Li outer PREPARE, phase C: paired planes (QC14 route A, unit U5)

The generic Hadamard-gadget evaluator of DeepMind `HGadgetSympQromAux.lean` (section
`HGadgetImpl` up to `andPairsC`), copied verbatim. `evolve_CNOT_ket` is restated locally from
`SelectSwapQROM.ket_CNOT` because its DeepMind home is not imported here. New: the Lempel-scheduled
gadget `hGadLempelC` with exact count and action, its table-XOR form `hLoadXorC`, the paired-plane
identity for overlapping fiber masks, the phase-only CZ table and rectangular bank allocation.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
section HGadgetImpl
open Operator QProg Matrix Circuit Real HermitianMat
open _root_.Function (update update_of_ne update_self update_idem update_eq_self)
open Solution.GroupUnary (predProj predProj_conjTranspose)
open Solution.XMeasCircuit (ket_H sqrtHalf sqrtHalf_mul_sqrtHalf bitSign_zero xorWireUnitary
  xorWireUnitary_mulVec_ket phaseFlipUnitary phaseFlipUnitary_mulVec_ket xMeasUnloadWireDyn
  count_xMeasUnloadWireDyn_toff count_xMeasUnloadWireDyn_t wp_xMeasUnloadWireDyn_update_self
  cleanFinsetProj restrictAssertionToCleanFinset restrictAssertionToCleanFinset_coe
  restrictAssertionToCleanFinset_wp_xorWireUnitary_xMeasUnloadWireDyn)
open Solution.SelectSwapQROM (zeroProjOn zeroProjOn_mulVec_ket
  zeroProjOn_conjTranspose bitSign bitSign_add bit_cases basisBits_symm ket_Z czCircuit
  ket_czCircuit czMaskCircuit count_czMaskCircuit_toff count_czMaskCircuit_t ket_czMaskCircuit
  monoEval monoEval_zero anfCoeffs sum_anfCoeffs_mul_monoEval disjoint_image_of_disjointWires)
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

/-- `CNOT` on a computational basis state (restated from `SelectSwapQROM.ket_CNOT` for the
`XMeasCircuit.ket` spelling used below). -/
theorem evolve_CNOT_ket {n : ℕ} (c t : Wire n) (h : c ≠ t) (β : BitAssignment n) :
    (Circuit.CNOT c t h).eval.1.mulVec (Solution.XMeasCircuit.ket β) =
      Solution.XMeasCircuit.ket (Function.update β t (β t + β c)) :=
  SelectSwapQROM.ket_CNOT c t h β

theorem ite_t {p : Prop} [Decidable p] {α} {a b : α} (h : p) : (if p then a else b) = a :=
  ite_eq_left h
theorem ite_f {p : Prop} [Decidable p] {α} {a b : α} (h : ¬p) : (if p then a else b) = b :=
  ite_eq_right h
theorem ket_sdk_eq {n : ℕ} (β : BitAssignment n) : Solution.XMeasCircuit.ket β =
  SelectSwapQROM.ket β := rfl
theorem bitSign_zero2 : bitSign 0 = 1 := rfl
/-- `Bool` to `ZMod 2`. -/
def b2z (b : Bool) : ZMod 2 := if b then 1 else 0
/-- `ZMod 2` to `Bool`. -/
def z2b (x : ZMod 2) : Bool := decide (x = 1)
theorem b2z_true : b2z true = 1 := rfl
theorem b2z_false : b2z false = 0 := rfl
theorem b2z_z2b (x : ZMod 2) : b2z (z2b x) = x := by rcases bit_cases x with rfl | rfl <;> rfl
theorem z2b_b2z (b : Bool) : z2b (b2z b) = b := by cases b <;> rfl
theorem b2z_xor (a b : Bool) : b2z (xor a b) = b2z a + b2z b := by cases a <;> cases b <;> rfl
theorem b2z_and (a b : Bool) : b2z (a && b) = b2z a * b2z b := by cases a <;> cases b <;> rfl
theorem b2z_xor_true (a : Bool) : b2z a + 1 = b2z (xor a true) := by cases a <;> rfl
theorem not_xor_left (a b : Bool) : xor (!a) b = !(xor a b) := by cases a <;> cases b <;> rfl
/-- 8th root `(1 + i) / √2`. -/
noncomputable def omega8C : ℂ := (1 + Complex.I) / (√2 : ℂ)
theorem omega8C_eq : omega8C = (1 + Complex.I) * sqrtHalf := by
  dsimp only [omega8C, sqrtHalf]
  have h2 : (√2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
  have hmul : (√(1 / 2 : ℝ) : ℂ) * (√2 : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by norm_num)]
    norm_num
  rw [div_eq_iff h2, mul_assoc, hmul, mul_one]
theorem sqrtHalf_sq_3 : sqrtHalf ^ 2 = 1 / 2 := by linear_combination sqrtHalf_mul_sqrtHalf
theorem i_pow3_2 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
theorem i_pow4_2 : Complex.I ^ 4 = 1 := by linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq
/-- Phase `i^b`. -/
noncomputable def bitPhaseI (b : ZMod 2) : ℂ := if b = 0 then 1 else Complex.I
/-- Phase `ω_8^b`. -/
noncomputable def bitPhaseT (b : ZMod 2) : ℂ := if b = 0 then 1 else omega8C
theorem eval_seq_mv {n : ℕ} (c₁ c₂ : Circuit n) (ψ : Fin (2 ^ n) → ℂ) : (c₁ ;;ᶜ c₂).eval.1.mulVec ψ
  = c₂.eval.1.mulVec (c₁.eval.1.mulVec ψ) := by
  rw [Circuit.eval_seq, Submonoid.coe_mul, ← mulVec_mulVec]
theorem ket_embedDiag1 {n : ℕ} (q : Wire n) (z : ℂ) (β : BitAssignment n) : ((QRegister.singleton
  q).embedMatrix (Matrix.diagonal fun i : Fin 2 ↦
    if i = 1 then z else 1)).mulVec (Solution.XMeasCircuit.ket β)
  = (if β q = 0 then 1 else z) • Solution.XMeasCircuit.ket β := by
  rw [Solution.XMeasCircuit.singleton_embedMatrix_mulVec_ket]
  have e := update_eq_self q β
  rcases bit_cases (β q) with hb | hb <;> rw [hb] at e <;> simp [hb, e]
theorem ket_S_3 {n : ℕ} (q : Wire n) (β : BitAssignment n) : (Circuit.S q).eval.1.mulVec
  (Solution.XMeasCircuit.ket β) = bitPhaseI (β q) • Solution.XMeasCircuit.ket β := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval_s_val]
  exact ket_embedDiag1 q Complex.I β
theorem ket_T_3 {n : ℕ} (q : Wire n) (β : BitAssignment n) : (Circuit.T q).eval.1.mulVec
  (Solution.XMeasCircuit.ket β) = bitPhaseT (β q) • Solution.XMeasCircuit.ket β := by
  rw [Circuit.eval_single, QRegister.embedUnitary_val, PrimitiveGate.eval_t_val]
  exact ket_embedDiag1 q omega8C β
/-- Single-qubit `S† = Z ;; S` (`0 T`, `0 TOFF`). -/
def sDagC {n : ℕ} (q : Wire n) : Circuit n :=
  Circuit.Z q ;;ᶜ Circuit.S q
@[simp] theorem count_sDagCirc_toff {n : ℕ} (q : Wire n) : (sDagC q).count .TOFF = 0 := rfl
@[simp] theorem count_sDagCirc_t {n : ℕ} (q : Wire n) : (sDagC q).count .T = 0 := rfl
theorem ket_sDagCirc {n : ℕ} (q : Wire n) (β : BitAssignment n) : (sDagC q).eval.1.mulVec
  (Solution.XMeasCircuit.ket β) = (bitSign (β q) * bitPhaseI (β q)) •
      Solution.XMeasCircuit.ket β := by
  rw [sDagC, eval_seq_mv, ket_sdk_eq _, ket_Z, ← ket_sdk_eq _, mulVec_smul, ket_S_3, smul_smul]
/-- Single-qubit `T† = Z ;; S ;; T` (`1 T`, `0 TOFF`). -/
def tDagC {n : ℕ} (q : Wire n) : Circuit n
  := Circuit.Z q ;;ᶜ Circuit.S q ;;ᶜ Circuit.T q
@[simp] theorem count_tDagCirc_toff {n : ℕ} (q : Wire n) : (tDagC q).count .TOFF = 0 := rfl
@[simp] theorem count_tDagCirc_t {n : ℕ} (q : Wire n) : (tDagC q).count .T = 1 := rfl
theorem ket_tDagCirc {n : ℕ} (q : Wire n) (β : BitAssignment n) : (tDagC q).eval.1.mulVec
  (Solution.XMeasCircuit.ket β) = (bitSign (β q) * (bitPhaseI (β q) * bitPhaseT (β q))) •
    Solution.XMeasCircuit.ket β
  := by
  rw [tDagC, eval_seq_mv, eval_seq_mv, ket_sdk_eq _, ket_Z, ← ket_sdk_eq _, mulVec_smul, ket_S_3,
    mulVec_smul, mulVec_smul, ket_T_3, smul_smul, smul_smul, mul_assoc]
attribute [irreducible] sDagC tDagC
/-- Control wire bundled with non-aliasing proof `c ≠ t`. -/
abbrev CtrlWire (n : ℕ) (t : Wire n) :
  Type := { c : Wire n // c ≠ t }
/-- Affine Boolean form `(cbit, vars)` over `V`. -/
abbrev AffForm (V : Type) : Type := Bool × List
  V
/-- Pair of affine Boolean forms over `V`. -/
abbrev AffPair (V : Type) : Type := AffForm V ×
  AffForm V
/-- CNOT fan-in from typed control wires into target `t` (`0 T`, `0 TOFF`). -/
def pLinsC {n : ℕ} (t
  : Wire n) : List (CtrlWire n t) → Circuit n
  | [] => .identity
  | c :: cs => Circuit.CNOT c.1 t c.2 ;;ᶜ pLinsC t cs
/-- Affine parity step `pLinsC t lins` followed by `X t` when `cbit = true`. -/
def pStepC {n : ℕ}
  (t : Wire n) (cbit : Bool) (lins : List (CtrlWire n t)) : Circuit n := pLinsC t lins ;;ᶜ if cbit
  then Circuit.X t else .identity
/-- Signed Hadamard-gadget steps (`neg = false`: `T`, `neg = true`: `tDagC`). -/
def hSignC (neg :
  Bool) {n : ℕ} (t : Wire n) : List (AffForm (CtrlWire n t)) → Circuit n
  | [] => .identity
  | st :: sts => (pStepC t st.1 st.2 ;;ᶜ if neg then tDagC t else Circuit.T t) ;;ᶜ hSignC neg t sts
/-- Complete `(ps.length + ns.length)`-`T` Hadamard gadget on wire `t`. -/
def hGadC {n : ℕ} (t :
  Wire n) (ps ns : List (AffForm (CtrlWire n t))) (uc : Bool) (ul : List (CtrlWire n t)) : Circuit n
  := Circuit.H t ;;ᶜ (hSignC false t ps ;;ᶜ (hSignC true t ns ;;ᶜ (pStepC t uc ul ;;ᶜ (Circuit.H t
  ;;ᶜ sDagC t))))
@[simp] theorem count_parLinsCirc_toff {n} (t : Wire n) (ls) : (pLinsC t ls).count .TOFF = 0 := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [pLinsC, ih]
@[simp] theorem count_parLinsCirc_t {n} (t : Wire n) (ls) : (pLinsC t ls).count .T = 0 := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [pLinsC, ih]
@[simp] theorem count_parStepCirc_toff {n} (t : Wire n) (c ls) : (pStepC t c ls).count .TOFF = 0
  := by cases c <;> simp [pStepC]
@[simp] theorem count_parStepCirc_t {n} (t : Wire n) (c ls) : (pStepC t c ls).count .T = 0 := by
  cases c <;> simp [pStepC]
@[simp] theorem count_hSignCirc_toff (neg) {n} (t : Wire n) (sts) : (hSignC neg t sts).count .TOFF =
  0 := by
  induction sts with
  | nil => rfl
  | cons _ _ ih => cases neg <;> simp [hSignC, ih]
@[simp] theorem count_hSignCirc_t (neg) {n} (t : Wire n) (s) : (hSignC neg t s).count .T = s.length
  := by
  induction s with
  | nil => rfl
  | cons _ _ ih => cases neg <;> simp [hSignC, ih, Nat.add_comm 1]
@[simp] theorem count_hGadgetCirc_toff {n} (t : Wire n) (ps ns uc ul) : (hGadC t ps ns uc ul).count
  .TOFF = 0 := by simp [hGadC]
@[simp] theorem count_hGadgetCirc_t {n} (t : Wire n) (ps ns uc ul) : (hGadC t ps ns uc ul).count .T
  = ps.length + ns.length := by simp [hGadC]
/-- Mod-8 phase addition (`neg = false`: `+1`, `neg = true`: `+7`). -/
def addZ8 (neg s0 s1 s2 a :
  Bool) : Bool × Bool × Bool :=
  let c0 := s0 && a
  let s1_a := xor s1 c0
  let s2_a := xor s2 (s1 && c0)
  if neg then (xor s0 a, xor s1_a a, xor (xor s2_a (s1_a && a)) a) else (xor s0 a, s1_a, s2_a)
/-- Generic XOR of `f c` over `c ∈ lins`. -/
def evLin {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | c :: cs => xor (f c) (evLin f cs)
/-- Generic affine parity `cbit ⊕ ⨁_{c ∈ lins} f c`. -/
def evStep {α : Type} (f : α → Bool) (st :
  AffForm α) : Bool := xor (evLin f st.2) st.1
/-- Run signed Hadamard-gadget steps on `(acc, (s0, s1, s2))`. -/
def runSignG (neg : Bool) {α :
  Type} (f : α → Bool) : List (AffForm α) → Bool → (Bool × Bool × Bool) → Bool × (Bool × Bool ×
  Bool)
  | [], acc, s => (acc, s)
  | st :: sts, acc, s =>
      let acc' := xor acc (evStep f st)
      runSignG neg f sts acc' (addZ8 neg s.1 s.2.1 s.2.2 acc')
/-- Evaluate `(acc, s0, s1, s2)` for a bundled Hadamard gadget. -/
def evalHGad {α : Type} (f : α →
  Bool) (ps ns : List (AffForm α)) (uc : Bool) (ul : List α) : Bool × Bool × Bool × Bool :=
  let r1 := runSignG false f ps false (false, false, false)
  let r2 := runSignG true f ns r1.1 r1.2
  (xor r2.1 (evStep f (uc, ul)), r2.2.1, r2.2.2.1, r2.2.2.2)
/-- Branch-`1` (`!acc'`) signed mod-8 phase accumulator. -/
def runSignB1 (neg : Bool) {α : Type} (f
  : α → Bool) : List (AffForm α) → Bool → (Bool × Bool × Bool) → Bool × Bool × Bool
  | [], _, p => p
  | st :: sts, acc, p =>
      let acc' := xor acc (evStep f st)
      runSignB1 neg f sts acc' (addZ8 neg p.1 p.2.1 p.2.2 (!acc'))
/-- 3-bit value `s0 + 2 * s1 + 4 * s2` in `ZMod 8`. -/
def val8 (s : Bool × Bool × Bool) : ZMod 8 :=
  (if s.1 then 1 else 0) + 2 * (if s.2.1 then 1 else 0) + 4 * (if s.2.2 then 1 else 0)
theorem val8_addZ8_sum (neg : Bool) (s p : Bool × Bool × Bool) (a : Bool) : val8 (addZ8 neg s.1
  s.2.1 s.2.2 a) + val8 (addZ8 neg p.1 p.2.1 p.2.2 (!a)) = val8 s + val8 p + if neg then 7 else 1
  := by
  rcases s with ⟨s0, s1, s2⟩
  rcases p with ⟨p0, p1, p2⟩
  revert neg s0 s1 s2 p0 p1 p2 a
  decide
theorem runSign_v8 (neg : Bool) {α : Type} (f : α → Bool) : ∀ (sts : List (AffForm α)) (acc : Bool)
  (s p : Bool × Bool × Bool), val8 (runSignG neg f sts acc s).2 + val8 (runSignB1 neg f sts acc p) =
  val8 s + val8 p + (if neg then 7 else 1) * (sts.length : ZMod 8)
  | [], _, _, _ => by simp [runSignG, runSignB1]
  | _ :: sts, _, _, _ => by
      simp only [runSignG, runSignB1, List.length_cons, runSign_v8 neg f sts, val8_addZ8_sum,
        Nat.cast_add, Nat.cast_one]
      ring
theorem neg_bits_val8 (s1 s2 : Bool) (p : Bool × Bool × Bool) (h : val8 (false, s1, s2) + val8 p =
  0) : p = (false, s1, xor s2 s1) := by
  rcases p with ⟨p0, p1, p2⟩
  revert s1 s2 p0 p1 p2 h
  decide
/-- 8th root of unity `ω_8^(s0 + 2 * s1 + 4 * s2)`. -/
noncomputable def omega8Bits (s : Bool × Bool
  × Bool) : ℂ := (if s.1 then omega8C else 1) * (if s.2.1 then Complex.I else 1) * (if s.2.2 then -1
  else 1)
/-- Two-branch Hadamard-gadget state on wire `t`. -/
noncomputable def hState {n : ℕ} (β :
  BitAssignment n) (t : Wire n) (acc : Bool) (s p : Bool × Bool × Bool) : Fin (2 ^ n) → ℂ :=
  sqrtHalf • (omega8Bits s • Solution.XMeasCircuit.ket (update β t (b2z acc)) + omega8Bits p •
    Solution.XMeasCircuit.ket
  (update β t (b2z (!acc))))
theorem ket_H_eq_hState {n : ℕ} (t : Wire n) (β : BitAssignment n) (ht0 : β t = 0) : (Circuit.H
  t).eval.1.mulVec (Solution.XMeasCircuit.ket β) = hState β t false (false, false, false) (false,
    false, false)
  := by
  rw [ket_H, ht0]
  simp [hState, omega8Bits, b2z, Solution.XMeasCircuit.bitSign]
theorem ket_parLinsCirc_upd {n} (t : Wire n) (ls β a) :
    (pLinsC t ls).eval.1.mulVec (Solution.XMeasCircuit.ket
  (update β t (b2z a))) = Solution.XMeasCircuit.ket (update β t (b2z (xor a (evLin (fun c ↦
    z2b (β c.1)) ls))))
  := by
  induction ls generalizing a with
  | nil => rw [pLinsC, Circuit.eval_identity, Submonoid.coe_one, one_mulVec, evLin, Bool.xor_false]
  | cons c _ ih =>
      rw [pLinsC, eval_seq_mv, evolve_CNOT_ket, update_self, update_of_ne c.2, update_idem, ←
        b2z_z2b (β c.1), ← b2z_xor, ih (xor a (z2b (β c.1))), evLin, Bool.xor_assoc]
theorem ket_parStepCirc_upd {n} (t : Wire n) (cbit ls β a) : (pStepC t cbit ls).eval.1.mulVec
  (Solution.XMeasCircuit.ket (update β t (b2z a))) =
    Solution.XMeasCircuit.ket (update β t (b2z (xor a (evStep (fun c ↦
  z2b (β c.1)) (cbit, ls))))) := by
  rw [pStepC, eval_seq_mv, ket_parLinsCirc_upd t ls β a]
  cases cbit
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_identity, Submonoid.coe_one, one_mulVec,
      evStep, Bool.xor_false]
  · simp only [↓reduceIte, Solution.XMeasCircuit.ket_X, update_self, update_idem, b2z_xor_true,
      evStep,
      Bool.xor_assoc]
theorem hState_parStepCirc {n} (t : Wire n) (cbit ls β acc s p) : (pStepC t cbit ls).eval.1.mulVec
  (hState β t acc s p) = hState β t (xor acc (evStep (fun c ↦ z2b (β c.1)) (cbit, ls))) s p := by
  simp only [hState, mulVec_smul, mulVec_add, ket_parStepCirc_upd, not_xor_left]
attribute [irreducible] pLinsC pStepC
theorem omega8_phase (neg : Bool) (s : Bool × Bool × Bool) (a : Bool) : omega8Bits s * (if neg then
  bitSign (b2z a) * (bitPhaseI (b2z a) * bitPhaseT (b2z a)) else bitPhaseT (b2z a)) = omega8Bits
  (addZ8 neg s.1 s.2.1 s.2.2 a) := by
  rcases s with ⟨s0, s1, s2⟩
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  cases neg <;> cases s0 <;> cases s1 <;> cases s2 <;> cases a <;> simp only [addZ8, omega8Bits,
    bitSign, bitPhaseI, bitPhaseT, omega8C_eq, b2z, one_ne_zero, Bool.false_eq_true, Bool.not_false,
    ↓reduceIte, Bool.and_self, Bool.and_true, Bool.and_false, Bool.xor_self, Bool.true_xor,
    Bool.false_xor] <;> ring_nf <;> simp only [sqrtHalf_sq_3, hi2, i_pow3_2, i_pow4_2] <;> ring
theorem hState_phase (neg : Bool) {n : ℕ} (t : Wire n) (β : BitAssignment n) (acc : Bool) (s p :
  Bool × Bool × Bool) : (if neg then tDagC t else Circuit.T t).eval.1.mulVec (hState β t acc s p) =
  hState β t acc (addZ8 neg s.1 s.2.1 s.2.2 acc) (addZ8 neg p.1 p.2.1 p.2.2 (!acc)) := by
  have h0 := omega8_phase false
  have h1 := omega8_phase true
  simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
  cases neg <;> simp only [Bool.false_eq_true, ↓reduceIte, hState, mulVec_smul, mulVec_add,
    ket_T_3, ket_tDagCirc, update_self, smul_smul, h0, h1]
theorem hState_hSign (neg : Bool) {n : ℕ} (t : Wire n) (sts : List (AffForm (CtrlWire n t))) (β :
  BitAssignment n) (acc : Bool) (s p : Bool × Bool × Bool) : (hSignC neg t sts).eval.1.mulVec
  (hState β t acc s p) = hState β t (runSignG neg (fun c ↦ z2b (β c.1)) sts acc s).1 (runSignG neg
  (fun c ↦ z2b (β c.1)) sts acc s).2 (runSignB1 neg (fun c ↦ z2b (β c.1)) sts acc p) := by
  induction sts generalizing acc s p with
  | nil => rw [hSignC, Circuit.eval_identity, Submonoid.coe_one, one_mulVec, runSignG, runSignB1]
  | cons _ _ ih => simp only [hSignC, eval_seq_mv, hState_parStepCirc, hState_phase, ih, runSignG,
      runSignB1]
attribute [irreducible] hSignC
theorem ket_HsDag_hState {n : ℕ} (t : Wire n) (β : BitAssignment n) (s1 s2 : Bool) : (Circuit.H t
  ;;ᶜ sDagC t).eval.1.mulVec (hState β t false (false, s1, s2) (false, s1, xor s2 s1)) = bitSign
  (b2z s2) • Solution.XMeasCircuit.ket (update β t (b2z s1)) := by
  have hk0 : (sDagC t).eval.1.mulVec (Solution.XMeasCircuit.ket (update β t 0)) =
    Solution.XMeasCircuit.ket (update β t 0)
    := by
    rw [ket_sDagCirc, update_self]
    simp [bitSign, bitPhaseI]
  have hk1 : (sDagC t).eval.1.mulVec (Solution.XMeasCircuit.ket (update β t 1)) = (-Complex.I) •
    Solution.XMeasCircuit.ket
    (update β t 1) := by
    rw [ket_sDagCirc, update_self]
    simp [bitSign, bitPhaseI]
  rw [eval_seq_mv, hState]
  simp only [b2z, Bool.false_eq_true, Bool.not_false, ↓reduceIte, mulVec_smul, mulVec_add, ket_H,
    update_self, update_idem, Solution.XMeasCircuit.bitSign, one_ne_zero, hk0, hk1]
  have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  cases s1 <;> cases s2 <;> ext i <;> simp only [omega8Bits, bitSign, Bool.false_eq_true,
    Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
    ↓reduceIte, one_ne_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;> ring_nf <;> simp only
    [sqrtHalf_sq_3, hi2] <;> ring
theorem ket_hGad_zero {n : ℕ} (t : Wire n) (ps ns : List (AffForm (CtrlWire n t))) (uc : Bool) (ul :
  List (CtrlWire n t)) (hlen : (ps.length : ZMod 8) + 7 * (ns.length : ZMod 8) = 0) (β :
  BitAssignment n) (ht0 : β t = 0) (hacc : (evalHGad (fun c ↦ z2b (β c.1)) ps ns uc ul).1 = false)
  (hs0 : (evalHGad (fun c ↦ z2b (β c.1)) ps ns uc ul).2.1 = false) : (hGadC t ps ns uc
  ul).eval.1.mulVec (Solution.XMeasCircuit.ket β) = bitSign (b2z (evalHGad (fun c ↦
    z2b (β c.1)) ps ns uc
  ul).2.2.2) • Solution.XMeasCircuit.ket (update β t (b2z (evalHGad (fun c ↦
    z2b (β c.1)) ps ns uc ul).2.2.1))
  := by
  let f := fun c : CtrlWire n t ↦ z2b (β c.1)
  let r1 := runSignG false f ps false (false, false, false)
  let p1 := runSignB1 false f ps false (false, false, false)
  let r2 := runSignG true f ns r1.1 r1.2
  let p2 := runSignB1 true f ns r1.1 p1
  let ev := evalHGad f ps ns uc ul
  have hr2 : r2.2 = (false, ev.2.2.1, ev.2.2.2) := Prod.ext hs0 (Prod.ext rfl rfl)
  have hp2 : p2 = (false, ev.2.2.1, xor ev.2.2.2 ev.2.2.1) := by
    apply neg_bits_val8
    rw [← hr2]
    dsimp only [r2, p2, r1, p1]
    rw [runSign_v8, runSign_v8]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    have hv0 : val8 (false, false, false) = 0 := rfl
    rw [hv0, zero_add, zero_add]
    exact hlen
  have hundo : xor r2.1 (evStep f (uc, ul)) = false := hacc
  unfold hGadC
  rw [eval_seq_mv, eval_seq_mv, eval_seq_mv, eval_seq_mv, ket_H_eq_hState t β ht0, hState_hSign,
    hState_hSign, hState_parStepCirc]
  change (Circuit.H t ;;ᶜ sDagC t).eval.1.mulVec (hState β t (xor r2.1 (evStep f (uc, ul))) r2.2 p2)
    = _
  rw [hundo, hr2, hp2]
  exact ket_HsDag_hState t β ev.2.2.1 ev.2.2.2
attribute [irreducible] hGadC
/-- CZ fan-out from `lins` to `t` (`0 T`). -/
def czLinsC {n : ℕ} (t : Wire n) : List (CtrlWire n t)
  → Circuit n
  | [] => .identity
  | c :: cs => czCircuit c.1 t c.2 ;;ᶜ czLinsC t cs
/-- Affine CZ phase on `t` (`0 T`). -/
def czStepC {n : ℕ} (t : Wire n) (cbit : Bool) (lins : List
  (CtrlWire n t)) : Circuit n := czLinsC t lins ;;ᶜ if cbit then Circuit.Z t else .identity
@[simp] theorem count_czLinsCirc_toff {n} (t : Wire n) (ls) : (czLinsC t ls).count .TOFF = 0 := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [czLinsC, ih]
@[simp] theorem count_czLinsCirc_t {n} (t : Wire n) (ls) : (czLinsC t ls).count .T = 0 := by
  induction ls with
  | nil => rfl
  | cons _ _ ih => simp [czLinsC, ih]
@[simp] theorem count_czStepCirc_toff {n} (t : Wire n) (c ls) : (czStepC t c ls).count .TOFF = 0
  := by cases c <;> simp [czStepC]
@[simp] theorem count_czStepCirc_t {n} (t : Wire n) (c ls) : (czStepC t c ls).count .T = 0 := by
  cases c <;> simp [czStepC]
theorem ket_czLins_upd {n} (t : Wire n) (ls β a) :
    (czLinsC t ls).eval.1.mulVec (Solution.XMeasCircuit.ket
  (update β t (b2z a))) = bitSign (b2z (a && evLin (fun c ↦
    z2b (β c.1)) ls)) • Solution.XMeasCircuit.ket
  (update β t (b2z a)) := by
  induction ls with
  | nil =>
      rw [czLinsC, Circuit.eval_identity, Submonoid.coe_one, one_mulVec, evLin, Bool.and_false,
        b2z_false, bitSign_zero2, one_smul]
  | cons c cs ih =>
      rw [czLinsC, eval_seq_mv, ket_sdk_eq _, ket_czCircuit, ← ket_sdk_eq _, mulVec_smul, ih,
        smul_smul, ← bitSign_add, update_of_ne c.2, update_self, ← b2z_z2b (β c.1)]
      have hmul : b2z (z2b (β c.1)) * b2z a + b2z (a && evLin (fun d ↦ z2b (β d.1)) cs) = b2z (a &&
        evLin (fun d ↦ z2b (β d.1)) (c :: cs)) := by
        dsimp only [evLin]
        cases a <;> cases z2b (β c.1) <;> cases evLin (fun d ↦ z2b (β d.1)) cs <;> decide
      rw [hmul]
theorem ket_czStep_upd {n} (t : Wire n) (cbit ls β a) : (czStepC t cbit ls).eval.1.mulVec
  (Solution.XMeasCircuit.ket (update β t (b2z a))) = bitSign (b2z (a && evStep (fun c ↦
    z2b (β c.1)) (cbit,
  ls))) • Solution.XMeasCircuit.ket (update β t (b2z a)) := by
  rw [czStepC, eval_seq_mv, ket_czLins_upd, mulVec_smul]
  cases cbit
  · simp only [Bool.false_eq_true, ↓reduceIte, Circuit.eval_identity, Submonoid.coe_one, one_mulVec,
      evStep, Bool.xor_false]
  · simp only [↓reduceIte]
    rw [ket_sdk_eq _, ket_Z, ← ket_sdk_eq _, update_self, smul_smul, ←
      bitSign_add, evStep]
    have hmul : b2z (a && evLin (fun d ↦ z2b (β d.1)) ls) + b2z a = b2z (a && xor (evLin (fun d ↦
      z2b (β d.1)) ls) true) := by cases a <;> cases evLin (fun d ↦ z2b (β d.1)) ls <;> decide
    rw [hmul]
attribute [irreducible] czLinsC czStepC
/-- Toggle variable `v` in a duplicate-free linear-form list mod 2. -/
def togVar {V : Type}
  [DecidableEq V] (v : V) : List V → List V
  | [] => [v]
  | x :: xs => if v = x then xs else x :: togVar v xs
/-- Symmetric-difference XOR of two linear-form variable lists. -/
def xorLin {V : Type}
  [DecidableEq V] (l1 l2 : List V) : List V := l1.foldr togVar l2
/-- Zero affine form `(false, [])`. -/
def zeroAff {V : Type} : AffForm V := (false, [])
/-- Pointwise XOR of two affine forms over `V`. -/
def xorAff {V : Type} [DecidableEq V] (a b :
  AffForm V) : AffForm V := (xor a.1 b.1, xorLin a.2 b.2)
theorem evalLin_toggle {V : Type} [DecidableEq V] (f : V → Bool) (v : V) : ∀ l : List V, evLin f
  (togVar v l) = xor (f v) (evLin f l)
  | [] => by simp [togVar, evLin]
  | x :: xs => by
      dsimp only [togVar]
      by_cases h : v = x
      · subst h
        simp only [↓reduceIte, evLin, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      · simp only [h, ↓reduceIte, evLin, evalLin_toggle f v xs, ← Bool.xor_assoc, Bool.xor_comm (f
          v) (f x)]
theorem evalLin_xorLin {V : Type} [DecidableEq V] (f : V → Bool) : ∀ l1 l2 : List V, evLin f (xorLin
  l1 l2) = xor (evLin f l1) (evLin f l2)
  | [], _ => by simp [xorLin, evLin]
  | x :: xs, l2 => by
      change evLin f (togVar x (xorLin xs l2)) = _
      rw [evalLin_toggle, evalLin_xorLin f xs l2, evLin, Bool.xor_assoc]
theorem evalStep_xorAff {V : Type} [DecidableEq V] (f : V → Bool) (a b : AffForm V) : evStep f
  (xorAff a b) = xor (evStep f a) (evStep f b) := by
  dsimp only [evStep, xorAff]
  rw [evalLin_xorLin]
  cases evLin f a.2 <;> cases evLin f b.2 <;> cases a.1 <;> cases b.1 <;> rfl
/-- Positive target parities `(pref ⊕ u_k) ⊕ v_k` for telescoping Lempel schedule. -/
def posTail {V
  : Type} [DecidableEq V] (pref : AffForm V) : List (AffPair V) → List (AffForm V)
  | [] => []
  | (u, v) :: ps => xorAff (xorAff pref u) v :: posTail (xorAff pref u) ps
/-- Negative target parities `pref ⊕ v_k` for telescoping Lempel schedule. -/
def negTail {V : Type}
  [DecidableEq V] (pref : AffForm V) : List (AffPair V) → List (AffForm V)
  | [] => []
  | (u, v) :: ps => xorAff pref v :: negTail (xorAff pref u) ps
/-- Total `u`-sum `pref ⊕ u_0 ⊕ ... ⊕ u_{r-1}`. -/
def sumU {V : Type} [DecidableEq V] (pref :
  AffForm V) : List (AffPair V) → AffForm V
  | [] => pref
  | (u, _) :: ps => sumU (xorAff pref u) ps
/-- Convert target parities into sequential delta steps from `prev`. -/
def dFrom {V : Type}
  [DecidableEq V] (prev : AffForm V) : List (AffForm V) → List (AffForm V)
  | [] => []
  | t :: ts => xorAff prev t :: dFrom t ts
/-- Final accumulated parity after `dFrom prev ts`. -/
def lastFrom {V : Type} (prev : AffForm V) :
  List (AffForm V) → AffForm V
  | [] => prev
  | t :: ts => lastFrom t ts
/-- `(2r + 2)`-`T` Lempel gadget schedule `(pos, neg, undo)`. -/
def lempelSch {V : Type}
  [DecidableEq V] (pairs : List (AffPair V)) : List (AffForm V) × List (AffForm V) × AffForm V :=
  (dFrom zeroAff (zeroAff :: posTail zeroAff pairs), dFrom (lastFrom zeroAff (zeroAff :: posTail
  zeroAff pairs)) (sumU zeroAff pairs :: negTail zeroAff pairs), lastFrom (lastFrom zeroAff (zeroAff
  :: posTail zeroAff pairs)) (sumU zeroAff pairs :: negTail zeroAff pairs))
theorem len_pos {V : Type} [DecidableEq V] : ∀ (pref : AffForm V) (ps : List (AffPair V)), (posTail
  pref ps).length = ps.length
  | _, [] => rfl
  | pref, (u, _) :: ps => by simp [posTail, len_pos (xorAff pref u) ps]
theorem len_neg {V : Type} [DecidableEq V] : ∀ (pref : AffForm V) (ps : List (AffPair V)), (negTail
  pref ps).length = ps.length
  | _, [] => rfl
  | pref, (u, _) :: ps => by simp [negTail, len_neg (xorAff pref u) ps]
theorem len_deltas {V : Type} [DecidableEq V] : ∀ (prev : AffForm V) (ts : List (AffForm V)), (dFrom
  prev ts).length = ts.length
  | _, [] => rfl
  | _, t :: ts => by simp [dFrom, len_deltas t ts]
theorem lempel_lens {V : Type} [DecidableEq V] (pairs : List (AffPair V)) : (lempelSch
  pairs).1.length = pairs.length + 1 ∧ (lempelSch pairs).2.1.length = pairs.length + 1 := by
  simp [lempelSch, len_deltas, len_pos, len_neg]
/-- Map an affine form across `emb : V → α`. -/
def mapAff {V α : Type} (emb : V → α) (a : AffForm
  V) : AffForm α := (a.1, a.2.map emb)
/-- Embed `Bool` into `ZMod 4` as `0` or `1`. -/
def b4 (b : Bool) : ZMod 4 := if b then 1 else 0
/-- 2-bit projection `s0 + 2 * s1` in `ZMod 4`. -/
def val4 (s : Bool × Bool × Bool) : ZMod 4 := b4
  s.1 + 2 * b4 s.2.1
/-- Sum of `b4 (evStep f t)` over a target list `ts`. -/
def sumB4 {V : Type} (f : V → Bool) : List
  (AffForm V) → ZMod 4
  | [] => 0
  | t :: ts => b4 (evStep f t) + sumB4 f ts
/-- Boolean inner product over `pairs`. -/
def xorPairs {V : Type} (f : V → Bool) : List (AffPair V)
  → Bool
  | [] => false
  | (u, v) :: ps => xor (evStep f u && evStep f v) (xorPairs f ps)
theorem val4_addZ8 (neg : Bool) (s : Bool × Bool × Bool) (a : Bool) : val4 (addZ8 neg s.1 s.2.1
  s.2.2 a) = val4 s + (if neg then -1 else 1) * b4 a := by
  rcases s with ⟨s0, s1, s2⟩
  revert neg s0 s1 s2 a
  decide
theorem runSign_deltas (neg : Bool) {V : Type} [DecidableEq V] (f : V → Bool) : ∀ (ts : List
  (AffForm V)) (prev : AffForm V) (s : Bool × Bool × Bool), (runSignG neg f (dFrom prev ts) (evStep
  f prev) s).1 = evStep f (lastFrom prev ts) ∧ val4 (runSignG neg f (dFrom prev ts) (evStep f prev)
  s).2 = val4 s + (if neg then -1 else 1) * sumB4 f ts
  | [], _, _ => ⟨rfl, by simp [runSignG, dFrom, sumB4]⟩
  | t :: ts, prev, s => by
      have hxor : xor (evStep f prev) (evStep f (xorAff prev t)) = evStep f t := by
        rw [evalStep_xorAff, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      simp only [dFrom, runSignG, hxor, lastFrom, sumB4]
      obtain ⟨h1, h2⟩ := runSign_deltas neg f ts t (addZ8 neg s.1 s.2.1 s.2.2 (evStep f t))
      refine ⟨h1, ?_⟩
      rw [h2, val4_addZ8]
      ring
theorem b4_two_xor (a b : Bool) : 2 * b4 (xor a b) = 2 * b4 a + 2 * b4 b := by
  revert a b
  decide
theorem b4_step_telescope (p u v : Bool) : b4 (xor (xor p u) v) - b4 (xor p v) = b4 (xor p u) - b4 p
  + 2 * b4 (u && v) := by
  revert p u v
  decide
theorem sumB4_pos_neg {V : Type} [DecidableEq V] (f : V → Bool) : ∀ (ps : List (AffPair V)) (pref :
  AffForm V), sumB4 f (posTail pref ps) - sumB4 f (negTail pref ps) = b4 (evStep f (sumU pref ps)) -
  b4 (evStep f pref) + 2 * b4 (xorPairs f ps)
  | [], _ => by
      simp only [posTail, negTail, sumU, sumB4, xorPairs, sub_self, show b4 false = 0 from rfl,
        mul_zero, add_zero]
  | (u, v) :: ps, pref => by
      simp only [posTail, negTail, sumU, sumB4, xorPairs]
      have ih := sumB4_pos_neg f ps (xorAff pref u)
      have htel := b4_step_telescope (evStep f pref) (evStep f u) (evStep f v)
      simp only [evalStep_xorAff] at ih ⊢
      rw [b4_two_xor]
      linear_combination ih + htel
theorem bits_of_val4 (s : Bool × Bool × Bool) (y : Bool) (h : val4 s = 2 * b4 y) : s.1 = false ∧
  s.2.1 = y := by
  rcases s with ⟨s0, s1, s2⟩
  revert s0 s1 s2 y h
  decide
theorem evalHGad_lempel {V : Type} [DecidableEq V] (f : V → Bool) (pairs : List (AffPair V)) :
  (evalHGad f (lempelSch pairs).1 (lempelSch pairs).2.1 (lempelSch pairs).2.2.1 (lempelSch
  pairs).2.2.2).1 = false ∧ (evalHGad f (lempelSch pairs).1 (lempelSch pairs).2.1 (lempelSch
  pairs).2.2.1 (lempelSch pairs).2.2.2).2.1 = false ∧ (evalHGad f (lempelSch pairs).1 (lempelSch
  pairs).2.1 (lempelSch pairs).2.2.1 (lempelSch pairs).2.2.2).2.2.1 = xorPairs f pairs := by
  dsimp only [lempelSch, evalHGad]
  set pTgts := zeroAff :: posTail zeroAff pairs
  set nTgts := sumU zeroAff pairs :: negTail zeroAff pairs
  set r1 := runSignG false f (dFrom zeroAff pTgts) false (false, false, false)
  set r2 := runSignG true f (dFrom (lastFrom zeroAff pTgts) nTgts) r1.1 r1.2
  obtain ⟨hp1, hp2⟩ := runSign_deltas false f pTgts zeroAff (false, false, false)
  change r1.1 = evStep f (lastFrom zeroAff pTgts) at hp1
  change val4 r1.2 = val4 (false, false, false) + (if false then -1 else 1) * sumB4 f pTgts at hp2
  obtain ⟨hn1, hn2⟩ := runSign_deltas true f nTgts (lastFrom zeroAff pTgts) r1.2
  rw [← hp1] at hn1 hn2
  change r2.1 = evStep f (lastFrom (lastFrom zeroAff pTgts) nTgts) at hn1
  change val4 r2.2 = val4 r1.2 + (if true then -1 else 1) * sumB4 f nTgts at hn2
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul] at hp2 hn2
  have hacc : xor r2.1 (evStep f (lastFrom (lastFrom zeroAff pTgts) nTgts)) = false := by
    rw [hn1, Bool.xor_self]
  have hv4 : val4 r2.2 = 2 * b4 (xorPairs f pairs) := by
    have hv0 : val4 (false, false, false) = 0 := rfl
    have hb0 : b4 (evStep f zeroAff) = 0 := rfl
    rw [hn2, hp2, hv0, zero_add, ← sub_eq_add_neg]
    dsimp only [pTgts, nTgts, sumB4]
    have htel := sumB4_pos_neg f pairs zeroAff
    rw [hb0] at htel ⊢
    linear_combination htel
  obtain ⟨hs0, hs1⟩ := bits_of_val4 r2.2 (xorPairs f pairs) hv4
  exact ⟨hacc, hs0, hs1⟩
theorem evalLinGen_map {V α : Type} (f : α → Bool) (emb : V → α) : ∀ l : List V, evLin f (l.map emb)
  = evLin (f ∘ emb) l
  | [] => rfl
  | _ :: xs => by simp [evLin, evalLinGen_map f emb xs]
theorem evalStep_map {V α : Type} (f : α → Bool) (emb : V → α) (a : AffForm V) : evStep f (mapAff
  emb a) = evStep (f ∘ emb) a := by
  dsimp only [evStep, mapAff]
  rw [evalLinGen_map]
theorem runSignG_map (neg : Bool) {V α : Type} (f : α → Bool) (emb : V → α) : ∀ (sts : List (AffForm
  V)) (acc : Bool) (s : Bool × Bool × Bool), runSignG neg f (sts.map (mapAff emb)) acc s = runSignG
  neg (f ∘ emb) sts acc s
  | [], _, _ => rfl
  | _ :: sts, _, _ => by simp [runSignG, evalStep_map, runSignG_map neg f emb sts]
theorem evalHGad_map {V α : Type} (f : α → Bool) (emb : V → α) (pos neg : List (AffForm V)) (undo :
  AffForm V) : evalHGad f (pos.map (mapAff emb)) (neg.map (mapAff emb)) undo.1 (undo.2.map emb) =
  evalHGad (f ∘ emb) pos neg undo.1 undo.2 := by
  simp only [evalHGad, runSignG_map]
  rw [← evalStep_map f emb undo]
  rfl
theorem xorPairs_map {V α : Type} (f : α → Bool) (emb : V → α) : ∀ ps : List (AffPair V), xorPairs f
  (ps.map fun p ↦ (mapAff emb p.1, mapAff emb p.2)) = xorPairs (f ∘ emb) ps
  | [] => rfl
  | _ :: ps => by simp [xorPairs, evalStep_map, xorPairs_map f emb ps]
/-- `0-T` phase `(-1)^{xorPairs}` via clean wire `t`. -/
def andPairsC {n : ℕ} (t : Wire n) : List
  (AffPair (CtrlWire n t)) → Circuit n
  | [] => .identity
  | (u, v) :: ps => (pStepC t u.1 u.2 ;;ᶜ czStepC t v.1 v.2 ;;ᶜ pStepC t u.1 u.2) ;;ᶜ andPairsC t ps
@[simp] theorem count_andPairsCirc_toff {n} (t : Wire n) (ps) : (andPairsC t ps).count .TOFF = 0
  := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [andPairsC, ih]
@[simp] theorem count_andPairsCirc_t {n} (t : Wire n) (ps) : (andPairsC t ps).count .T = 0 := by
  induction ps with
  | nil => rfl
  | cons _ _ ih => simp [andPairsC, ih]
theorem ket_andPairsCirc_zero {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) (β :
  BitAssignment n) (ht0 : β t = 0) : (andPairsC t ps).eval.1.mulVec (Solution.XMeasCircuit.ket β) =
    bitSign
  (b2z (xorPairs (fun c ↦ z2b (β c.1)) ps)) • Solution.XMeasCircuit.ket β := by
  induction ps with
  | nil =>
      rw [andPairsC, Circuit.eval_identity, Submonoid.coe_one, one_mulVec, xorPairs, b2z_false,
        bitSign_zero2, one_smul]
  | cons p _ ih =>
      rcases p with ⟨_, _⟩
      have hβ0 : update β t (b2z false) = β := by rw [b2z_false, ← ht0, update_eq_self]
      rw [andPairsC, eval_seq_mv, eval_seq_mv, eval_seq_mv, ← hβ0, ket_parStepCirc_upd,
        Bool.false_xor, ket_czStep_upd, mulVec_smul, ket_parStepCirc_upd, Bool.xor_self, hβ0,
        mulVec_smul, ih, smul_smul, ← bitSign_add, ← b2z_xor, xorPairs]
attribute [irreducible] andPairsC

/-! ## Lempel gadget, table XOR, paired planes, CZ tables and rectangular banks (new) -/

/-- Lempel-scheduled Hadamard gadget on clean target `t` for the affine pairs `ps`. -/
def hGadLempelC {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) : Circuit n :=
  hGadC t (lempelSch ps).1 (lempelSch ps).2.1 (lempelSch ps).2.2.1 (lempelSch ps).2.2.2

/-- The mod-two carry exponent left by `hGadLempelC` on basis input `β`. -/
def hGadLempelSign {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t)))
    (β : BitAssignment n) : Bool :=
  (evalHGad (fun c ↦ z2b (β c.1)) (lempelSch ps).1 (lempelSch ps).2.1 (lempelSch ps).2.2.1
    (lempelSch ps).2.2.2).2.2.2

theorem count_hGadLempelC_t {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) :
    (hGadLempelC t ps).count .T = 2 * ps.length + 2 := by
  rw [hGadLempelC, count_hGadgetCirc_t, (lempel_lens ps).1, (lempel_lens ps).2]
  ring

theorem count_hGadLempelC_toff {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) :
    (hGadLempelC t ps).count .TOFF = 0 := by
  rw [hGadLempelC, count_hGadgetCirc_toff]

theorem ket_hGadLempelC {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t)))
    (β : BitAssignment n) (ht0 : β t = 0) :
    (hGadLempelC t ps).eval.1.mulVec (Solution.XMeasCircuit.ket β) =
      bitSign (b2z (hGadLempelSign t ps β)) •
        Solution.XMeasCircuit.ket (update β t (b2z (xorPairs (fun c ↦ z2b (β c.1)) ps))) := by
  obtain ⟨hacc, hs0, hx⟩ := evalHGad_lempel (fun c : CtrlWire n t ↦ z2b (β c.1)) ps
  have hlen : (((lempelSch ps).1.length : ℕ) : ZMod 8) +
      7 * (((lempelSch ps).2.1.length : ℕ) : ZMod 8) = 0 := by
    rw [(lempel_lens ps).1, (lempel_lens ps).2]
    have h8 : (8 : ZMod 8) = 0 := rfl
    linear_combination (((ps.length + 1 : ℕ) : ZMod 8)) * h8
  rw [hGadLempelC, ket_hGad_zero t _ _ _ _ hlen β ht0 hacc hs0, hx]
  rfl

/-- Table-XOR specialization: load the paired bit on clean `t`, then XOR it into `out`. -/
def hLoadXorC {n : ℕ} (t out : Wire n) (hto : t ≠ out) (ps : List (AffPair (CtrlWire n t))) :
    Circuit n :=
  hGadLempelC t ps ;;ᶜ Circuit.CNOT t out hto

theorem count_hLoadXorC_t {n : ℕ} (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) :
    (hLoadXorC t out hto ps).count .T = 2 * ps.length + 2 := by
  simp [hLoadXorC, count_hGadLempelC_t]

theorem ket_hLoadXorC {n : ℕ} (t out : Wire n) (hto : t ≠ out)
    (ps : List (AffPair (CtrlWire n t))) (β : BitAssignment n) (ht0 : β t = 0) :
    (hLoadXorC t out hto ps).eval.1.mulVec (Solution.XMeasCircuit.ket β) =
      bitSign (b2z (hGadLempelSign t ps β)) •
        Solution.XMeasCircuit.ket
          (update (update β t (b2z (xorPairs (fun c ↦ z2b (β c.1)) ps))) out
            (β out + b2z (xorPairs (fun c ↦ z2b (β c.1)) ps))) := by
  rw [hLoadXorC, eval_seq_mv, ket_hGadLempelC t ps β ht0, mulVec_smul, evolve_CNOT_ket,
    update_self, update_of_ne (Ne.symm hto)]

/-- Mask parity `∑ᵢ mᵢ xᵢ` over GF(2) on a unary bank. -/
def linZ {k : ℕ} (m x : Fin k → ZMod 2) : ZMod 2 := ∑ i, m i * x i

/-- A bank that is one-hot or all zero. -/
def AtMostOne {k : ℕ} (x : Fin k → ZMod 2) : Prop := ∀ i j, x i = 1 → x j = 1 → i = j

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases bit_cases x with h | h
  · exact Or.inl h
  · exact Or.inr h

/-- On a one-hot-or-zero bank the product of two mask parities is the parity of the
pointwise product mask. -/
theorem linZ_mul_of_atMostOne {k : ℕ} (a b x : Fin k → ZMod 2) (hx : AtMostOne x) :
    linZ a x * linZ b x = linZ (fun i ↦ a i * b i) x := by
  unfold linZ
  by_cases h : ∃ i, x i = 1
  · obtain ⟨i₀, hi₀⟩ := h
    have hz : ∀ j, j ≠ i₀ → x j = 0 := fun j hj ↦ by
      rcases zmod2_cases (x j) with h | h
      · exact h
      · exact absurd (hx j i₀ h hi₀) hj
    have hs : ∀ m : Fin k → ZMod 2, ∑ i, m i * x i = m i₀ := fun m ↦ by
      rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by rw [hz j hj, mul_zero])
        (fun h ↦ absurd (Finset.mem_univ _) h), hi₀, mul_one]
    rw [hs a, hs b, hs (fun i ↦ a i * b i)]
  · have hz : ∀ j, x j = 0 := fun j ↦ by
      rcases zmod2_cases (x j) with h' | h'
      · exact h'
      · exact absurd ⟨j, h'⟩ h
    simp [hz]

/-- Paired-plane identity with arbitrary, possibly overlapping fiber masks: the Lempel product of
the pair `(F_b ⊕ R_a, F_a ⊕ R_b)` equals the two loaded terms `R_a F_a ⊕ R_b F_b` plus two
same-bank masks, each a linear form on its bank that a CNOT correction removes. -/
theorem pairedPlanes_overlap {H L : ℕ} (Ra Rb : Fin H → ZMod 2) (Fa Fb : Fin L → ZMod 2)
    (h : Fin H → ZMod 2) (l : Fin L → ZMod 2) (hh : AtMostOne h) (hl : AtMostOne l) :
    (linZ Fb l + linZ Ra h) * (linZ Fa l + linZ Rb h) =
      linZ Ra h * linZ Fa l + linZ Rb h * linZ Fb l +
        linZ (fun i ↦ Ra i * Rb i) h + linZ (fun j ↦ Fa j * Fb j) l := by
  have h1 := linZ_mul_of_atMostOne Fb Fa l hl
  have h2 := linZ_mul_of_atMostOne Ra Rb h hh
  have h3 : (fun j ↦ Fb j * Fa j) = (fun j ↦ Fa j * Fb j) := funext fun j ↦ mul_comm _ _
  rw [h3] at h1
  linear_combination h1 + h2

/-- Phase-only table: `CZ(high i, low j)` for every entry `M i j = 1` (`0 T`). -/
def czTableC {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (M : Fin H → Fin L → ZMod 2) : Circuit n :=
  (List.finRange H).foldr
    (fun i c ↦ Circuit.seq (czMaskCircuit (hR i) L lR (hne i) (M i)) c) .identity

theorem count_czTableC_t {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (M : Fin H → Fin L → ZMod 2) :
    (czTableC hR lR hne M).count .T = 0 := by
  unfold czTableC
  induction (List.finRange H) with
  | nil => rfl
  | cons i l ih => simp [ih, count_czMaskCircuit_t]

theorem count_czTableC_toff {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (M : Fin H → Fin L → ZMod 2) :
    (czTableC hR lR hne M).count .TOFF = 0 := by
  unfold czTableC
  induction (List.finRange H) with
  | nil => rfl
  | cons i l ih => simp [ih, count_czMaskCircuit_toff]

theorem ket_czTable_list {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (M : Fin H → Fin L → ZMod 2) (β : BitAssignment n)
    (l : List (Fin H)) :
    (l.foldr (fun i c ↦ Circuit.seq (czMaskCircuit (hR i) L lR (hne i) (M i)) c)
        .identity).eval.1.mulVec (SelectSwapQROM.ket β) =
      bitSign ((l.map fun i ↦ β (hR i) * ∑ j, M i j * β (lR j)).sum) •
        SelectSwapQROM.ket β := by
  induction l with
  | nil =>
    rw [List.foldr_nil, Circuit.eval_identity, Submonoid.coe_one, one_mulVec, List.map_nil,
      List.sum_nil, bitSign_zero2, one_smul]
  | cons i l ih =>
    rw [List.foldr_cons, ← ket_sdk_eq, eval_seq_mv, ket_sdk_eq, ket_czMaskCircuit, mulVec_smul,
      ih, smul_smul, ← bitSign_add, List.map_cons, List.sum_cons, add_comm]

theorem ket_czTableC {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (M : Fin H → Fin L → ZMod 2) (β : BitAssignment n) :
    (czTableC hR lR hne M).eval.1.mulVec (SelectSwapQROM.ket β) =
      bitSign (∑ i, β (hR i) * ∑ j, M i j * β (lR j)) • SelectSwapQROM.ket β := by
  rw [czTableC, ket_czTable_list, Fin.sum_univ_def]

/-- On one-hot high and low banks the CZ table applies exactly the table phase `(-1)^M(i₀, j₀)`. -/
theorem ket_czTableC_oneHot {n H L : ℕ} (hR : QRegister H n) (lR : QRegister L n)
    (hne : ∀ i j, hR i ≠ lR j) (M : Fin H → Fin L → ZMod 2) (β : BitAssignment n)
    (i₀ : Fin H) (j₀ : Fin L) (hh : ∀ i, β (hR i) = if i = i₀ then 1 else 0)
    (hl : ∀ j, β (lR j) = if j = j₀ then 1 else 0) :
    (czTableC hR lR hne M).eval.1.mulVec (SelectSwapQROM.ket β) =
      bitSign (M i₀ j₀) • SelectSwapQROM.ket β := by
  rw [ket_czTableC]
  simp [hh, hl]

theorem rectIndex_lt {H L : ℕ} (i : Fin H) (j : Fin L) : L * i.val + j.val < H * L := by
  have hi := i.isLt
  have hj := j.isLt
  calc L * i.val + j.val < L * i.val + L := by omega
    _ = L * (i.val + 1) := by ring
    _ ≤ L * H := Nat.mul_le_mul_left _ hi
    _ = H * L := Nat.mul_comm _ _

/-- Wire `(i, j)` of an `H × L` rectangular bank stored row-major from offset `off`. -/
def rectWire {n : ℕ} (off H L : ℕ) (h : off + H * L ≤ n) (i : Fin H) (j : Fin L) : Wire n :=
  ⟨off + L * i.val + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    have hlt : L * i.val + j.val < H * L := by
      calc L * i.val + j.val < L * i.val + L := by omega
        _ = L * (i.val + 1) := by ring
        _ ≤ L * H := Nat.mul_le_mul_left _ hi
        _ = H * L := Nat.mul_comm _ _
    omega⟩

theorem rectWire_injective {n off H L : ℕ} (h : off + H * L ≤ n) :
    Function.Injective (fun p : Fin H × Fin L ↦ rectWire off H L h p.1 p.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ hEq
  have e0 := congrArg Fin.val hEq
  simp only [rectWire] at e0
  have e : L * i.val + j.val = L * i'.val + j'.val := by omega
  have hj := j.isLt
  have hj' := j'.isLt
  have hL : 0 < L := by omega
  have e1 := congrArg (· / L) e
  have e2 := congrArg (· % L) e
  simp only [Nat.mul_add_div hL, Nat.div_eq_of_lt hj, Nat.div_eq_of_lt hj', add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at e1 e2
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

theorem rectWire_range {n off H L : ℕ} (h : off + H * L ≤ n) (i : Fin H) (j : Fin L) :
    off ≤ (rectWire off H L h i j).val ∧ (rectWire off H L h i j).val < off + H * L := by
  have := rectIndex_lt i j
  simp only [rectWire]
  omega

/-- Banks allocated one after another never share a wire. -/
theorem rectWire_ne_of_le {n o₁ H₁ L₁ o₂ H₂ L₂ : ℕ} (h₁ : o₁ + H₁ * L₁ ≤ n)
    (h₂ : o₂ + H₂ * L₂ ≤ n) (hle : o₁ + H₁ * L₁ ≤ o₂) (i₁ : Fin H₁) (j₁ : Fin L₁)
    (i₂ : Fin H₂) (j₂ : Fin L₂) :
    rectWire o₁ H₁ L₁ h₁ i₁ j₁ ≠ rectWire o₂ H₂ L₂ h₂ i₂ j₂ := by
  intro hEq
  have e0 := congrArg Fin.val hEq
  have := rectIndex_lt i₁ j₁
  simp only [rectWire] at e0
  omega

end HGadgetImpl

end QC14.RouteA.Prep.Route
