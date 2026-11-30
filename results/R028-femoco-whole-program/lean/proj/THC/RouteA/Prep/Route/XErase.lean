/-
Copyright 2026 QC14 route A. Original work for the Li outer PREPARE (unit U5, phase C).
-/
module

public import THC.RouteA.Prep.Route.PairedPlanes

/-!
# Li outer PREPARE, phase C: measured erases (QC14 route A, unit U5)

Measurement-based erases with Clifford corrections, proved on every input of the clean set with
arbitrary spectators: the right-child erase of the unary inverse (`CZ(ctrl, parent)` fixup) and the
loaded paired-bit erase (`andPairsC` fixup), both `0 T`. Also the exact T count of a measured leaf
tree whose leaves differ in cost (the maximum) and a re-export of the corrected tag erase.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix Circuit HermitianMat Real
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowRouteXErase (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

section XErase
open Solution.XMeasCircuit (xorWireUnitary phaseFlipUnitary xMeasUnloadWireDyn
  restrictAssertionToCleanFinset)
open Solution.SelectSwapQROM (czCircuit CleanUnloadsSet CleanRealizesSet measureXResetAndBranch
  xorLoadUnitary diagPhaseUnitary parityPhaseTable)

/-- The product bit `β a ∧ β b`. -/
def andFn {n : ℕ} (a b : Wire n) (β : BitAssignment n) : ZMod 2 := β a * β b

theorem andFn_update {n : ℕ} {a b q : Wire n} (ha : q ≠ a) (hb : q ≠ b) :
    ∀ (β : BitAssignment n) (x : ZMod 2), andFn a b (Function.update β q x) = andFn a b β := by
  intro β x
  simp only [andFn, Function.update_of_ne ha.symm, Function.update_of_ne hb.symm]

/-- `CZ(a, b)` is the phase flip by `β a ∧ β b`. -/
theorem czCircuit_eval_eq_phaseFlip {n : ℕ} (a b : Wire n) (hab : a ≠ b) :
    (czCircuit a b hab).eval = phaseFlipUnitary (andFn a b) := by
  apply Subtype.ext
  apply SelectSwapQROM.matrix_ext_ket
  intro β
  rw [SelectSwapQROM.ket_czCircuit]
  refine Eq.trans ?_ (XMeasCircuit.phaseFlipUnitary_mulVec_ket (andFn a b) β).symm
  simp only [andFn, SelectSwapQROM.bitSign, XMeasCircuit.bitSign]
  rfl

/-- On the clean set, `qcWpQAssign` only sees the unitary composed with the clean projector. -/
theorem restrict_qcWpQAssign_congr {Var : Type} [Fintype Var] {n : ℕ} (U V : Unitary (2 ^ n))
    (S : Finset (Wire n)) (Θ : QCAssertion Var (2 ^ n))
    (h : U.1 * XMeasCircuit.cleanFinsetProj S = V.1 * XMeasCircuit.cleanFinsetProj S) :
    restrictAssertionToCleanFinset (qcWpQAssign U Θ) S =
      restrictAssertionToCleanFinset (qcWpQAssign V Θ) S := by
  funext σ
  apply Subtype.ext
  have h' : XMeasCircuit.cleanFinsetProj S * U.1ᴴ = XMeasCircuit.cleanFinsetProj S * V.1ᴴ := by
    have := congrArg (·ᴴ) h
    simpa only [Matrix.conjTranspose_mul, XMeasCircuit.cleanFinsetProj_conjTranspose] using this
  simp only [XMeasCircuit.restrictAssertionToCleanFinset_coe, qcWpQAssign, qcQAssignObsMap,
    Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose, conj_conj, h']

/-- Right-child erase of the measured unary inverse: a wire holding `ctrl ∧ parent` is X-read and
reset, and outcome one is corrected by `CZ(ctrl, parent)` (`0 T`). Holds for every input on the
clean set, with arbitrary spectators. -/
theorem restrict_wp_xorWire_xMeasUnload_cz {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    (v : Var) (q ctrl par : Wire n) (hqc : q ≠ ctrl) (hqp : q ≠ par) (hcp : ctrl ≠ par)
    (S : Finset (Wire n)) (hq : q ∈ S) (Θ : QCAssertion Var (2 ^ n))
    (hΘ : ∀ σ val, Θ (Function.update σ v val) = Θ σ) :
    restrictAssertionToCleanFinset
      (qcWpQAssign (xorWireUnitary q (andFn ctrl par) (andFn_update hqc hqp))
        (wp (xMeasUnloadWireDyn v q (.circuit (czCircuit ctrl par hcp))).compile Θ)) S =
      restrictAssertionToCleanFinset Θ S := by
  refine XMeasCircuit.restrictAssertionToCleanFinset_wp_xorWireUnitary_xMeasUnloadWireDyn
    v q S hq _ _ _ Θ hΘ ?_
  rw [DynamicCircuit.compile_circuit, DynamicCircuit.qc_wp_circuit_compile,
    czCircuit_eval_eq_phaseFlip]

theorem count_xMeasUnload_cz_t {Var : Type} {n : ℕ} (v : Var) (q ctrl par : Wire n)
    (hcp : ctrl ≠ par) :
    (xMeasUnloadWireDyn v q (.circuit (czCircuit ctrl par hcp))).count .T = 0 := by
  simp

/-- The paired bit loaded by `hGadLempelC`, as a function of the basis input. -/
def pairsBitFn {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t)))
    (β : BitAssignment n) : ZMod 2 :=
  b2z (xorPairs (fun c ↦ z2b (β c.1)) ps)

theorem pairsBitFn_update {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t))) :
    ∀ (β : BitAssignment n) (x : ZMod 2),
      pairsBitFn t ps (Function.update β t x) = pairsBitFn t ps β := by
  intro β x
  have hf : (fun c : CtrlWire n t ↦ z2b (Function.update β t x c.1)) = fun c ↦ z2b (β c.1) :=
    funext fun c ↦ by rw [Function.update_of_ne c.2]
  unfold pairsBitFn
  rw [hf]

/-- On states clean on `S ∋ t`, `andPairsC t ps` acts as the phase flip by the paired bit. -/
theorem andPairsC_mul_cleanFinsetProj {n : ℕ} (t : Wire n) (ps : List (AffPair (CtrlWire n t)))
    (S : Finset (Wire n)) (ht : t ∈ S) :
    (andPairsC t ps).eval.1 * XMeasCircuit.cleanFinsetProj S =
      (phaseFlipUnitary (pairsBitFn t ps)).1 * XMeasCircuit.cleanFinsetProj S := by
  apply SelectSwapQROM.matrix_ext_ket
  intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← ket_sdk_eq,
    XMeasCircuit.ket_cleanFinsetProj]
  split_ifs with hc
  · rw [ket_andPairsCirc_zero t ps β (hc t ht), XMeasCircuit.phaseFlipUnitary_mulVec_ket]
    simp only [pairsBitFn, SelectSwapQROM.bitSign, XMeasCircuit.bitSign]
    rfl
  · simp

/-- Measured erase of a loaded paired bit: X-read and reset `t`, and on outcome one apply the
`0-T` phase `andPairsC t ps`, which uses `t` as its clean scratch. Holds for every input on the
clean set. -/
theorem restrict_wp_xorWire_xMeasUnload_andPairs {Var : Type} [Fintype Var] [DecidableEq Var]
    {n : ℕ} (v : Var) (t : Wire n) (ps : List (AffPair (CtrlWire n t))) (S : Finset (Wire n))
    (ht : t ∈ S) (Θ : QCAssertion Var (2 ^ n))
    (hΘ : ∀ σ val, Θ (Function.update σ v val) = Θ σ) :
    restrictAssertionToCleanFinset
      (qcWpQAssign (xorWireUnitary t (pairsBitFn t ps) (pairsBitFn_update t ps))
        (wp (xMeasUnloadWireDyn v t (.circuit (andPairsC t ps))).compile Θ)) S =
      restrictAssertionToCleanFinset Θ S := by
  refine XMeasCircuit.restrictAssertionToCleanFinset_wp_xorWireUnitary_xMeasUnloadWireDyn
    v t S ht _ _ _ Θ hΘ ?_
  rw [DynamicCircuit.compile_circuit, DynamicCircuit.qc_wp_circuit_compile]
  exact restrict_qcWpQAssign_congr _ _ S Θ (andPairsC_mul_cleanFinsetProj t ps S ht)

theorem count_xMeasUnload_andPairs_t {Var : Type} {n : ℕ} (v : Var) (t : Wire n)
    (ps : List (AffPair (CtrlWire n t))) :
    (xMeasUnloadWireDyn v t (.circuit (andPairsC t ps))).count .T = 0 := by
  simp

theorem count_measureXResetAndBranch_t_le {Var : Type} {N : ℕ} (v : Var) (b C : ℕ)
    (rMeas : QRegister b N) (k : Fin (2 ^ b) → DynamicCircuit Var N)
    (hle : ∀ m, (k m).count .T ≤ C) :
    (measureXResetAndBranch v b rMeas k).count .T ≤ C := by
  induction b with
  | zero =>
    simp only [measureXResetAndBranch]
    exact hle _
  | succ b ih =>
    simp only [measureXResetAndBranch, SelectSwapQROM.count_measureXReset1AndBranch_t]
    exact max_le (ih _ _ fun _ ↦ hle _) (ih _ _ fun _ ↦ hle _)

theorem count_measureXResetAndBranch_t_ge {Var : Type} {N : ℕ} (v : Var) (b : ℕ)
    (rMeas : QRegister b N) (k : Fin (2 ^ b) → DynamicCircuit Var N) (m₀ : Fin (2 ^ b)) :
    (k m₀).count .T ≤ (measureXResetAndBranch v b rMeas k).count .T := by
  induction b with
  | zero =>
    simp only [measureXResetAndBranch]
    have hm : m₀ = ⟨0, by simp⟩ := Fin.ext (by have := m₀.isLt; simp at this; omega)
    exact le_of_eq (by rw [hm])
  | succ b ih =>
    simp only [measureXResetAndBranch, SelectSwapQROM.count_measureXReset1AndBranch_t]
    have h2 : m₀.val < 2 * 2 ^ b :=
      calc m₀.val < 2 ^ (b + 1) := m₀.isLt
        _ = 2 * 2 ^ b := pow_succ' 2 b
    rcases lt_or_ge m₀.val (2 ^ b) with hm | hm
    · exact le_trans (ih _ (fun mLo ↦ k ⟨mLo.val, by have := mLo.isLt; rw [pow_succ']; omega⟩)
        ⟨m₀.val, hm⟩) (le_max_right _ _)
    · have hlt : m₀.val - 2 ^ b < 2 ^ b := by omega
      refine le_trans (le_of_eq ?_) (le_trans
        (ih _ (fun mLo ↦ k ⟨2 ^ b + mLo.val, by have := mLo.isLt; rw [pow_succ']; omega⟩)
          ⟨m₀.val - 2 ^ b, hlt⟩) (le_max_left _ _))
      exact congrArg (fun m ↦ (k m).count .T)
        (Fin.ext (show m₀.val = 2 ^ b + (m₀.val - 2 ^ b) by omega))

/-- Exact T count of a measured leaf tree whose leaves have different costs: the maximum. -/
theorem count_measureXResetAndBranch_t_max {Var : Type} {N : ℕ} (v : Var) (b C : ℕ)
    (rMeas : QRegister b N) (k : Fin (2 ^ b) → DynamicCircuit Var N)
    (hle : ∀ m, (k m).count .T ≤ C) (m₀ : Fin (2 ^ b)) (heq : (k m₀).count .T = C) :
    (measureXResetAndBranch v b rMeas k).count .T = C := by
  have hge := count_measureXResetAndBranch_t_ge v b rMeas k m₀
  rw [heq] at hge
  exact le_antisymm (count_measureXResetAndBranch_t_le v b C rMeas k hle) hge

/-- Corrected tag erase on every input: the X-measured leaf tree unloads the table XOR when every
leaf realizes the residual times the outcome's parity phase. -/
theorem tagErase_cleanUnloadsSet {Var : Type} [Fintype Var] [DecidableEq Var]
    {N nIdx : ℕ} [NeZero (2 ^ N)] (v : Var) (S : Finset (Wire N))
    (b L : ℕ) (T : ℕ → (Fin b → Bool))
    (rIdx : QRegister nIdx N) (rMeas : QRegister b N)
    (hIdxMeas : rIdx.DisjointWires rMeas)
    (hMeasSubS : rMeas.image ⊆ S)
    (U_base : Unitary (2 ^ N))
    (k : Fin (2 ^ b) → DynamicCircuit Var N)
    (hk : ∀ m : Fin (2 ^ b),
      CleanRealizesSet v S
        (U_base * rIdx.embedUnitary (diagPhaseUnitary nIdx L (parityPhaseTable b T m)))
        (k m)) :
    CleanUnloadsSet v S rMeas.image
      ((rIdx.concat rMeas hIdxMeas).embedUnitary (xorLoadUnitary nIdx b L T))
      U_base
      (measureXResetAndBranch v b rMeas k) :=
  SelectSwapQROM.cleanUnloadsSet_measureXResetAndBranch v S b L T rIdx rMeas hIdxMeas
    hMeasSubS U_base k hk

end XErase

end QC14.RouteA.Prep.Route
