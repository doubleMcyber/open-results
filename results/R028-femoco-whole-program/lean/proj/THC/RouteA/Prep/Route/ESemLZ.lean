/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemLZC
public import THC.RouteA.Prep.Route.ESemPT

/-!
# Li outer PREPARE, phase E: the zero leaf `liLeafZeroDyn` realizes the identity phase

The three banks of `liLeafZeroDyn` read disjoint index bits (`4..8`, `9..12`, `0..3`) and touch
disjoint scratch apart from the shared clean wire `69`. Each bank is checked at its own index
value (`ESemLZC`); the offset lemmas of `ESemX` carry the checks to the full index.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Route
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select QC14.RouteA.Prep
open Operator QProg Matrix Circuit HermitianMat Real
open scoped Matrix BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowRouteESemLZ (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (bitSign diagPhaseUnitary parityPhaseTable)

/-! ## Xor and offsets -/

theorem xc1 (a b c : ℕ) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize a.testBit i = x
  generalize b.testBit i = y
  generalize c.testBit i = z
  revert x y z
  decide

theorem xc2 (a b c : ℕ) : a ^^^ (b ^^^ c) = c ^^^ (a ^^^ b) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize a.testBit i = x
  generalize b.testBit i = y
  generalize c.testBit i = z
  revert x y z
  decide

theorem end_xor {N : ℕ → Bool} {a b : ℕ} (ha : ENd N a) (hb : ENd N b) : ENd N (a ^^^ b) := by
  intro w hw
  rw [Nat.testBit_xor, ha w hw, hb w hw]
  rfl

theorem avoidB_end {N : ℕ → Bool} {c : ℕ} (h : avoidB N c = true)
    (hN : ∀ w, N w = true → w < 109) : ENd N c := by
  intro w hw
  have := List.all_eq_true.1 h w (List.mem_range.2 (hN w hw))
  simpa [hw] using this

theorem lzNF_lt : ∀ w, lzNF w = true → w < 109 := by
  intro w hw
  simp [lzNF] at hw
  omega

theorem lzNL_lt : ∀ w, lzNL w = true → w < 109 := by
  intro w hw
  simp [lzNL] at hw
  omega

/-- Index parts read by the hi, fiber and low banks. -/
def lzZH (y : ℕ) : ℕ := y / 2 ^ 4 % 2 ^ 5 * 2 ^ 4
def lzZF (y : ℕ) : ℕ := y / 2 ^ 9 * 2 ^ 9
def lzZL (y : ℕ) : ℕ := y % 2 ^ 4

theorem tb13 {y : ℕ} (hy : y < 2 ^ 13) {w : ℕ} (hw : 13 ≤ w) : y.testBit w = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hw))

theorem lz_split {y : ℕ} (hy : y < 2 ^ 13) : lzZH y ^^^ (lzZF y ^^^ lzZL y) = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold lzZH lzZF lzZL
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    Nat.testBit_mod_two_pow]
  by_cases h4 : i < 4
  · simp [h4, show ¬ (4 ≤ i) by omega, show ¬ (9 ≤ i) by omega]
  · by_cases h9 : i < 9
    · have e : i - 4 + 4 = i := by omega
      simp [h4, h9, show 4 ≤ i by omega, show ¬ (9 ≤ i) by omega, show i - 4 < 5 by omega, e]
    · have e : i - 9 + 9 = i := by omega
      by_cases h13 : i < 13
      · simp [h4, show 4 ≤ i by omega, show 9 ≤ i by omega, show ¬ (i - 4 < 5) by omega, e]
      · simp [h4, show 4 ≤ i by omega, show 9 ≤ i by omega, show ¬ (i - 4 < 5) by omega, e,
          tb13 hy (show 13 ≤ i by omega)]

theorem lzZH_lt (y : ℕ) : y / 2 ^ 4 % 2 ^ 5 < 32 :=
  lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num)

theorem lzZF_lt {y : ℕ} (hy : y < 2 ^ 13) : y / 2 ^ 9 < 16 := by
  exact (Nat.div_lt_iff_lt_mul (by norm_num)).2 (lt_of_lt_of_eq hy (by norm_num))

theorem lzZL_lt (y : ℕ) : y % 2 ^ 4 < 16 :=
  lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num)

theorem lz_eH {y : ℕ} (hy : y < 2 ^ 13) : ENd lzNH (lzZF y ^^^ lzZL y) := by
  intro w hw
  have hw' : (4 ≤ w ∧ w < 9) ∨ 13 ≤ w := by
    simp [lzNH] at hw
    omega
  unfold lzZF lzZL
  rw [Nat.testBit_xor, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  rcases hw' with h | h
  · simp [show ¬ (9 ≤ w) by omega, show ¬ (w < 4) by omega]
  · have e : w - 9 + 9 = w := by omega
    simp [show ¬ (w < 4) by omega, e, tb13 hy h]

theorem lz_zLF (y : ℕ) : ENd lzNF (lzZL y) := by
  intro w hw
  have hw' : 9 ≤ w := by
    simp [lzNF] at hw
    omega
  unfold lzZL
  rw [Nat.testBit_mod_two_pow]
  simp [show ¬ (w < 4) by omega]

/-! ## The ideal unitary on basis states -/

theorem lf_disj : (QRegister.block 0 13 (by decide) : QRegister 13 109).DisjointWires
    (QRegister.block 13 96 (by decide) : QRegister 96 109) :=
  QRegister.block_disjoint_of_le 0 13 13 96 (by decide) (by decide) (by decide)

/-- The diagonal phase of the leaf on a clean basis state. -/
theorem leafKet (P : ℕ → Bool) (y : Fin (2 ^ 13)) :
    ((QRegister.block 0 13 (by decide) : QRegister 13 109).embedUnitary
        (diagPhaseUnitary 13 8192 P)).1.mulVec (SelectSwapQROM.ket (toBA y.val)) =
      bitSign (b2z (P y.val)) • SelectSwapQROM.ket (toBA y.val) := by
  rw [SelectSwapQROM.embed_diagPhaseUnitary_mulVec_ket]
  have hz : (basisBits 13).symm (fun i ↦ (toBA y.val : BitAssignment 109)
      ((QRegister.block 0 13 (by decide) : QRegister 13 109) i)) = y := by
    rw [Equiv.symm_apply_eq]
    funext i
    rw [b2z_testBit, toBA_apply, QRegister.block_apply_val, zero_add]
    rfl
  try dsimp only
  rw [hz]
  have hlt : y.val < 8192 := y.isLt
  cases P y.val <;> simp [hlt, b2z, bitSign]

/-- The codes `y < 2^13` are exactly the basis states with clean scratch `13..108`. -/
theorem famPred_lf13 :
    famPred (n := 109) (fun y : Fin (2 ^ 13) ↦ y.val) =
      fun β ↦ decide (∀ j : Fin 96,
        β ((QRegister.block 13 96 (by decide) : QRegister 96 109) j) = 0) := by
  funext β
  apply Bool.eq_iff_iff.2
  rw [famPred_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨z, rfl⟩ j
    have h : z.val.testBit ((QRegister.block 13 96 (by decide) : QRegister 96 109) j).val =
        false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le z.isLt
        (Nat.pow_le_pow_right (by norm_num) (by rw [QRegister.block_apply_val]; omega)))
    rw [toBA_apply, h]
    rfl
  · intro hc
    refine ⟨(basisBits 13).symm
      (fun i ↦ β ((QRegister.block 0 13 (by decide) : QRegister 13 109) i)), ?_⟩
    funext w
    rw [toBA_apply]
    by_cases hw : w.val < 13
    · have e := congrFun ((basisBits 13).apply_symm_apply
        (fun i ↦ β ((QRegister.block 0 13 (by decide) : QRegister 13 109) i))) ⟨w.val, hw⟩
      rw [b2z_testBit] at e
      have hw' : (QRegister.block 0 13 (by decide) : QRegister 13 109) ⟨w.val, hw⟩ = w :=
        Fin.ext (by rw [QRegister.block_apply_val]; simp)
      rw [hw'] at e
      rw [← e]
      rfl
    · have hlt : w.val < 109 := w.isLt
      have hj : w.val - 13 < 96 := by omega
      have h0 := hc ⟨w.val - 13, hj⟩
      have hw' : (QRegister.block 13 96 (by decide) : QRegister 96 109) ⟨w.val - 13, hj⟩ = w :=
        Fin.ext (by rw [QRegister.block_apply_val]; show 13 + (w.val - 13) = w.val; omega)
      rw [hw'] at h0
      rw [h0, Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fin.isLt _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      rfl

/-- The zero-outcome parity table vanishes on the index range. -/
theorem parity_zero (y : ℕ) (hy : y < 8192) : parityPhaseTable 5 liTagTable 0 y = false := by
  rw [← liLeafPhase_table 0 y hy, liLeafPhaseVal, if_pos rfl]

/-! ## The block chain -/

section Chain
variable {Var : Type} [Fintype Var] [DecidableEq Var]

theorem liLeafZero_famTR (v : Var) :
    FamTR v (fun y : Fin (2 ^ 13) ↦ y.val) (fun y ↦ y.val) (fun _ ↦ 0) (liLeafZeroDyn v) := by
  have KH : ∀ y : Fin (2 ^ 13), lzHOk (lzZH y.val) = true := fun y ↦ lzH_all _ (lzZH_lt _)
  have KF : ∀ y : Fin (2 ^ 13), lzFOk (lzZF y.val) = true := fun y ↦ lzF_all _ (lzZF_lt y.isLt)
  have KL : ∀ y : Fin (2 ^ 13), lzLOk (lzZL y.val) = true := fun y ↦ lzL_all _ (lzZL_lt _)
  have eF : ∀ y : Fin (2 ^ 13), ENd lzNF (lzCH (lzZH y.val) ^^^ lzZL y.val) := fun y ↦
    end_xor (avoidB_end (psL (psR (psR (psR (KH y))))) lzNF_lt) (lz_zLF _)
  have eL : ∀ y : Fin (2 ^ 13), ENd lzNL (lzCH (lzZH y.val) ^^^ lzCF (lzZF y.val)) := fun y ↦
    end_xor (avoidB_end (psR (psR (psR (psR (KH y))))) lzNL_lt)
      (avoidB_end (psR (psR (psR (KF y)))) lzNL_lt)
  have F1 : FamTR v (fun y : Fin (2 ^ 13) ↦ lzZH y.val ^^^ (lzZF y.val ^^^ lzZL y.val))
      (fun y ↦ lzCH (lzZH y.val) ^^^ (lzZF y.val ^^^ lzZL y.val)) (fun _ ↦ 0)
      (liEZHiBank v) := by
    rw [liEZHiBank, liEBankDyn_eq]
    refine (FamTR.liBankDyn liEZHiTop liEZHiR0 liEZHiR1 _ liEZHiFin
      (fun y : Fin (2 ^ 13) ↦ lzZH y.val ^^^ (lzZF y.val ^^^ lzZL y.val)) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [bankOk_xe (lz_eH y.isLt) lzHNd]
      exact psL (KH y)
    · try dsimp only
      exact bankCode_xe (lz_eH y.isLt) lzHNd
  have F2 : FamTR v (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzZF y.val ^^^ lzZL y.val))
      (fun y ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzZL y.val)) (fun _ ↦ 0)
      (liEZFibBank v) := by
    rw [liEZFibBank, liEBankDyn_eq]
    refine (FamTR.liBankDyn liEZFibTop liEZFibR0 liEZFibR1 _ liEZFibFin
      (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzZF y.val ^^^ lzZL y.val))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [xc1 (lzCH (lzZH y.val)), bankOk_xe (eF y) lzFNd]
      exact psL (KF y)
    · try dsimp only
      rw [xc1 (lzCH (lzZH y.val)), bankCode_xe (eF y) lzFNd]
      exact xc1 _ _ _
  have F3 : FamTR v (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzZL y.val))
      (fun y ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzCL (lzZL y.val))) (fun _ ↦ 0)
      (liEZLoBank v) := by
    rw [liEZLoBank, liEBankDyn_eq]
    refine (FamTR.liBankDyn liEZLoTop liEZLoR0 liEZLoR1 _ liEZLoFin
      (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzZL y.val))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [xc2 (lzCH (lzZH y.val)), bankOk_xe (eL y) lzLNd]
      exact psL (KL y)
    · try dsimp only
      rw [xc2 (lzCH (lzZH y.val)), bankCode_xe (eL y) lzLNd]
      exact (xc2 _ _ _).symm
  have F4 : FamTR v
      (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzCL (lzZL y.val)))
      (fun y ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzZL y.val)) (fun _ ↦ 0)
      (liEZLoUnbank v) := by
    rw [liEZLoUnbank, liEUnbankDyn_eq]
    refine (FamTR.liUnbankDyn liEZLoTop liEZLoR0 liEZLoR1 liEZLoUn liEZLoFin lzLUnW
      (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzCL (lzZL y.val)))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [xc2 (lzCH (lzZH y.val)), unbankOk_xe (eL y) lzLUnNd]
      exact psL (psR (KL y))
    · try dsimp only
      rw [xc2 (lzCH (lzZH y.val)), unbankCode_xe (eL y) lzLUnNd, beq_iff_eq.1 (psR (psR (KL y)))]
      exact (xc2 _ _ _).symm
  have F5 : FamTR v
      (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzZL y.val))
      (fun y ↦ lzCH (lzZH y.val) ^^^ (lzZF y.val ^^^ lzZL y.val)) (fun _ ↦ 0)
      (liEZFibUnbank v) := by
    rw [liEZFibUnbank, liEUnbankDyn_eq]
    refine (FamTR.liUnbankDyn liEZFibTop liEZFibR0 liEZFibR1 liEZFibUn liEZFibFin lzFUnW
      (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzCF (lzZF y.val) ^^^ lzZL y.val))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [xc1 (lzCH (lzZH y.val)), unbankOk_xe (eF y) lzFUnNd]
      exact psL (psR (KF y))
    · try dsimp only
      rw [xc1 (lzCH (lzZH y.val)), unbankCode_xe (eF y) lzFUnNd,
        beq_iff_eq.1 (psL (psR (psR (KF y))))]
      exact xc1 _ _ _
  have F6 : FamTR v (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzZF y.val ^^^ lzZL y.val))
      (fun y ↦ lzZH y.val ^^^ (lzZF y.val ^^^ lzZL y.val)) (fun _ ↦ 0) (liEZHiUnbank v) := by
    rw [liEZHiUnbank, liEUnbankDyn_eq]
    refine (FamTR.liUnbankDyn liEZHiTop liEZHiR0 liEZHiR1 liEZHiUn liEZHiFin lzHUnW
      (fun y : Fin (2 ^ 13) ↦ lzCH (lzZH y.val) ^^^ (lzZF y.val ^^^ lzZL y.val))
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [unbankOk_xe (lz_eH y.isLt) lzHUnNd]
      exact psL (psR (KH y))
    · try dsimp only
      rw [unbankCode_xe (lz_eH y.isLt) lzHUnNd, beq_iff_eq.1 (psL (psR (psR (KH y))))]
  rw [liLeafZeroDyn]
  refine ((F1.seq (F2.seq (F3.seq (F4.seq (F5.seq F6))))).congr
    (fun y ↦ ?_) (fun y ↦ ?_)).congr_pre (fun y ↦ ?_)
  · exact lz_split y.isLt
  · simp only [add_zero]
  · exact lz_split y.isLt

theorem lfKet0 (y : Fin (2 ^ 13)) :
    ((QRegister.block 0 13 (by decide) : QRegister 13 109).embedUnitary
        (diagPhaseUnitary 13 8192 (parityPhaseTable 5 liTagTable 0))).1.mulVec
        (SelectSwapQROM.ket (toBA y.val)) =
      bitSign 0 • SelectSwapQROM.ket (toBA y.val) := by
  rw [leafKet, parity_zero _ y.isLt]
  rfl

/-- `liLeaf_clean` at outcome `0`. -/
theorem liLeafZero_clean (v : Var) :
    Solution.CleanDyn.CleanRealizes v (QRegister.block 0 13 (by decide) : QRegister 13 109)
      (QRegister.block 13 96 (by decide) : QRegister 96 109)
      (diagPhaseUnitary 13 8192 (parityPhaseTable 5 liTagTable 0)) (liPhaseLeaf v 0) := by
  rw [liPhaseLeaf, if_pos rfl]
  refine cleanRealizes_of_transRealizes _ _ lf_disj ?_
  have hT := (FamWp.ofFamTR (liLeafZero_famTR v)).toTR _ lfKet0
  rw [famPred_lf13] at hT
  refine TransRealizes.congr_pred ?_ ?_ hT <;> funext β <;>
    exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff])

end Chain

end QC14.RouteA.Prep.Route
