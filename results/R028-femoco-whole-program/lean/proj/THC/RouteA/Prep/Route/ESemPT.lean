/-
QC14 route A, unit U5 phase E. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.ESemPC

/-!
# Li outer PREPARE, phase E: the tag XOR `liPreSwap` from per-coordinate checks

For an 18-bit input `y`, the private coordinate is `z = y % 2^9`; the rest `psE y = y ⊕ z` lives on
wires `9..17`. Every block of `liPreSwap` except the selector stage ignores those wires, so it acts
on `z ⊕ psE y` as on `z`, shifted by `psE y` (`ESemX`). The selector stage reads the packet wires
`9..12` and writes the tag wires `13..17`; it is checked for all 16 packet values and ignores the
tag wires. `liPreSwap_clean_of` derives the frozen statement from the per-coordinate checks
`psOk z` on all `z < 512`.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteESemPT (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (bitSign xorLoadUnitary)

theorem psL {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> simp_all
theorem psR {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> simp_all

/-! ## Xor identities -/

theorem xs1 (x q e : ℕ) : x ^^^ e = x ^^^ q ^^^ (e ^^^ q) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize x.testBit i = a
  generalize q.testBit i = b
  generalize e.testBit i = c
  revert a b c
  decide

theorem xs2 (x q t e : ℕ) : x ^^^ q ^^^ t ^^^ (e ^^^ q) = x ^^^ (e ^^^ t) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  generalize x.testBit i = a
  generalize q.testBit i = b
  generalize t.testBit i = c
  generalize e.testBit i = d
  revert a b c d
  decide

theorem xs3 (z e : ℕ) : z ^^^ (z ^^^ e) = e := by
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-! ## The tag code -/

theorem tb_ite_pow (c : Bool) (k w : ℕ) :
    (if c = true then 2 ^ k else 0).testBit w = (c && decide (k = w)) := by
  cases c <;> simp [Nat.testBit_two_pow]

theorem tagX_testBit_out (b : Fin 5 → Bool) (w : ℕ) (h : w < 13 ∨ 18 ≤ w) :
    (tagX b).testBit w = false := by
  have h0 : ¬ (13 = w) := by omega
  have h1 : ¬ (14 = w) := by omega
  have h2 : ¬ (15 = w) := by omega
  have h3 : ¬ (16 = w) := by omega
  have h4 : ¬ (17 = w) := by omega
  unfold tagX
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, tb_ite_pow, tb_ite_pow,
    tb_ite_pow, tb_ite_pow, tb_ite_pow]
  simp [h0, h1, h2, h3, h4]

theorem tagX_testBit_reg (b : Fin 5 → Bool) (j : Fin 5) : (tagX b).testBit (13 + j.val) = b j := by
  unfold tagX
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_xor, tb_ite_pow, tb_ite_pow,
    tb_ite_pow, tb_ite_pow, tb_ite_pow]
  fin_cases j <;> simp <;> rfl

theorem ite_pow_lt (c : Bool) (k : ℕ) (hk : k < 18) : (if c = true then 2 ^ k else 0) < 2 ^ 18 := by
  cases c
  · simp
  · simpa using Nat.pow_lt_pow_right (by norm_num : 1 < 2) hk

theorem tagX_lt (b : Fin 5 → Bool) : tagX b < 2 ^ 18 := by
  unfold tagX
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow
    (ite_pow_lt _ _ (by norm_num)) (ite_pow_lt _ _ (by norm_num))) (ite_pow_lt _ _ (by norm_num)))
    (ite_pow_lt _ _ (by norm_num))) (ite_pow_lt _ _ (by norm_num))

theorem tb_mod8192 (y i : ℕ) (hi : i < 13) : (y % 8192).testBit i = y.testBit i := by
  rw [show (8192 : ℕ) = 2 ^ 13 by norm_num, Nat.testBit_mod_two_pow]
  simp [hi]

theorem xor_tagX_mod (y : ℕ) (b : Fin 5 → Bool) : (y ^^^ tagX b) % 8192 = y % 8192 := by
  rw [show (8192 : ℕ) = 2 ^ 13 by norm_num]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_xor]
  by_cases hi : i < 13
  · rw [tagX_testBit_out b i (Or.inl hi), Bool.xor_false]
  · simp [hi]

/-! ## Decomposition of the input -/

/-- Private coordinate. -/
def psZ (y : ℕ) : ℕ := y % 2 ^ 9
/-- Bits `9..17` of `y`. -/
def psE (y : ℕ) : ℕ := y ^^^ y % 2 ^ 9
/-- Packet value (bits `9..12`). -/
def psQv (y : ℕ) : ℕ := y / 2 ^ 9 % 2 ^ 4
/-- Tag-wire part of `y` (bits `13..17`). -/
def psEt (y : ℕ) : ℕ := psE y ^^^ psQv y * 2 ^ 9
/-- Tag bits written by the selector stage. -/
def psTb (y : ℕ) : Fin 5 → Bool := psTagBit (psC3 (psZ y)) (psQv y)
/-- Offset of the code after the selector stage. -/
def psE2 (y : ℕ) : ℕ := psE y ^^^ tagX (psTb y)
/-- The target map: XOR the table word of the 13-bit index into the tag wires. -/
def psSigN (y : ℕ) : ℕ := y ^^^ tagX (fun j ↦ liTagTable (y % 8192) j)

/-- Wires the selector stage may read: everything except the tag wires `13..17`. -/
def ndT (w : ℕ) : Bool := !(decide (13 ≤ w) && decide (w < 18))

theorem psZ_lt (y : ℕ) : psZ y < 512 := lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num)

theorem psZ_xor_psE (y : ℕ) : psZ y ^^^ psE y = y := by
  show y % 2 ^ 9 ^^^ (y ^^^ y % 2 ^ 9) = y
  rw [Nat.xor_comm y, xs3]

theorem psE_nd {y : ℕ} (hy : y < 2 ^ 18) : ENd nd (psE y) := by
  intro w hw
  have hw' : w < 9 ∨ 18 ≤ w := by simpa [nd] using hw
  unfold psE
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow]
  rcases hw' with h | h
  · simp [h]
  · have h0 : y.testBit w = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) h))
    simp [h0]

theorem psEt_nd {y : ℕ} (hy : y < 2 ^ 18) : ENd ndT (psEt y) := by
  intro w hw
  have hw' : w < 13 ∨ 18 ≤ w := by
    by_contra hc
    push_neg at hc
    simp [ndT, hc.1, hc.2] at hw
  unfold psEt psE psQv
  rw [Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  rcases hw' with h | h
  · by_cases h9 : w < 9
    · simp [h9, show ¬ (9 ≤ w) by omega]
    · have e : w - 9 + 9 = w := by omega
      simp [h9, show 9 ≤ w by omega, show w - 9 < 4 by omega, e]
  · have h0 : y.testBit w = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) h))
    simp [h0, show ¬ (w < 9) by omega, show ¬ (w - 9 < 4) by omega]

theorem psE2_nd {y : ℕ} (hy : y < 2 ^ 18) : ENd nd (psE2 y) := by
  intro w hw
  have hw' : w < 9 ∨ 18 ≤ w := by simpa [nd] using hw
  unfold psE2
  rw [Nat.testBit_xor, psE_nd hy w hw, tagX_testBit_out _ _ (by omega)]
  rfl

theorem psSel_split (x y : ℕ) : x ^^^ psE y = x ^^^ psQv y * 2 ^ 9 ^^^ psEt y := xs1 _ _ _

theorem psQv_lt (y : ℕ) : psQv y < 16 := lt_of_lt_of_eq (Nat.mod_lt _ (by norm_num)) (by norm_num)

/-! ## The tag bits are the table word -/

theorem psTb_eq {y : ℕ} (hok : psOk (psZ y) = true) :
    psTb y = fun j ↦ liTagTable (y % 8192) j := by
  funext j
  have hp := psL (psR (psR (psR hok)))
  have hpl : ∀ j : Fin 13, (psC3 (psZ y)).testBit (80 + j.val) = liTagPlaneVal j (psZ y) := by
    intro j
    have := List.all_eq_true.1 hp j (List.mem_finRange j)
    simpa using this
  have e1 : y % 8192 % 512 = psZ y := by
    unfold psZ
    norm_num
  have e2 : y % 8192 / 512 % 16 = psQv y := by
    unfold psQv
    norm_num
    omega
  have hk : (fun i : Fin 8 ↦ b2z ((psC3 (psZ y)).testBit (80 + i.val))) =
      fun i ↦ b2z (liTagPlaneVal (Fin.castLE (by decide) i) (psZ y)) :=
    funext fun i ↦ congrArg b2z (hpl (Fin.castLE (by decide) i))
  have h88 : (psC3 (psZ y)).testBit (88 + j.val) = liTagPlaneVal (Fin.natAdd 8 j) (psZ y) := by
    have := hpl (Fin.natAdd 8 j)
    rw [Fin.coe_natAdd] at this
    rw [show 88 + j.val = 80 + (8 + j.val) by omega]
    exact this
  have hq : ∀ h : y % 8192 / 512 % 16 < 2 ^ 4,
      basisBits 4 ⟨y % 8192 / 512 % 16, h⟩ = psQ (psQv y) := by
    intro h
    funext i
    rw [b2z_testBit]
    show b2z ((y % 8192 / 512 % 16).testBit i.val) = psQ (psQv y) i
    rw [e2]
    rfl
  rw [← liTagPlanes_table (y % 8192) (Nat.mod_lt _ (by norm_num)) j, hq, e1]
  show psTagBit (psC3 (psZ y)) (psQv y) j = _
  unfold psTagBit
  rw [hk, h88]

/-! ## Structural facts -/

theorem psHiNd : bankNd nd liETHiTop liETHiR0 liETHiR1 (liETHiSteps.map LiETreeStep.toL)
    liETHiFin = true := by decide +kernel
theorem psLoNd : bankNd nd liETLoTop liETLoR0 liETLoR1 (liETLoSteps.map LiETreeStep.toL)
    liETLoFin = true := by decide +kernel
theorem psPlNd : planesNd nd liETT liETD liETD_ne liETPlanes = true := by decide +kernel
theorem psAndsNd : andsNd ndT liETAnds = true := by decide +kernel
theorem psMeasNd : measNd ndT liETMuxErase = true := by decide +kernel
theorem psAndsW : andsWOk liETAnds = true := by decide +kernel
theorem psMeasW : measErasesWOk liETMuxErase = true := by decide +kernel
theorem psPEW : planeErasesWOk liETRows liETCols liETPlanes = true := by decide +kernel
theorem psRowsNd : regNd nd liETRows = true := by decide +kernel
theorem psColsNd : regNd nd liETCols = true := by decide +kernel
theorem psOutsNd : outsNd nd liETPlanes = true := by decide +kernel
theorem psLoUnNd : unbankNd nd liETLoTop liETLoR0 liETLoR1 liETLoUn liETLoFin = true := by
  decide +kernel
theorem psHiUnNd : unbankNd nd liETHiTop liETHiR0 liETHiR1 liETHiUn liETHiFin = true := by
  decide +kernel
theorem psLoUnW : unlevelsWOk liETLoUn = true := by decide +kernel
theorem psHiUnW : unlevelsWOk liETHiUn = true := by decide +kernel

/-! ## Families and the target map -/

theorem psSigN_lt {y : ℕ} (hy : y < 2 ^ 18) : psSigN y < 2 ^ 18 :=
  Nat.xor_lt_two_pow hy (tagX_lt _)

theorem psSigN_invol (y : ℕ) : psSigN (psSigN y) = y := by
  unfold psSigN
  rw [xor_tagX_mod, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

/-- The codes `y < 2^18` are exactly the basis states with clean scratch `18..129`. -/
theorem famPred_ps18 :
    famPred (n := 130) (fun y : Fin (2 ^ 18) ↦ y.val) =
      fun β ↦ decide (∀ j : Fin 112,
        β ((QRegister.block 18 112 (by decide) : QRegister 112 130) j) = 0) := by
  funext β
  apply Bool.eq_iff_iff.2
  rw [famPred_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨z, rfl⟩ j
    have h : z.val.testBit ((QRegister.block 18 112 (by decide) : QRegister 112 130) j).val =
        false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le z.isLt
        (Nat.pow_le_pow_right (by norm_num) (by rw [QRegister.block_apply_val]; omega)))
    rw [toBA_apply, h]
    rfl
  · intro hc
    refine ⟨(basisBits 18).symm
      (fun i ↦ β ((QRegister.block 0 18 (by decide) : QRegister 18 130) i)), ?_⟩
    funext w
    rw [toBA_apply]
    by_cases hw : w.val < 18
    · have e := congrFun ((basisBits 18).apply_symm_apply
        (fun i ↦ β ((QRegister.block 0 18 (by decide) : QRegister 18 130) i))) ⟨w.val, hw⟩
      rw [b2z_testBit] at e
      have hw' : (QRegister.block 0 18 (by decide) : QRegister 18 130) ⟨w.val, hw⟩ = w :=
        Fin.ext (by rw [QRegister.block_apply_val]; simp)
      rw [hw'] at e
      rw [← e]
      rfl
    · have hlt : w.val < 130 := w.isLt
      have hj : w.val - 18 < 112 := by omega
      have h0 := hc ⟨w.val - 18, hj⟩
      have hw' : (QRegister.block 18 112 (by decide) : QRegister 112 130) ⟨w.val - 18, hj⟩ = w :=
        Fin.ext (by rw [QRegister.block_apply_val]; show 18 + (w.val - 18) = w.val; omega)
      rw [hw'] at h0
      rw [h0, Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fin.isLt _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      rfl

/-- The target family is a relabelling of the input family. -/
theorem famPred_psSig :
    famPred (n := 130) (fun y : Fin (2 ^ 18) ↦ psSigN y.val) =
      famPred (fun y : Fin (2 ^ 18) ↦ y.val) := by
  funext β
  apply Bool.eq_iff_iff.2
  rw [famPred_iff, famPred_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨⟨psSigN y.val, psSigN_lt y.isLt⟩, hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨⟨psSigN y.val, psSigN_lt y.isLt⟩, ?_⟩
    show toBA (psSigN (psSigN y.val)) = β
    rw [psSigN_invol]
    exact hy

/-! ## The ideal unitary on basis states -/

theorem ps_disj : (QRegister.block 0 13 (by decide) : QRegister 13 130).DisjointWires
    (QRegister.block 13 5 (by decide) : QRegister 5 130) :=
  QRegister.block_disjoint_of_le 0 13 13 5 (by decide) (by decide) (by decide)

theorem ps_concat :
    (QRegister.block 0 18 (by decide) : QRegister (13 + 5) 130) =
      (QRegister.block 0 13 (by decide) : QRegister 13 130).concat
        (QRegister.block 13 5 (by decide) : QRegister 5 130) ps_disj := by
  apply QRegister.ext
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  obtain ⟨i', rfl⟩ | ⟨i', rfl⟩ : (∃ i' : Fin 13, i = Fin.castAdd 5 i') ∨
      (∃ i' : Fin 5, i = Fin.natAdd 13 i') := by
    by_cases hi : i.val < 13
    · exact Or.inl ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨i.val - 13, by omega⟩, Fin.ext (by show i.val = 13 + (i.val - 13); omega)⟩
  · change ((QRegister.block 0 18 (by decide) : QRegister (13 + 5) 130) (Fin.castAdd 5 i')).val =
      ((QRegister.block 0 13 (by decide) : QRegister 13 130).concat
        (QRegister.block 13 5 (by decide) : QRegister 5 130) ps_disj (Fin.castAdd 5 i')).val
    rw [QRegister.concat_apply_left]
    simp only [QRegister.block_apply_val, Fin.coe_castAdd]
  · change ((QRegister.block 0 18 (by decide) : QRegister (13 + 5) 130) (Fin.natAdd 13 i')).val =
      ((QRegister.block 0 13 (by decide) : QRegister 13 130).concat
        (QRegister.block 13 5 (by decide) : QRegister 5 130) ps_disj (Fin.natAdd 13 i')).val
    rw [QRegister.concat_apply_right]
    simp only [QRegister.block_apply_val, Fin.coe_natAdd, Nat.zero_add]

theorem psKet (y : Fin (2 ^ 18)) :
    ((QRegister.block 0 18 (by decide) : QRegister 18 130).embedUnitary
        (xorLoadUnitary 13 5 8192 liTagTable)).1.mulVec (SelectSwapQROM.ket (toBA y.val)) =
      bitSign 0 • SelectSwapQROM.ket (toBA (psSigN y.val)) := by
  rw [bitSign_zero', one_smul]
  have e := SelectSwapQROM.embed_xorLoadUnitary_mulVec_ket (L := 8192)
    (QRegister.block 0 13 (by decide) : QRegister 13 130)
    (QRegister.block 13 5 (by decide) : QRegister 5 130) ps_disj liTagTable (toBA y.val)
  dsimp only at e
  rw [← ps_concat] at e
  refine e.trans (congrArg SelectSwapQROM.ket ?_)
  have hz : (fun i ↦ (toBA y.val : BitAssignment 130)
      ((QRegister.block 0 13 (by decide) : QRegister 13 130) i)) =
      basisBits 13 ⟨y.val % 8192, Nat.mod_lt _ (by norm_num)⟩ := by
    funext i
    rw [b2z_testBit, toBA_apply, QRegister.block_apply_val, zero_add]
    show _ = b2z ((y.val % 8192).testBit i.val)
    rw [tb_mod8192 _ _ i.isLt]
    rfl
  rw [hz, Equiv.symm_apply_apply]
  have hlt : y.val % 8192 < 8192 := Nat.mod_lt _ (by norm_num)
  funext w
  by_cases hw : 13 ≤ w.val ∧ w.val < 18
  · obtain ⟨j, hjw⟩ : ∃ j : Fin 5, (QRegister.block 13 5 (by decide) : QRegister 5 130) j = w :=
      ⟨⟨w.val - 13, by omega⟩,
        Fin.ext (by rw [QRegister.block_apply_val]; show 13 + (w.val - 13) = w.val; omega)⟩
    have hwv : w.val = 13 + j.val := by subst hjw; rw [QRegister.block_apply_val]
    rw [← hjw, SelectSwapQROM.xorRegBits_apply_reg, hjw]
    beta_reduce
    rw [toBA_apply, toBA_apply, hwv, psSigN, Nat.testBit_xor, tagX_testBit_reg]
    simp only [hlt, true_and, decide_eq_true_eq]
    generalize y.val.testBit (13 + j.val) = a
    generalize liTagTable (y.val % 8192) j = b
    revert a b
    decide
  · have hn : w ∉ (QRegister.block 13 5 (by decide) : QRegister 5 130).image := by
      intro h
      obtain ⟨j, hj⟩ := (QRegister.mem_image _ _).mp h
      have h1 : w.val = 13 + j.val := by subst hj; rw [QRegister.block_apply_val]
      have := j.isLt
      omega
    rw [SelectSwapQROM.xorRegBits_apply_of_not_mem _ _ _ _ hn, toBA_apply, toBA_apply, psSigN,
      Nat.testBit_xor, tagX_testBit_out _ _ (by omega), Bool.xor_false]

/-! ## The block chain -/

section Chain
variable {Var : Type} [Fintype Var] [DecidableEq Var]

theorem liPreSwap_famTR_of (v : Var) (hall : ∀ z, z < 512 → psOk z = true) :
    FamTR v (fun y : Fin (2 ^ 18) ↦ y.val) (fun y ↦ psSigN y.val) (fun _ ↦ 0) (liPreSwap v) := by
  have K : ∀ y : Fin (2 ^ 18), psOk (psZ y.val) = true := fun y ↦ hall _ (psZ_lt _)
  have hsel : ∀ y : Fin (2 ^ 18), psBq (psC3 (psZ y.val)) (psQv y.val) = true := fun y ↦
    List.all_eq_true.1 (psL (psR (psR (psR (psR (K y)))))) _ (List.mem_range.2 (psQv_lt _))
  have F1 : FamTR v (fun y : Fin (2 ^ 18) ↦ psZ y.val ^^^ psE y.val)
      (fun y ↦ psC1 (psZ y.val) ^^^ psE y.val) (fun _ ↦ 0) (liETHiBank v) := by
    rw [liETHiBank, liEBankDyn_eq]
    refine (FamTR.liBankDyn liETHiTop liETHiR0 liETHiR1 _ liETHiFin
      (fun y : Fin (2 ^ 18) ↦ psZ y.val ^^^ psE y.val) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [bankOk_xe (psE_nd y.isLt) psHiNd]
      exact psL (K y)
    · try dsimp only
      exact bankCode_xe (psE_nd y.isLt) psHiNd
  have F2 : FamTR v (fun y : Fin (2 ^ 18) ↦ psC1 (psZ y.val) ^^^ psE y.val)
      (fun y ↦ psC2 (psZ y.val) ^^^ psE y.val) (fun _ ↦ 0) (liETLoBank v) := by
    rw [liETLoBank, liEBankDyn_eq]
    refine (FamTR.liBankDyn liETLoTop liETLoR0 liETLoR1 _ liETLoFin
      (fun y : Fin (2 ^ 18) ↦ psC1 (psZ y.val) ^^^ psE y.val) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [bankOk_xe (psE_nd y.isLt) psLoNd]
      exact psL (psR (K y))
    · try dsimp only
      exact bankCode_xe (psE_nd y.isLt) psLoNd
  have F3 : FamTR v (fun y : Fin (2 ^ 18) ↦ psC2 (psZ y.val) ^^^ psE y.val)
      (fun y ↦ psC3 (psZ y.val) ^^^ psE y.val)
      (fun y ↦ planesSign liETT liETD liETD_ne liETPlanes (psC2 (psZ y.val)))
      (liEPlanesDyn v liETT liETD liETD_ne liETPlanes) := by
    rw [liEPlanesDyn_eq]
    refine (FamTR.liPlanesDyn liETT liETD liETD_ne liETPlanes
      (fun y : Fin (2 ^ 18) ↦ psC2 (psZ y.val) ^^^ psE y.val) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun y ↦ ?_)
    · try dsimp only
      rw [planesOk_xe (psE_nd y.isLt) _ _ psPlNd]
      exact psL (psR (psR (K y)))
    · try dsimp only
      exact planesCode_xe (psE_nd y.isLt) _ _ psPlNd
    · try dsimp only
      exact planesSign_xe (psE_nd y.isLt) _ _ psPlNd
  have F4 : FamTR v (fun y : Fin (2 ^ 18) ↦ psC3 (psZ y.val) ^^^ psE y.val)
      (fun y ↦ andsCode liETAnds (psC3 (psZ y.val) ^^^ psQv y.val * 2 ^ 9) ^^^ psEt y.val)
      (fun _ ↦ 0) (liEAndsDyn v liETAnds) := by
    refine (FamTR.liEAndsDyn liETAnds psAndsW
      (fun y : Fin (2 ^ 18) ↦ psC3 (psZ y.val) ^^^ psE y.val) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [psSel_split, andsOk_xe (psEt_nd y.isLt) _ _ psAndsNd]
      exact psL (hsel y)
    · try dsimp only
      rw [psSel_split, andsCode_xe (psEt_nd y.isLt) _ _ psAndsNd]
  have F5 : FamTR v
      (fun y : Fin (2 ^ 18) ↦
        andsCode liETAnds (psC3 (psZ y.val) ^^^ psQv y.val * 2 ^ 9) ^^^ psEt y.val)
      (fun y ↦ psC3 (psZ y.val) ^^^ psE2 y.val) (fun _ ↦ 0) (liEMeasErases v liETMuxErase) := by
    refine (FamTR.liEMeasErases liETMuxErase psMeasW
      (fun y : Fin (2 ^ 18) ↦
        andsCode liETAnds (psC3 (psZ y.val) ^^^ psQv y.val * 2 ^ 9) ^^^ psEt y.val)
      (fun y ↦ ?_)).congr (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [measErasesOk_xe (psEt_nd y.isLt) _ _ psMeasNd]
      exact psL (psR (hsel y))
    · try dsimp only
      rw [measErasesCode_xe (psEt_nd y.isLt) _ _ psMeasNd, beq_iff_eq.1 (psR (psR (hsel y)))]
      exact xs2 _ _ _ _
  have F6 : FamTR v (fun y : Fin (2 ^ 18) ↦ psC3 (psZ y.val) ^^^ psE2 y.val)
      (fun y ↦ psC4 (psZ y.val) ^^^ psE2 y.val) (fun _ ↦ 0)
      (liEPlaneErases v liETT liETD liETD_ne liETRows liETCols liET_ne liETPlanes) := by
    refine (FamTR.liEPlaneErases liETT liETD liETD_ne liETRows liETCols liET_ne 0 0 liETPlanes
      psPEW (fun y : Fin (2 ^ 18) ↦ psC3 (psZ y.val) ^^^ psE2 y.val) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [planeErasesOk_xe (psE2_nd y.isLt) psRowsNd psColsNd _ _ psOutsNd]
      exact psL (psR (psR (psR (psR (psR (K y))))))
    · try dsimp only
      exact planeErasesCode_xe (psE2_nd y.isLt) _ _ psOutsNd
  have F7 : FamTR v (fun y : Fin (2 ^ 18) ↦ psC4 (psZ y.val) ^^^ psE2 y.val)
      (fun y ↦ psC4 (psZ y.val) ^^^ psE2 y.val)
      (fun y ↦ liESignTab liETT liETD liETD_ne liETRows liETCols (liETPlanes.map fun p ↦ p.2.1)
        (liHot liETRows (psC4 (psZ y.val)) 0) (liHot liETCols (psC4 (psZ y.val)) 0))
      (.circuit (czTableC liETRows liETCols liET_ne
        (liESignTab liETT liETD liETD_ne liETRows liETCols (liETPlanes.map fun p ↦ p.2.1)))) := by
    refine (FamTR.czTableC liETRows liETCols liET_ne _
      (fun y : Fin (2 ^ 18) ↦ psC4 (psZ y.val) ^^^ psE2 y.val)).congr
      (fun _ ↦ rfl) (fun y ↦ ?_)
    try dsimp only
    refine czPhase_oneHot liETRows liETCols _ _ _ _ ?_ ?_
    · rw [liOneHotB_xe (psE2_nd y.isLt) psRowsNd]
      exact psL (psR (psR (psR (psR (psR (psR (K y)))))))
    · rw [liOneHotB_xe (psE2_nd y.isLt) psColsNd]
      exact psL (psR (psR (psR (psR (psR (psR (psR (K y))))))))
  have F8 : FamTR v (fun y : Fin (2 ^ 18) ↦ psC4 (psZ y.val) ^^^ psE2 y.val)
      (fun y ↦ psC6 (psZ y.val) ^^^ psE2 y.val) (fun _ ↦ 0) (liETLoUnbank v) := by
    rw [liETLoUnbank, liEUnbankDyn_eq]
    refine (FamTR.liUnbankDyn liETLoTop liETLoR0 liETLoR1 liETLoUn liETLoFin psLoUnW
      (fun y : Fin (2 ^ 18) ↦ psC4 (psZ y.val) ^^^ psE2 y.val) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [unbankOk_xe (psE2_nd y.isLt) psLoUnNd]
      exact psL (psR (psR (psR (psR (psR (psR (psR (psR (psR (K y))))))))))
    · try dsimp only
      exact unbankCode_xe (psE2_nd y.isLt) psLoUnNd
  have F9 : FamTR v (fun y : Fin (2 ^ 18) ↦ psC6 (psZ y.val) ^^^ psE2 y.val)
      (fun y ↦ psC7 (psZ y.val) ^^^ psE2 y.val) (fun _ ↦ 0) (liETHiUnbank v) := by
    rw [liETHiUnbank, liEUnbankDyn_eq]
    refine (FamTR.liUnbankDyn liETHiTop liETHiR0 liETHiR1 liETHiUn liETHiFin psHiUnW
      (fun y : Fin (2 ^ 18) ↦ psC6 (psZ y.val) ^^^ psE2 y.val) (fun y ↦ ?_)).congr
      (fun y ↦ ?_) (fun _ ↦ rfl)
    · try dsimp only
      rw [unbankOk_xe (psE2_nd y.isLt) psHiUnNd]
      exact psL (psR (psR (psR (psR (psR (psR (psR (psR (psR (psR (K y)))))))))))
    · try dsimp only
      exact unbankCode_xe (psE2_nd y.isLt) psHiUnNd
  rw [liPreSwap]
  refine ((F1.seq (F2.seq (F3.seq (F4.seq (F5.seq (F6.seq (F7.seq (F8.seq F9)))))))).congr
    (fun y ↦ ?_) (fun y ↦ ?_)).congr_pre (fun y ↦ ?_)
  · try dsimp only
    have hlast := psR (psR (psR (psR (psR (psR (psR (psR (psR (psR (psR (K y)))))))))))
    rw [beq_iff_eq.1 hlast]
    unfold psE2
    rw [psTb_eq (K y), ← Nat.xor_assoc, psZ_xor_psE]
    rfl
  · try dsimp only
    simp only [zero_add, add_zero]
    exact of_decide_eq_true (psL (psR (psR (psR (psR (psR (psR (psR (psR (K y))))))))))
  · try dsimp only
    exact psZ_xor_psE _

theorem liPreSwap_clean_of (v : Var) (hall : ∀ z, z < 512 → psOk z = true) :
    Solution.CleanDyn.CleanRealizes v (QRegister.block 0 18 (by decide) : QRegister 18 130)
      (QRegister.block 18 112 (by decide) : QRegister 112 130)
      (xorLoadUnitary 13 5 8192 liTagTable) (liPreSwap v) := by
  refine cleanRealizes_of_transRealizes _ _
    (QRegister.block_disjoint_of_le 0 18 18 112 (by decide) (by decide) (by decide)) ?_
  have hT := (FamWp.ofFamTR (liPreSwap_famTR_of v hall)).toTR _ psKet
  rw [famPred_psSig, famPred_ps18] at hT
  refine TransRealizes.congr_pred ?_ ?_ hT <;> funext β <;>
    exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff])

end Chain

end QC14.RouteA.Prep.Route
