/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameSemCheck

/-!
# Li outer PREPARE, phase D: composition of the frame circuits (QC14 route A, unit U5)

`liFrame_famWp` composes the generic family lemmas of `FrameSem*` along the code chain of
`FrameSemCheck`: from the per-address checks `liAddrOk pl perm` on all 512 addresses, the frame
circuit with load planes `pl` and sweep map `perm` sends address `z` to `perm z` with no phase.
`famPred_liFrameAddr` identifies the address family with the clean-scratch predicate.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteFrameSemCompose (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (bitSign measureXResetAndBranch)

theorem bAndL {a b : Bool} (h : (a && b) = true) : a = true := by cases a <;> simp_all
theorem bAndR {a b : Bool} (h : (a && b) = true) : b = true := by cases a <;> simp_all

/-! ## Address families -/

/-- The codes `z < 512` are exactly the basis states with clean scratch. -/
theorem famPred_liFrameAddr :
    famPred (n := liFrameN) (fun z : Fin (2 ^ 9) ↦ z.val) =
      fun β ↦ decide (∀ j : Fin liFrameScr, β (liFrameScrReg j) = 0) := by
  funext β
  apply Bool.eq_iff_iff.2
  rw [famPred_iff, decide_eq_true_iff]
  constructor
  · rintro ⟨z, rfl⟩ j
    have h : z.val.testBit (liFrameScrReg j).val = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le z.isLt
        (Nat.pow_le_pow_right (by norm_num) (by rw [QRegister.block_apply_val]; omega)))
    rw [toBA_apply, h]
    rfl
  · intro hc
    refine ⟨(basisBits 9).symm (fun i ↦ β (liFrameAddr i)), ?_⟩
    funext w
    rw [toBA_apply]
    by_cases hw : w.val < 9
    · have e := congrFun ((basisBits 9).apply_symm_apply (fun i ↦ β (liFrameAddr i))) ⟨w.val, hw⟩
      rw [b2z_testBit] at e
      have hw' : liFrameAddr ⟨w.val, hw⟩ = w := Fin.ext (by rw [QRegister.block_apply_val]; simp)
      rw [hw'] at e
      rw [← e]
      rfl
    · have hlt : w.val < 85 := w.isLt
      have hj : w.val - 9 < liFrameScr := by show w.val - 9 < 76; omega
      have h0 := hc ⟨w.val - 9, hj⟩
      have hw' : liFrameScrReg ⟨w.val - 9, hj⟩ = w :=
        Fin.ext (by rw [QRegister.block_apply_val]; show 9 + (w.val - 9) = w.val; omega)
      rw [hw'] at h0
      rw [h0, Nat.testBit_lt_two_pow (lt_of_lt_of_le (Fin.isLt _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
      rfl

/-- Relabelling a family by a permutation does not change its predicate. -/
theorem famPred_perm {n : ℕ} (σ : Equiv.Perm (Fin (2 ^ 9))) :
    famPred (n := n) (fun z : Fin (2 ^ 9) ↦ (σ z).val) = famPred (fun z : Fin (2 ^ 9) ↦ z.val) := by
  funext β
  apply Bool.eq_iff_iff.2
  rw [famPred_iff, famPred_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨σ y, hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨σ.symm y, by rw [Equiv.apply_symm_apply]; exact hy⟩

/-- The basis-form frame map on the code of `z` is the code of `σ z`. -/
theorem liFrame_toBA (σ : Equiv.Perm (Fin (2 ^ 9))) (z : Fin (2 ^ 9)) :
    (fun w : Wire liFrameN ↦ if h : w.val < 9 then
        basisBits 9 (σ ((basisBits 9).symm
          (fun i ↦ (toBA z.val : BitAssignment liFrameN) (liFrameAddr i)))) ⟨w.val, h⟩
        else (toBA z.val : BitAssignment liFrameN) w) = toBA (σ z).val := by
  have hz : (fun i ↦ (toBA z.val : BitAssignment liFrameN) (liFrameAddr i)) = basisBits 9 z := by
    funext i
    rw [b2z_testBit, toBA_apply, QRegister.block_apply_val, zero_add]
    rfl
  rw [hz, Equiv.symm_apply_apply]
  funext w
  split_ifs with h
  · rw [b2z_testBit, toBA_apply]
    rfl
  · rw [toBA_apply, toBA_apply,
      Nat.testBit_lt_two_pow (lt_of_lt_of_le z.isLt (Nat.pow_le_pow_right (by norm_num) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (σ z).isLt
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]

/-! ## Composition -/

section Compose
variable {Var : Type} [Fintype Var] [DecidableEq Var] {v : Var}

/-- Generic frame-circuit transport: if every address passes `liAddrOk pl perm`, the circuit with
load planes `pl` and sweep map `perm` sends the code of `z` to the code of `perm z`, no phase. -/
theorem liFrame_famWp (pl : List (LiPlane liFrameN)) (perm : Equiv.Perm (Fin (2 ^ 9)))
    (hok : ∀ z : Fin (2 ^ 9), liAddrOk pl perm z.val = true) :
    FamWp v (fun z : Fin (2 ^ 9) ↦ z.val) (fun z ↦ (perm z).val) (fun _ ↦ 0)
      (.seq (liLoadDyn v pl) (.seq (liCorrBanksDyn v) (liCorrSweepDyn v perm))) := by
  have k1 := fun z : Fin (2 ^ 9) ↦ bAndL (hok z)
  have k2 := fun z : Fin (2 ^ 9) ↦ bAndL (bAndR (hok z))
  have k3 := fun z : Fin (2 ^ 9) ↦ bAndL (bAndR (bAndR (hok z)))
  have k4 := fun z : Fin (2 ^ 9) ↦ bAndL (bAndR (bAndR (bAndR (hok z))))
  have k5 := fun z : Fin (2 ^ 9) ↦ bAndL (bAndR (bAndR (bAndR (bAndR (hok z)))))
  have k6 := fun z : Fin (2 ^ 9) ↦ of_decide_eq_true
    (bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (hok z)))))))
  have k7 := fun z : Fin (2 ^ 9) ↦ bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (hok z)))))))
  have k8 := fun z : Fin (2 ^ 9) ↦
    bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (hok z))))))))
  have k9 := fun z : Fin (2 ^ 9) ↦
    bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (hok z)))))))))
  have k10 := fun z : Fin (2 ^ 9) ↦
    bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (hok z))))))))))
  have k11 := fun z : Fin (2 ^ 9) ↦
    bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (hok z)))))))))))
  have k12 := fun z : Fin (2 ^ 9) ↦ bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR
    (bAndR (bAndR (bAndR (bAndR (hok z))))))))))))
  have k13 := fun z : Fin (2 ^ 9) ↦ bAndL (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR
    (bAndR (bAndR (bAndR (bAndR (bAndR (hok z)))))))))))))
  have k14 := fun z : Fin (2 ^ 9) ↦ beq_iff_eq.mp (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR
    (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (bAndR (hok z))))))))))))))
  -- load
  have L1 : FamTR v (fun z : Fin (2 ^ 9) ↦ z.val) (fun z ↦ liC1 z.val) (fun _ ↦ 0)
      (liLdHiBank v) := FamTR.liBankDyn _ _ _ _ _ _ k1
  have L2 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC1 z.val) (fun z ↦ liC2 z.val) (fun _ ↦ 0)
      (liLdLoBank v) := FamTR.liBankDyn _ _ _ _ _ _ k2
  have L3 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC2 z.val) (fun z ↦ liC3 pl z.val)
      (fun z ↦ planesSign liT liD liD_ne pl (liC2 z.val)) (liPlanesDyn v liT liD liD_ne pl) :=
    FamTR.liPlanesDyn _ _ _ _ _ k3
  have L4 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC3 pl z.val) (fun z ↦ liC3 pl z.val)
      (fun z ↦ liSignTab liT liD liD_ne liLdRows liLdCols (pl.map fun p ↦ p.2.1)
        (liLdI pl z.val) (liLdJ pl z.val))
      (.circuit (czTableC liLdRows liLdCols liLd_ne
        (liSignTab liT liD liD_ne liLdRows liLdCols (pl.map fun p ↦ p.2.1)))) :=
    (FamTR.czTableC _ _ _ _ _).congr (fun _ ↦ rfl)
      (fun z ↦ czPhase_oneHot _ _ _ _ _ _ (k4 z) (k5 z))
  have L5 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC3 pl z.val) (fun z ↦ liC5 pl z.val) (fun _ ↦ 0)
      (liUnbankDyn v liLdLoTop liLdLoR0 liLdLoR1 liLdLoUn liLdLoFin) :=
    FamTR.liUnbankDyn _ _ _ _ _ liLdLoUn_wok _ k7
  have L6 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC5 pl z.val) (fun z ↦ liC6 pl z.val) (fun _ ↦ 0)
      (liUnbankDyn v liLdHiTop liLdHiR0 liLdHiR1 liLdHiUn liLdHiFin) :=
    FamTR.liUnbankDyn _ _ _ _ _ liLdHiUn_wok _ k8
  have L7 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC6 pl z.val) (fun z ↦ liC7 pl z.val) (fun _ ↦ 0)
      (.circuit (liCnots liDispToAddr)) := FamTR.liCnots _ _
  have LD : FamTR v (fun z : Fin (2 ^ 9) ↦ z.val) (fun z ↦ liC7 pl z.val) (fun _ ↦ 0)
      (liLoadDyn v pl) := by
    refine (L1.seq (L2.seq (L3.seq (L4.seq (L5.seq (L6.seq L7)))))).congr (fun _ ↦ rfl)
      (fun z ↦ ?_)
    simp only [zero_add, add_zero]
    exact k6 z
  -- inverse-table banks
  have B1 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC7 pl z.val) (fun z ↦ liC8 pl z.val) (fun _ ↦ 0)
      (liUlHiBank v) := FamTR.liBankDyn _ _ _ _ _ _ k9
  have B2 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC8 pl z.val) (fun z ↦ liC9 pl z.val) (fun _ ↦ 0)
      (liUlLoBank v) := FamTR.liBankDyn _ _ _ _ _ _ k10
  have BK : FamTR v (fun z : Fin (2 ^ 9) ↦ liC7 pl z.val) (fun z ↦ liC9 pl z.val) (fun _ ↦ 0)
      (liCorrBanksDyn v) := (B1.seq B2).congr (fun _ ↦ rfl) (fun _ ↦ by simp)
  -- sweep
  have SW1 : FamWp v (fun z : Fin (2 ^ 9) ↦ liC9 pl z.val) (fun z ↦ liC10 pl z.val) (fun _ ↦ 0)
      (measureXResetAndBranch v 9 liFrameDisp
        (fun m ↦ .circuit (czTableC liUlRows liUlCols liUl_ne (liUnloadTab perm m)))) := by
    refine FamWp.mxrb 9 liFrameDisp _ _ _ _ fun m ↦ ?_
    refine (FamWp.ofFamTR (FamTR.czTableC liUlRows liUlCols liUl_ne (liUnloadTab perm m)
      (fun z : Fin (2 ^ 9) ↦ liC10 pl z.val))).congr (fun _ ↦ rfl) (fun z ↦ ?_)
    beta_reduce
    rw [zero_add]
    have hs := k11 z
    unfold liSweepOk at hs
    rcases Bool.or_eq_true_iff.mp hs with h | h
    · refine (czPhase_oneHot _ _ _ _ _ _ (bAndL h) (bAndL (bAndR h))).trans ?_
      refine liUnloadTab_eq_mxPhase perm m _ _ _ fun b ↦ ?_
      exact beq_iff_eq.mp (List.all_eq_true.mp (bAndR (bAndR h)) b (List.mem_finRange b))
    · exact (czPhase_zeroRows _ _ _ _ (bAndL h)).trans (mxPhase_zero _ _ _ (bAndR h)).symm
  have U1 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC10 pl z.val) (fun z ↦ liC11 pl z.val) (fun _ ↦ 0)
      (liUnbankDyn v liUlLoTop liUlLoR0 liUlLoR1 liUlLoUn liUlLoFin) :=
    FamTR.liUnbankDyn _ _ _ _ _ liUlLoUn_wok _ k12
  have U2 : FamTR v (fun z : Fin (2 ^ 9) ↦ liC11 pl z.val) (fun z ↦ liC12 pl z.val) (fun _ ↦ 0)
      (liUnbankDyn v liUlHiTop liUlHiR0 liUlHiR1 liUlHiUn liUlHiFin) :=
    FamTR.liUnbankDyn _ _ _ _ _ liUlHiUn_wok _ k13
  have SW : FamWp v (fun z : Fin (2 ^ 9) ↦ liC9 pl z.val) (fun z ↦ liC12 pl z.val) (fun _ ↦ 0)
      (liCorrSweepDyn v perm) :=
    (SW1.seq (FamWp.ofFamTR (U1.seq U2))).congr (fun _ ↦ rfl) (fun _ ↦ by simp)
  refine ((FamWp.ofFamTR LD).seq ((FamWp.ofFamTR BK).seq SW)).congr (fun z ↦ ?_)
    (fun _ ↦ by simp)
  show liC12 pl z.val = (perm z).val
  rw [k14 z, liTarget, dif_pos z.isLt]

end Compose

end QC14.RouteA.Prep.Route
