/-
QC14 route A, unit U5 phase D. Original work for the Li outer PREPARE.
-/
module

public import THC.RouteA.Prep.Route.FrameSemCompose
public import THC.RouteA.Prep.Route.FrameShards03
public import THC.RouteA.Prep.Route.FrameShards04
public import THC.RouteA.Prep.Route.FrameShards05
public import THC.RouteA.Prep.Route.FrameShards06
public import THC.RouteA.Prep.Route.FrameShards07
public import THC.RouteA.Prep.Route.FrameShards08
public import THC.RouteA.Prep.Route.FrameShards09
public import THC.RouteA.Prep.Route.FrameShards10

/-!
# Li outer PREPARE, phase D: the frame circuits realize the frame maps (QC14 route A, unit U5)

The kernel-checked shards `FrameShards03` .. `FrameShards10` give `liAddrOk` on all 512 addresses
for the decode and encode data; with `liFrame_famWp` this proves `liDecodeCirc_cleanRealizes` and
`liEncodeCirc_cleanRealizes`.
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

local instance (priority := 1000000) instNeZeroTwoPowRouteFrameSemTop (k : ℕ) :
    NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

open Solution.SelectSwapQROM (bitSign measureXResetAndBranch)

/-! ## Per-address checks on all addresses -/

theorem liDecAddrOk (z : Fin (2 ^ 9)) : liAddrOk liDecPlanes liFrame.symm z.val = true := by
  refine liChunk8_all (K := 64) (fun c hc ↦ ?_) z.val (lt_of_lt_of_eq z.isLt (by norm_num))
  interval_cases c
  exacts [liDecAddrChunk00, liDecAddrChunk01, liDecAddrChunk02, liDecAddrChunk03, liDecAddrChunk04, liDecAddrChunk05, liDecAddrChunk06, liDecAddrChunk07, liDecAddrChunk08, liDecAddrChunk09, liDecAddrChunk10, liDecAddrChunk11, liDecAddrChunk12, liDecAddrChunk13, liDecAddrChunk14, liDecAddrChunk15, liDecAddrChunk16, liDecAddrChunk17, liDecAddrChunk18, liDecAddrChunk19, liDecAddrChunk20, liDecAddrChunk21, liDecAddrChunk22, liDecAddrChunk23, liDecAddrChunk24, liDecAddrChunk25, liDecAddrChunk26, liDecAddrChunk27, liDecAddrChunk28, liDecAddrChunk29, liDecAddrChunk30, liDecAddrChunk31, liDecAddrChunk32, liDecAddrChunk33, liDecAddrChunk34, liDecAddrChunk35, liDecAddrChunk36, liDecAddrChunk37, liDecAddrChunk38, liDecAddrChunk39, liDecAddrChunk40, liDecAddrChunk41, liDecAddrChunk42, liDecAddrChunk43, liDecAddrChunk44, liDecAddrChunk45, liDecAddrChunk46, liDecAddrChunk47, liDecAddrChunk48, liDecAddrChunk49, liDecAddrChunk50, liDecAddrChunk51, liDecAddrChunk52, liDecAddrChunk53, liDecAddrChunk54, liDecAddrChunk55, liDecAddrChunk56, liDecAddrChunk57, liDecAddrChunk58, liDecAddrChunk59, liDecAddrChunk60, liDecAddrChunk61, liDecAddrChunk62, liDecAddrChunk63]

theorem liEncAddrOk (z : Fin (2 ^ 9)) : liAddrOk liEncPlanes liFrame z.val = true := by
  refine liChunk8_all (K := 64) (fun c hc ↦ ?_) z.val (lt_of_lt_of_eq z.isLt (by norm_num))
  interval_cases c
  exacts [liEncAddrChunk00, liEncAddrChunk01, liEncAddrChunk02, liEncAddrChunk03, liEncAddrChunk04, liEncAddrChunk05, liEncAddrChunk06, liEncAddrChunk07, liEncAddrChunk08, liEncAddrChunk09, liEncAddrChunk10, liEncAddrChunk11, liEncAddrChunk12, liEncAddrChunk13, liEncAddrChunk14, liEncAddrChunk15, liEncAddrChunk16, liEncAddrChunk17, liEncAddrChunk18, liEncAddrChunk19, liEncAddrChunk20, liEncAddrChunk21, liEncAddrChunk22, liEncAddrChunk23, liEncAddrChunk24, liEncAddrChunk25, liEncAddrChunk26, liEncAddrChunk27, liEncAddrChunk28, liEncAddrChunk29, liEncAddrChunk30, liEncAddrChunk31, liEncAddrChunk32, liEncAddrChunk33, liEncAddrChunk34, liEncAddrChunk35, liEncAddrChunk36, liEncAddrChunk37, liEncAddrChunk38, liEncAddrChunk39, liEncAddrChunk40, liEncAddrChunk41, liEncAddrChunk42, liEncAddrChunk43, liEncAddrChunk44, liEncAddrChunk45, liEncAddrChunk46, liEncAddrChunk47, liEncAddrChunk48, liEncAddrChunk49, liEncAddrChunk50, liEncAddrChunk51, liEncAddrChunk52, liEncAddrChunk53, liEncAddrChunk54, liEncAddrChunk55, liEncAddrChunk56, liEncAddrChunk57, liEncAddrChunk58, liEncAddrChunk59, liEncAddrChunk60, liEncAddrChunk61, liEncAddrChunk62, liEncAddrChunk63]

/-! ## The frozen semantic theorems -/

theorem liFrame_disj : liFrameAddr.DisjointWires liFrameScrReg :=
  QRegister.block_disjoint_of_le 0 9 9 76 (by decide) (by decide) (by decide)

theorem liDecode_famKet (z : Fin (2 ^ 9)) : (liFrameAddr.embedUnitary liDecodeUnitary).1.mulVec
    (SelectSwapQROM.ket (toBA z.val)) =
      bitSign 0 • SelectSwapQROM.ket (toBA (liFrame.symm z).val) := by
  rw [liDecode_embed_mulVec_ket, bitSign_zero', one_smul]
  exact congrArg SelectSwapQROM.ket (liFrame_toBA liFrame.symm z)

theorem liEncode_famKet (z : Fin (2 ^ 9)) : (liFrameAddr.embedUnitary liEncodeUnitary).1.mulVec
    (SelectSwapQROM.ket (toBA z.val)) =
      bitSign 0 • SelectSwapQROM.ket (toBA (liFrame z).val) := by
  rw [liEncode_embed_mulVec_ket, bitSign_zero', one_smul]
  exact congrArg SelectSwapQROM.ket (liFrame_toBA liFrame z)

section Top
variable {Var : Type} [Fintype Var] [DecidableEq Var]

theorem liDecode_famWp (v : Var) :
    FamWp v (fun z : Fin (2 ^ 9) ↦ z.val) (fun z ↦ (liFrame.symm z).val) (fun _ ↦ 0)
      (liDecodeCirc v) :=
  liFrame_famWp liDecPlanes liFrame.symm liDecAddrOk

theorem liEncode_famWp (v : Var) :
    FamWp v (fun z : Fin (2 ^ 9) ↦ z.val) (fun z ↦ (liFrame z).val) (fun _ ↦ 0)
      (liEncodeCirc v) :=
  liFrame_famWp liEncPlanes liFrame liEncAddrOk

theorem liDecode_transRealizes (v : Var) :
    TransRealizes v (fun β ↦ decide (∀ j : Fin liFrameScr, β (liFrameScrReg j) = 0))
      (fun β ↦ decide (∀ j : Fin liFrameScr, β (liFrameScrReg j) = 0))
      (liFrameAddr.embedUnitary liDecodeUnitary) (liDecodeCirc v) := by
  have hT := (liDecode_famWp v).toTR _ liDecode_famKet
  rw [famPred_perm, famPred_liFrameAddr] at hT
  exact hT

theorem liEncode_transRealizes (v : Var) :
    TransRealizes v (fun β ↦ decide (∀ j : Fin liFrameScr, β (liFrameScrReg j) = 0))
      (fun β ↦ decide (∀ j : Fin liFrameScr, β (liFrameScrReg j) = 0))
      (liFrameAddr.embedUnitary liEncodeUnitary) (liEncodeCirc v) := by
  have hT := (liEncode_famWp v).toTR _ liEncode_famKet
  rw [famPred_perm, famPred_liFrameAddr] at hT
  exact hT

end Top

theorem liDecodeCirc_cleanRealizes {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v liFrameAddr liFrameScrReg liDecodeUnitary (liDecodeCirc v) := by
  refine cleanRealizes_of_transRealizes liFrameAddr liFrameScrReg liFrame_disj ?_
  refine TransRealizes.congr_pred ?_ ?_ (liDecode_transRealizes v) <;> funext β <;>
    exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff])

theorem liEncodeCirc_cleanRealizes {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v liFrameAddr liFrameScrReg liEncodeUnitary (liEncodeCirc v) := by
  refine cleanRealizes_of_transRealizes liFrameAddr liFrameScrReg liFrame_disj ?_
  refine TransRealizes.congr_pred ?_ ?_ (liEncode_transRealizes v) <;> funext β <;>
    exact Bool.eq_iff_iff.2 (by simp only [decide_eq_true_iff])

end QC14.RouteA.Prep.Route
