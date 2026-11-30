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

QC14 route A, unit U6 phase 5.
-/
module

public import THC.RouteA.Prep.Inner.Legs.BwdMid
public import THC.RouteA.Prep.Inner.Legs.Count
public import THC.RouteA.Prep.Inner.Legs.Mux
public import THC.RouteA.Prep.Inner.Legs.Ideal
public import THC.RouteA.Prep.Inner.Legs.Defs

/-!
# Li inner PREP, phase 5: the backward leg as a clean measured unload

`asymMidMux wOuter 18 liMainInner` factors as spin cancel, swap, ideal load and initializer.
On the clean context this product equals the inverse half word times the context `liG0`,
times the half word and the initializer. The five middle legs reach the clean context
(`BwdMid`, `BwdUnload`); the backward initializer then removes the initializer.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM hiding czCircuit
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CoherentAlias (ctrlHHalf)
open QC14.RouteA.Select.Prefix (ketMapOp SubspaceStepU ketMapOp_congr)
open QC14.RouteA.Select (mMidUB nUB rMidUB asymMidMux liSpinCancelUBMux)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP14U6E3B (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-- The initializer word on the 25 mid wires. -/
local notation "liZw" =>
  liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21))

theorem liP14_init_disj :
    (QRegister.block 6 14 (by decide) : QRegister 14 (mMidUB 18)).DisjointWires
      liInnerInit11Loc :=
  QRegister.disjoint_iff.mpr fun i j e ↦ by
    have hv := congrArg Fin.val e
    rw [QRegister.block_apply_val, liInnerInit11Loc_val] at hv
    have := i.isLt
    have := j.isLt
    split_ifs at hv <;> omega

section
variable {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (hDisj : rUB.DisjointWires rScrUb)

theorem liPS_split :
    zeroProjOn (liSet rUB rScrUb) =
      rScrUb.basisOutcomeProjector 0 * (liP14 rUB).basisOutcomeProjector 0 := by
  unfold liSet
  rw [SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn,
    SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn, zeroProjOn_mul_union]

theorem liPS_comm {k : ℕ} (r : QRegister k N) (hs : rScrUb.DisjointWires r)
    (hp : (liP14 rUB).DisjointWires r) (A : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℂ) :
    zeroProjOn (liSet rUB rScrUb) * r.embedMatrix A =
      r.embedMatrix A * zeroProjOn (liSet rUB rScrUb) := by
  rw [liPS_split, Matrix.mul_assoc,
    QubitisedWalk.basisOutcomeProjector_comm_embedMatrix (liP14 rUB) r hp 0 A,
    ← Matrix.mul_assoc, QubitisedWalk.basisOutcomeProjector_comm_embedMatrix rScrUb r hs 0 A,
    Matrix.mul_assoc]

/-- The initializer register, fully composed. -/
theorem liIn_val :
    (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 =
      ((rUB.compose (rMidUB wOuter 18)).compose liInnerInit11Loc).embedMatrix
        (liInnerInit11 (liInnerUniformWord liInnerWord21)).1 := by
  rw [← QRegister.embedUnitary_compose, ← QRegister.embedUnitary_compose,
    QRegister.embedUnitary_val]

include hDisj in
theorem liScr_init_disj :
    rScrUb.DisjointWires ((rUB.compose (rMidUB wOuter 18)).compose liInnerInit11Loc) :=
  QRegister.disjoint_iff.mpr fun i j e ↦ QRegister.disjoint_iff.1 hDisj _ i e.symm

include hDisj in
theorem liPI_comm :
    zeroProjOn (liSet rUB rScrUb) * (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 =
      (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 *
        zeroProjOn (liSet rUB rScrUb) := by
  rw [liIn_val]
  exact liPS_comm rUB rScrUb _ (liScr_init_disj rUB rScrUb hDisj)
    (liCompose_disj (liLegMid rUB) liP14_init_disj) _

include hDisj in
theorem liPE_comm :
    zeroProjOn (liSet rUB rScrUb) *
        ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 =
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
        zeroProjOn (liSet rUB rScrUb) := by
  have hs : rScrUb.DisjointWires (QRegister.singleton (liLegSpinW rUB)) :=
    QRegister.disjoint_iff.mpr fun i j e ↦ by
      rw [QRegister.singleton_apply, liSpinW_eq] at e
      exact QRegister.disjoint_iff.1 hDisj _ _ e.symm
  have hp : (liP14 rUB).DisjointWires (QRegister.singleton (liLegSpinW rUB)) :=
    QRegister.disjoint_iff.mpr fun i j e ↦ by
      rw [QRegister.singleton_apply] at e
      exact liSpin_ne_P14 rUB i e.symm
  rw [QRegister.embedUnitary_val]
  exact liPS_comm rUB rScrUb _ hs hp _

theorem liEId_comm :
    ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
        (rUB.embedUnitary (liIdealLoadMux wOuter)).1 =
      (rUB.embedUnitary (liIdealLoadMux wOuter)).1 *
        ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 := by
  have := congrArg Subtype.val (liIdeal_comm rUB ctrlHHalf.eval)
  simp only [Submonoid.coe_mul] at this
  exact this.symm

end

section
variable {Var : Type} [Fintype Var] [DecidableEq Var]
  {N wOuter sUb : ℕ} (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N)
  (h : 768 ≤ sUb) (hDisj : rUB.DisjointWires rScrUb)

include hDisj in
/-- The product `asymMidMux * P_S` as the inverse half word times the context `liG0`. -/
theorem liBwd_start :
    (rUB.embedUnitary (asymMidMux wOuter 18 liMainInner)).1 * zeroProjOn (liSet rUB rScrUb) =
      (liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1)
          (liG0 rUB rScrUb h hDisj) *
        (((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
          (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1) := by
  have hI : ∀ β, liQS rUB rScrUb β →
      (rUB.embedUnitary (liIdealLoadMux wOuter)).1 *ᵥ XMeasCircuit.ket ((fun β ↦ β) β) =
        XMeasCircuit.ket (liGi rUB rScrUb h hDisj β) :=
    fun β _ ↦ liIdeal_ket rUB rScrUb h hDisj β
  have hS : ∀ β, liQS rUB rScrUb β →
      (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary
          (liSwap24Loc.embedUnitary liInnerSwap))).1 *ᵥ
        XMeasCircuit.ket (liGi rUB rScrUb h hDisj β) =
        XMeasCircuit.ket (liGs rUB rScrUb h hDisj β) :=
    fun β _ ↦ liSw_ket rUB _
  have hX : ∀ β, liQS rUB rScrUb β →
      (rUB.embedUnitary (liSpinXMux wOuter)).1 *ᵥ XMeasCircuit.ket (liGs rUB rScrUb h hDisj β) =
        XMeasCircuit.ket (liG0 rUB rScrUb h hDisj β) :=
    fun β _ ↦ liSpinX_ket rUB _
  rw [asymMidMux_liMainInner_factor]
  simp only [QRegister.embedUnitary_mul]
  rw [liSpin_conj, liFc_eval]
  simp only [Submonoid.coe_mul, Matrix.mul_assoc]
  rw [← liPI_comm rUB rScrUb hDisj, liMulComm (liSw_comm rUB ctrlHHalf.eval),
    liMulComm (liEId_comm rUB), ← liMulComm (liPE_comm rUB rScrUb hDisj), liPS_ctx,
    ← Matrix.mul_assoc (rUB.embedUnitary (liIdealLoadMux wOuter)).1,
    ClassBank.ctx_mul _ _ _ _ _ hI,
    ← Matrix.mul_assoc (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary
      (liSwap24Loc.embedUnitary liInnerSwap))).1,
    ClassBank.ctx_mul _ _ _ _ _ hS,
    ← Matrix.mul_assoc (rUB.embedUnitary (liSpinXMux wOuter)).1,
    ClassBank.ctx_mul _ _ _ _ _ hX]

include hDisj in
/-- The backward initializer on the clean context, behind the half word and the initializer. -/
theorem liBwd_init (v : Var) :
    StepV v
      ((liFc rUB).eval.1 * ClassBank.ctxOp (liQS rUB rScrUb) (fun _ ↦ 1) (fun β ↦ β) *
        (((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 *
          (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1))
      (zeroProjOn (liSet rUB rScrUb))
      (liLegInitBwd v rUB rScrUb h) := by
  have hc := (cleanRealizes_iff_set v rUB rScrUb _ _).1
    (liLegInitBwd_cleanUB v rUB rScrUb h hDisj)
  have hII : (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw⁻¹)).1 *
      (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 = 1 := by
    rw [← QRegister.embedUnitary_compose, ← QRegister.embedUnitary_compose]
    have := congrArg Subtype.val (liEmbU_inv_mul (rUB.compose (rMidUB wOuter 18)) liZw)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  have hEiE : ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval⁻¹).1 *
      ((QRegister.singleton (liLegSpinW rUB)).embedUnitary ctrlHHalf.eval).1 = 1 := by
    have := congrArg Subtype.val
      (liEmbU_inv_mul (QRegister.singleton (liLegSpinW rUB)) ctrlHHalf.eval)
    simpa only [Submonoid.coe_mul, Submonoid.coe_one] using this
  have hsub : rScrUb.image ⊆ liSet rUB rScrUb := Finset.subset_union_left
  have hR : zeroProjOn rScrUb.image *
      ((rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 *
        zeroProjOn (liSet rUB rScrUb)) =
      (rUB.embedUnitary ((rMidUB wOuter 18).embedUnitary liZw)).1 *
        zeroProjOn (liSet rUB rScrUb) := by
    rw [← SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn rScrUb, liIn_val,
      ← Matrix.mul_assoc,
      QubitisedWalk.basisOutcomeProjector_comm_embedMatrix rScrUb _
        (liScr_init_disj rUB rScrUb hDisj) 0 _,
      Matrix.mul_assoc, SelectSwapQROM.basisOutcomeProjector_zero_eq_zeroProjOn rScrUb,
      zeroProjOn_mul_union, Finset.union_eq_right.mpr hsub]
  refine StepV.congr ?_ ?_ (StepV.of_clean hc hR)
  · rw [← liPS_ctx, liFc_eval, Matrix.mul_assoc,
      ← Matrix.mul_assoc (zeroProjOn (liSet rUB rScrUb)), liPE_comm rUB rScrUb hDisj,
      Matrix.mul_assoc, ← Matrix.mul_assoc, hEiE, Matrix.one_mul, liPI_comm rUB rScrUb hDisj]
  · rw [← Matrix.mul_assoc, hII, Matrix.one_mul]

include hDisj in
/-- The whole backward leg as one step from `asymMidMux * P_S` to `P_S`. -/
theorem liBwd_stepV (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb) (v : Var) :
    StepV v
      ((rUB.embedUnitary (asymMidMux wOuter 18 liMainInner)).1 * zeroProjOn (liSet rUB rScrUb))
      (zeroProjOn (liSet rUB rScrUb))
      (liInnerBwd rUB rScrUb kInner hk hUb hDisj v) := by
  have h : 768 ≤ sUb := le_trans hk hUb
  refine StepV.congr (liBwd_start rUB rScrUb h hDisj).symm rfl ?_
  exact StepV.seq ((liBwd_enc rUB rScrUb h hDisj v).mul_right _)
    (StepV.seq ((liBwd_spin rUB rScrUb h hDisj v).mul_right _)
      (StepV.seq ((liBwd_route rUB rScrUb h hDisj v).mul_right _)
        (StepV.seq ((liUnload_stepV rUB rScrUb h hDisj v).mul_right _)
          (StepV.seq ((liBwd_dec rUB rScrUb h hDisj v).mul_right _)
            (liBwd_init rUB rScrUb h hDisj v)))))

end

theorem liInnerBwd_wp {Var : Type} [Fintype Var] [DecidableEq Var]
    {N wOuter sUb : ℕ}  (rUB : QRegister (nUB wOuter 18) N)
    (rScrUb : QRegister sUb N) (kInner : ℕ) (hk : 768 ≤ kInner) (hUb : kInner ≤ sUb)
    (hDisj : rUB.DisjointWires rScrUb) (v : Var) :
    CleanUnloadsWp v
      (rScrUb.image ∪
        ((rUB.compose (rMidUB wOuter 18)).compose (midZeroPrefixReg 18 14 (by decide))).image)
      (rUB.embedUnitary (asymMidMux wOuter 18 liMainInner))
      (liInnerBwd rUB rScrUb kInner hk hUb hDisj v) := by
  exact cleanUnloadsWp_of_stepV (liInnerBwd_toff rUB rScrUb kInner hk hUb hDisj v)
    (liBwd_stepV rUB rScrUb hDisj kInner hk hUb v)

end QC14.RouteA.Prep.Inner
