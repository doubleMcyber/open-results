/-
QC14 route A, unit U7 phase J.
-/
module

public import THC.RouteA.Select.SliceReloc

/-!
# `SliceClean`: the frozen clean-realization theorem of the Li SELECT slice

The witness on `(wOuter, wInner2)` is the accepted `(0, 0)` select witness `liSelWit` placed
through `liUBEmbed wOuter wInner2` (identity on `g_out` and `g_in`).  The clean conjunct is the
transport `cleanRealizesSet_liSelectSlice_of`.  The catalyst conjunct transfers along the inner
embedding `liUBInner` (`liPassPure` at general widths is the `liUBInner` placement of the `(0, 0)`
pass, by `liPassPure_eq_mux17`).  `PreservesWires` and the commutation conjuncts follow from the
multiplexer form of the placed witness.
-/

@[expose] public section

namespace QC14.RouteA.Select.Slice

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (CleanRealizesSet cleanRealizes_iff_set)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore (muxUnitary)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CleanDyn
  (compose_basisOutcomeProjector)
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.CircuitModular
  (phaseGradientLowFactor)
open QC14.RouteA.Select.Router (liRouterWidth)
open QC14.RouteA.Select.Pass
open Operator QProg Matrix HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Registers -/

theorem liSC_qext {k n : ℕ} {r₁ r₂ : QRegister k n}
    (h : ∀ i : Fin k, (r₁ i).val = (r₂ i).val) : r₁ = r₂ :=
  QRegister.ext (Function.Embedding.ext fun i ↦ Fin.ext (h i))

theorem liSC_disj_compose {k n a b : ℕ} (r : QRegister k n) {A : QRegister a k}
    {B : QRegister b k} (h : A.DisjointWires B) : (r.compose A).DisjointWires (r.compose B) :=
  QRegister.disjoint_iff.mpr fun i j e ↦ h.ne i j (r.wires.injective e)

/-- The `(0, 0)` block-encoding layout (`nUB 0 0` wires) inside the `(wOuter, wInner2)` one. -/
def liUBInner (wOuter wInner2 : ℕ) : QRegister (nUB 0 0) (nUB wOuter wInner2) where
  wires :=
    ⟨fun i ↦ ⟨liUBWireNat wOuter wInner2 i.val, by
        have := i.isLt
        dsimp only [liUBWireNat, nUB, mAncUB, mOutUB, mMidUB] at this ⊢
        split_ifs <;> omega⟩,
      fun a b h ↦ by
        have h' := congrArg Fin.val h
        have ha := a.isLt
        have hb := b.isLt
        dsimp only [liUBWireNat, nUB, mAncUB, mOutUB, mMidUB] at h' ha hb
        apply Fin.ext
        split_ifs at h' <;> omega⟩

theorem liUBEmbed_val (w w' : ℕ) (i : Fin (nUB 0 0 + 11)) :
    (liUBEmbed w w' i).val = liUBWireNat w w' i.val := rfl

theorem liUBInner_val (w w' : ℕ) (i : Fin (nUB 0 0)) :
    (liUBInner w w' i).val = liUBWireNat w w' i.val := rfl

theorem liSC_ub (w w' : ℕ) :
    (rUBInCat w w' 11).compose (liUBInner w w') = (liUBEmbed w w').compose (rUBInCat 0 0 11) :=
  liSC_qext fun i ↦ by
    show 0 + liUBWireNat w w' i.val = liUBWireNat w w' (0 + i.val)
    simp only [Nat.zero_add]

theorem liSC_cat (w w' : ℕ) :
    rCatInCat w w' 11 = (liUBEmbed w w').compose (rCatInCat 0 0 11) :=
  liSC_qext fun i ↦ by
    show nUB w w' + i.val = liUBWireNat w w' (nUB 0 0 + i.val)
    have := i.isLt
    dsimp only [liUBWireNat, nUB, mAncUB, mOutUB, mMidUB]
    split_ifs <;> omega

theorem liSC_ctrl (w w' : ℕ) :
    (liUBInner w w').compose ((rAllUB 0 0).compose (liCtrlInAnc 0 0)) =
      (rAllUB w w').compose (liCtrlInAnc w w') :=
  liSC_qext fun j ↦ by
    show liUBWireNat w w' (2 * 76 + (liCtrlInAnc 0 0 j).val) = 2 * 76 + (liCtrlInAnc w w' j).val
    rw [liCtrlInAnc_val, liCtrlInAnc_val]
    have := j.isLt
    dsimp only [liUBWireNat, mOutUB]
    split_ifs <;> omega

theorem liSC_sys (w w' : ℕ) : (liUBInner w w').compose (rSysUB 0 0) = rSysUB w w' :=
  liSC_qext fun i ↦ by
    show liUBWireNat w w' (0 + i.val) = 0 + i.val
    have := i.isLt
    dsimp only [liUBWireNat]
    split_ifs <;> omega

theorem liSC_xo (w w' : ℕ) :
    rXoPolyInCatLowBit w w' 11 = (liUBEmbed w w').compose (rXoPolyInCatLowBit 0 0 11) :=
  liSC_qext fun j ↦ by
    show 0 + (2 * 76 + (0 + j.val)) = liUBWireNat w w' (0 + (2 * 76 + (0 + j.val)))
    have := j.isLt
    dsimp only [liUBWireNat]
    split_ifs <;> omega

theorem liSC_selCtrlE_val (w w' : ℕ) (j : Fin 17) :
    (((liUBEmbed w w').compose liSelCtrl) j).val = liUBWireNat w w' (152 + j.val) := by
  show liUBWireNat w w' (liSelCtrl j).val = _
  rw [liSelCtrl_val]

theorem liSC_ctrl11_val (w w' : ℕ) (i : Fin 11) :
    ((((liUBEmbed w w').compose liSelCtrl).compose liSub11) i).val =
      liUBWireNat w w' (152 + if i.val < 10 then i.val else 16) := by
  show liUBWireNat w w' (liSelCtrl (liSub11 i)).val = _
  rw [liSelCtrl_val, liSub11_val]

theorem liSC_selTgtE_val (w w' : ℕ) (i : Fin (2 * 76 + 11)) :
    (((liUBEmbed w w').compose liSelTgt) i).val =
      liUBWireNat w w' (if i.val < 152 then i.val else i.val + 17) := by
  show liUBWireNat w w' (liSelTgt i).val = _
  rw [liSelTgt_val]

theorem liSC_midCore_val (w w' : ℕ) (j : Fin (6 + w')) :
    (rMidCoreInCatLowBit w w' 11 j).val = 162 + w + j.val := by
  show 0 + (2 * 76 + (9 + w + 1) + (0 + j.val)) = _
  omega

theorem liSC_midInner_val (w w' : ℕ) (j : Fin w') :
    (rMidInnerInCat w w' 11 j).val = 168 + w + j.val := by
  show 0 + (2 * 76 + (9 + w + 1) + (6 + j.val)) = _
  omega

theorem liSC_anc_val (w w' : ℕ) (a : Fin (mAncUB w w')) :
    (((rUBInCat w w' 11).compose (rAllUB w w')) a).val = 152 + a.val := by
  show 0 + (2 * 76 + a.val) = _
  omega

theorem liSC_xoCtrl (w w' : ℕ) :
    rXoPolyInCatLowBit w w' 11 =
      ((liUBEmbed w w').compose liSelCtrl).compose (QRegister.block 0 9 (by omega)) :=
  liSC_qext fun j ↦ by
    show 0 + (2 * 76 + (0 + j.val)) =
      (((liUBEmbed w w').compose liSelCtrl) (QRegister.block 0 9 (by omega) j)).val
    rw [liSC_selCtrlE_val, QRegister.block_apply_val]
    have := j.isLt
    dsimp only [liUBWireNat]
    split_ifs <;> omega

/-! ## Disjointness -/

theorem liSC_PT (w w' : ℕ) :
    ((liUBEmbed w w').compose liSelCtrl).DisjointWires ((liUBEmbed w w').compose liSelTgt) :=
  liSC_disj_compose _ liSelCtrl_disj

theorem liSC_P11T (w w' : ℕ) :
    (((liUBEmbed w w').compose liSelCtrl).compose liSub11).DisjointWires
      ((liUBEmbed w w').compose liSelTgt) :=
  QRegister.disjoint_iff.mpr fun i j ↦ (liSC_PT w w').ne (liSub11 i) j

theorem liSC_P11_midCore (w w' : ℕ) :
    (((liUBEmbed w w').compose liSelCtrl).compose liSub11).DisjointWires
      (rMidCoreInCatLowBit w w' 11) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [liSC_ctrl11_val, liSC_midCore_val] at hv
  have := i.isLt
  have := j.isLt
  dsimp only [liUBWireNat] at hv
  split_ifs at hv <;> omega

theorem liSC_T_midCore (w w' : ℕ) :
    ((liUBEmbed w w').compose liSelTgt).DisjointWires (rMidCoreInCatLowBit w w' 11) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [liSC_selTgtE_val, liSC_midCore_val] at hv
  have := i.isLt
  have := j.isLt
  dsimp only [liUBWireNat] at hv
  split_ifs at hv <;> omega

theorem liSC_xo_midCore (w w' : ℕ) :
    (rXoPolyInCatLowBit w w' 11).DisjointWires (rMidCoreInCatLowBit w w' 11) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [liSC_midCore_val] at hv
  change 0 + (2 * 76 + (0 + i.val)) = _ at hv
  have := i.isLt
  omega

theorem liSC_E_midInner (w w' : ℕ) :
    (liUBEmbed w w').DisjointWires (rMidInnerInCat w w' 11) := by
  rw [QRegister.disjoint_iff]
  intro i j h
  have hv := congrArg Fin.val h
  rw [liSC_midInner_val] at hv
  change liUBWireNat w w' i.val = _ at hv
  have hi := i.isLt
  have := j.isLt
  dsimp only [liUBWireNat, nUB, mAncUB, mOutUB, mMidUB] at hv hi
  split_ifs at hv <;> omega

theorem liSC_anc_T (w w' : ℕ) :
    ((rUBInCat w w' 11).compose (rAllUB w w')).DisjointWires
      ((liUBEmbed w w').compose liSelTgt) := by
  rw [QRegister.disjoint_iff]
  intro a i h
  have hv := congrArg Fin.val h
  rw [liSC_anc_val, liSC_selTgtE_val] at hv
  have ha := a.isLt
  have := i.isLt
  dsimp only [liUBWireNat, mAncUB, mOutUB, mMidUB] at hv ha
  split_ifs at hv <;> omega

/-! ## The placed witness is a multiplexer -/

theorem liSC_embedMatrix_mux {n m kc kt : ℕ} (F : QRegister n m) (P : QRegister kc n)
    (T : QRegister kt n) (h : P.DisjointWires T) (G : Fin (2 ^ kc) → Unitary (2 ^ kt))
    (h' : (F.compose P).DisjointWires (F.compose T)) :
    F.embedMatrix (muxUnitary P T h G).1 = (muxUnitary (F.compose P) (F.compose T) h' G).1 := by
  dsimp only [muxUnitary]
  rw [QRegister.embedMatrix_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [QRegister.embedMatrix_mul, compose_basisOutcomeProjector,
    QRegister.embedMatrix_compose]

theorem liSC_embed_selWit (oddPass : Bool) (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (w w' : ℕ) :
    ((liUBEmbed w w').embedUnitary (liSelWit oddPass Wp Wn)).1 =
      (muxUnitary ((liUBEmbed w w').compose liSelCtrl) ((liUBEmbed w w').compose liSelTgt)
        (liSC_PT w w') (liSelG oddPass Wp Wn)).1 := by
  rw [QRegister.embedUnitary_val]
  exact liSC_embedMatrix_mux _ _ _ _ _ _

/-! ## `liPassPure` at general widths -/

theorem liSC_pure (oddPass : Bool) (w w' : ℕ) :
    (liPassPure oddPass w w').1 = (liUBInner w w').embedMatrix (liPassPure oddPass 0 0).1 := by
  rw [liPassPure_eq_mux17 oddPass w w', liPassPure_eq_mux17 oddPass 0 0,
    liSC_embedMatrix_mux _ _ _ _ _ (liSC_disj_compose (liUBInner w w') (disjoint_rCtrl17_rSysUB 0 0))]
  dsimp only [muxUnitary]
  rw [liSC_ctrl, liSC_sys]

/-! ## Index transport for the catalyst conjunct -/

theorem liSC_ub_extract (w w' : ℕ) (g : Fin (2 ^ (nUB w w' + 11))) :
    (rUBInCat 0 0 11).extractIndex ((liUBEmbed w w').extractIndex g) =
      (liUBInner w w').extractIndex ((rUBInCat w w' 11).extractIndex g) := by
  rw [← QRegister.extractIndex_compose, ← QRegister.extractIndex_compose, liSC_ub]

theorem liSC_cat_extract (w w' : ℕ) (g : Fin (2 ^ (nUB w w' + 11))) :
    (rCatInCat 0 0 11).extractIndex ((liUBEmbed w w').extractIndex g) =
      (rCatInCat w w' 11).extractIndex g := by
  rw [← QRegister.extractIndex_compose, ← liSC_cat]

theorem liSC_cat_extract_replace (w w' : ℕ) (g : Fin (2 ^ (nUB w w' + 11)))
    (j : Fin (2 ^ (nUB 0 0 + 11))) :
    (rCatInCat w w' 11).extractIndex ((liUBEmbed w w').replaceIndex g j) =
      (rCatInCat 0 0 11).extractIndex j := by
  rw [liSC_cat w w', QRegister.extractIndex_compose, QRegister.extractIndex_replaceIndex]

theorem liSC_ub_extract_replace (w w' : ℕ) (g : Fin (2 ^ (nUB w w' + 11)))
    (j : Fin (2 ^ (nUB 0 0 + 11))) :
    (rUBInCat w w' 11).extractIndex ((liUBEmbed w w').replaceIndex g j) =
      (liUBInner w w').replaceIndex ((rUBInCat w w' 11).extractIndex g)
        ((rUBInCat 0 0 11).extractIndex j) := by
  apply (basisBits (nUB w w')).injective
  funext q
  rw [QRegister.basisBits_extractIndex]
  by_cases hq : q ∈ Set.range (liUBInner w w').wires
  · obtain ⟨q0, hq0⟩ := hq
    have hq1 : liUBInner w w' q0 = q := hq0
    rw [← hq1]
    have e1 : (rUBInCat w w' 11) (liUBInner w w' q0) =
        liUBEmbed w w' (rUBInCat 0 0 11 q0) :=
      congrArg (fun r : QRegister (nUB 0 0) (nUB w w' + 11) ↦ r q0) (liSC_ub w w')
    rw [e1, QRegister.basisBits_replaceIndex_apply, QRegister.basisBits_replaceIndex_apply,
      QRegister.basisBits_extractIndex]
  · have hq' : (rUBInCat w w' 11) q ∉ Set.range (liUBEmbed w w').wires := by
      rintro ⟨p, hp⟩
      apply hq
      have hv := congrArg Fin.val hp
      change liUBWireNat w w' p.val = 0 + q.val at hv
      have hp' := p.isLt
      have hqv := q.isLt
      dsimp only [liUBWireNat, nUB, mAncUB, mOutUB, mMidUB] at hv hp' hqv
      have hp169 : p.val < nUB 0 0 := by
        dsimp only [nUB, mAncUB, mOutUB, mMidUB]
        split_ifs at hv <;> omega
      refine ⟨⟨p.val, hp169⟩, Fin.ext ?_⟩
      change liUBWireNat w w' p.val = q.val
      dsimp only [liUBWireNat]
      split_ifs at hv ⊢ <;> omega
    rw [QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hq',
      QRegister.basisBits_replaceIndex_of_not_mem _ _ _ _ hq, QRegister.basisBits_extractIndex]

/-- Catalyst conjunct transfer from `(0, 0)` to `(w, w')` through `liUBEmbed`. -/
theorem liSC_selCatEq_lift (oddPass : Bool) (w w' : ℕ) {U : Unitary (2 ^ (nUB 0 0 + 11))}
    (h : LiSelCatEqOuterInner 0 0 U (liPassPure oddPass 0 0)) :
    LiSelCatEqOuterInner w w' ((liUBEmbed w w').embedUnitary U) (liPassPure oddPass w w') := by
  intro u
  funext g
  have key := congrFun (h fun j0 ↦
    u ((liUBInner w w').replaceIndex ((rUBInCat w w' 11).extractIndex g) j0))
    ((liUBEmbed w w').extractIndex g)
  have hL : ∀ j : Fin (2 ^ (nUB 0 0 + 11)),
      tensorUBCat (w_go := w) (w_gi := w') (k_cat := 11) u (phaseGradientLowFactor 11 3)
        ((liUBEmbed w w').replaceIndex g j) =
      tensorUBCat (w_go := 0) (w_gi := 0) (k_cat := 11)
        (fun j0 ↦ u ((liUBInner w w').replaceIndex ((rUBInCat w w' 11).extractIndex g) j0))
        (phaseGradientLowFactor 11 3) j := by
    intro j
    unfold tensorUBCat
    rw [liSC_ub_extract_replace, liSC_cat_extract_replace]
  rw [QRegister.embedUnitary_val, QRegister.embedMatrix_mulVec_apply]
  refine (Finset.sum_congr rfl fun j _ ↦ congrArg (HMul.hMul _) (hL j)).trans ?_
  refine Eq.trans key ?_
  rw [liSC_pure oddPass w w']
  unfold tensorUBCat
  rw [liSC_ub_extract, liSC_cat_extract, QRegister.embedMatrix_mulVec_apply]
  simp only [Matrix.mulVec, dotProduct, QRegister.replaceIndex]

/-! ## `PreservesWires` -/

theorem liSC_entry_zero {k n : ℕ} (r : QRegister k n) (A : Operator (2 ^ n))
    (hc : ∀ o, r.basisOutcomeProjector o * A = A * r.basisOutcomeProjector o)
    (i j : Fin (2 ^ n)) (hij : r.extractIndex i ≠ r.extractIndex j) : A i j = 0 := by
  have e : (r.basisOutcomeProjector (r.extractIndex i) * A) i j =
      (A * r.basisOutcomeProjector (r.extractIndex i)) i j := by
    rw [hc]
  rw [r.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    if_pos rfl, if_neg (Ne.symm hij), one_mul, mul_zero] at e
  exact e

theorem liSC_preservesWires_of {N : ℕ} (A : Operator (2 ^ N)) (T : Finset (Wire N))
    (hT : ∀ q ∈ T, ∃ (k : ℕ) (r : QRegister k N), q ∈ Set.range r.wires ∧
      ∀ o, r.basisOutcomeProjector o * A = A * r.basisOutcomeProjector o) :
    PreservesWires A T := by
  rintro i j ⟨q, hq, hne⟩
  obtain ⟨k, r, ⟨a, rfl⟩, hc⟩ := hT q hq
  refine liSC_entry_zero r A hc i j fun he ↦ hne ?_
  have := congrArg (fun x ↦ basisBits k x a) he
  rw [QRegister.basisBits_extractIndex, QRegister.basisBits_extractIndex] at this
  exact this

theorem liSC_anc_comm (oddPass : Bool) (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11)))
    (w w' : ℕ) (o : Fin (2 ^ mAncUB w w')) :
    ((rUBInCat w w' 11).compose (rAllUB w w')).basisOutcomeProjector o *
        ((liUBEmbed w w').embedUnitary (liSelWit oddPass Wp Wn)).1 =
      ((liUBEmbed w w').embedUnitary (liSelWit oddPass Wp Wn)).1 *
        ((rUBInCat w w' 11).compose (rAllUB w w')).basisOutcomeProjector o := by
  have hc : ∀ B, ((rUBInCat w w' 11).compose (rAllUB w w')).basisOutcomeProjector o *
      ((liUBEmbed w w').compose liSelTgt).embedMatrix B =
      ((liUBEmbed w w').compose liSelTgt).embedMatrix B *
        ((rUBInCat w w' 11).compose (rAllUB w w')).basisOutcomeProjector o := fun B ↦
    ((rUBInCat w w' 11).compose (rAllUB w w')).embedMatrix_comm_of_disjoint _ (liSC_anc_T w w')
      (compProj o) B
  rw [liSC_embed_selWit]
  dsimp only [muxUnitary]
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← mul_assoc, passDiag_proj_comm _ ((liUBEmbed w w').compose liSelCtrl) o c]
  simp only [mul_assoc, hc]

theorem liSC_preservesWires {N sUb : ℕ} (w w' : ℕ) (rMain : QRegister (nUB w w' + 11) N)
    (rScrUb : QRegister sUb N) (hdisj : rMain.DisjointWires rScrUb) (oddPass : Bool)
    (Wp Wn : Fin (2 ^ liRouterWidth) → Unitary (2 ^ (76 + 11))) :
    PreservesWires (rMain.embedUnitary ((liUBEmbed w w').embedUnitary (liSelWit oddPass Wp Wn))).1
      ((((rMain.compose (rUBInCat w w' 11)).compose (rAllUB w w')).image) ∪ rScrUb.image) := by
  apply liSC_preservesWires_of
  intro q hq
  rcases Finset.mem_union.mp hq with hq | hq
  · obtain ⟨a, rfl⟩ := (QRegister.mem_image _ _).mp hq
    refine ⟨_, (rMain.compose (rUBInCat w w' 11)).compose (rAllUB w w'), ⟨a, rfl⟩, fun o ↦ ?_⟩
    have hp : ((rMain.compose (rUBInCat w w' 11)).compose (rAllUB w w')).basisOutcomeProjector o =
        rMain.embedMatrix
          (((rUBInCat w w' 11).compose (rAllUB w w')).basisOutcomeProjector o) := by
      rw [compose_basisOutcomeProjector, compose_basisOutcomeProjector,
        QRegister.embedMatrix_compose]
    rw [hp, QRegister.embedUnitary_val, ← QRegister.embedMatrix_mul, ← QRegister.embedMatrix_mul,
      liSC_anc_comm]
  · obtain ⟨a, rfl⟩ := (QRegister.mem_image _ _).mp hq
    refine ⟨_, rScrUb, ⟨a, rfl⟩, fun o ↦ ?_⟩
    rw [QRegister.embedUnitary_val]
    exact rScrUb.embedMatrix_comm_of_disjoint rMain (QRegister.disjoint_comm.mp hdisj)
      (compProj o) _

/-! ## Commutation conjuncts -/

theorem liSC_midCoreComm (oddPass : Bool) (Wp' Wn' : Fin (2 ^ 474) → Unitary (2 ^ (76 + 11)))
    (w w' : ℕ) :
    @LiOneBodyMidCoreComm w w' 11 ((liUBEmbed w w').embedUnitary
      (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)))) := by
  refine ⟨fun x ↦ ?_, fun x V hx ↦ ?_⟩
  · rw [liSC_xo w w', compose_basisOutcomeProjector, QRegister.embedUnitary_val,
      ← QRegister.embedMatrix_mul, ← QRegister.embedMatrix_mul, liSelWit_projComm]
  · have h285 : ¬ x.val < 285 := by
      intro hlt
      rw [QC14.RouteA.Select.liXoEquiv_val, if_pos hlt] at hx
      omega
    let G11 : Fin (2 ^ 11) → Unitary (2 ^ (2 * 76 + 11)) := fun c ↦
      liSelG oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)) (liExt c)
    have hS : (rXoPolyInCatLowBit w w' 11).basisOutcomeProjector x *
          ((liUBEmbed w w').embedUnitary
            (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c)))).1 =
        (rXoPolyInCatLowBit w w' 11).basisOutcomeProjector x *
          (muxUnitary (((liUBEmbed w w').compose liSelCtrl).compose liSub11)
            ((liUBEmbed w w').compose liSelTgt) (liSC_P11T w w') G11).1 := by
      rw [liSC_embed_selWit, passMux_pullback_ctrl ((liUBEmbed w w').compose liSelCtrl)
        ((liUBEmbed w w').compose liSelTgt) (liSC_PT w w') liSub11 G11, liSC_xoCtrl]
      exact passProj_mul_mux_congr ((liUBEmbed w w').compose liSelCtrl)
        ((liUBEmbed w w').compose liSelTgt) (liSC_PT w w') (QRegister.block 0 9 (by omega)) x _ _
        fun d hd ↦ liSelG_b_indep oddPass Wp' Wn' d (by rw [hd]; exact h285)
    have hE : (muxUnitary (((liUBEmbed w w').compose liSelCtrl).compose liSub11)
          ((liUBEmbed w w').compose liSelTgt) (liSC_P11T w w') G11).1 *
          (rMidCoreInCatLowBit w w' 11).embedMatrix V.1 =
        (rMidCoreInCatLowBit w w' 11).embedMatrix V.1 *
          (muxUnitary (((liUBEmbed w w').compose liSelCtrl).compose liSub11)
            ((liUBEmbed w w').compose liSelTgt) (liSC_P11T w w') G11).1 :=
      passMux_comm_embedMatrix_of_disjoint _ _ _ _ (liSC_P11_midCore w w') (liSC_T_midCore w w')
        _ V.1
    have hX : (rXoPolyInCatLowBit w w' 11).basisOutcomeProjector x *
          (rMidCoreInCatLowBit w w' 11).embedMatrix V.1 =
        (rMidCoreInCatLowBit w w' 11).embedMatrix V.1 *
          (rXoPolyInCatLowBit w w' 11).basisOutcomeProjector x :=
      (rXoPolyInCatLowBit w w' 11).embedMatrix_comm_of_disjoint _ (liSC_xo_midCore w w')
        (compProj x) V.1
    rw [hS]
    simp only [mul_assoc, hE]
    simp only [← mul_assoc, hX]

theorem liSC_innerComm (w w' : ℕ) (U : Unitary (2 ^ (nUB 0 0 + 11))) (A : Operator (2 ^ w')) :
    ((liUBEmbed w w').embedUnitary U).1 * (rMidInnerInCat w w' 11).embedMatrix A =
      (rMidInnerInCat w w' 11).embedMatrix A * ((liUBEmbed w w').embedUnitary U).1 := by
  rw [QRegister.embedUnitary_val]
  exact (liUBEmbed w w').embedMatrix_comm_of_disjoint _ (liSC_E_midInner w w') U.1 A

/-! ## The frozen theorem -/

theorem cleanRealizesSetLiSelectSlice {Var : Type} [Fintype Var] [DecidableEq Var]
    {N sUb : ℕ} (oddPass : Bool) (hs : 4096 ≤ sUb) (v :
      Var) (wOuter wInner2 : ℕ)
    (hGiPos : 0 < wInner2) (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb :
      QRegister sUb N) (hdisj :
    rMain.DisjointWires rScrUb) : ∃ selectCat : Unitary (2 ^ (nUB wOuter wInner2 + 11)),
      CleanRealizesSet
    v rScrUb.image (rMain.embedUnitary selectCat) (liSelectSlice oddPass hs v
    wOuter wInner2 hGiPos rMain rScrUb) ∧ PreservesWires (rMain.embedUnitary selectCat).1
    ((((rMain.compose (rUBInCat wOuter wInner2 11)).compose (rAllUB wOuter wInner2)).image) ∪
      rScrUb.image) ∧
    LiSelCatEqOuterInner wOuter wInner2 selectCat
      (liPassPure oddPass wOuter
    wInner2) ∧
      LiSelCatEqOuterInner wOuter wInner2 selectCat⁻¹ (liPassPure
    oddPass wOuter wInner2)⁻¹ ∧ LiOneBodyMidCoreComm selectCat ∧ (∀ A :
      Operator (2 ^ wInner2),
    selectCat.1 * (rMidInnerInCat wOuter wInner2 11).embedMatrix A =
      (rMidInnerInCat wOuter wInner2 11).embedMatrix A
    * selectCat.1) := by
  obtain ⟨Wp', Wn', hp, hn, hpF, hnF⟩ := liPassWitPlanes
  have hSel := liSC_selCatEq_lift oddPass wOuter wInner2 (liSelWit_hSel oddPass Wp' Wn' hpF hnF)
  exact ⟨(liUBEmbed wOuter wInner2).embedUnitary
      (liSelWit oddPass (fun c ↦ Wp' (liSmallIdx c)) (fun c ↦ Wn' (liSmallIdx c))),
    cleanRealizesSet_liSelectSlice_of oddPass hs v wOuter wInner2 hGiPos rMain rScrUb hdisj
      (liCanonicalSelectPass_cleanRealizesSet_of oddPass (fun c ↦ Wp' (liSmallIdx c))
        (fun c ↦ Wn' (liSmallIdx c)) hp hn _ (liSelWit_hCK oddPass Wp' Wn')),
    liSC_preservesWires wOuter wInner2 rMain rScrUb hdisj oddPass _ _, hSel,
    liSelCatEqOuterInner_inv hSel, liSC_midCoreComm oddPass Wp' Wn' wOuter wInner2,
    liSC_innerComm wOuter wInner2 _⟩

end QC14.RouteA.Select.Slice
