module

public import THC.PairProgramQ
public import THC.AliasCircuitM

/-!
# The pair program with the measured alias PREPARE (QC14, P4.1b)

`PairProgramQ.pairProgramQ` with `pairPrepA` and its inverse replaced by measured programs:
`pairPrepM` is `AliasCircuitM.aliasPrepM` on the first `aliasAncM` chain wires followed by
`H_o` and `CSWAP(o; A, B)` (the unitary tail of `AliasProgram.pairPrepA`, as a `.circuit`);
`pairPrepMinv` is the inverse of that tail followed by `AliasCircuitM.aliasPrepMinv`.
`pairProgramM` is `pairPrepM ; pairSelProgramQ ; pairPrepMinv`, with the SELECT scratch on
`rS.slice (ancPM N M aleph) (selQScr N (bIC N M) beth)` as in `pairProgramQ`.

The worker defines `pairPrepM`, `pairPrepMinv` and `pairProgramM`; the statements are fixed.
-/

@[expose] public section

namespace QC14.PairProgramM

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows QC14.SelectL QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgram QC14.AliasProgram QC14.SelectQ
open QC14.PairProgramQ QC14.AliasCircuitM
open QC14 (blkA blkS blkSys prepU sA sA_le_gC)
open scoped Matrix

variable {n : ℕ}

/-- Chain register of the measured pair PREPARE. -/
abbrev ancPM (N M aleph : ℕ) : ℕ :=
  max (bP N M + gP N M aleph + 1) (aliasAncM (bP N M) (gP N M aleph) (sA N M))

/-- Scratch of the pair program: PREPARE chain, then SELECT scratch. -/
abbrev scratchM (N M aleph beth : ℕ) : ℕ := ancPM N M aleph + selQScr N (bIC N M) beth

/-- `T` of one measured pair PREPARE (alias PREPARE plus `CSWAP`). -/
abbrev prepTM (N M aleph : ℕ) : ℕ := aliasTM (bP N M) (gP N M aleph) (sA N M) + 8 * bIC N M

theorem ancP_le_M (N M aleph : ℕ) : ancP N M aleph ≤ ancPM N M aleph := by
  exact max_le_max (le_refl _) (aliasAnc_le_M _ _ _)

theorem pmAlias_le (N M aleph : ℕ) :
    0 + aliasAncM (bP N M) (gP N M aleph) (sA N M) ≤ ancPM N M aleph := by
  rw [Nat.zero_add]
  exact le_max_right _ _

theorem pmBase_le (N M aleph : ℕ) :
    0 + (bP N M + gP N M aleph + 1) ≤ ancPM N M aleph := by
  rw [Nat.zero_add]
  exact le_max_left _ _

def pmTail {N M aleph : ℕ} (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancPM N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) : Circuit n :=
  .seq ((Circuit.H (⟨idxC N M, by simp only [idxC, bP]; omega⟩ :
        Wire (bP N M + gP N M aleph))).onRegister
        (rData.slice (2 * N) (bP N M + gP N M aleph) le_rfl))
      ((cswapLoc N M (bIC N M) le_rfl).onRegister
        (cswReg rData (rAnc.slice 0 _ (pmBase_le N M aleph)) (fun _ _ ↦ hd _ _)))

noncomputable def pmTailU (N M aleph : ℕ) :=
  permutationUnitary (cswapPerm N M (gP N M aleph)) * hO N M (gP N M aleph)

noncomputable def pairPrepM {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancPM N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    DynamicCircuit Var n :=
  .seq (aliasPrepM v (sA_le_gP N M aleph) (indP thc D aleph) (altP thc D aleph)
      (aliasTabs thc D aleph).2.2 rData (rAnc.slice 0 _ (pmAlias_le N M aleph)) (fun _ _ ↦ hd _ _))
    (.circuit (pmTail rData rAnc hd))

noncomputable def pairPrepMinv {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancPM N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    DynamicCircuit Var n :=
  .seq (.circuit (pmTail rData rAnc hd).inverse)
    (aliasPrepMinv v (sA_le_gP N M aleph) (indP thc D aleph) (altP thc D aleph)
      (aliasTabs thc D aleph).2.2 rData (rAnc.slice 0 _ (pmAlias_le N M aleph)) (fun _ _ ↦ hd _ _))

theorem pmTail_ket {N M aleph : ℕ} (d : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (a : QRegister (ancPM N M aleph) n) (hd : ∀ i j, d i ≠ a j)
    (β : BitAssignment n) (h0 : localIdx a β = 0) :
    (pmTail d a hd).eval.1 *ᵥ ket β =
      (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
        (pmTailU N M aleph))).1 *ᵥ ket β := by
  let r := d.slice (2 * N) (bP N M + gP N M aleph) le_rfl
  let H := (Circuit.H (⟨idxC N M, by simp only [idxC, bP]; omega⟩ :
    Wire (bP N M + gP N M aleph))).onRegister r
  let C := (cswapLoc N M (bIC N M) le_rfl).onRegister
    (cswReg d (a.slice 0 _ (pmBase_le N M aleph)) (fun _ _ ↦ hd _ _))
  have hH : H.eval = r.embedUnitary (hO N M (gP N M aleph)) := Circuit.eval_onRegister _ _
  have hC (γ : BitAssignment n) (hz : localIdx a γ = 0) :=
    cswap_clean d (a.slice 0 _ (pmBase_le N M aleph)) (fun _ _ ↦ hd _ _) γ
      (QC14.localIdx_slice_zero a 0 _ (pmBase_le N M aleph) γ hz)
  rw [← QRegister.embedUnitary_compose]
  change (Circuit.seq H C).eval.1 *ᵥ ket β = (r.embedUnitary (pmTailU N M aleph)).1 *ᵥ ket β -- CHECK
  rw [Circuit.eval_seq]
  exact amChainKet r a (QRegister.disjoint_iff.2 (fun _ _ ↦ hd _ _)) H.eval.1 C.eval.1
    (hO N M (gP N M aleph)) (permutationUnitary (cswapPerm N M (gP N M aleph)))
    (fun γ _ ↦ congrArg (fun U : Unitary (2 ^ n) ↦ U.1 *ᵥ ket γ) hH) hC β h0

theorem pmTailInv_ket {N M aleph : ℕ} (d : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (a : QRegister (ancPM N M aleph) n) (hd : ∀ i j, d i ≠ a j)
    (β : BitAssignment n) (h0 : localIdx a β = 0) :
    (pmTail d a hd).inverse.eval.1 *ᵥ ket β =
      (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
        (pmTailU N M aleph)))).1 *ᵥ ket β := by
  rw [QC14.embedUnitary_star']
  refine QC14.PairProgram.inv_ket a (pmTail d a hd).eval (pmTail d a hd).inverse.eval _
    (pmTail_ket d a hd) ?_ ?_ β h0
  · rw [← QC14.embedUnitary_star']
    exact (CleanSubroutineBridge.embed_comm_proj d a (QRegister.disjoint_iff.2 hd) _).symm
  · rw [Circuit.eval_inverse]
    exact congrArg Subtype.val (inv_mul_cancel (pmTail d a hd).eval)

theorem pairPrepM_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancPM N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      LowerKraus (pairPrepM v thc D aleph rData rAnc hd).compile R ∧
      ∀ β, localIdx rAnc β = 0 →
        R *ᵥ ket β = (rData.embedUnitary ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
          (pairPrepU thc D aleph))).1 *ᵥ ket β := by
  let U := prepU (bP N M) (gP N M aleph) (fP thc D aleph)
  let B := blkA (2 * N) (bP N M) (gP N M aleph)
  let T := pmTailU N M aleph
  have e : B.embedUnitary (pairPrepU thc D aleph) = B.embedUnitary T * B.embedUnitary U :=
    QRegister.embedUnitary_mul B T U
  obtain ⟨A, hA, hket⟩ := aliasPrepM_kraus v (sA_le_gP N M aleph) (indP thc D aleph)
    (altP thc D aleph) (aliasTabs thc D aleph).2.2 (aliasTabs_K_lt thc D aleph)
    rData (rAnc.slice 0 _ (pmAlias_le N M aleph)) (fun _ _ ↦ hd _ _)
  have hz (γ : BitAssignment n) (h : localIdx rAnc γ = 0) :=
    QC14.localIdx_slice_zero rAnc 0 _ (pmAlias_le N M aleph) γ h
  refine ⟨_, hA.qSeq (lowerKraus_circuit (Var := Var) (pmTail rData rAnc hd)), ?_⟩
  intro β h0
  change _ = (rData.embedUnitary (B.embedUnitary (pairPrepU thc D aleph))).1 *ᵥ ket β
  rw [e]
  exact amChainKet rData rAnc (QRegister.disjoint_iff.2 hd) A _ (B.embedUnitary U)
    (B.embedUnitary T) (fun γ h ↦ hket γ (hz γ h)) (pmTail_ket rData rAnc hd) β h0

theorem pairPrepMinv_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) {N M : ℕ}
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancPM N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    ∃ R : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ,
      LowerKraus (pairPrepMinv v thc D aleph rData rAnc hd).compile R ∧
      ∀ β, localIdx rAnc β = 0 →
        R *ᵥ ket β = (rData.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
          (pairPrepU thc D aleph)))).1 *ᵥ ket β := by
  let U := prepU (bP N M) (gP N M aleph) (fP thc D aleph)
  let B := blkA (2 * N) (bP N M) (gP N M aleph)
  let T := pmTailU N M aleph
  have e : B.embedUnitary (pairPrepU thc D aleph) = B.embedUnitary T * B.embedUnitary U :=
    QRegister.embedUnitary_mul B T U
  obtain ⟨A, hA, hket⟩ := aliasPrepMinv_kraus v (sA_le_gP N M aleph) (indP thc D aleph)
    (altP thc D aleph) (aliasTabs thc D aleph).2.2 (aliasTabs_K_lt thc D aleph)
    rData (rAnc.slice 0 _ (pmAlias_le N M aleph)) (fun _ _ ↦ hd _ _)
  have hz (γ : BitAssignment n) (h : localIdx rAnc γ = 0) :=
    QC14.localIdx_slice_zero rAnc 0 _ (pmAlias_le N M aleph) γ h
  refine ⟨_, (lowerKraus_circuit (Var := Var) (pmTail rData rAnc hd).inverse).qSeq hA, ?_⟩
  intro β h0
  rw [show (blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph) =
    B.embedUnitary T * B.embedUnitary U from e, star_mul]
  exact amChainKet rData rAnc (QRegister.disjoint_iff.2 hd) _ A
    (star (B.embedUnitary T)) (star (B.embedUnitary U)) (pmTailInv_ket rData rAnc hd)
    (fun γ h ↦ hket γ (hz γ h)) β h0

theorem pmTail_count {N M aleph : ℕ} (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancPM N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    (pmTail rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
    (pmTail rData rAnc hd).count PrimitiveGate.T ≤ 8 * bIC N M := by
  obtain ⟨hO, hT⟩ := cswapLoc_count N M (bIC N M) le_rfl
  simpa [pmTail, Circuit.count_seq, Circuit.count_onRegister] using And.intro hO (le_of_eq hT)

theorem pairPrepM_count {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancPM N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    (pairPrepM v thc D aleph rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
      (pairPrepM v thc D aleph rData rAnc hd).count PrimitiveGate.T ≤ prepTM N M aleph := by
  have ha := aliasPrepM_count v (sA_le_gP N M aleph) (indP thc D aleph) (altP thc D aleph)
      (aliasTabs thc D aleph).2.2 rData (rAnc.slice 0 _ (pmAlias_le N M aleph)) (fun _ _ ↦ hd _ _)
  have ht := pmTail_count rData rAnc hd
  simp only [pairPrepM, DynamicCircuit.count, prepTM]
  constructor <;> omega

theorem pairPrepMinv_count {Var : Type} (v : Var) {N M : ℕ} (thc : THCFactorization N M)
    (D : CData N M) (aleph : ℕ) (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancPM N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    (pairPrepMinv v thc D aleph rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
      (pairPrepMinv v thc D aleph rData rAnc hd).count PrimitiveGate.T ≤ prepTM N M aleph := by
  have ha := aliasPrepMinv_count v (sA_le_gP N M aleph) (indP thc D aleph) (altP thc D aleph)
      (aliasTabs thc D aleph).2.2 rData (rAnc.slice 0 _ (pmAlias_le N M aleph)) (fun _ _ ↦ hd _ _)
  have ht := pmTail_count rData rAnc hd
  simp only [pairPrepMinv, DynamicCircuit.count, prepTM, Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
    Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp)]
  constructor <;> omega

theorem pmAnc_le (N M aleph beth : ℕ) : 0 + ancPM N M aleph ≤ scratchM N M aleph beth := by
  unfold scratchM; omega

/-- Disjointness facts of the SELECT call, from those of the whole program. -/
theorem pmSel_disj {N M aleph beth : ℕ}
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchM N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    ∃ hsc' : (rS.slice (ancPM N M aleph) (selQScr N (bIC N M) beth) le_rfl).DisjointWires rCat,
      (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph))).DisjointWires
        ((rS.slice (ancPM N M aleph) (selQScr N (bIC N M) beth) le_rfl).concat rCat hsc') := by
  refine ⟨pqDisj_sub (pqSlice_wires rS _ _ _) hsc, ?_⟩
  apply QRegister.DisjointWires.compose_left
  have hr : ∀ i, ∃ j, rS.slice (ancPM N M aleph) (selQScr N (bIC N M) beth) le_rfl i =
      (rS.concat rCat hsc) j :=
    fun i ↦ ⟨Fin.castAdd beth ⟨ancPM N M aleph + i.val, by unfold scratchM; omega⟩,
      by rw [QRegister.concat_apply_left]; rfl⟩
  have hs : ∀ i, ∃ j, rCat i = (rS.concat rCat hsc) j :=
    fun i ↦ ⟨Fin.natAdd (scratchM N M aleph beth) i, by rw [QRegister.concat_apply_right]⟩
  exact QRegister.disjoint_comm.mp
    (pqDisj_sub (pqConcat_wires hr hs) (QRegister.disjoint_comm.mp hdisj))

/-- `pairPrepM ; pairSelProgramQ ; pairPrepMinv` (worker-defined). -/
noncomputable def pairProgramM {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ}
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) (hbI : 1 ≤ bIC N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchM N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    DynamicCircuit Var n :=
  have hd : ∀ i j, rData i ≠ rS.slice 0 (ancPM N M aleph) (pmAnc_le N M aleph beth) j :=
    fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rData rS rCat hsc hdisj).2 i _
  .seq (pairPrepM v thc D aleph rData _ hd)
    (.seq (pairSelProgramQ v beth D hbI (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
        (rS.slice (ancPM N M aleph) (selQScr N (bIC N M) beth) le_rfl) rCat
        (pmSel_disj rData rS rCat hsc hdisj).1 (pmSel_disj rData rS rCat hsc hdisj).2)
      (pairPrepMinv v thc D aleph rData _ hd))

theorem pair_catKetM {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    (hb : 2 ≤ beth) {N M : ℕ} [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (aleph : ℕ) (hbI : 1 ≤ bIC N M) (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchM N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    ∃ S : Unitary (2 ^ (2 * N + bP N M)),
      S.1 = pairSelOp D beth ∧
      CatKet rData rS rCat hsc
        (pairProgramM v beth thc D aleph hbI rData rS rCat hsc hdisj).compile
        (lcuQ N (bP N M) (gP N M aleph) (pairPrepU thc D aleph) S) := by
  have hd : ∀ i j, rData i ≠ rS.slice 0 (ancPM N M aleph) (pmAnc_le N M aleph beth) j :=
    fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rData rS rCat hsc hdisj).2 i _
  obtain ⟨hsc', hdisj'⟩ := pmSel_disj rData rS rCat hsc hdisj
  obtain ⟨S, hSval, hSel⟩ := pairSelQ_catKet v beth hb D hbI
    (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
    (rS.slice (ancPM N M aleph) (selQScr N (bIC N M) beth) le_rfl) rCat hsc' hdisj'
  have hSel2 := CatKet.compose (blkS (2 * N) (bP N M) (gP N M aleph)) hSel
  have hSel3 : CatKet rData rS rCat hsc _ _ := pqCatKet_sub (pqSlice_wires rS _ _ _) hSel2
  have hz : ∀ β, localIdx rS β = 0 →
      localIdx (rS.slice 0 (ancPM N M aleph) (pmAnc_le N M aleph beth)) β = 0 := by
    intro β h0
    apply localIdx_eq_zero_of_forall
    intro i
    rw [QRegister.slice_apply]
    exact eq_zero_of_localIdx_eq_zero _ β h0 _
  obtain ⟨R, hR, hK⟩ := pairPrepM_kraus v thc D aleph rData _ hd
  obtain ⟨Ri, hRi, hKi⟩ := pairPrepMinv_kraus v thc D aleph rData _ hd
  have hPrep := QC14.LookupKraus.lkCatKet_of_kraus rData rS rCat hsc
    ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph)) hR
    (fun β h0 ↦ hK β (hz β h0))
  have hInvK := QC14.LookupKraus.lkCatKet_of_kraus rData rS rCat hsc
    (star ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph))) hRi
    (fun β h0 ↦ hKi β (hz β h0))
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ
  simp only [pairProgramM, DynamicCircuit.compile_seq]
  exact CatKet.seq hdisj hPrep (CatKet.seq hdisj hSel3 hInvK)

theorem pair_countM {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) (hbI : 1 ≤ bIC N M)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rS : QRegister (scratchM N M aleph beth) n) (rCat : QRegister beth n)
    (hsc : rS.DisjointWires rCat) (hdisj : rData.DisjointWires (rS.concat rCat hsc)) :
    (pairProgramM v beth thc D aleph hbI rData rS rCat hsc hdisj).count PrimitiveGate.TOFF = 0 ∧
      (pairProgramM v beth thc D aleph hbI rData rS rCat hsc hdisj).count PrimitiveGate.T ≤
        2 * prepTM N M aleph + selTQ N M beth := by
  have hd : ∀ i j, rData i ≠ rS.slice 0 (ancPM N M aleph) (pmAnc_le N M aleph beth) j :=
    fun i _ ↦ QRegister.disjoint_iff.1 (disjoint_cat rData rS rCat hsc hdisj).2 i _
  have hp := pairPrepM_count v thc D aleph rData _ hd
  have hs := pairSelQ_count v beth D hbI (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
    (rS.slice (ancPM N M aleph) (selQScr N (bIC N M) beth) le_rfl) rCat
    (pmSel_disj rData rS rCat hsc hdisj).1 (pmSel_disj rData rS rCat hsc hdisj).2
  have hi := pairPrepMinv_count v thc D aleph rData _ hd
  simp only [pairProgramM, DynamicCircuit.count]
  omega

end QC14.PairProgramM
