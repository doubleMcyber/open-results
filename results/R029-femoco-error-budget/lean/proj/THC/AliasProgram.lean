/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AliasCircuit

/-!
# The pair program with the alias PREPARE (QC14, E1c)

`pairPrepA` is `pairPrepC` with phase one's `2^gP`-entry lookup replaced by the alias PREPARE
`aliasPrepC` over `2^sA` slots (`THC/AliasCircuit.lean`) for the chosen exact tables
(`PairPrep.aliasTabs`, `indP`, `altP`). Both act on clean scratch as the embedded
`prepU bP gP fP`, since `fP` is now the alias fibre function itself, so the ket lemmas of
`pairPrepC` carry over. The chain register grows to
`ancP = max (bP + gP + 1) (aliasAnc bP gP sA)`: the alias PREPARE uses its first `aliasAnc` wires,
`CSWAP` and SELECT use the first `bP + gP + 1` as before.
-/

@[expose] public section

namespace QC14.AliasProgram

open QuantumComputation QuantumComputation.Specs Matrix Finset
open QuantumComputation.Specs.ArcsinImpl
open Operator QProg Function
open QC14.Catalytic QC14.GivensPlane QC14.RowProgram QC14.SelectRows QC14.SelectL QC14.BlockLCU QC14.WeightsC
open QC14.PairBlock QC14.PairPrep QC14.PairProgram QC14.AliasCircuit
open QC14 (blkA blkS blkSys prepU sA sA_le_gC)
open scoped Matrix

variable {n : ℕ}

/-- Wire bounds on the pair index (`bP = 2 bIC + 2`), as in `PairProgram`. -/
local macro "pairw" : tactic =>
  `(tactic| ((try simp only [ne_eq, Fin.ext_iff, bP, idxC] at *) <;> omega))

/-- Chain register of the pair program. -/
abbrev ancP (N M aleph : ℕ) : ℕ := max (bP N M + gP N M aleph + 1) (aliasAnc (bP N M) (gP N M aleph) (sA N M))

theorem sA_le_gP (N M aleph : ℕ) : sA N M ≤ gP N M aleph := by
  rw [gP_eq]; exact sA_le_gC N M aleph

theorem ancP_base (N M aleph : ℕ) : 0 + (bP N M + gP N M aleph + 1) ≤ ancP N M aleph := by
  rw [Nat.zero_add]; exact le_max_left _ _

theorem ancP_alias (N M aleph : ℕ) :
    0 + aliasAnc (bP N M) (gP N M aleph) (sA N M) ≤ ancP N M aleph := by
  rw [Nat.zero_add]; exact le_max_right _ _

theorem ancP_sel (N M aleph : ℕ) : 0 + (bIC N M + 1) ≤ ancP N M aleph := by
  have h := ancP_base N M aleph
  have h2 : bP N M = 2 * bIC N M + 2 := rfl
  omega

/-- The alias PREPARE stage on the first `aliasAnc` chain wires. -/
noncomputable def prepA {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) : Circuit n :=
  aliasPrepC (sA_le_gP N M aleph) (indP thc D aleph) (altP thc D aleph)
    (aliasTabs thc D aleph).2.2 rData (rAnc.slice 0 _ (ancP_alias N M aleph)) (fun _ _ ↦ hd _ _)

/-- Alias PREPARE, `H_o`, `CSWAP(o; A, B)`. -/
noncomputable def pairPrepA {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) : Circuit n :=
  .seq (prepA thc D aleph rData rAnc hd)
    (.seq ((Circuit.H (⟨idxC N M, by pairw⟩ : Wire (bP N M + gP N M aleph))).onRegister
        (rData.slice (2 * N) (bP N M + gP N M aleph) le_rfl))
      ((cswapLoc N M (bIC N M) le_rfl).onRegister
        (cswReg rData (rAnc.slice 0 _ (ancP_base N M aleph)) (fun _ _ ↦ hd _ _))))

theorem prepA_ket {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j)
    (β : BitAssignment n) (h0 : localIdx rAnc β = 0) :
    (prepA thc D aleph rData rAnc hd).eval.1 *ᵥ ket β =
      (rData.embedUnitary ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
        (prepU (bP N M) (gP N M aleph) (fP thc D aleph)))).1 *ᵥ ket β :=
  aliasPrepC_ket (sA_le_gP N M aleph) (indP thc D aleph) (altP thc D aleph)
    (aliasTabs thc D aleph).2.2 (aliasTabs_K_lt thc D aleph) rData _ (fun _ _ ↦ hd _ _) β
    (QC14.localIdx_slice_zero rAnc 0 _ (ancP_alias N M aleph) β h0)

/-- On kets with clean scratch, the alias pair PREPARE is the embedded `pairPrepU`. -/
theorem pairPrepA_ket {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j)
    (β : BitAssignment n) (h0 : localIdx rAnc β = 0) :
    (pairPrepA thc D aleph rData rAnc hd).eval.1 *ᵥ ket β =
      (rData.embedUnitary ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
        (pairPrepU thc D aleph))).1 *ᵥ ket β := by
  have hdD : rData.DisjointWires rAnc := QRegister.disjoint_iff.2 hd
  have e : (blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph) =
      (blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
          (permutationUnitary (cswapPerm N M (gP N M aleph))) *
        (blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (hO N M (gP N M aleph)) *
        (blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
          (prepU (bP N M) (gP N M aleph) (fP thc D aleph)) := by
    unfold pairPrepU
    rw [QRegister.embedUnitary_mul, QRegister.embedUnitary_mul]
  have hC2 : ((Circuit.H (⟨idxC N M, by pairw⟩ : Wire (bP N M + gP N M aleph))).onRegister
      (rData.slice (2 * N) (bP N M + gP N M aleph) le_rfl)).eval =
      rData.embedUnitary ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
        (hO N M (gP N M aleph))) := by
    rw [Circuit.eval_onRegister]
    show (rData.compose (blkA (2 * N) (bP N M) (gP N M aleph))).embedUnitary
      (hO N M (gP N M aleph)) = _
    rw [QRegister.embedUnitary_compose]
  rw [e]
  have := chain3_ket rData rAnc hdD
    (prepA thc D aleph rData rAnc hd).eval.1
    ((Circuit.H (⟨idxC N M, by pairw⟩ : Wire (bP N M + gP N M aleph))).onRegister
      (rData.slice (2 * N) (bP N M + gP N M aleph) le_rfl)).eval.1
    ((cswapLoc N M (bIC N M) le_rfl).onRegister
      (cswReg rData (rAnc.slice 0 _ (ancP_base N M aleph)) (fun _ _ ↦ hd _ _))).eval.1
    ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
      (prepU (bP N M) (gP N M aleph) (fP thc D aleph)))
    ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (hO N M (gP N M aleph)))
    ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
      (permutationUnitary (cswapPerm N M (gP N M aleph))))
    (fun β h0 ↦ prepA_ket thc D aleph rData rAnc hd β h0)
    (fun β _ ↦ congrArg (fun U : Unitary (2 ^ n) ↦ U.1 *ᵥ ket β) hC2)
    (fun β h0 ↦ by
      have := cswap_clean rData (rAnc.slice 0 _ (ancP_base N M aleph)) (fun _ _ ↦ hd _ _) β
        (QC14.localIdx_slice_zero rAnc 0 _ (ancP_base N M aleph) β h0)
      rwa [QRegister.embedUnitary_compose] at this)
    β h0
  unfold pairPrepA
  rw [Circuit.eval_seq, Circuit.eval_seq]
  exact this

theorem pairPrepAinv_ket {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j)
    (β : BitAssignment n) (h0 : localIdx rAnc β = 0) :
    (pairPrepA thc D aleph rData rAnc hd).inverse.eval.1 *ᵥ ket β =
      (rData.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary
        (pairPrepU thc D aleph)))).1 *ᵥ ket β := by
  have hdD : rData.DisjointWires rAnc := QRegister.disjoint_iff.2 hd
  rw [QC14.embedUnitary_star']
  refine QC14.PairProgram.inv_ket rAnc (pairPrepA thc D aleph rData rAnc hd).eval
    (pairPrepA thc D aleph rData rAnc hd).inverse.eval _
    (fun β h0 ↦ pairPrepA_ket thc D aleph rData rAnc hd β h0) ?_ ?_ β h0
  · rw [← QC14.embedUnitary_star']
    exact (CleanSubroutineBridge.embed_comm_proj rData rAnc hdD _).symm
  · rw [Circuit.eval_inverse]
    exact congrArg Subtype.val (inv_mul_cancel (pairPrepA thc D aleph rData rAnc hd).eval)

/-- `T` count of the alias PREPARE stage plus `CSWAP`. -/
abbrev prepTA (N M aleph : ℕ) : ℕ :=
  16 * 2 ^ sA N M + 32 * (gP N M aleph - sA N M + 1) + 16 * bP N M + 8 * bIC N M

theorem pairPrepA_count {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (hd : ∀ i j, rData i ≠ rAnc j) :
    (pairPrepA thc D aleph rData rAnc hd).count PrimitiveGate.TOFF = 0 ∧
      (pairPrepA thc D aleph rData rAnc hd).count PrimitiveGate.T ≤ prepTA N M aleph := by
  have hp := aliasPrepC_count (sA_le_gP N M aleph) (indP thc D aleph) (altP thc D aleph)
    (aliasTabs thc D aleph).2.2 rData (rAnc.slice 0 _ (ancP_alias N M aleph)) (fun _ _ ↦ hd _ _)
  obtain ⟨hc1, hc2⟩ := cswapLoc_count N M (bIC N M) le_rfl
  have hH1 : (Circuit.H (⟨idxC N M, by pairw⟩ : Wire (bP N M + gP N M aleph))).count
      PrimitiveGate.TOFF = 0 := by simp
  have hH2 : (Circuit.H (⟨idxC N M, by pairw⟩ : Wire (bP N M + gP N M aleph))).count
      PrimitiveGate.T = 0 := by simp
  simp only [pairPrepA, prepA, prepTA, Circuit.count_seq, Circuit.count_onRegister] at hp ⊢
  omega

/-! ## The whole program -/

/-- `PREPARE; SELECT; PREPARE†`; SELECT uses the first `bIC + 1` chain wires. -/
noncomputable def pairProgramA {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ}
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (rK : QRegister (2 * beth) n)
    (rCat : QRegister beth n) (hd : ∀ i j, rData i ≠ rAnc j) (hcD : rCat.DisjointWires rData) :
    DynamicCircuit Var n :=
  .seq (.circuit (pairPrepA thc D aleph rData rAnc hd))
    (.seq (pairSelProgram v beth D (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
        (rAnc.slice 0 (bIC N M + 1) (ancP_sel N M aleph)) rK rCat (fun i j ↦ hd _ _)
        (hcD.compose_right _))
      (.circuit (pairPrepA thc D aleph rData rAnc hd).inverse))

theorem pair_catKetA {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) (beth : ℕ)
    {N M : ℕ} [NeZero N] (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (rK : QRegister (2 * beth) n)
    (rCat : QRegister beth n) (hd : ∀ i j, rData i ≠ rAnc j) (hcD : rCat.DisjointWires rData)
    (hAK : rAnc.DisjointWires rK) (hsc : (rAnc.concat rK hAK).DisjointWires rCat)
    (hdisj : rData.DisjointWires ((rAnc.concat rK hAK).concat rCat hsc)) :
    ∃ S : Unitary (2 ^ (2 * N + bP N M)),
      S.1 = pairSelOp D beth ∧
      CatKet rData (rAnc.concat rK hAK) rCat hsc
        (pairProgramA v beth thc D aleph rData rAnc rK rCat hd hcD).compile
        (lcuQ N (bP N M) (gP N M aleph) (pairPrepU thc D aleph) S) := by
  have hb : 0 + (bIC N M + 1) ≤ ancP N M aleph := ancP_sel N M aleph
  have hAK' : (rAnc.slice 0 (bIC N M + 1) hb).DisjointWires rK := hAK.compose_left _
  have hsc' : ((rAnc.slice 0 (bIC N M + 1) hb).concat rK hAK').DisjointWires rCat := by
    rw [QRegister.disjoint_iff]
    intro i j h
    obtain ⟨i', hi'⟩ := QC14.PairProgram.concat_sub2 rAnc rK hb hAK hAK' i
    exact (QRegister.disjoint_iff.1 hsc i' j) (hi'.symm.trans h)
  have hdisj' : (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph))).DisjointWires
      (((rAnc.slice 0 (bIC N M + 1) hb).concat rK hAK').concat rCat hsc') := by
    rw [QRegister.disjoint_iff]
    intro i j h
    obtain ⟨j', hj'⟩ := QC14.PairProgram.concat_sub3 rAnc rK rCat hb hAK hAK' hsc hsc' j
    exact (QRegister.disjoint_iff.1 hdisj (blkS (2 * N) (bP N M) (gP N M aleph) i) j')
      (h.trans hj')
  obtain ⟨S, hSval, hSel⟩ := pairSel_catKet v beth D
    (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
    (rAnc.slice 0 (bIC N M + 1) hb) rK rCat (fun i j ↦ hd _ _) (hcD.compose_right _) hAK' hsc'
    hdisj'
  have hSel2 := CatKet.compose (blkS (2 * N) (bP N M) (gP N M aleph)) hSel
  have hsub : ∀ β : BitAssignment n,
      localIdx ((rAnc.concat rK hAK).concat rCat hsc) β = 0 →
      localIdx (((rAnc.slice 0 (bIC N M + 1) hb).concat rK hAK').concat rCat hsc') β = 0 := by
    intro β h0
    apply localIdx_eq_zero_of_forall
    intro i
    obtain ⟨i', hi'⟩ := QC14.PairProgram.concat_sub3 rAnc rK rCat hb hAK hAK' hsc hsc' i
    rw [hi']
    exact eq_zero_of_localIdx_eq_zero _ β h0 i'
  have hSel3 := catKet_mono_scratch hsub hSel2
  have hPrep := catKet_circuit_ket (Var := Var) rData (rAnc.concat rK hAK) rCat hsc
    (pairPrepA thc D aleph rData rAnc hd)
    ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph))
    (fun β h0 ↦ pairPrepA_ket thc D aleph rData rAnc hd β
      (localIdx_concat_zero rAnc rK hAK β h0).1)
  have hInvK := catKet_circuit_ket (Var := Var) rData (rAnc.concat rK hAK) rCat hsc
    (pairPrepA thc D aleph rData rAnc hd).inverse
    (star ((blkA (2 * N) (bP N M) (gP N M aleph)).embedUnitary (pairPrepU thc D aleph)))
    (fun β h0 ↦ pairPrepAinv_ket thc D aleph rData rAnc hd β
      (localIdx_concat_zero rAnc rK hAK β h0).1)
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ
  simp only [pairProgramA, DynamicCircuit.compile_seq]
  exact CatKet.seq hdisj hPrep (CatKet.seq hdisj hSel3 hInvK)

theorem pair_countA {Var : Type} (v : Var) (beth : ℕ) {N M : ℕ} [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    (rData : QRegister (2 * N + (bP N M + gP N M aleph)) n)
    (rAnc : QRegister (ancP N M aleph) n) (rK : QRegister (2 * beth) n)
    (rCat : QRegister beth n) (hd : ∀ i j, rData i ≠ rAnc j) (hcD : rCat.DisjointWires rData) :
    (pairProgramA v beth thc D aleph rData rAnc rK rCat hd hcD).count PrimitiveGate.TOFF = 0 ∧
      (pairProgramA v beth thc D aleph rData rAnc rK rCat hd hcD).count PrimitiveGate.T ≤
        2 * prepTA N M aleph +
          2 * (2 * (N + M) * (16 * (N - 1) * (beth - 1) + 8 * bIC N M)) := by
  have hp := pairPrepA_count thc D aleph rData rAnc hd
  have hs := pairSel_count v beth D (rData.compose (blkS (2 * N) (bP N M) (gP N M aleph)))
    (rAnc.slice 0 (bIC N M + 1) (ancP_sel N M aleph)) rK rCat (fun i j ↦ hd _ _)
    (hcD.compose_right _)
  have hiT : ∀ c : Circuit n, c.inverse.count PrimitiveGate.T = c.count PrimitiveGate.T :=
    fun c ↦ Circuit.count_inverse_of_ne _ (by simp) (by simp) c
  have hiO : ∀ c : Circuit n, c.inverse.count PrimitiveGate.TOFF = c.count PrimitiveGate.TOFF :=
    fun c ↦ Circuit.count_inverse_of_ne _ (by simp) (by simp) c
  simp only [pairProgramA, DynamicCircuit.count, hiT, hiO]
  omega

end QC14.AliasProgram
