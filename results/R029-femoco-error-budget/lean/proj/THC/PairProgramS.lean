/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.AliasCircuitS
public import THC.PairProgramLR
public import THC.CatalystZero

/-! P4.4 pair program with the spatial alias PREPARE (QC14, lead skeleton 2026-11-25 from
`workers_codex/cx_p44/DESIGN.md`).

FROZEN: `pairTS`; the signature of `pairProgramS` (body worker-defined); the statements of `pair_catKetS`
and `pair_countS`; `DataS`, `WorkS`. Worker-defined or free to change: `coreWorkS`, `scratchS` (keep
`scratchS_ge`), `PartsS`, `partsS`, `partsS_lookup`, `tailS`, `selSliceS`, `selDisjS`, `prepLegS`,
`liveS`, `prepLegS_kraus` (suggested route, not frozen). -/

@[expose] public section

namespace QC14.PairProgramS

open QuantumComputation QuantumComputation.Specs Matrix Finset Operator QProg
open QuantumComputation.Specs.ArcsinImpl
open QC14.WeightsC QC14.PairBlock QC14.PairPrep QC14.PairProgramM
open QC14.Catalytic QC14.GivensPlane QC14.SelectR QC14.PairSelR
open QC14.SpatialAlias QC14.AliasCircuitM QC14.AliasCircuitS
open scoped Matrix

def pairTS (N M a beth : ℕ) : ℕ :=
  aliasTS N M a + 2 * (8 * bIC N M) + selTR N M beth

def coreWorkS (N M a : ℕ) : ℕ :=
  let m := slotBitsS N M
  max (ancPM N M a) (max (amWork m (wordBitsS N M a) + (m + 1)) (decWorkS N M a))

def scratchS (N M a beth : ℕ) : ℕ :=
  coreWorkS N M a + wordBitsS N M a + selRScr N (bIC N M) beth

theorem scratchS_ge (N M a beth : ℕ) : scratchM N M a beth ≤ scratchS N M a beth := by
  have h : ancPM N M a ≤ coreWorkS N M a := le_max_left _ _
  unfold scratchM scratchS selRScr
  omega

abbrev DataS (N M a n : ℕ) := QRegister (2 * N + (bP N M + gP N M a)) n
abbrev WorkS (N M a beth n : ℕ) := QRegister (scratchS N M a beth) n

variable {n N M a beth : ℕ}

/-- Only the lookup word survives the decoder. The other slices can overlap in time. -/
structure PartsS (N M a n : ℕ) where
  wires : SelectPauliImpl.Wires (slotBitsS N M) (wordBitsS N M a) n
  lk : QRegister (amWork (slotBitsS N M) (wordBitsS N M a)) n
  idx : QRegister (bP N M) n
  seed : QRegister (gP N M a) n
  raw : QRegister (wordBitsS N M a) n
  tmp : QRegister (decWorkS N M a) n
  dd : DecDisj idx seed raw tmp

/-! ### Layout (worker-defined)

`r` = core (`coreWorkS`) ++ raw word (`wordBitsS`) ++ SELECT scratch. Inside the core the lookup
work `lk` and its address-ancilla slot `aw` sit side by side; the decoder work `tmp`, the tail
ancilla and the clean helper of the ideal SELECT reuse the low core wires. The address wires are
the seed bits `2 .. 2 + m` and the lookup target is the raw word. -/

theorem psSlot_le (N M a : ℕ) : 2 + slotBitsS N M ≤ gP N M a := by
  rw [gP_eq]
  have h4 := four_d_le_pow_gC N M a
  have hi : idxC N M + 1 ≤ gC N M a := le_max_left _ _
  unfold slotBitsS
  rcases Nat.eq_zero_or_pos (Nat.clog 2 (dC N M)) with h0 | hpos
  · rw [h0]; unfold idxC at hi; omega
  · have hd : 1 < dC N M := by
      by_contra hc
      rw [Nat.clog_of_right_le_one (by omega)] at hpos
      exact absurd hpos (lt_irrefl 0)
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) hd
    rw [Nat.pred_eq_sub_one] at hlt
    have h5 : 4 * dC N M ≤ 4 * dC N M * 2 ^ a := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos a)
    by_contra hc
    have h6 : 2 ^ gC N M a ≤ 2 ^ (Nat.clog 2 (dC N M) - 1 + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h7 : 2 ^ (Nat.clog 2 (dC N M) - 1 + 2) = 2 ^ (Nat.clog 2 (dC N M) - 1) * 4 := by
      rw [pow_add]; norm_num
    omega

theorem psCore_le (N M a beth : ℕ) : coreWorkS N M a ≤ scratchS N M a beth := by
  unfold scratchS; omega

theorem psAncC (N M a : ℕ) : ancPM N M a ≤ coreWorkS N M a := le_max_left _ _

theorem psAmC (N M a : ℕ) :
    amWork (slotBitsS N M) (wordBitsS N M a) + (slotBitsS N M + 1) ≤ coreWorkS N M a := by
  unfold coreWorkS; exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem psTmpC (N M a : ℕ) : decWorkS N M a ≤ coreWorkS N M a := by
  unfold coreWorkS; exact le_trans (le_max_right _ _) (le_max_right _ _)

theorem psAnc_le (N M a beth : ℕ) : 0 + ancPM N M a ≤ scratchS N M a beth := by
  have := psAncC N M a; have := psCore_le N M a beth; omega

theorem psLk_le (N M a beth : ℕ) :
    0 + amWork (slotBitsS N M) (wordBitsS N M a) ≤ scratchS N M a beth := by
  have := psAmC N M a; have := psCore_le N M a beth; omega

theorem psAw_le (N M a beth : ℕ) :
    amWork (slotBitsS N M) (wordBitsS N M a) + (slotBitsS N M + 1) ≤ scratchS N M a beth := by
  have := psAmC N M a; have := psCore_le N M a beth; omega

theorem psTmp_le (N M a beth : ℕ) : 0 + decWorkS N M a ≤ scratchS N M a beth := by
  have := psTmpC N M a; have := psCore_le N M a beth; omega

theorem psHelp_le (N M a beth : ℕ) : 0 + (gP N M a + 1) ≤ scratchS N M a beth := by
  have := pmBase_le N M a; have := psAncC N M a; have := psCore_le N M a beth; omega

theorem psRaw_le (N M a beth : ℕ) :
    coreWorkS N M a + wordBitsS N M a ≤ scratchS N M a beth := by
  unfold scratchS; omega

/-- The PREPARE register `index ++ seed` of the data. -/
abbrev psI (d : DataS N M a n) : QRegister (bP N M + gP N M a) n :=
  d.slice (2 * N) (bP N M + gP N M a) le_rfl

abbrev psIdx (d : DataS N M a n) : QRegister (bP N M) n := d.slice (2 * N) (bP N M) (by omega)

abbrev psSeed (d : DataS N M a n) : QRegister (gP N M a) n := (psI d).slice (bP N M) (gP N M a) le_rfl

abbrev psAnc (r : WorkS N M a beth n) : QRegister (ancPM N M a) n :=
  r.slice 0 (ancPM N M a) (psAnc_le N M a beth)

abbrev psLk (r : WorkS N M a beth n) : QRegister (amWork (slotBitsS N M) (wordBitsS N M a)) n :=
  r.slice 0 _ (psLk_le N M a beth)

abbrev psAw (r : WorkS N M a beth n) : QRegister (slotBitsS N M + 1) n :=
  r.slice (amWork (slotBitsS N M) (wordBitsS N M a)) (slotBitsS N M + 1) (psAw_le N M a beth)

abbrev psTmp (r : WorkS N M a beth n) : QRegister (decWorkS N M a) n :=
  r.slice 0 (decWorkS N M a) (psTmp_le N M a beth)

abbrev psHelp (r : WorkS N M a beth n) : QRegister (gP N M a + 1) n :=
  r.slice 0 (gP N M a + 1) (psHelp_le N M a beth)

abbrev psRaw (r : WorkS N M a beth n) : QRegister (wordBitsS N M a) n :=
  r.slice (coreWorkS N M a) (wordBitsS N M a) (psRaw_le N M a beth)

theorem ps_ne {k : ℕ} (r : QRegister k n) {x y : ℕ} {hx : x < k} {hy : y < k} (h : x ≠ y) :
    r ⟨x, hx⟩ ≠ r ⟨y, hy⟩ := fun e ↦ h (PairProgramLR.pl_inj r e)

theorem psNe {k : ℕ} (r : QRegister k n) (x y : Fin k) (h : x.val ≠ y.val) : r x ≠ r y :=
  fun e ↦ h (congrArg Fin.val (r.wires.injective e))

theorem psBit {k : ℕ} (r : QRegister k n) (β : BitAssignment n) (i : Fin k) :
    β (r i) = basisBits k (localIdx r β) i := by
  rw [Equiv.apply_symm_apply]

/-- Lookup wires: target = raw word, address = seed bits `2 .. 2 + m`. -/
def psW (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    SelectPauliImpl.Wires (slotBitsS N M) (wordBitsS N M a) n where
  sw j := psRaw r j
  xw i := psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩
  aw k := psAw r k
  sw_inj := fun _ _ h ↦ (psRaw r).wires.injective h
  xw_inj := fun x y h ↦ by
    have h2 := congrArg Fin.val ((psSeed d).wires.injective h)
    change 2 + x.val = 2 + y.val at h2
    exact Fin.ext (by omega)
  aw_inj := fun _ _ h ↦ (psAw r).wires.injective h
  sx := fun _ _ e ↦ hd _ _ e.symm
  sa := fun q k ↦ psNe r _ _ (by
    change coreWorkS N M a + q.val ≠ amWork (slotBitsS N M) (wordBitsS N M a) + k.val
    have := k.isLt; have := psAmC N M a; omega)
  xa := fun _ _ ↦ hd _ _

theorem psDD (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    DecDisj (psIdx d) (psSeed d) (psRaw r) (psTmp r) where
  iseed := QRegister.disjoint_iff.2 fun i j ↦ psNe d _ _ (by
    change 2 * N + i.val ≠ 2 * N + (bP N M + j.val); have := i.isLt; omega)
  iraw := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  iwork := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  sr := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  sw := QRegister.disjoint_iff.2 fun _ _ ↦ hd _ _
  rwires := QRegister.disjoint_iff.2 fun i j ↦ psNe r _ _ (by
    change coreWorkS N M a + i.val ≠ 0 + j.val; have := j.isLt; have := psTmpC N M a; omega)

theorem psHd1 (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    (amReg (psW d r hd)).DisjointWires (psLk r) :=
  amReg_disjoint _ _ (fun i j ↦ psNe r _ _ (by
    change coreWorkS N M a + i.val ≠ 0 + j.val; have := j.isLt; have := psAmC N M a; omega))
    (fun _ _ ↦ hd _ _)

theorem psSlot (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j)
    (β : BitAssignment n) : amRow (psW d r hd) β = slotS N M (localIdx (psSeed d) β).val := by
  apply (basisBits (slotBitsS N M)).injective
  funext i
  have h1 : basisBits (slotBitsS N M) (amRow (psW d r hd) β) i =
      β (psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩) := by
    unfold amRow; rw [Equiv.apply_symm_apply]; rfl
  have e : ∀ x : ℕ, (x / 4 % 2 ^ slotBitsS N M).testBit i.val = x.testBit (2 + i.val) := by
    intro x
    rw [Nat.testBit_mod_two_pow, show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.testBit_div_two_pow,
      decide_eq_true i.isLt, Bool.true_and, Nat.add_comm]
  rw [h1, psBit (psSeed d) β, basisBits_eq_testBit, basisBits_eq_testBit,
    show (slotS N M (localIdx (psSeed d) β).val).val =
      (localIdx (psSeed d) β).val / 4 % 2 ^ slotBitsS N M from rfl, e]

def partsS [NeZero N] (d : DataS N M a n) (r : WorkS N M a beth n)
    (hd : ∀ i j, d i ≠ r j) : PartsS N M a n where
  wires := psW d r hd
  lk := psLk r
  idx := psIdx d
  seed := psSeed d
  raw := psRaw r
  tmp := psTmp r
  dd := psDD d r hd

-- CHECK: ties the physical lookup to the same seed and raw word used by decodeS.
theorem partsS_lookup [NeZero N] (d : DataS N M a n) (r : WorkS N M a beth n)
    (hd : ∀ i j, d i ≠ r j) :
    let p := partsS d r hd
    (∀ β, amRow p.wires β = slotS N M (localIdx p.seed β).val) ∧
      (∀ j, p.wires.sw j = p.raw j) ∧ (amReg p.wires).DisjointWires p.lk :=
  ⟨psSlot d r hd, fun _ ↦ rfl, psHd1 d r hd⟩

def tailS (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) : Circuit n :=
  pmTail d (psAnc r) (fun _ _ ↦ hd _ _)

def selSliceS (r : WorkS N M a beth n) : QRegister (selRScr N (bIC N M) beth) n :=
  r.slice (coreWorkS N M a + wordBitsS N M a) _ le_rfl

theorem selDisjS (d : DataS N M a n) (r : WorkS N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ h : (selSliceS r).DisjointWires c,
      (d.compose (blkS (2*N) (bP N M) (gP N M a))).DisjointWires ((selSliceS r).concat c h) := by
  refine ⟨PairProgramQ.pqDisj_sub (PairProgramQ.pqSlice_wires r _ _ _) hsc, ?_⟩
  apply QRegister.DisjointWires.compose_left
  have hr : ∀ i, ∃ j, selSliceS r i = (r.concat c hsc) j :=
    fun i ↦ ⟨Fin.castAdd beth ⟨coreWorkS N M a + wordBitsS N M a + i.val,
      by have := i.isLt; unfold scratchS; omega⟩, by rw [QRegister.concat_apply_left]; rfl⟩
  have hs : ∀ i, ∃ j, c i = (r.concat c hsc) j :=
    fun i ↦ ⟨Fin.natAdd (scratchS N M a beth) i, by rw [QRegister.concat_apply_right]⟩
  exact QRegister.disjoint_comm.mp
    (PairProgramQ.pqDisj_sub (PairProgramQ.pqConcat_wires hr hs) (QRegister.disjoint_comm.mp hd))

noncomputable def prepLegS {Var : Type} [NeZero N] (v : Var) (undo : Bool)
    (thc : THCFactorization N M) (D : CData N M) (d : DataS N M a n)
    (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) : DynamicCircuit Var n :=
  let p := partsS d r hd
  let decode := decodeS p.idx p.seed p.raw p.tmp p.dd
  let gates := Circuit.seq decode (tailS d r hd)
  let tab := tableS thc D a
  if undo then
    .seq (.circuit gates.inverse) (.seq (amUnload v p.wires tab p.lk) (.circuit (amH d)))
  else
    .seq (.circuit (amH d)) (.seq (amLoad v p.wires tab p.lk) (.circuit gates))

noncomputable abbrev liveS [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) :=
  PairProgramLR.plPM (amFlip (psW d r hd) (tableS thc D a))

/-! ### The garbage map `amFlip` (generic in the wires and the table) -/

section Garbage

open QC14.AliasCircuit PairProgramLR

variable {s w : ℕ} (W : SelectPauliImpl.Wires s w n) (tab : Fin (2 ^ s) → BitAssignment w)

/-- A wire that is neither a lookup address nor a lookup target. -/
abbrev psAv (x : Wire n) : Prop := (∀ i, x ≠ W.xw i) ∧ (∀ j, x ≠ W.sw j)

theorem psFlip_off (β : BitAssignment n) (x : Wire n) (h : ∀ j, x ≠ W.sw j) :
    amFlip W tab β x = β x := by
  unfold amFlip
  rw [Pi.add_apply, W.sysAdd_other _ _ h, add_zero]

theorem psRow_congr (η η' : BitAssignment n) (h : ∀ i, η (W.xw i) = η' (W.xw i)) :
    amRow W η = amRow W η' := by
  unfold amRow; congr 1; funext i; exact h i

theorem psFlip_add (η δ : BitAssignment n) (hδ : ∀ i, δ (W.xw i) = 0) :
    amFlip W tab (η + δ) = amFlip W tab η + δ := by
  unfold amFlip
  rw [psRow_congr W (η + δ) η (fun i ↦ by rw [Pi.add_apply, hδ i, add_zero])]
  exact add_right_comm _ _ _

theorem psFlip_write {k : ℕ} (r : QRegister k n) (hr : ∀ i, psAv W (r i)) (x : BitAssignment k)
    (η : BitAssignment n) : amFlip W tab (writeReg η r x) = writeReg (amFlip W tab η) r x := by
  have hrow : amRow W (writeReg η r x) = amRow W η :=
    psRow_congr W _ _ fun i ↦
      writeReg_apply_of_not_mem _ _ _ _ (by rintro ⟨j, hj⟩; exact (hr j).1 i hj)
  funext y
  by_cases hy : y ∈ Set.range r.wires
  · obtain ⟨j, rfl⟩ := hy
    rw [psFlip_off W tab _ _ (hr j).2]
    exact (writeReg_apply_reg η r x j).trans (writeReg_apply_reg _ r x j).symm
  · unfold amFlip
    rw [hrow, Pi.add_apply, writeReg_apply_of_not_mem _ _ _ _ hy,
      writeReg_apply_of_not_mem _ _ _ _ hy, Pi.add_apply]

theorem psFlip_loc {k : ℕ} (r : QRegister k n) (hr : ∀ i, psAv W (r i)) (η : BitAssignment n) :
    localIdx r (amFlip W tab η) = localIdx r η := by
  show (basisBits k).symm (fun i ↦ amFlip W tab η (r i)) = (basisBits k).symm (fun i ↦ η (r i))
  congr 1
  funext i
  exact psFlip_off W tab η _ (hr i).2

theorem psX_comm {k : ℕ} (r : QRegister k n) (hr : ∀ i, psAv W (r i)) (U : Unitary (2 ^ k)) :
    (r.embedUnitary U).1 * plPM (amFlip W tab) = plPM (amFlip W tab) * (r.embedUnitary U).1 := by
  apply matrix_ext_ket
  intro β
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, plPM_ket, QRegister.embedUnitary_val,
    embedMatrix_mulVec_ket, embedMatrix_mulVec_ket, Matrix.mulVec_sum, psFlip_loc W tab r hr]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.mulVec_smul, plPM_ket, psFlip_write W tab r hr]

theorem psX_circ (c : Circuit n) (hc : ∀ x ∈ c.support, psAv W x) :
    c.eval.1 * plPM (amFlip W tab) = plPM (amFlip W tab) * c.eval.1 := by
  induction c with
  | identity => simp
  | gate g r =>
    exact psX_comm W tab r (fun i ↦ hc _ ((QRegister.mem_image r _).2 ⟨i, rfl⟩)) g.eval
  | seq c₁ c₂ ih₁ ih₂ =>
    have h1 := ih₁ (fun x hx ↦ hc x (Finset.mem_union_left _ hx))
    have h2 := ih₂ (fun x hx ↦ hc x (Finset.mem_union_right _ hx))
    show c₂.eval.1 * c₁.eval.1 * _ = _ * (c₂.eval.1 * c₁.eval.1)
    rw [mul_assoc, h1, ← mul_assoc, h2, mul_assoc]

theorem psX_vec (c : Circuit n) (hc : ∀ x ∈ c.support, psAv W x) (v : Fin (2 ^ n) → ℂ) :
    c.eval.1 *ᵥ (plPM (amFlip W tab) *ᵥ v) = plPM (amFlip W tab) *ᵥ (c.eval.1 *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, psX_circ W tab c hc]

theorem psX_cat {b : ℕ} (rCat : QRegister b n) (hr : ∀ i, psAv W (rCat i)) (γ : BitAssignment n) :
    plPM (amFlip W tab) *ᵥ catalystKet rCat γ = catalystKet rCat (amFlip W tab γ) := by
  unfold catalystKet
  rw [Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mulVec_smul, plPM_ket, psFlip_write W tab rCat hr]

theorem psZ2 (ζ δ : BitAssignment n) : ζ + δ + δ = ζ := by
  funext x
  rw [Pi.add_apply, Pi.add_apply, add_assoc]
  have h : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [h, add_zero]

theorem psBits_val {k x : ℕ} (hx : x < 2 ^ k) :
    (basisBits k).symm (fun j ↦ AliasCircuit.bitN x j.val) = ⟨x, hx⟩ := by
  rw [Equiv.symm_apply_eq]
  funext j
  rw [basisBits_eq_div_mod]
  rfl

end Garbage

/-! ### Wire facts for the spatial layout -/

section Wires

variable (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem psW_xw (i : Fin (slotBitsS N M)) :
    (psW d r hd).xw i = psSeed d ⟨2 + i.val, by have := psSlot_le N M a; omega⟩ := rfl

theorem psW_sw (j : Fin (wordBitsS N M a)) : (psW d r hd).sw j = psRaw r j := rfl

theorem psAv_d (j : ℕ) (hj : j < 2 * N + bP N M) : psAv (psW d r hd) (d ⟨j, by omega⟩) :=
  ⟨fun i ↦ by
    rw [psW_xw]
    exact psNe d _ _ (by change j ≠ 2 * N + (bP N M + (2 + i.val)); omega),
   fun q ↦ by rw [psW_sw]; exact hd _ _⟩

theorem psAv_r (j : ℕ) (hj : j < scratchS N M a beth)
    (hn : j < coreWorkS N M a ∨ coreWorkS N M a + wordBitsS N M a ≤ j) :
    psAv (psW d r hd) (r ⟨j, hj⟩) :=
  ⟨fun i ↦ by rw [psW_xw]; exact fun e ↦ hd _ _ e.symm,
   fun q ↦ by
    rw [psW_sw]
    exact psNe r _ _ (by change j ≠ coreWorkS N M a + q.val; have := q.isLt; omega)⟩

theorem psTail_av : ∀ x ∈ (tailS d r hd).support, psAv (psW d r hd) x := by
  intro x hx
  simp only [tailS, pmTail, Circuit.support_seq, Finset.mem_union] at hx
  rcases hx with h | h
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 h
    have hb : bP N M = idxC N M + 1 := rfl
    exact psAv_d d r hd (2 * N + idxC N M) (by omega)
  · obtain ⟨i, rfl⟩ := (QRegister.mem_image _ _).1 (Circuit.support_onRegister_subset _ _ h)
    induction i using Fin.addCases with
    | left j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_left]
      exact psAv_d d r hd (2 * N + j.val) (by have := j.isLt; omega)
    | right j =>
      unfold QC14.PairProgram.cswReg
      rw [QRegister.concat_apply_right]
      have := j.isLt
      have := pmBase_le N M a
      have := psAncC N M a
      have := psCore_le N M a beth
      exact psAv_r d r hd (0 + (0 + (0 + j.val))) (by omega) (Or.inl (by omega))

theorem psTail_ket (β : BitAssignment n) (h0 : localIdx r β = 0) :
    (tailS d r hd).eval.1 *ᵥ ket β =
      (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary (pmTailU N M a))).1 *ᵥ
        ket β :=
  pmTail_ket d (psAnc r) (fun _ _ ↦ hd _ _) β (QC14.localIdx_slice_zero r _ _ _ β h0)

theorem psTailInv_ket (β : BitAssignment n) (h0 : localIdx r β = 0) :
    (tailS d r hd).inverse.eval.1 *ᵥ ket β =
      (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
        (pmTailU N M a)))).1 *ᵥ ket β :=
  pmTailInv_ket d (psAnc r) (fun _ _ ↦ hd _ _) β (QC14.localIdx_slice_zero r _ _ _ β h0)

end Wires

/-! ### The ideal SELECT table and the decoder on basis kets -/

section Kets

variable [NeZero N] (thc : THCFactorization N M) (D : CData N M) (d : DataS N M a n)

/-- The index word that the ideal SELECT table XORs in, read from the seed. -/
noncomputable def psDel (ζ : BitAssignment n) : BitAssignment n :=
  ∑ q : Fin (bP N M), Pi.single (psIdx d q)
    (AliasCircuit.bitN (spatialF thc D a (localIdx (psSeed d) ζ)).val q.val)

theorem psDel_off (ζ : BitAssignment n) (x : Wire n) (h : ∀ q, x ≠ psIdx d q) :
    psDel thc D d ζ x = 0 := by
  unfold psDel
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun q _ ↦ by rw [Pi.single_apply, if_neg (h q)]

theorem psDel_seed (ζ : BitAssignment n) (i : Fin (gP N M a)) : psDel thc D d ζ (psSeed d i) = 0 :=
  psDel_off thc D d ζ _ fun q ↦ psNe d _ _ (by
    change 2 * N + (bP N M + i.val) ≠ 2 * N + q.val; have := q.isLt; omega)

theorem psDel_add (ζ δ : BitAssignment n) (h : ∀ i, δ (psSeed d i) = 0) :
    psDel thc D d (ζ + δ) = psDel thc D d ζ := by
  have e : localIdx (psSeed d) (ζ + δ) = localIdx (psSeed d) ζ := by
    show (basisBits _).symm (fun i ↦ (ζ + δ) (psSeed d i)) =
      (basisBits _).symm (fun i ↦ ζ (psSeed d i))
    congr 1; funext i; rw [Pi.add_apply, h i, add_zero]
  unfold psDel; rw [e]

variable (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j)

include hd in
theorem psDel_r (ζ : BitAssignment n) (j : Fin (scratchS N M a beth)) : psDel thc D d ζ (r j) = 0 :=
  psDel_off thc D d ζ _ fun q e ↦ hd _ _ e.symm

theorem psDel_xw (ζ : BitAssignment n) (i : Fin (slotBitsS N M)) :
    psDel thc D d ζ ((psW d r hd).xw i) = 0 := by
  rw [psW_xw]; exact psDel_seed thc D d ζ _

include hd in
theorem psSel (ζ : BitAssignment n) (hζ : localIdx (psHelp r) ζ = 0) :
    ((psI d).embedUnitary (selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
      (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a)))).1 *ᵥ ket ζ =
      ket (ζ + psDel thc D d ζ) := by
  classical
  have hz : ∀ j, ζ (psHelp r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
  have hdP : (psI d).DisjointWires (psHelp r) := QRegister.disjoint_iff.2 (fun _ _ ↦ hd _ _)
  have hk : (psHelp r).basisOutcomeProjector 0 *ᵥ ket ζ = ket ζ := by
    rw [TableLookupSteps.basisOutcomeProjector_mulVec_ket, if_pos hζ]
  have hS := congrArg (fun A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ ↦ A *ᵥ ket ζ)
    (PrepareImpl.sel_clean (bP N M) (gP N M a)
      (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a)) (psI d) (psHelp r) hdP)
  simp only [← Matrix.mulVec_mulVec, hk] at hS
  rw [← hS]
  have hx : ∀ i : Fin (gP N M a),
      ζ (psSeed d i) = AliasCircuit.bitN (localIdx (psSeed d) ζ).val i.val := fun i ↦ by
    rw [psBit (psSeed d) ζ i, basisBits_eq_div_mod]; rfl
  refine Eq.trans (AliasCircuit.lookup_ket
    (SelectPauliImpl.mkWires (b := gP N M a) (N := bP N M) (psI d) (psHelp r) hdP.ne)
    (fun j q ↦ basisBits (bP N M) (spatialF thc D a j) q) (localIdx (psSeed d) ζ) ζ
    (fun k ↦ hz k) (fun i ↦ hx i)) ?_
  rw [AliasCircuit.sysAdd_xrow]
  unfold psDel
  refine congrArg ket (congrArg (ζ + ·) (Finset.sum_congr rfl (fun q _ ↦ ?_)))
  rw [basisBits_eq_div_mod]; rfl

theorem psDec (ζ : BitAssignment n) (hζ : localIdx r ζ = 0) :
    (decodeS (psIdx d) (psSeed d) (psRaw r) (psTmp r) (psDD d r hd)).eval.1 *ᵥ
      ket (amFlip (psW d r hd) (tableS thc D a) ζ) =
      ket (amFlip (psW d r hd) (tableS thc D a) ζ + psDel thc D d ζ) := by
  have hz : ∀ j, ζ (r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
  have htmp : localIdx (psTmp r) (amFlip (psW d r hd) (tableS thc D a) ζ) = 0 :=
    localIdx_eq_zero_of_forall _ _ fun j ↦ by
      have := j.isLt; have := psTmpC N M a; have := psCore_le N M a beth
      change amFlip (psW d r hd) (tableS thc D a) ζ (r ⟨0 + j.val, by omega⟩) = 0
      rw [psFlip_off (psW d r hd) (tableS thc D a) ζ _
        (psAv_r d r hd (0 + j.val) (by omega) (Or.inl (by omega))).2]
      exact hz _
  have hseed : localIdx (psSeed d) (amFlip (psW d r hd) (tableS thc D a) ζ) =
      localIdx (psSeed d) ζ := by
    show (basisBits _).symm (fun i ↦ amFlip (psW d r hd) (tableS thc D a) ζ (psSeed d i)) =
      (basisBits _).symm (fun i ↦ ζ (psSeed d i))
    congr 1; funext i
    exact psFlip_off _ _ ζ _ (fun j ↦ by rw [psW_sw]; exact hd _ _)
  have hR := rowWordS_spec thc D a (localIdx (psSeed d) ζ)
  have hraw : (localIdx (psRaw r) (amFlip (psW d r hd) (tableS thc D a) ζ)).val =
      rowWordS thc D a (slotS N M (localIdx (psSeed d) ζ).val) := by
    have e : localIdx (psRaw r) (amFlip (psW d r hd) (tableS thc D a) ζ) =
        (basisBits _).symm (fun j ↦
          AliasCircuit.bitN (rowWordS thc D a (slotS N M (localIdx (psSeed d) ζ).val)) j.val) := by
      show (basisBits _).symm (fun j ↦ amFlip (psW d r hd) (tableS thc D a) ζ ((psW d r hd).sw j)) = _
      congr 1; funext j
      unfold amFlip
      rw [Pi.add_apply, AliasCircuit.lookup_sysAdd_sw, psSlot d r hd ζ,
        show ζ ((psW d r hd).sw j) = 0 from hz _, zero_add]
      rfl
    rw [e, psBits_val hR.1]
  rw [decodeS_ket (psIdx d) (psSeed d) (psRaw r) (psTmp r) (psDD d r hd) _ htmp, hseed, hraw, hR.2]
  rfl

end Kets

/-! ### PREPARE and PREPARE† through the garbage -/

section Legs

variable [NeZero N] (thc : THCFactorization N M) (D : CData N M) (d : DataS N M a n)
  (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j)

theorem psFwd {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ F, LowerKraus (prepLegS v false thc D d r hd).compile F ∧
      ∀ η, localIdx r η = 0 → F *ᵥ ket η =
        (liveS thc D d r hd * (d.embedUnitary ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a)))).1) *ᵥ ket η := by
  obtain ⟨L, hL, hLk⟩ := amLoad_kraus v (psW d r hd) (tableS thc D a) (psLk r) (psHd1 d r hd)
  let dec := decodeS (psIdx d) (psSeed d) (psRaw r) (psTmp r) (psDD d r hd)
  refine ⟨_, (lowerKraus_circuit (Var := Var) (amH d)).qSeq (hL.qSeq
    (lowerKraus_circuit (Var := Var) (Circuit.seq dec (tailS d r hd)))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M a)
  let S := selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
    (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a))
  let H := (PrepareImpl.hPre (bP N M) (gP N M a) (gP N M a) le_rfl).eval
  let T := pmTailU N M a
  have hPU : orientedPrep (spatialF thc D a) = T * (S * H) := rfl
  have he : (amH d).eval = (psI d).embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx r ζ = 0 →
      ((Circuit.seq dec (tailS d r hd)).eval.1 * L) *ᵥ ket ζ =
        (liveS thc D d r hd * ((d.embedUnitary (B.embedUnitary T)).1 *
          ((psI d).embedUnitary S).1)) *ᵥ ket ζ := by
    intro ζ hζ
    have hz : ∀ j, ζ (r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
    have hζ' : localIdx r (ζ + psDel thc D d ζ) = 0 :=
      localIdx_eq_zero_of_forall _ _ fun j ↦ by rw [Pi.add_apply, hz, psDel_r thc D d r hd, add_zero]
    simp only [← Matrix.mulVec_mulVec]
    rw [hLk ζ (QC14.localIdx_slice_zero r _ _ _ ζ hζ), seq_mulVec, psDec thc D d r hd ζ hζ,
      psSel thc D d r hd ζ (QC14.localIdx_slice_zero r _ _ _ ζ hζ),
      ← psFlip_add (psW d r hd) (tableS thc D a) ζ _ (psDel_xw thc D d r hd ζ),
      ← PairProgramLR.plPM_ket (amFlip (psW d r hd) (tableS thc D a)) (ζ + psDel thc D d ζ),
      psX_vec (psW d r hd) (tableS thc D a) _ (psTail_av d r hd),
      psTail_ket d r hd _ hζ']
  have hlin := PairProgramLR.plLinK (psI d) r (QRegister.disjoint_iff.2 (fun _ _ ↦ hd _ _))
    _ _ key H η hη
  have hR : (d.embedUnitary (B.embedUnitary (orientedPrep (spatialF thc D a)))).1 =
      (d.embedUnitary (B.embedUnitary T)).1 *
        (((psI d).embedUnitary S).1 * ((psI d).embedUnitary H).1) := by
    rw [hPU, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
      QRegister.embedUnitary_mul, ← QRegister.embedUnitary_compose d B S,
      ← QRegister.embedUnitary_compose d B H]
    rfl
  change (_ * L * (amH d).eval.1) *ᵥ ket η = _
  rw [he, hR]
  simp only [← Matrix.mulVec_mulVec] at hlin ⊢
  exact hlin

theorem psInv {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var) :
    ∃ I, LowerKraus (prepLegS v true thc D d r hd).compile I ∧
      ∀ η, localIdx r η = 0 → (I * liveS thc D d r hd) *ᵥ ket η =
        (d.embedUnitary (star ((blkA (2 * N) (bP N M) (gP N M a)).embedUnitary
          (orientedPrep (spatialF thc D a))))).1 *ᵥ ket η := by
  obtain ⟨U, hU, hUk⟩ := amUnload_kraus v (psW d r hd) (tableS thc D a) (psLk r) (psHd1 d r hd)
  let dec := decodeS (psIdx d) (psSeed d) (psRaw r) (psTmp r) (psDD d r hd)
  refine ⟨_, (lowerKraus_circuit (Var := Var) (Circuit.seq dec (tailS d r hd)).inverse).qSeq
      (hU.qSeq (lowerKraus_circuit (Var := Var) (amH d))), ?_⟩
  intro η hη
  let B := blkA (2 * N) (bP N M) (gP N M a)
  let S := selectPauliUnitary (gP N M a) (bP N M) (2 ^ gP N M a)
    (PrepareImpl.tblOf (bP N M) (gP N M a) (spatialF thc D a))
  let H := (PrepareImpl.hPre (bP N M) (gP N M a) (gP N M a) le_rfl).eval
  let T := pmTailU N M a
  have hPU : orientedPrep (spatialF thc D a) = T * (S * H) := rfl
  have he : (amH d).eval = (psI d).embedUnitary H := Circuit.eval_onRegister _ _
  have key : ∀ ζ, localIdx r ζ = 0 →
      ((amH d).eval.1 * U * dec.inverse.eval.1 * liveS thc D d r hd) *ᵥ ket ζ =
        (((psI d).embedUnitary H).1 * ((psI d).embedUnitary S).1) *ᵥ ket ζ := by
    intro ζ hζ
    have hz : ∀ j, ζ (r j) = 0 := (QC14.localIdx_eq_zero_iff _ _).1 hζ
    have hz' : ∀ j, (ζ + psDel thc D d ζ) (r j) = 0 := fun j ↦ by
      rw [Pi.add_apply, hz, psDel_r thc D d r hd, add_zero]
    have hζ' : localIdx r (ζ + psDel thc D d ζ) = 0 := localIdx_eq_zero_of_forall _ _ hz'
    have hflip : amFlip (psW d r hd) (tableS thc D a) ζ =
        amFlip (psW d r hd) (tableS thc D a) (ζ + psDel thc D d ζ) +
          psDel thc D d (ζ + psDel thc D d ζ) := by
      rw [psDel_add thc D d ζ _ (psDel_seed thc D d ζ),
        ← psFlip_add (psW d r hd) (tableS thc D a) _ _ (psDel_xw thc D d r hd ζ), psZ2]
    simp only [← Matrix.mulVec_mulVec]
    rw [PairProgramLR.plPM_ket, hflip, ← psDec thc D d r hd _ hζ', SelectPauliImpl.inv_mulVec,
      hUk _ (QC14.localIdx_slice_zero r _ _ _ _ hζ') (fun i ↦ by rw [psW_sw]; exact hz' _), he,
      psSel thc D d r hd ζ (QC14.localIdx_slice_zero r _ _ _ ζ hζ)]
  have hlin := PairProgramLR.plLinK d r (QRegister.disjoint_iff.2 hd) _ _ key
    (star (B.embedUnitary T)) η hη
  have hSs : star (B.embedUnitary S) = B.embedUnitary S := by
    rw [← QC14.embedUnitary_star', QC14.star_selectPauliUnitary]
  have hHs : star (B.embedUnitary H) = B.embedUnitary H := by
    rw [← QC14.embedUnitary_star', amHStar]
  have hR : (d.embedUnitary (star (B.embedUnitary (orientedPrep (spatialF thc D a))))).1 =
      ((psI d).embedUnitary H).1 * ((psI d).embedUnitary S).1 *
        (d.embedUnitary (star (B.embedUnitary T))).1 := by
    rw [hPU, QRegister.embedUnitary_mul, QRegister.embedUnitary_mul, star_mul, star_mul, hSs, hHs,
      QRegister.embedUnitary_mul, QRegister.embedUnitary_mul,
      ← QRegister.embedUnitary_compose d B S, ← QRegister.embedUnitary_compose d B H]
    rfl
  have hTinv : ∀ x ∈ (tailS d r hd).inverse.support, psAv (psW d r hd) x := fun x hx ↦
    psTail_av d r hd x (by rwa [Circuit.support_inverse] at hx)
  rw [hR]
  simp only [← Matrix.mulVec_mulVec] at hlin ⊢
  rw [← hlin]
  change (amH d).eval.1 *ᵥ (U *ᵥ ((Circuit.seq (tailS d r hd).inverse dec.inverse).eval.1 *ᵥ
      (liveS thc D d r hd *ᵥ ket η))) = _
  rw [seq_mulVec, psX_vec (psW d r hd) (tableS thc D a) _ hTinv, psTailInv_ket d r hd η hη]

/-! ### The SELECT step through the garbage -/

theorem psSelX {Var : Type} [DecidableEq Var] {P : QProg Var (2 ^ n)} (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hdisj : d.DisjointWires (r.concat c hsc))
    (hsc' : (selSliceS r).DisjointWires c) (S : Unitary (2 ^ (2 * N + bP N M)))
    (h : CatKet d (selSliceS r) c hsc' P ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)) :
    ∃ R, LowerKraus P R ∧ ∀ γ, localIdx (r.concat c hsc) γ = 0 →
      (R * liveS thc D d r hd) *ᵥ catalystKet c γ =
        (liveS thc D d r hd *
          (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1) *ᵥ
            catalystKet c γ := by
  obtain ⟨R, hR, hk⟩ := h
  refine ⟨R, hR, fun γ hγ ↦ ?_⟩
  obtain ⟨hTC, -⟩ := disjoint_cat d r c hsc hdisj
  have hcav : ∀ i, psAv (psW d r hd) (c i) := fun i ↦
    ⟨fun j e ↦ by rw [psW_xw] at e; exact QRegister.disjoint_iff.1 hTC _ i e.symm,
     fun j e ↦ by rw [psW_sw] at e; exact QRegister.disjoint_iff.1 hsc _ i e.symm⟩
  have hz := eq_zero_of_localIdx_eq_zero _ γ hγ
  have hzS : ∀ j, γ (r j) = 0 := fun j ↦ by
    have := hz (Fin.castAdd beth j); rwa [QRegister.concat_apply_left] at this
  have hzC : ∀ j, γ (c j) = 0 := fun j ↦ by
    have := hz (Fin.natAdd (scratchS N M a beth) j); rwa [QRegister.concat_apply_right] at this
  have hav : ∀ i, psAv (psW d r hd) (((selSliceS r).concat c hsc') i) := by
    intro i
    induction i using Fin.addCases with
    | left j =>
      rw [QRegister.concat_apply_left]
      have := j.isLt
      exact psAv_r d r hd (coreWorkS N M a + wordBitsS N M a + j.val)
        (by unfold scratchS; omega) (Or.inr (by omega))
    | right j =>
      rw [QRegister.concat_apply_right]
      exact hcav j
  have hcl : localIdx ((selSliceS r).concat c hsc') (amFlip (psW d r hd) (tableS thc D a) γ) = 0 := by
    rw [psFlip_loc _ _ _ hav]
    refine localIdx_eq_zero_of_forall _ _ fun i ↦ ?_
    induction i using Fin.addCases with
    | left j => rw [QRegister.concat_apply_left]; exact hzS _
    | right j => rw [QRegister.concat_apply_right]; exact hzC j
  have hdav : ∀ i, psAv (psW d r hd) ((d.compose (blkS (2 * N) (bP N M) (gP N M a))) i) :=
    fun i ↦ psAv_d d r hd (0 + i.val) (by have := i.isLt; omega)
  have hcomm : (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1 *
      liveS thc D d r hd = liveS thc D d r hd *
        (d.embedUnitary ((blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S)).1 := by
    rw [← QRegister.embedUnitary_compose]
    exact psX_comm _ _ _ hdav S
  rw [← hcomm]
  simp only [← Matrix.mulVec_mulVec]
  rw [psX_cat _ _ c hcav, hk _ hcl]

end Legs

-- CHECK: exact forward and valid-image inverse contracts; no equality of prepared columns suffices.
theorem prepLegS_kraus {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] [NeZero N]
    (v : Var) (thc : THCFactorization N M) (D : CData N M) (d : DataS N M a n)
    (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    let A := (blkA (2*N) (bP N M) (gP N M a)).embedUnitary (orientedPrep (spatialF thc D a))
    let X := liveS thc D d r hd
    ∃ F I, LowerKraus (prepLegS v false thc D d r hd).compile F ∧
      LowerKraus (prepLegS v true thc D d r hd).compile I ∧
      ∀ β, localIdx r β = 0 →
        (F *ᵥ ket β = (X * (d.embedUnitary A).1) *ᵥ ket β) ∧
        ((I * X) *ᵥ ket β = (d.embedUnitary (star A)).1 *ᵥ ket β) := by
  intro A X
  obtain ⟨F, hF, hkF⟩ := psFwd thc D d r hd v
  obtain ⟨I, hI, hkI⟩ := psInv thc D d r hd v
  exact ⟨F, I, hF, hI, fun β hβ ↦ ⟨hkF β hβ, hkI β hβ⟩⟩

noncomputable def pairProgramS {Var : Type} [NeZero N] (v : Var) (beth : ℕ)
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkS N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) : DynamicCircuit Var n :=
  let dr := fun i j ↦ (disj_of_concat_left hd).ne i j
  let sep := selDisjS d r c hsc hd
  .seq (prepLegS v false thc D d r dr)
    (.seq (pairSelProgramR v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
        (selSliceS r) c sep.1 sep.2)
      (prepLegS v true thc D d r dr))

-- CHECK: replaces pair_catKetLR at the assembly boundary.
theorem pair_catKetS {Var : Type} [DecidableEq Var] [NeZero (2 ^ n)] (v : Var)
    (beth : ℕ) (hb : 2 ≤ beth) [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (hbI : 1 ≤ bIC N M) (d : DataS N M a n) (r : WorkS N M a beth n)
    (c : QRegister beth n) (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    ∃ S : Unitary (2 ^ (2*N + bP N M)), S.1 = pairSelOp D beth ∧
      CatKet d r c hsc (pairProgramS v beth thc D a hbI d r c hsc hd).compile
        (lcuQ N (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) S) := by
  have hdR : ∀ i j, d i ≠ r j := fun i j ↦ (disj_of_concat_left hd).ne i j
  obtain ⟨hsc', hdisj'⟩ := selDisjS d r c hsc hd
  obtain ⟨S, hSval, hSel⟩ := pairSelR_catKet v beth hb D hbI
    (d.compose (blkS (2 * N) (bP N M) (gP N M a))) (selSliceS r) c hsc' hdisj'
  obtain ⟨RS, hRS, hkS⟩ := psSelX thc D d r hdR c hsc hd hsc' S (CatKet.compose _ hSel)
  obtain ⟨RP, RI, hRP, hRI, hk⟩ := prepLegS_kraus v thc D d r hdR
  refine ⟨S, hSval, ?_⟩
  unfold lcuQ CatKet
  simp only [pairProgramS, DynamicCircuit.compile_seq]
  refine ⟨_, hRP.qSeq (hRS.qSeq hRI), fun β hβ ↦ ?_⟩
  let A := (blkA (2 * N) (bP N M) (gP N M a)).embedUnitary (orientedPrep (spatialF thc D a))
  let Sb := (blkS (2 * N) (bP N M) (gP N M a)).embedUnitary S
  have hm : ∀ {k : ℕ} (U V : Unitary k), (U * V).1 = U.1 * V.1 := fun _ _ ↦ rfl
  have hP := PairProgramLR.plCat r c hsc _ _ (fun η hη ↦ (hk η hη).1) β hβ
  have hS := PairProgramLR.plLin d r c hsc hd _ _ hkS A β hβ
  have hI := PairProgramLR.plLin d r c hsc hd _ _
    (fun γ hγ ↦ PairProgramLR.plCat r c hsc _ _ (fun η hη ↦ (hk η hη).2) γ hγ) (Sb * A) β hβ
  simp only [QRegister.embedUnitary_mul, hm, ← Matrix.mulVec_mulVec] at hP hS hI ⊢
  rw [hP, hS, hI]

section Count

open QC14.AliasCircuit QC14.LookupKraus TableLookupSteps SelectSwapImpl Mbl2Impl

theorem psFwd_count {Var : Type} [NeZero N] (v : Var) (thc : THCFactorization N M) (D : CData N M)
    (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    (prepLegS v false thc D d r hd).count PrimitiveGate.TOFF = 0 ∧
      (prepLegS v false thc D d r hd).count PrimitiveGate.T ≤
        mbl2T (slotBitsS N M) (wordBitsS N M a) (lkSplit (slotBitsS N M) (wordBitsS N M a))
          (slotBitsS N M / 2) + decodeTS N M a + 8 * bIC N M := by
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  obtain ⟨hLO, hLT⟩ : (amLoad v (psW d r hd) (tableS thc D a) (psLk r) : DynamicCircuit Var n).count
        PrimitiveGate.TOFF = 0 ∧
      (amLoad v (psW d r hd) (tableS thc D a) (psLk r) : DynamicCircuit Var n).count
        PrimitiveGate.T ≤ mbl2T (slotBitsS N M) (wordBitsS N M a)
          (lkSplit (slotBitsS N M) (wordBitsS N M a)) (slotBitsS N M / 2) :=
    lkMbl2Prog_count v (amParams (slotBitsS N M) (wordBitsS N M a))
      (lkSplit (slotBitsS N M) _) (slotBitsS N M / 2)
      (by change lkSplit (slotBitsS N M) _ ≤ slotBitsS N M; unfold lkSplit; omega)
      (by change slotBitsS N M / 2 ≤ slotBitsS N M; omega)
      (amTable (tableS thc D a)) (amReg (psW d r hd)) (psLk r) le_rfl
  obtain ⟨hDO, hDT⟩ := decodeS_count (psIdx d) (psSeed d) (psRaw r) (psTmp r) (psDD d r hd)
  obtain ⟨hTO, hTT⟩ := pmTail_count d (psAnc r) (fun _ _ ↦ hd _ _)
  simp only [prepLegS, partsS, tailS, Bool.false_eq_true, ↓reduceIte, DynamicCircuit.count, amH,
    Circuit.count_onRegister, Circuit.count_seq]
  constructor <;> omega

theorem psInv_count {Var : Type} [NeZero N] (v : Var) (thc : THCFactorization N M) (D : CData N M)
    (d : DataS N M a n) (r : WorkS N M a beth n) (hd : ∀ i j, d i ≠ r j) :
    (prepLegS v true thc D d r hd).count PrimitiveGate.TOFF = 0 ∧
      (prepLegS v true thc D d r hd).count PrimitiveGate.T ≤
        ssT (slotBitsS N M) 1 (slotBitsS N M / 2) + decodeTS N M a + 8 * bIC N M := by
  have hT := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.T (by simp)
  have hO := PrepareImpl.count_hPre (bP N M) (gP N M a) (gP N M a) le_rfl PrimitiveGate.TOFF
    (by simp)
  obtain ⟨hUO, hUT⟩ : (amUnload v (psW d r hd) (tableS thc D a) (psLk r) :
        DynamicCircuit Var n).count PrimitiveGate.TOFF = 0 ∧
      (amUnload v (psW d r hd) (tableS thc D a) (psLk r) : DynamicCircuit Var n).count
        PrimitiveGate.T ≤ ssT (slotBitsS N M) 1 (slotBitsS N M / 2) :=
    lkMbuProg_count v (amParams (slotBitsS N M) (wordBitsS N M a)) (slotBitsS N M / 2)
      (by change slotBitsS N M / 2 ≤ slotBitsS N M; omega)
      (amTable (tableS thc D a)) (amReg (psW d r hd)) (psLk r)
      (amUnloadWork_le (slotBitsS N M) (wordBitsS N M a))
  obtain ⟨hDO, hDT⟩ := decodeS_count (psIdx d) (psSeed d) (psRaw r) (psTmp r) (psDD d r hd)
  obtain ⟨hTO, hTT⟩ := pmTail_count d (psAnc r) (fun _ _ ↦ hd _ _)
  simp only [prepLegS, partsS, tailS, ↓reduceIte, DynamicCircuit.count, amH,
    Circuit.count_onRegister, Circuit.count_seq,
    Circuit.count_inverse_of_ne PrimitiveGate.T (by simp) (by simp),
    Circuit.count_inverse_of_ne PrimitiveGate.TOFF (by simp) (by simp)]
  constructor <;> omega

end Count

theorem pair_countS {Var : Type} (v : Var) (beth : ℕ) [NeZero N]
    (thc : THCFactorization N M) (D : CData N M) (a : ℕ) (hbI : 1 ≤ bIC N M)
    (d : DataS N M a n) (r : WorkS N M a beth n) (c : QRegister beth n)
    (hsc : r.DisjointWires c) (hd : d.DisjointWires (r.concat c hsc)) :
    let P := pairProgramS v beth thc D a hbI d r c hsc hd
    P.count PrimitiveGate.TOFF = 0 ∧ P.count PrimitiveGate.T ≤ pairTS N M a beth := by
  have hp := psFwd_count v thc D d r (fun i j ↦ (disj_of_concat_left hd).ne i j)
  have hi := psInv_count v thc D d r (fun i j ↦ (disj_of_concat_left hd).ne i j)
  have hs := pairSelR_count v beth D hbI (d.compose (blkS (2*N) (bP N M) (gP N M a)))
    (selSliceS r) c (selDisjS d r c hsc hd).1 (selDisjS d r c hsc hd).2
  simp only [pairProgramS, DynamicCircuit.count, pairTS, aliasTS]
  constructor <;> omega

end QC14.PairProgramS
