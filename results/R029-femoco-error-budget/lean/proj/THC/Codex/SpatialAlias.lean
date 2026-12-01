/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
The oriented column calculation below adapts THC.PairPrep.
-/
module

public import THC.PairPrep
public import Mathlib.Data.Finset.Sort
import all THC.PairPrep
import Mathlib.Order.Interval.Finset.Fin

/-! P4.4b. One spatial alias table and two spin bits.
The proposed interface is `card_spatialF`, with its block consequence `spatial_block`.
All proofs in this worker file await cluster elaboration. -/

@[expose] public section

namespace QC14.SpatialAlias

open QuantumComputation QuantumComputation.Specs QC14.WeightsC QC14.PairBlock Finset
open QC14.PairPrep
open Matrix Operator
open scoped Matrix

abbrev Label (N M : ℕ) := Fin N ⊕ {p : Fin M × Fin M // p.1 ≤ p.2}

def byLabel {N M : ℕ} {V : Type*} (one : Fin N → V) (two : Fin M → Fin M → V) :
    Label N M → V :=
  Sum.elim one (fun p => two p.val.1 p.val.2)

private theorem sum_labels {N M : ℕ} (one : Fin N → ℕ) (two : Fin M → Fin M → ℕ) :
    ∑ l, byLabel one two l =
      (∑ i, one i) + ∑ i, ∑ j, if i ≤ j then two i j else 0 := by
  classical
  rw [Fintype.sum_sum_type]
  congr 1
  let S := univ.filter (fun p : Fin M × Fin M => p.1 ≤ p.2)
  have hs : ∀ p : Fin M × Fin M, p ∈ S ↔ p.1 ≤ p.2 := by simp [S]
  change (∑ p : {p : Fin M × Fin M // p.1 ≤ p.2}, two p.val.1 p.val.2) = _
  rw [← Finset.sum_subtype S hs (fun p => two p.1 p.2)]
  unfold S
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem card_label (N M : ℕ) : Fintype.card (Label N M) = dC N M := by
  classical
  have hcard : Fintype.card (Label N M) =
      ∑ l : Label N M, byLabel (fun _ => 1) (fun _ _ => 1) l := by
    have hc : ∀ l : Label N M, byLabel (fun _ => (1 : ℕ)) (fun _ _ => 1) l = 1 := by
      rintro (i | p) <;> rfl
    simp [hc]
  have hcol (j : Fin M) : (∑ i : Fin M, if i ≤ j then 1 else 0 : ℕ) = j.val + 1 := by
    have he : (univ.filter (fun i : Fin M => i ≤ j)) = Iic j := by ext i; simp
    rw [← Finset.card_filter, he, Fin.card_Iic]
  have htri : (∑ j : Fin M, (j.val + 1)) = M * (M + 1) / 2 := by
    calc
      _ = ∑ j ∈ range M, (j + 1) := (Finset.sum_range (fun j => j + 1)).symm
      _ = ∑ j ∈ range (M + 1), j := by rw [Finset.sum_range_succ'] <;> simp
      _ = _ := by rw [Finset.sum_range_id] <;> simp [Nat.mul_comm]
  rw [hcard, sum_labels]
  conv_lhs => rhs; rw [Finset.sum_comm]
  simp only [hcol, htri] <;> simp [dC]

/-- Sort first by the one-body index, then by the larger and smaller pair indices.
Restricting this order to the upper triangle puts the valid descriptors in consecutive slots. -/
def address (N M : ℕ) : Label N M ≃ Fin (dC N M) :=
  let pairKey : {p : Fin M × Fin M // p.1 ≤ p.2} ↪ Fin (M * M) :=
    (Function.Embedding.subtype _).trans
      ((Equiv.prodComm (Fin M) (Fin M)).trans finProdFinEquiv).toEmbedding
  let key : Label N M ↪ Fin (N + M * M) :=
    ((Function.Embedding.refl (Fin N)).sumMap pairKey).trans finSumFinEquiv.toEmbedding
  letI : LinearOrder (Label N M) := LinearOrder.lift' key key.injective
  (Fintype.orderIsoFinOfCardEq (Label N M) (card_label N M)).toEquiv.symm

def mass {N M : ℕ} (D : CData N M) : Label N M → ℕ := byLabel D.j1 D.j2

def tableMass {N M : ℕ} (D : CData N M) (i : ℕ) : ℕ :=
  if hi : i < dC N M then mass D ((address N M).symm ⟨i, hi⟩) else 0

private theorem total_tableMass {N M a b : ℕ} {lam : ℝ} {thc : THCFactorization N M}
    {D : CData N M} (hD : CFacts thc a b lam D) (hp : 0 < lamRepC thc D.t) :
    ∑ i ∈ range (dC N M), tableMass D i = dC N M * 2 ^ a := by
  have hsplit (i j : Fin M) :
      (if i ≤ j then D.j2 i j else 0) =
        (if i < j then D.j2 i j else 0) + (if i = j then D.j2 i i else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h.le, h, h.ne]
    · simp
    · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']
  calc
    _ = ∑ i : Fin (dC N M), mass D ((address N M).symm i) := by
      rw [Finset.sum_range]; exact Finset.sum_congr rfl fun i _ => dif_pos i.isLt
    _ = ∑ l, mass D l := Equiv.sum_comp (address N M).symm (mass D)
    _ = _ := by
      rw [mass, sum_labels]
      simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, mem_univ, if_true]
      rw [← add_assoc]
      exact sum_j_eq_dC hD hp

abbrev halfWidth (N M a : ℕ) := gC N M a - 2
abbrev slots (N M : ℕ) := 2 ^ Nat.clog 2 (dC N M)

private theorem width_eq (N M a : ℕ) : halfWidth N M a + 2 = gC N M a := by
  have h : idxC N M + 1 ≤ gC N M a := le_max_left _ _
  unfold idxC at h
  unfold halfWidth
  omega

private theorem rectangle_fits {N M a : ℕ} (hd : 0 < dC N M) :
    slots N M * 2 ^ a ≤ 2 ^ halfWidth N M a := by
  have hrect : dC N M * 2 ^ a ≤ 2 ^ halfWidth N M a := by
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)
    calc
      4 * (dC N M * 2 ^ a) = 4 * dC N M * 2 ^ a := (Nat.mul_assoc _ _ _).symm
      _ ≤ 2 ^ gC N M a := four_d_le_pow_gC N M a
      _ = 4 * 2 ^ halfWidth N M a := by
        rw [← width_eq N M a, pow_add]
        exact Nat.mul_comm _ _
  have hk : 2 ^ a ≤ dC N M * 2 ^ a :=
    calc 2 ^ a = 1 * 2 ^ a := (one_mul _).symm
      _ ≤ dC N M * 2 ^ a := Nat.mul_le_mul_right (2 ^ a) (show 1 ≤ dC N M from hd)
  have ha : a ≤ halfWidth N M a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 (hk.trans hrect)
  have he : 2 ^ (halfWidth N M a - a) * 2 ^ a = 2 ^ halfWidth N M a := by
    rw [← pow_add, Nat.sub_add_cancel ha]
  rw [← he] at hrect ⊢
  have hd' := Nat.le_of_mul_le_mul_right hrect (Nat.two_pow_pos a)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 hd'))

def labelAt (N M i : ℕ) : Option (Label N M) :=
  if hi : i < dC N M then some ((address N M).symm ⟨i, hi⟩) else none

private theorem labelAt_eq {N M : ℕ} (i : ℕ) (l : Label N M) :
    labelAt N M i = some l ↔ i = ((address N M) l).val := by
  by_cases hi : i < dC N M
  · simp only [labelAt, dif_pos hi, Option.some.injEq]
    constructor
    · intro he
      simpa using congrArg (fun k => ((address N M) k).val) he
    · intro he
      exact (address N M).symm_apply_eq.mpr (Fin.ext he)
  · have hn : i ≠ ((address N M) l).val := by have := ((address N M) l).isLt; omega
    simp [labelAt, hi, hn]

/-- The low address bits choose one spatial record. Excess ticket bits and unused addresses pad. -/
noncomputable def tag {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (a : ℕ)
    (r : Fin (2 ^ halfWidth N M a)) : Option (Label N M) :=
  let i := r.val % slots N M
  let t := r.val / slots N M
  if 0 < lamRepC thc D.t ∧ i < dC N M ∧ t < 2 ^ a then
    labelAt N M (AliasPort.aliasOut (2 ^ a) (dC N M) (tableMass D) i t)
  else none

theorem spatial_table_bounds {N M a b : ℕ} {lam : ℝ} {thc : THCFactorization N M}
    {D : CData N M} (hD : CFacts thc a b lam D) (hp : 0 < lamRepC thc D.t)
    (i : Fin (dC N M)) :
    let entry := AliasPort.aliasTable (2 ^ a) (dC N M) (tableMass D) i.val
    entry.1 < 2 ^ a ∧ entry.2 < dC N M :=
  AliasPort.aliasTable_lt _ _ _ (Nat.two_pow_pos _) (total_tableMass hD hp) i.val i.isLt

private theorem card_rectangle {P d K Q : ℕ} (hP : 0 < P) (hd : d ≤ P) (hQ : P * K ≤ Q)
    (win : ℕ → ℕ → Prop) [DecidableRel win] :
    (univ.filter fun r : Fin Q => r.val % P < d ∧ r.val / P < K ∧ win (r.val % P) (r.val / P)).card =
      ((range d ×ˢ range K).filter fun p => win p.1 p.2).card := by
  refine Finset.card_bij (fun r _ => (r.val % P, r.val / P)) ?_ ?_ ?_
  · intro r hr
    obtain ⟨_, hi, ht, hw⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hi, mem_range.mpr ht⟩, hw⟩
  · intro r _ r' _ h
    rw [Prod.mk.injEq] at h
    apply Fin.ext
    rw [← Nat.mod_add_div r.val P, ← Nat.mod_add_div r'.val P, h.1, h.2]
  · intro p hp
    rw [mem_filter, mem_product, mem_range, mem_range] at hp
    have hi := lt_of_lt_of_le hp.1.1 hd
    have hb : p.1 + P * p.2 < Q := calc
      _ < P + P * p.2 := by omega
      _ = P * (p.2 + 1) := by ring
      _ ≤ P * K := Nat.mul_le_mul_left _ hp.1.2
      _ ≤ Q := hQ
    refine ⟨⟨p.1 + P * p.2, hb⟩, ?_, ?_⟩
    · apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hP,
        Nat.div_eq_of_lt hi, zero_add] using (show p.1 < d ∧ p.2 < K ∧ win p.1 p.2 from
          ⟨hp.1.1, hp.1.2, hp.2⟩)
    · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ hP,
        Nat.div_eq_of_lt hi, zero_add]

theorem card_tag {N M a b : ℕ} {lam : ℝ} {thc : THCFactorization N M} {D : CData N M}
    (hD : CFacts thc a b lam D) (l : Label N M) :
    (univ.filter fun r => tag thc D a r = some l).card = mass D l := by
  classical
  by_cases hp : 0 < lamRepC thc D.t
  · let K := 2 ^ a
    let j := ((address N M) l).val
    let win := fun i t => AliasPort.aliasOut K (dC N M) (tableMass D) i t = j
    have hiff (r : Fin (2 ^ halfWidth N M a)) :
        tag thc D a r = some l ↔ r.val % slots N M < dC N M ∧ r.val / slots N M < K ∧
          win (r.val % slots N M) (r.val / slots N M) := by
      by_cases hi : r.val % slots N M < dC N M
      · by_cases ht : r.val / slots N M < 2 ^ a
        · simp [tag, hp, hi, ht, K, j, win, labelAt_eq]
        · simp [tag, hp, hi, ht, K]
      · simp [tag, hp, hi]
    simp only [hiff]
    rw [card_rectangle (Nat.two_pow_pos _) (Nat.le_pow_clog (by decide : 1 < 2) _)
      (rectangle_fits (a := a) (dC_pos_of_lamRepC_pos thc D.t hp)) win]
    have hc := AliasPort.aliasOut_card K (dC N M) (tableMass D) (Nat.two_pow_pos _)
      (total_tableMass hD hp) j ((address N M) l).isLt
    exact hc.trans (by simp [tableMass, j, dif_pos ((address N M) l).isLt])
  · have hzero := le_antisymm (not_lt.mp hp) (lamRepC_nonneg thc D.t)
    obtain ⟨h1, h2⟩ := hD.2.2.2.2.2.2 hzero
    rcases l with i | p <;> simp [tag, hp, mass, byLabel, h1, h2]

/-- Evaluate a row-pair observable on a two-body descriptor and two spin bits. -/
noncomputable def twoValue {N M : ℕ} {V : Type*} (thc : THCFactorization N M)
    (G : ℕ → ℕ → Bool → V) (i j : Fin M) (s t : Fin 2) : V :=
  let A := 2 * N + 2 * i.val
  let z := decide (thc.zeta i j < 0)
  if i = j then
    if s = t then G (rowI N M) (rowI N M) false else G A (A + 1) z
  else G (2 * N + (2 * i.val + s.val)) (2 * N + (2 * j.val + t.val)) z

noncomputable def readRows {N M : ℕ} {V : Type*} (thc : THCFactorization N M) (D : CData N M)
    (G : ℕ → ℕ → Bool → V) (l : Option (Label N M)) (s t : Fin 2) : V :=
  match l with
  | none => G (rowI N M) (rowI N M) false
  | some (.inl i) => G (2 * i.val + s.val) (rowI N M) (decide (0 ≤ D.t i))
  | some (.inr p) => twoValue thc G p.val.1 p.val.2 s t

/-- Total extension for use as the natural-row test in `pairW_sum_decomp`. -/
def pack (N M A B : ℕ) (z : Bool) : Fin (2 ^ idxC N M) :=
  encC ⟨A % 2 ^ bIC N M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    ⟨B % 2 ^ bIC N M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ z

private theorem pack_fin {N M : ℕ} (A B : Fin (2 ^ bIC N M)) (z : Bool) :
    pack N M A.val B.val z = encC A B z := by
  unfold pack
  have ha : (⟨A.val % 2 ^ bIC N M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ bIC N M)) = A :=
    Fin.ext (Nat.mod_eq_of_lt A.isLt)
  have hb : (⟨B.val % 2 ^ bIC N M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩ : Fin (2 ^ bIC N M)) = B :=
    Fin.ext (Nat.mod_eq_of_lt B.isLt)
  rw [ha, hb]

/-- Flatten (spatial seed, spin 1, spin 2) by ordinary binary place values. -/
def seedEquiv (N M a : ℕ) :
    Fin (2 ^ halfWidth N M a) × (Fin 2 × Fin 2) ≃ Fin (2 ^ gP N M a) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by
      calc
        2 ^ halfWidth N M a * (2 * 2) = 2 ^ (halfWidth N M a + 2) := (pow_add 2 _ 2).symm
        _ = 2 ^ gP N M a := by rw [width_eq, gP_eq])))

noncomputable def spatialF {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (a : ℕ)
    (w : Fin (2 ^ gP N M a)) : Fin (2 ^ bP N M) :=
  let p := (seedEquiv N M a).symm w
  encP (readRows thc D (pack N M) (tag thc D a p.1) p.2.1 p.2.2) false

theorem spatialF_clear {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (a : ℕ)
    (w : Fin (2 ^ gP N M a)) : oP (spatialF thc D a w) = false :=
  oP_encP _ false

private theorem sum_over_fibres {S L V : Type*} [AddCommMonoid V] [Fintype S] [Fintype L] [DecidableEq L]
    (F : S → L) (K : L → V) :
    ∑ w, K (F w) = ∑ y, (univ.filter fun w => F w = y).card • K y := by
  simpa only [Finset.sum_const] using (Finset.sum_fiberwise' univ F K).symm

private def spinRow {M : ℕ} (i : Fin M) (s : Fin 2) : Fin (2 * M) :=
  ⟨2 * i.val + s.val, by have := i.isLt; have := s.isLt; omega⟩

private theorem spin_grid (M : ℕ) (f : Fin (2 * M) → Fin (2 * M) → ℕ) :
    ∑ a, ∑ b, f a b =
      ∑ i : Fin M, ∑ j : Fin M, ∑ s : Fin 2, ∑ t : Fin 2, f (spinRow i s) (spinRow j t) := by
  rw [sum_sum_fin_two_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Fin.sum_univ_two, spinRow, Fin.val_zero, Fin.val_one, Nat.add_zero] <;> omega

private noncomputable def orderedTerm {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (G : ℕ → ℕ → Bool → ℕ) (a b : Fin (2 * M)) : ℕ :=
  if a.val < b.val then twoWt D a b * G (2 * N + a.val) (2 * N + b.val) (twoZ thc a b)
  else 0

private theorem term_at_spin {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (G : ℕ → ℕ → Bool → ℕ) (i j : Fin M) (s t : Fin 2) :
    orderedTerm thc D G (spinRow i s) (spinRow j t) =
      (if i < j then D.j2 i j else 2 * D.j2 i i) *
      (if i < j ∨ i = j ∧ s < t then
        G (2 * N + (2 * i.val + s.val)) (2 * N + (2 * j.val + t.val)) (decide (thc.zeta i j < 0))
       else 0) := by
  have half (k : Fin M) (u : Fin 2) : (spinRow k u).val / 2 = k.val := by
    change (2 * k.val + u.val) / 2 = k.val
    have := u.isLt
    omega
  have pick (k : Fin M) (u : Fin 2) :
      (⟨(spinRow k u).val / 2, by have := (spinRow k u).isLt; omega⟩ : Fin M) = k :=
    Fin.ext (half k u)
  have hlt : (spinRow i s).val < (spinRow j t).val ↔ i < j ∨ i = j ∧ s < t := by
    change 2 * i.val + s.val < 2 * j.val + t.val ↔ i.val < j.val ∨ i = j ∧ s.val < t.val
    rw [← Fin.val_inj]
    have := s.isLt
    have := t.isLt
    omega
  unfold orderedTerm twoWt twoZ
  simp only [pick, half, hlt]
  by_cases h : i < j ∨ i = j ∧ s < t
  · simp only [if_pos h] <;> rfl
  · simp [h]

private theorem spin_pair {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (G : ℕ → ℕ → Bool → ℕ) (hG : G (rowI N M) (rowI N M) false = 0) (i j : Fin M) :
    (if i ≤ j then D.j2 i j * ∑ s : Fin 2, ∑ t : Fin 2, twoValue thc G i j s t else 0) =
      ∑ s : Fin 2, ∑ t : Fin 2, orderedTerm thc D G (spinRow i s) (spinRow j t) := by
  simp only [term_at_spin]
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.le, h.ne, twoValue] <;> ring
  · have h01 : (0 : Fin 2) < 1 := by decide
    simp [Fin.sum_univ_two, twoValue, hG, Nat.add_assoc, h01, not_lt.mpr h01.le] <;> ring
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

private theorem flat_observable {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (f : Fin (2 ^ idxC N M) → ℕ) :
    ∑ y, flatW thc D a y * f y =
      ∑ A : Fin (2 ^ bIC N M), ∑ B : Fin (2 ^ bIC N M), ∑ z : Bool,
        pairW thc D a A.val B.val z • f (pack N M A.val B.val z) := by
  rw [sum_idx_eq (fun y => flatW thc D a y * f y)]
  simp only [flatW, idxA_encC, idxB_encC, idxZ_encC, pack_fin, Nat.nsmul_eq_mul]

private theorem centered_weights {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (a : ℕ) (f : Fin (2 ^ idxC N M) → ℕ) (hf : f (pack N M (rowI N M) (rowI N M) false) = 0) :
    ∑ l : Label N M, mass D l * ∑ s : Fin 2, ∑ t : Fin 2,
        readRows thc D (fun A B z => f (pack N M A B z)) (some l) s t =
      ∑ y, flatW thc D a y * f y := by
  let G := fun A B z => f (pack N M A B z)
  let one := fun i : Fin N => D.j1 i * ∑ s : Fin 2, ∑ _t : Fin 2,
    G (2 * i.val + s.val) (rowI N M) (decide (0 ≤ D.t i))
  let two := fun i j : Fin M => D.j2 i j * ∑ s : Fin 2, ∑ t : Fin 2, twoValue thc G i j s t
  have hcase (l : Label N M) :
      mass D l * (∑ s : Fin 2, ∑ t : Fin 2, readRows thc D G (some l) s t) = byLabel one two l := by
    rcases l with i | p <;> rfl
  change (∑ l, mass D l * (∑ s : Fin 2, ∑ t : Fin 2, readRows thc D G (some l) s t)) = _
  simp only [hcase]
  rw [sum_labels, flat_observable, pairW_sum_decomp thc D a G]
  simp only [Nat.nsmul_eq_mul, show G (rowI N M) (rowI N M) false = 0 from hf, mul_zero, add_zero]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    simp [one, Fin.sum_univ_two] <;> ring
  · change (∑ i, ∑ j, if i ≤ j then two i j else 0) = ∑ u, ∑ v, orderedTerm thc D G u v
    rw [spin_grid M (orderedTerm thc D G)]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => spin_pair thc D G hf i j

private theorem read_map {N M : ℕ} (thc : THCFactorization N M) (D : CData N M)
    (f : Fin (2 ^ idxC N M) → ℕ) (l : Option (Label N M)) (s t : Fin 2) :
    f (readRows thc D (pack N M) l s t) =
      readRows thc D (fun A B z => f (pack N M A B z)) l s t := by
  rcases l with _ | (i | p)
  · rfl
  · rfl
  · simp only [readRows, twoValue]; split_ifs <;> rfl

private theorem centered_seed {N M a b : ℕ} {lam : ℝ} {thc : THCFactorization N M}
    {D : CData N M} (hD : CFacts thc a b lam D) (f : Fin (2 ^ idxC N M) → ℕ)
    (hf : f (pack N M (rowI N M) (rowI N M) false) = 0) :
    ∑ w, f (loP (spatialF thc D a w)) = ∑ y, flatW thc D a y * f y := by
  let G := fun A B z => f (pack N M A B z)
  let k := fun l : Option (Label N M) =>
    ∑ s : Fin 2, ∑ t : Fin 2, readRows thc D G l s t
  have hk : k none = 0 := by simp [k, readRows, G, hf]
  calc
    _ = ∑ r, k (tag thc D a r) := by
      rw [← Equiv.sum_comp (seedEquiv N M a) (fun w => f (loP (spatialF thc D a w)))]
      simp only [spatialF, Equiv.symm_apply_apply, loP_encP, Fintype.sum_prod_type, read_map] <;> rfl
    _ = ∑ l : Label N M, mass D l * k (some l) := by
      rw [sum_over_fibres (tag thc D a) k, Fintype.sum_option]
      simp only [Nat.nsmul_eq_mul, hk, mul_zero, zero_add, card_tag hD]
    _ = _ := centered_weights thc D a f hf

/-- PROPOSED P4.4b fibre statement. The table in this particular loader ranges over spatial
descriptors and its keep threshold fits in `a` bits whenever a record is used. -/
theorem card_spatialF {N M a b : ℕ} {lam : ℝ} {thc : THCFactorization N M}
    {D : CData N M} (hD : CFacts thc a b lam D) (y : Fin (2 ^ idxC N M)) :
    (univ.filter fun w => spatialF thc D a w = encP y false).card = flatW thc D a y := by
  classical
  let F := fun w : Fin (2 ^ gP N M a) => loP (spatialF thc D a w)
  let n := fun z : Fin (2 ^ idxC N M) => (univ.filter fun w => F w = z).card
  let pad := pack N M (rowI N M) (rowI N M) false
  have hoff (z : Fin (2 ^ idxC N M)) (hz : z ≠ pad) : n z = flatW thc D a z := by
    have he := centered_seed hD (fun k => if k = z then 1 else 0) (if_neg hz.symm)
    simpa only [n, F, Finset.card_filter, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      mem_univ, if_true] using he
  have hall : n y = flatW thc D a y := by
    by_cases hy : y = pad
    · have hs : ∑ z, n z = ∑ z, flatW thc D a z := by
        have h := sum_over_fibres F (fun _ => (1 : ℕ))
        simpa [n, Nat.nsmul_eq_mul, sum_flatW hD, gP_eq] using h.symm
      rw [← Finset.sum_erase_add _ n (mem_univ y), ← Finset.sum_erase_add _ (flatW thc D a)
        (mem_univ y)] at hs
      have ht : ∑ z ∈ univ.erase y, n z = ∑ z ∈ univ.erase y, flatW thc D a z :=
        Finset.sum_congr rfl fun z hz => hoff z (fun e => (mem_erase.mp hz).1 (e.trans hy.symm))
      omega
    · exact hoff y hy
  have he (w : Fin (2 ^ gP N M a)) : spatialF thc D a w = encP y false ↔ F w = y := by
    constructor
    · intro e
      change loP (spatialF thc D a w) = y
      rw [e, loP_encP]
    · intro e
      calc
        spatialF thc D a w = encP (F w) false := by
          simpa only [F, spatialF_clear] using (encP_loP (spatialF thc D a w)).symm
        _ = encP y false := congrArg (fun u => encP u false) e
  simpa only [he] using (show (univ.filter fun w => F w = y).card = flatW thc D a y from hall)

/- The column argument below generalizes PairPrep.pairPrep_vec and PairPrep.pairPrepU_col
to a loader with an initially clear orientation bit. Its gate lemmas are imported unchanged. -/
open PrepareImpl SelectPauliImpl SelectPauliSteps

noncomputable def orientedPrep {N M g : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ bP N M)) :
    Unitary (2 ^ (bP N M + g)) :=
  permutationUnitary (cswapPerm N M g) * hO N M g * prepU (bP N M) g F

private theorem oriented_vec {N M g : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ bP N M))
    (hF : ∀ w, F w = encP (loP (F w)) false) :
    (orientedPrep F).1 *ᵥ basisState 0 =
      ((Real.sqrt (1 / 2) : ℂ) ^ (g + 1)) •
        ∑ σ, (basisState (prepareDataEquiv (bP N M) g
                (encP (loP (F σ)) false, σ)) +
              basisState (prepareDataEquiv (bP N M) g
                (encP (swapAB (loP (F σ))) true, σ))) := by
  have h1 : (orientedPrep F).1 *ᵥ basisState 0 =
      (permutationUnitary (cswapPerm N M g)).1 *ᵥ
        ((hO N M g).1 *ᵥ
          ((prepU (bP N M) g F).1 *ᵥ basisState 0)) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; rfl
  have hstep : ∀ σ : Fin (2 ^ g),
      (hO N M g).1 *ᵥ
        basisState (prepareDataEquiv (bP N M) g (F σ, σ)) =
      (Real.sqrt (1 / 2) : ℂ) •
        (basisState (prepareDataEquiv (bP N M) g
            (encP (loP (F σ)) false, σ)) +
          basisState (prepareDataEquiv (bP N M) g
            (encP (loP (F σ)) true, σ))) := by
    intro σ
    obtain ⟨y, hy⟩ : ∃ y, F σ = encP y false := ⟨_, hF σ⟩
    rw [hy, loP_encP]
    exact PairPrep.hO_basis _ _ (PairPrep.pd_bit y σ) (PairPrep.pd_add y σ)
  rw [h1, PairPrep.prepU_col, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [hstep]
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, PairPrep.perm_basis, PairPrep.cswapPerm_pd, PairPrep.cswapIdx_false,
    PairPrep.cswapIdx_true]
  simp only [← Finset.smul_sum, smul_smul, pow_succ]

/-- Column zero of the oriented loader for any initially clear orientation bit. -/
private theorem oriented_col {N M g : ℕ} (F : Fin (2 ^ g) → Fin (2 ^ bP N M))
    (hF : ∀ w, F w = encP (loP (F w)) false) (x : Fin (2 ^ bP N M))
    (σ : Fin (2 ^ g)) :
    (orientedPrep F).1 (prepareDataEquiv (bP N M) g (x, σ)) 0 =
      (Real.sqrt (1 / 2) : ℂ) ^ (g + 1) *
        (if F σ = encP (if oP x then swapAB (loP x) else loP x) false
          then 1 else 0) := by
  have key : ((if x = F σ then 1 else 0) +
      (if x = encP (swapAB (loP (F σ))) true then 1 else 0) : ℂ) =
      if F σ = encP (if oP x then swapAB (loP x) else loP x) false
        then 1 else 0 := by
    obtain ⟨y, hy⟩ : ∃ y, F σ = encP y false := ⟨_, hF σ⟩
    obtain ⟨lx, ox, rfl⟩ : ∃ lx ox, x = encP lx ox := ⟨loP x, oP x, (encP_loP x).symm⟩
    have e : (y = swapAB lx) ↔ (lx = swapAB y) :=
      ⟨fun h => by rw [h, swapAB_swapAB], fun h => by rw [h, swapAB_swapAB]⟩
    rw [hy]
    cases ox
    · simp [oP_encP, loP_encP, PairPrep.encP_inj]
      exact if_congr eq_comm rfl rfl
    · simp [oP_encP, loP_encP, PairPrep.encP_inj, e]
  have hent : (orientedPrep F).1 (prepareDataEquiv (bP N M) g (x, σ)) 0 =
      ((orientedPrep F).1 *ᵥ basisState 0)
        (prepareDataEquiv (bP N M) g (x, σ)) :=
    (mulVec_basisState _ _ _).symm
  rw [hent, oriented_vec F hF]
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, basisState_apply, smul_eq_mul,
    Equiv.apply_eq_iff_eq, Prod.mk.injEq]
  congr 1
  rw [Finset.sum_eq_single σ]
  · rw [← hF σ]
    simp only [and_true]
    exact key
  · intro σ' _ hne
    simp [Ne.symm hne]
  · intro h; exact absurd (mem_univ _) h

private theorem same_redAmp {N M a b : ℕ} {lam : ℝ} {thc : THCFactorization N M}
    {D : CData N M} (hD : CFacts thc a b lam D) (u v : Fin (2 ^ bP N M)) :
    redAmp (bP N M) (gP N M a) (orientedPrep (spatialF thc D a)) u v =
      redAmp (bP N M) (gP N M a) (pairPrepU thc D a) u v := by
  classical
  let F := spatialF thc D a
  let old := fP thc D a
  have hF (w) : F w = encP (loP (F w)) false := by
    simpa only [F, spatialF_clear] using (encP_loP (F w)).symm
  let amp := fun (x : Fin (2 ^ bP N M)) (y : Fin (2 ^ idxC N M)) =>
    (Real.sqrt (1 / 2) : ℂ) ^ (gP N M a + 1) *
      (if encP (N := N) (M := M) y false = encP (if oP x then swapAB (loP x) else loP x) false then 1 else 0)
  let K := fun y => star (amp u y) * amp v y
  have hcol (x w) :
      (orientedPrep F).1 (prepareDataEquiv (bP N M) (gP N M a) (x,w)) 0 = amp x (loP (F w)) := by
    simpa only [amp, ← hF w] using oriented_col F hF x w
  have hold (x w) :
      (pairPrepU thc D a).1 (prepareDataEquiv (bP N M) (gP N M a) (x,w)) 0 =
        amp x (loP (old w)) := by
    simpa only [amp, old, ← fP_eq_encP hD w] using pairPrepU_col hD x w
  have hist (y : Fin (2 ^ idxC N M)) :
      (univ.filter fun w => loP (F w) = y).card = (univ.filter fun w => loP (old w) = y).card := by
    have aux (f : Fin (2 ^ gP N M a) → Fin (2 ^ bP N M))
        (hf : ∀ w, f w = encP (loP (f w)) false) (w) : loP (f w) = y ↔ f w = encP y false := by
      constructor
      · intro e
        exact (hf w).trans (congrArg (fun k => encP k false) e)
      · intro e
        simpa only [loP_encP] using congrArg loP e
    calc
      _ = (univ.filter fun w => F w = encP y false).card := by simp only [aux F hF]
      _ = flatW thc D a y := card_spatialF hD y
      _ = (univ.filter fun w => old w = encP y false).card := (card_fP hD y).symm
      _ = _ := by simp only [aux old (fP_eq_encP hD)]
  change redAmp _ _ (orientedPrep F) u v = redAmp _ _ (pairPrepU thc D a) u v
  unfold redAmp
  simp only [hcol, hold]
  change (∑ w, K (loP (F w))) = ∑ w, K (loP (old w))
  exact (sum_over_fibres (fun w => loP (F w)) K).trans
    ((Finset.sum_congr rfl fun y _ => congrArg (fun n : ℕ => n • K y) (hist y)).trans
      (sum_over_fibres (fun w => loP (old w)) K).symm)

/-- Top-left block of `Q† S Q`: exactly `α⁻¹ (thcHamiltonian - c' 1)` on the system. -/
theorem spatial_block {N M : ℕ} [NeZero N] {thc : THCFactorization N M} {aleph beth : ℕ}
    {lam : ℝ} {D : CData N M} (hD : CFacts thc aleph beth lam D) :
    (blkA (2 * N) (bP N M) (gP N M aleph)).basisOutcomeProjector 0 *
        (lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc D aleph)) (pairSelU D beth)).1 *
        (blkA (2 * N) (bP N M) (gP N M aleph)).basisOutcomeProjector 0 =
      (blkA (2 * N) (bP N M) (gP N M aleph)).basisOutcomeProjector 0 *
        (blkSys (2 * N) (bP N M) (gP N M aleph)).embedMatrix
          (((alphaC thc D aleph)⁻¹ : ℂ) • (thcHamiltonian thc - (offsetC thc D aleph : ℂ) • 1)) *
        (blkA (2 * N) (bP N M) (gP N M aleph)).basisOutcomeProjector 0 := by
  rw [lcuQ_block_map N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc D aleph)) (pairSelU D beth)
    swapP (selPW D beth) rfl]
  simp only [same_redAmp hD]
  rw [pair_sum_eq hD, blockSumC_eq hD]

/-- `Q† S Q` is Hermitian. -/
theorem spatial_herm {N M : ℕ} [NeZero N] (thc : THCFactorization N M) (D : CData N M)
    (aleph beth : ℕ) :
    (lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc D aleph)) (pairSelU D beth)).1ᴴ =
      (lcuQ N (bP N M) (gP N M aleph) (orientedPrep (spatialF thc D aleph)) (pairSelU D beth)).1 := by
  exact lcuQ_herm N (bP N M) (gP N M aleph) _ (pairSelU D beth) (pairSelOp_conjTranspose D beth)

end QC14.SpatialAlias
