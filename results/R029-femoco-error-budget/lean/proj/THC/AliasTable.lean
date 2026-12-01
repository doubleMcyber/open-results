/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.WeightsC

/-!
# Exact alias tables for the pair weights (QC14, E1a)

Alias sampling over `2^g` garbage values (`notes/PHASE3.md`, sections 2 and 3). Split `σ < 2^g` into
the slot `x = σ mod 2^s` (low `s` bits) and the sub-slot `r = σ / 2^s` (high `g − s` bits). With
classical tables `ind, alt : Fin (2^s) → Fin L` and keep values `K : Fin (2^s) → ℕ`,
`aliasF σ = if r < K x then ind x else alt x`.

`exists_alias` (Vose): for natural weights `w` on `Fin L` with `Σ w = 2^g`, at most `2^s` nonzero
weights and `s ≤ g`, there are tables with `K x < 2^(g−s)` such that every fibre of `aliasF` has
exactly `w y` elements. Proof idea: pad the support to `2^s` entries with zero weights; the mean
weight per slot is `2^(g−s)`, an integer, so Vose's construction keeps every keep value a natural
number. A computable Vose table with its counting theorem exists in the owner's QC7 lane
(`<project-source>`, `AliasTable.aliasTable`,
`aliasOut_card`, commit f1a647e); port it (copy with a provenance comment) and transfer along an
injection of the support into the slots.

THC instance: the support of `flatW` has at most `nSupp N M = 2N + M(2M−1) + 1` elements (2N
one-body entries, `M(2M−1)` spin-orbital pairs `A < B` of the leaves, one filler), and
`sA N M = ⌈log₂ nSupp⌉ ≤ gC`. `exists_alias_flatW` combines the two with `sum_flatW`.
-/

@[expose] public section

namespace QC14
open QuantumComputation QuantumComputation.Specs Finset QC14.WeightsC

/-! ## Vose's table -/

-- Ported from QC7_alias notes/aliasprep/work/Alias.lean (commit f1a647e)
namespace AliasPort

/-- Vose's algorithm on a list `S` of active slots with residual masses `r`, by recursion on a fuel
bound (the number of active slots). -/
def aliasBuild (M : ℕ) : ℕ → List ℕ → (ℕ → ℕ) → (ℕ → ℕ × ℕ)
  | 0, _, _ => fun i => (0, i)
  | k + 1, S, r =>
    match S.find? (fun j => decide (r j ≤ M)) with
    | none => fun i => (0, i)
    | some s =>
      match (S.erase s).find? (fun j => decide (M ≤ r j)) with
      | none => Function.update (aliasBuild M k (S.erase s) r) s (0, s)
      | some l =>
        Function.update
          (aliasBuild M k (S.erase s) (Function.update r l (r l + r s - M))) s
          (if r s < M then (r s, l) else (0, s))

/-- Alias table for `N` slots, each of `M` sub-slots, for counts `m j` (j < N) summing to `N * M`.
Entry `i` is `(K_i, a_i)`: sub-slot `s` of slot `i` goes to `i` if `s < K_i`, else to `a_i`. -/
def aliasTable (M N : ℕ) (m : ℕ → ℕ) : ℕ → ℕ × ℕ :=
  aliasBuild M N (List.range N) m

def aliasOut (M N : ℕ) (m : ℕ → ℕ) (i s : ℕ) : ℕ :=
  if s < (aliasTable M N m i).1 then i else (aliasTable M N m i).2

/-- Number of sub-slots of slot `i` sent to `j`. -/
def contrib (M : ℕ) (T : ℕ → ℕ × ℕ) (i j : ℕ) : ℕ :=
  (if i = j then (T i).1 else 0) + (if (T i).2 = j then M - (T i).1 else 0)

def Good (M : ℕ) (S : List ℕ) (r : ℕ → ℕ) (T : ℕ → ℕ × ℕ) : Prop :=
  (∀ i ∈ S, (T i).1 < M ∧ (T i).2 ∈ S) ∧
    ∀ j ∈ S, r j = (S.map (fun i ↦ contrib M T i j)).sum

lemma sum_erase (S : List ℕ) (s : ℕ) (hs : s ∈ S) (f : ℕ → ℕ) :
    (S.map f).sum = f s + ((S.erase s).map f).sum := by
  have := ((List.perm_cons_erase hs).map f).sum_eq
  simpa using this

lemma sum_lt_of_lt (M : ℕ) (r : ℕ → ℕ) : ∀ S : List ℕ, S ≠ [] → (∀ j ∈ S, r j < M) →
    (S.map r).sum < S.length * M := by
  intro S
  induction S with
  | nil => simp
  | cons a t ih =>
    intro _ h
    have ha := h a (by simp)
    have h2 : ∀ j ∈ t, r j < M := fun j hj ↦ h j (by simp [hj])
    by_cases ht : t = []
    · subst ht; simpa using ha
    · have := ih ht h2
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

lemma sum_gt_of_gt (M : ℕ) (r : ℕ → ℕ) : ∀ S : List ℕ, S ≠ [] → (∀ j ∈ S, M < r j) →
    S.length * M < (S.map r).sum := by
  intro S
  induction S with
  | nil => simp
  | cons a t ih =>
    intro _ h
    have ha := h a (by simp)
    have h2 : ∀ j ∈ t, M < r j := fun j hj ↦ h j (by simp [hj])
    by_cases ht : t = []
    · subst ht; simpa using ha
    · have := ih ht h2
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith

lemma good_step (M : ℕ) (S : List ℕ) (r r' : ℕ → ℕ) (T' : ℕ → ℕ × ℕ) (s : ℕ) (e : ℕ × ℕ)
    (hnd : S.Nodup) (hs : s ∈ S) (hG : Good M (S.erase s) r' T')
    (he1 : e.1 < M) (he2 : e.2 ∈ S)
    (hr1 : ∀ j ∈ S.erase s, r j = r' j + if e.2 = j then M - e.1 else 0)
    (hr2 : r s = e.1 + if e.2 = s then M - e.1 else 0) :
    Good M S r (Function.update T' s e) := by
  have hne : ∀ i ∈ S.erase s, i ≠ s := fun i hi ↦ ((hnd.mem_erase_iff).1 hi).1
  refine ⟨?_, ?_⟩
  · intro i hi
    by_cases his : i = s
    · subst his; simpa using And.intro he1 he2
    · have hi' : i ∈ S.erase s := (hnd.mem_erase_iff).2 ⟨his, hi⟩
      have := hG.1 i hi'
      simp only [Function.update_of_ne his]
      exact ⟨this.1, List.mem_of_mem_erase this.2⟩
  · intro j hj
    rw [sum_erase S s hs]
    have hcongr : ((S.erase s).map (fun i ↦ contrib M (Function.update T' s e) i j)).sum
        = ((S.erase s).map (fun i ↦ contrib M T' i j)).sum := by
      congr 1
      apply List.map_congr_left
      intro i hi
      simp [contrib, Function.update_of_ne (hne i hi)]
    rw [hcongr]
    by_cases hjs : j = s
    · subst hjs
      have h0 : ((S.erase j).map (fun i ↦ contrib M T' i j)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have h2 := (hG.1 i hi).2
        have hij := hne i hi
        have h3 : (T' i).2 ≠ j := fun h ↦ hne _ h2 h
        simp [contrib, hij, h3]
      rw [h0, hr2]
      simp [contrib]
    · have hj' : j ∈ S.erase s := (hnd.mem_erase_iff).2 ⟨hjs, hj⟩
      have h1 := hG.2 j hj'
      have h2 := hr1 j hj'
      rw [← h1] at *
      rw [h2]
      simp [contrib, Ne.symm hjs]
      omega

theorem build_good (M : ℕ) (hM : 0 < M) : ∀ (k : ℕ) (S : List ℕ) (r : ℕ → ℕ), S.Nodup →
    S.length = k → (S.map r).sum = k * M → Good M S r (aliasBuild M k S r) := by
  intro k
  induction k with
  | zero =>
    intro S r _ hlen _
    have : S = [] := List.length_eq_zero_iff.1 hlen
    subst this
    simp [Good]
  | succ k ih =>
    intro S r hnd hlen hsum
    have hne : S ≠ [] := by
      rintro rfl; simp at hlen
    have hex : ∃ s ∈ S, r s ≤ M := by
      by_contra h
      push Not at h
      have := sum_gt_of_gt M r S hne h
      rw [hlen, hsum] at this
      exact lt_irrefl _ this
    simp only [aliasBuild]
    split
    · rename_i hs
      exfalso
      obtain ⟨j, hj, hjr⟩ := hex
      have := List.find?_eq_none.1 hs j hj
      simp [hjr] at this
    · rename_i s hs
      have hsS : s ∈ S := List.mem_of_find?_eq_some hs
      have hsr : r s ≤ M := by simpa using List.find?_some hs
      have hndE : (S.erase s).Nodup := hnd.erase s
      have hlenE : (S.erase s).length = k := by
        rw [List.length_erase_of_mem hsS, hlen]; rfl
      have hsumS := sum_erase S s hsS r
      have hsM : (k + 1) * M = k * M + M := by ring
      split
      · rename_i hl
        have hk : k = 0 := by
          by_contra hk0
          have hneE : S.erase s ≠ [] := by
            intro h; rw [h] at hlenE; simp at hlenE; omega
          have hlt : ∀ j ∈ S.erase s, r j < M := by
            intro j hj
            have := List.find?_eq_none.1 hl j hj
            simpa using this
          have := sum_lt_of_lt M r _ hneE hlt
          rw [hlenE] at this
          omega
        subst hk
        have hE : S.erase s = [] := List.length_eq_zero_iff.1 hlenE
        have hrs : r s = M := by
          rw [hE] at hsumS
          simp at hsumS hsum
          omega
        have hG := ih (S.erase s) r hndE hlenE (by rw [hE]; simp)
        refine good_step M S r r _ s (0, s) hnd hsS hG (by simpa using hM) hsS ?_ ?_
        · intro j hj; rw [hE] at hj; simp at hj
        · simp [hrs]
      · rename_i l hl
        have hlE : l ∈ S.erase s := List.mem_of_find?_eq_some hl
        have hlM : M ≤ r l := by simpa using List.find?_some hl
        have hls : l ≠ s := ((hnd.mem_erase_iff).1 hlE).1
        have hlS : l ∈ S := List.mem_of_mem_erase hlE
        have hsumE := sum_erase (S.erase s) l hlE r
        have hsumE' := sum_erase (S.erase s) l hlE (Function.update r l (r l + r s - M))
        have hndEE : ((S.erase s).erase l).Nodup := hndE.erase l
        have hW : (((S.erase s).erase l).map (Function.update r l (r l + r s - M))).sum
            = (((S.erase s).erase l).map r).sum := by
          congr 1
          apply List.map_congr_left
          intro j hj
          have : j ≠ l := ((hndE.mem_erase_iff).1 hj).1
          simp [Function.update_of_ne this]
        have hsum' : ((S.erase s).map (Function.update r l (r l + r s - M))).sum = k * M := by
          rw [hsumE', hW]
          simp only [Function.update_self]
          omega
        have hG := ih (S.erase s) (Function.update r l (r l + r s - M)) hndE hlenE hsum'
        have hrl : ∀ j ∈ S.erase s, Function.update r l (r l + r s - M) j
            = if j = l then r l + r s - M else r j := by
          intro j _
          by_cases h : j = l
          · subst h; simp
          · simp [h]
        by_cases hlt : r s < M
        · simp only [hlt, ite_true]
          refine good_step M S r _ _ s (r s, l) hnd hsS hG hlt hlS ?_ ?_
          · intro j hj
            rw [hrl j hj]
            by_cases h : j = l
            · subst h; simp; omega
            · simp [h, Ne.symm h]
          · simp [hls]
        · simp only [hlt, ite_false]
          have hrs : r s = M := by omega
          refine good_step M S r _ _ s (0, s) hnd hsS hG (by simpa using hM) hsS ?_ ?_
          · intro j hj
            rw [hrl j hj]
            have hjs : s ≠ j := (Ne.symm ((hnd.mem_erase_iff).1 hj).1)
            by_cases h : j = l
            · subst h; simp [hjs]; omega
            · simp [h, hjs]
          · simp [hrs]

lemma list_range_sum (f : ℕ → ℕ) (N : ℕ) : ((List.range N).map f).sum = ∑ i ∈ range N, f i := by
  induction N with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

lemma aliasTable_good (M N : ℕ) (m : ℕ → ℕ) (hM : 0 < M)
    (hsum : ∑ j ∈ range N, m j = N * M) :
    Good M (List.range N) m (aliasTable M N m) :=
  build_good M hM N (List.range N) m (List.nodup_range) (by simp)
    (by rw [list_range_sum]; exact hsum)

theorem aliasTable_lt (M N : ℕ) (m : ℕ → ℕ) (hM : 0 < M) (hsum : ∑ j ∈ range N, m j = N * M)
    (i : ℕ) (hi : i < N) : (aliasTable M N m i).1 < M ∧ (aliasTable M N m i).2 < N := by
  have := (aliasTable_good M N m hM hsum).1 i (List.mem_range.2 hi)
  simpa using this

lemma card_row (M N : ℕ) (m : ℕ → ℕ) (i j : ℕ) (hK : (aliasTable M N m i).1 ≤ M) :
    ((range M).filter (fun s ↦ aliasOut M N m i s = j)).card = contrib M (aliasTable M N m) i j := by
  rw [Finset.card_filter, ← Finset.sum_range_add_sum_Ico _ hK]
  have h1 : ∑ s ∈ range (aliasTable M N m i).1, (if aliasOut M N m i s = j then 1 else 0)
      = if i = j then (aliasTable M N m i).1 else 0 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ if i = j then 1 else 0)]
    · simp
    · intro s hs
      have := Finset.mem_range.1 hs
      simp [aliasOut, this]
  have h2 : ∑ s ∈ Ico (aliasTable M N m i).1 M, (if aliasOut M N m i s = j then 1 else 0)
      = if (aliasTable M N m i).2 = j then M - (aliasTable M N m i).1 else 0 := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ if (aliasTable M N m i).2 = j then 1 else 0)]
    · simp
    · intro s hs
      have := (Finset.mem_Ico.1 hs).1
      simp [aliasOut, not_lt.2 this]
  rw [h1, h2]
  rfl

theorem aliasOut_card (M N : ℕ) (m : ℕ → ℕ) (hM : 0 < M) (hsum : ∑ j ∈ range N, m j = N * M)
    (j : ℕ) (hj : j < N) :
    ((range N ×ˢ range M).filter (fun p ↦ aliasOut M N m p.1 p.2 = j)).card = m j := by
  have hG := (aliasTable_good M N m hM hsum).2 j (List.mem_range.2 hj)
  rw [hG, list_range_sum, Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.card_filter]
  exact card_row M N m i j (aliasTable_lt M N m hM hsum i (Finset.mem_range.1 hi)).1.le


end AliasPort

/-! ## Generic alias fibre function -/

/-- Slot of a garbage value: the low `s` bits. -/
def aliasSlot {g s : ℕ} (σ : Fin (2 ^ g)) : Fin (2 ^ s) :=
  ⟨σ.val % 2 ^ s, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

/-- Sub-slot of a garbage value: the high `g − s` bits. -/
def aliasSub {g s : ℕ} (σ : Fin (2 ^ g)) : ℕ := σ.val / 2 ^ s

/-- Alias fibre function: sub-slots below the keep value go to `ind`, the rest to `alt`. -/
def aliasF {L g s : ℕ} (ind alt : Fin (2 ^ s) → Fin L) (K : Fin (2 ^ s) → ℕ)
    (σ : Fin (2 ^ g)) : Fin L :=
  if aliasSub (s := s) σ < K (aliasSlot σ) then ind (aliasSlot σ) else alt (aliasSlot σ)

/-- Exact alias tables exist for natural weights summing to `2^g` with support at most `2^s`. -/
theorem exists_alias {L g s : ℕ} (w : Fin L → ℕ) (hsum : ∑ y, w y = 2 ^ g) (hs : s ≤ g)
    (hsupp : (univ.filter fun y ↦ w y ≠ 0).card ≤ 2 ^ s) :
    ∃ (ind alt : Fin (2 ^ s) → Fin L) (K : Fin (2 ^ s) → ℕ), (∀ x, K x < 2 ^ (g - s)) ∧
      ∀ y, (univ.filter fun σ : Fin (2 ^ g) ↦ aliasF ind alt K σ = y).card = w y := by
  classical
  set S : Finset (Fin L) := univ.filter fun y ↦ w y ≠ 0 with hS
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · have := Nat.two_pow_pos g
      simp at hsum
      omega
    · exact h
  have hpos : 0 < 2 ^ s := Nat.two_pow_pos _
  have hM : 0 < 2 ^ (g - s) := Nat.two_pow_pos _
  have hgs : 2 ^ s * 2 ^ (g - s) = 2 ^ g := by rw [← pow_add]; congr 1; omega
  let y0 : Fin L := ⟨0, hL⟩
  obtain ⟨e0⟩ : Nonempty ({y // y ∈ S} ↪ Fin (2 ^ s)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hsupp)
  let e : Fin L → Fin (2 ^ s) := fun y ↦ if h : y ∈ S then e0 ⟨y, h⟩ else ⟨0, hpos⟩
  have he : ∀ y ∈ S, ∀ y' ∈ S, e y = e y' → y = y' := by
    intro y hy y' hy' h
    have h1 : e y = e0 ⟨y, hy⟩ := dif_pos hy
    have h2 : e y' = e0 ⟨y', hy'⟩ := dif_pos hy'
    rw [h1, h2] at h
    exact congrArg Subtype.val (e0.injective h)
  let m : Fin (2 ^ s) → ℕ := fun i ↦ ∑ y ∈ S.filter (fun y ↦ e y = i), w y
  have hm_sum : ∑ i, m i = 2 ^ g := by
    calc ∑ i, m i = ∑ y ∈ S, w y :=
          Finset.sum_fiberwise_of_maps_to (s := S) (t := univ) (g := e)
            (fun _ _ ↦ mem_univ _) w
      _ = ∑ y, w y := Finset.sum_filter_ne_zero _
      _ = 2 ^ g := hsum
  let ind : Fin (2 ^ s) → Fin L := fun i ↦ if h : ∃ y ∈ S, e y = i then h.choose else y0
  have hind : ∀ y ∈ S, ind (e y) = y := by
    intro y hy
    have h : ∃ y' ∈ S, e y' = e y := ⟨y, hy, rfl⟩
    have h1 : ind (e y) = h.choose := dif_pos h
    rw [h1]
    exact he _ h.choose_spec.1 y hy h.choose_spec.2
  let mN : ℕ → ℕ := fun i ↦ if h : i < 2 ^ s then m ⟨i, h⟩ else 0
  have hmN : ∀ i : Fin (2 ^ s), mN i.val = m i := fun i ↦ by
    simp only [mN, dif_pos i.2]
  have hsumN : ∑ j ∈ range (2 ^ s), mN j = 2 ^ s * 2 ^ (g - s) := by
    rw [hgs, ← hm_sum, Finset.sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ hmN i
  let sl : ℕ → Fin (2 ^ s) := fun a ↦ ⟨a % 2 ^ s, Nat.mod_lt _ hpos⟩
  have hsl : ∀ i : Fin (2 ^ s), sl i.val = i := fun i ↦ Fin.ext (Nat.mod_eq_of_lt i.2)
  let T := AliasPort.aliasTable (2 ^ (g - s)) (2 ^ s) mN
  have hlt := AliasPort.aliasTable_lt (2 ^ (g - s)) (2 ^ s) mN hM hsumN
  refine ⟨ind, fun i ↦ ind (sl (T i.val).2), fun i ↦ (T i.val).1,
    fun i ↦ (hlt i.val i.2).1, ?_⟩
  intro y
  -- Step 1: the fibre function through the ported output
  have hF : ∀ σ : Fin (2 ^ g), aliasF ind (fun i ↦ ind (sl (T i.val).2)) (fun i ↦ (T i.val).1) σ
      = ind (sl (AliasPort.aliasOut (2 ^ (g - s)) (2 ^ s) mN (σ.val % 2 ^ s) (σ.val / 2 ^ s))) := by
    intro σ
    unfold aliasF AliasPort.aliasOut
    split_ifs with h1 h2 h2
    · congr 1
      apply Fin.ext
      simp [sl, aliasSlot]
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  -- Step 2: transfer to pairs (slot, sub-slot)
  have hcard1 : (univ.filter fun σ : Fin (2 ^ g) ↦
        aliasF ind (fun i ↦ ind (sl (T i.val).2)) (fun i ↦ (T i.val).1) σ = y).card =
      ((range (2 ^ s) ×ˢ range (2 ^ (g - s))).filter fun p ↦
        ind (sl (AliasPort.aliasOut (2 ^ (g - s)) (2 ^ s) mN p.1 p.2)) = y).card := by
    refine Finset.card_bij (fun σ _ ↦ (σ.val % 2 ^ s, σ.val / 2 ^ s)) ?_ ?_ ?_
    · intro σ hσ
      rw [mem_filter] at hσ ⊢
      refine ⟨?_, by rw [← hF]; exact hσ.2⟩
      rw [mem_product, mem_range, mem_range]
      refine ⟨Nat.mod_lt _ hpos, Nat.div_lt_of_lt_mul ?_⟩
      rw [hgs]; exact σ.2
    · intro σ _ σ' _ h
      rw [Prod.mk.injEq] at h
      apply Fin.ext
      rw [← Nat.mod_add_div σ.val (2 ^ s), ← Nat.mod_add_div σ'.val (2 ^ s), h.1, h.2]
    · intro p hp
      rw [mem_filter, mem_product, mem_range, mem_range] at hp
      have hb : p.1 + 2 ^ s * p.2 < 2 ^ g := by
        rw [← hgs]
        calc p.1 + 2 ^ s * p.2 < 2 ^ s + 2 ^ s * p.2 := by omega
          _ = 2 ^ s * (p.2 + 1) := by ring
          _ ≤ 2 ^ s * 2 ^ (g - s) := Nat.mul_le_mul_left _ hp.1.2
      refine ⟨⟨p.1 + 2 ^ s * p.2, hb⟩, ?_, ?_⟩
      · rw [mem_filter]
        refine ⟨mem_univ _, ?_⟩
        rw [hF]
        simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1,
          Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp.1.1, zero_add]
        exact hp.2
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1.1,
          Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hp.1.1, zero_add]
  -- Step 3: sum over the output slots
  have hcard2 : ((range (2 ^ s) ×ˢ range (2 ^ (g - s))).filter fun p ↦
        ind (sl (AliasPort.aliasOut (2 ^ (g - s)) (2 ^ s) mN p.1 p.2)) = y).card =
      ∑ j ∈ range (2 ^ s), if ind (sl j) = y then mN j else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun p : ℕ × ℕ ↦ AliasPort.aliasOut (2 ^ (g - s)) (2 ^ s) mN p.1 p.2)
      (t := range (2 ^ s))]
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.filter_filter]
      by_cases hy : ind (sl j) = y
      · rw [if_pos hy,
          ← AliasPort.aliasOut_card (2 ^ (g - s)) (2 ^ s) mN hM hsumN j (mem_range.1 hj)]
        congr 1
        apply Finset.filter_congr
        intro p _
        constructor
        · exact fun h ↦ h.2
        · intro h; exact ⟨by rw [h]; exact hy, h⟩
      · rw [if_neg hy]
        apply Finset.card_eq_zero.2
        apply Finset.filter_eq_empty_iff.2
        intro p _ h
        exact hy (by rw [← h.2]; exact h.1)
    · intro p hp
      rw [Finset.mem_coe, mem_filter, mem_product, mem_range, mem_range] at hp
      rw [Finset.mem_coe, mem_range]
      have := AliasPort.aliasTable_lt (2 ^ (g - s)) (2 ^ s) mN hM hsumN
      -- aliasOut is either the slot itself or its alias, both below `2 ^ s`
      show AliasPort.aliasOut (2 ^ (g - s)) (2 ^ s) mN p.1 p.2 < 2 ^ s
      unfold AliasPort.aliasOut
      split_ifs
      · exact hp.1.1
      · exact (this p.1 hp.1.1).2
  -- Step 4: back to slots as `Fin`
  have hcard3 : (∑ j ∈ range (2 ^ s), if ind (sl j) = y then mN j else 0) =
      ∑ i : Fin (2 ^ s), if ind i = y then m i else 0 := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hsl i, hmN i]
  -- Step 5: group the slot masses by support point
  have hper : ∀ i : Fin (2 ^ s), (if ind i = y then m i else 0) =
      ∑ y' ∈ S.filter (fun y' ↦ e y' = i), if y' = y then w y' else 0 := by
    intro i
    have hk : ∀ y' ∈ S.filter (fun y' ↦ e y' = i), ind i = y' := fun y' hy' ↦ by
      rw [mem_filter] at hy'
      rw [← hy'.2]
      exact hind y' hy'.1
    by_cases h : ind i = y
    · rw [if_pos h]
      refine Finset.sum_congr rfl fun y' hy' ↦ ?_
      rw [if_pos ((hk y' hy').symm.trans h)]
    · rw [if_neg h]
      symm
      apply Finset.sum_eq_zero
      intro y' hy'
      rw [if_neg (fun hh ↦ h ((hk y' hy').trans hh))]
  have hfin : (∑ i : Fin (2 ^ s), if ind i = y then m i else 0) = w y := by
    rw [Finset.sum_congr rfl fun i _ ↦ hper i,
      Finset.sum_fiberwise_of_maps_to (s := S) (t := univ) (g := e) (fun _ _ ↦ mem_univ _)
        (fun y' ↦ if y' = y then w y' else 0)]
    rw [Finset.sum_ite_eq' S y w]
    by_cases hy : y ∈ S
    · rw [if_pos hy]
    · rw [if_neg hy]
      have : ¬ w y ≠ 0 := fun h' ↦ hy (by rw [hS, mem_filter]; exact ⟨mem_univ _, h'⟩)
      exact (not_not.1 this).symm
  rw [hcard1, hcard2, hcard3, hfin]

/-! ## The THC instance -/

/-- Support bound for the spin-resolved pair weights: `2N + M(2M−1) + 1`. -/
def nSupp (N M : ℕ) : ℕ := 2 * N + M * (2 * M - 1) + 1

/-- Slot bits of the alias PREPARE. -/
def sA (N M : ℕ) : ℕ := Nat.clog 2 (nSupp N M)

theorem nSupp_le_pow_sA (N M : ℕ) : nSupp N M ≤ 2 ^ sA N M :=
  Nat.le_pow_clog (by norm_num) _

theorem sA_le_gC (N M aleph : ℕ) : sA N M ≤ gC N M aleph := by
  rcases Nat.eq_zero_or_pos (N + M) with h | h
  · have hN : N = 0 := by omega
    have hM : M = 0 := by omega
    subst hN hM
    simp [sA, nSupp]
  · have hq : 2 * (M * (M + 1) / 2) = M * (M + 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self M)
    have hd : dC N M = N + M * (M + 1) / 2 := rfl
    have hle : nSupp N M ≤ 4 * dC N M * 2 ^ aleph := by
      have h2 : 1 ≤ 2 ^ aleph := Nat.one_le_two_pow
      refine le_trans ?_ (Nat.le_mul_of_pos_right _ h2)
      rw [hd]
      unfold nSupp
      rcases M with _ | k
      · simp at hq ⊢
        omega
      · have : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
        rw [this]
        nlinarith [hq]
    calc sA N M ≤ Nat.clog 2 (4 * dC N M * 2 ^ aleph) := Nat.clog_mono_right 2 hle
      _ ≤ gC N M aleph := le_max_right _ _

/-- Row set and sign of a nonzero pair weight: the sign is determined by the rows. -/
noncomputable def zOf {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (A B : ℕ) : Bool :=
  if hA : A < 2 * N then decide (0 ≤ D.t ⟨A / 2, by omega⟩)
  else if hAB : A < B ∧ B < 2 * (N + M) then
    decide (thc.zeta ⟨A / 2 - N, by omega⟩ ⟨B / 2 - N, by omega⟩ < 0)
  else false

theorem pairW_ne_zero {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ)
    {A B : ℕ} {z : Bool} (h : pairW thc D aleph A B z ≠ 0) :
    ((A < 2 * N ∧ B = rowI N M) ∨ (2 * N ≤ A ∧ A < B ∧ B < 2 * (N + M)) ∨
      (A = rowI N M ∧ B = rowI N M)) ∧ z = zOf thc D A B := by
  unfold pairW at h
  unfold zOf
  by_cases h1 : A < 2 * N
  · rw [dif_pos h1] at h ⊢
    by_cases hc : B = rowI N M ∧ z = decide (0 ≤ D.t ⟨A / 2, by omega⟩)
    · exact ⟨Or.inl ⟨h1, hc.1⟩, hc.2⟩
    · rw [if_neg hc] at h
      exact absurd rfl h
  · rw [dif_neg h1] at h ⊢
    by_cases h2 : A < B ∧ B < 2 * (N + M)
    · rw [dif_pos h2] at h ⊢
      by_cases hc : z = decide (thc.zeta ⟨A / 2 - N, by omega⟩ ⟨B / 2 - N, by omega⟩ < 0)
      · exact ⟨Or.inr (Or.inl ⟨by omega, h2.1, h2.2⟩), hc⟩
      · rw [if_neg hc] at h
        exact absurd rfl h
    · rw [dif_neg h2] at h ⊢
      by_cases hc : A = rowI N M ∧ B = rowI N M ∧ z = false
      · exact ⟨Or.inr (Or.inr ⟨hc.1, hc.2.1⟩), hc.2.2⟩
      · rw [if_neg hc] at h
        exact absurd rfl h

theorem support_flatW {N M : ℕ} (thc : THCFactorization N M) (D : CData N M) (aleph : ℕ) :
    (univ.filter fun x ↦ flatW thc D aleph x ≠ 0).card ≤ nSupp N M := by
  classical
  have hrow : rowI N M = 2 * (N + M) := rfl
  let P2 : Finset (ℕ × ℕ) :=
    ((range (2 * M)).sigma fun k ↦ range k).image fun p ↦ (2 * N + p.2, 2 * N + p.1)
  let P : Finset (ℕ × ℕ) :=
    range (2 * N) ×ˢ {rowI N M} ∪ P2 ∪ {(rowI N M, rowI N M)}
  have hP2 : P2.card ≤ M * (2 * M - 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_sigma]
    simp only [Finset.card_range]
    rw [Finset.sum_range_id]
    have : 2 * M * (2 * M - 1) = 2 * (M * (2 * M - 1)) := by ring
    rw [this, Nat.mul_div_cancel_left _ (by norm_num)]
  have hPc : P.card ≤ nSupp N M := by
    calc P.card ≤ (range (2 * N) ×ˢ {rowI N M} ∪ P2).card + ({(rowI N M, rowI N M)} :
          Finset (ℕ × ℕ)).card := Finset.card_union_le _ _
      _ ≤ ((range (2 * N) ×ˢ {rowI N M}).card + P2.card) + 1 := by
          have := Finset.card_union_le (range (2 * N) ×ˢ {rowI N M}) P2
          simp only [Finset.card_singleton]
          omega
      _ ≤ nSupp N M := by
          simp only [Finset.card_product, Finset.card_range, Finset.card_singleton, mul_one]
          unfold nSupp
          omega
  refine le_trans (Finset.card_le_card_of_injOn
    (fun x ↦ (((idxA x).val, (idxB x).val) : ℕ × ℕ)) ?_ ?_) hPc
  · intro x hx
    rw [Finset.mem_coe, mem_filter] at hx
    have hc := (pairW_ne_zero thc D aleph hx.2).1
    simp only [P, P2, Finset.mem_coe, mem_union, mem_product, mem_range, mem_singleton, mem_image,
      Finset.mem_sigma, Prod.mk.injEq]
    rcases hc with hc | hc | hc
    · exact Or.inl (Or.inl ⟨hc.1, hc.2⟩)
    · refine Or.inl (Or.inr ⟨⟨(idxB x).val - 2 * N, (idxA x).val - 2 * N⟩, ?_, ?_, ?_⟩)
      · simp only [hrow] at hc ⊢
        refine ⟨by omega, by omega⟩
      · dsimp only
        omega
      · dsimp only
        omega
    · exact Or.inr ⟨hc.1, hc.2⟩
  · intro x hx x' hx' h
    rw [Finset.mem_coe, mem_filter] at hx hx'
    have h1 := (pairW_ne_zero thc D aleph hx.2).2
    have h2 := (pairW_ne_zero thc D aleph hx'.2).2
    simp only [Prod.mk.injEq] at h
    have hA : idxA x = idxA x' := Fin.ext h.1
    have hB : idxB x = idxB x' := Fin.ext h.2
    have hz : idxZ x = idxZ x' := by
      rw [h1, h2, hA, hB]
    rw [← encC_idx x, ← encC_idx x', hA, hB, hz]

/-- Exact alias tables for the pair weights at `s = sA`, `g = gC`. -/
theorem exists_alias_flatW {N M : ℕ} {thc : THCFactorization N M} {aleph beth : ℕ} {lam : ℝ}
    {D : CData N M} (hD : CFacts thc aleph beth lam D) :
    ∃ (ind alt : Fin (2 ^ sA N M) → Fin (2 ^ idxC N M)) (K : Fin (2 ^ sA N M) → ℕ),
      (∀ x, K x < 2 ^ (gC N M aleph - sA N M)) ∧
      ∀ y, (univ.filter fun σ : Fin (2 ^ gC N M aleph) ↦ aliasF ind alt K σ = y).card =
        flatW thc D aleph y :=
  exists_alias (flatW thc D aleph) (sum_flatW hD) (sA_le_gC N M aleph)
    ((support_flatW thc D aleph).trans (nSupp_le_pow_sA N M))

end QC14
