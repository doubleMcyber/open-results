/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.EvalMain

/-!
# E8 Eval, ball soundness (QC14 P8)

Membership of the real block, leaf, pair and one-body quantities in the evaluator balls.
-/

@[expose] public section

namespace QC14.E8Eval

open Finset Matrix QuantumComputation.Specs QC14.E8Generic
open scoped Matrix

lemma getD_map_lt {α γ : Type*} (l : List α) (f : α → γ) (i : ℕ) (d : α) (d' : γ)
    (h : i < l.length) : (l.map f).getD i d' = f (l.getD i d) := by
  simp [List.getD_eq_getElem?_getD, h]

lemma maxR_ge : ∀ (bs : List Bl) (i : ℕ), i < bs.length → (bs.getD i Bl.zero).r ≤ maxR bs
  | [], i, h => by simp at h
  | b :: bs, 0, _ => by simp [maxR, List.foldr]
  | b :: bs, i + 1, h => by
    have := maxR_ge bs i (by simpa using h)
    simp only [List.getD_cons_succ]
    simp only [maxR, List.foldr] at this ⊢
    omega

/-- Midpoints of a list of balls, with the common radius `maxR`. -/
lemma mids_err (bs : List Bl) (x : ℕ → ℝ)
    (h : ∀ i < bs.length, Bl.mem (x i) (bs.getD i Bl.zero)) :
    ∀ i < bs.length, |(eS : ℝ) * x i - ((bs.map Bl.m).getD i SN.zero).z| ≤ maxR bs := by
  intro i hi
  rw [getD_map_lt bs Bl.m i Bl.zero SN.zero hi]
  exact le_trans (h i hi) (by exact_mod_cast maxR_ge bs i hi)

namespace EvIn

variable (E : EvIn)

/-- Soundness of the block core. -/
theorem blockCore_mem (r : ℕ) (D : List LD) (Y : List (List Bl)) (W : List (List SN))
    (n : ℕ → ℝ) (Yr : ℕ → ℕ → ℝ)
    (hDl : D.length = E.B) (hn : ∀ b < E.B, Bl.mem (n b) (D.getD b LD.dflt).n)
    (hYl : Y.length = E.B) (hYbl : ∀ b < E.B, (Y.getD b []).length = E.B)
    (hY : ∀ b < E.B, ∀ b' < E.B, Bl.mem (Yr b b') ((Y.getD b []).getD b' Bl.zero))
    (hWl : ∀ c < E.C, (W.getD c []).length = E.B)
    (hW : ∀ c < E.C, ∀ b < E.B,
      |(eS : ℝ) * (E.wQ r c b : ℝ) - ((W.getD c []).getD b SN.zero).z| ≤ 1) :
    Bl.mem (2 * ∑ b ∈ range E.B, (E.αQ (r * E.B + b) : ℝ) * n b +
      (∑ c ∈ range E.C, (E.fQ r c : ℝ) * (∑ b ∈ range E.B, (E.wQ r c b : ℝ) * n b) ^ 2 +
       ∑ c ∈ range E.C, (E.fQ r c : ℝ) * ∑ b ∈ range E.B, (E.wQ r c b : ℝ) *
         ∑ b' ∈ range E.B, (E.wQ r c b' : ℝ) * Yr b b')) (E.blockCore r D Y W) := by
  unfold blockCore
  simp only [forceLBl_eq, forceLSN_eq, strictNat_eq]
  have hnl : (D.map LD.n).length = E.B := by simp [hDl]
  have hnb : ∀ b < (D.map LD.n).length, Bl.mem (n b) ((D.map LD.n).getD b Bl.zero) := by
    intro b hb
    rw [getD_map_lt D LD.n b LD.dflt Bl.zero (by simpa using hb)]
    exact hn b (by rw [← hnl]; exact hb)
  refine Bl.mem_add (Bl.mem_dbl (sumBl_mem _ (fun b ↦ (E.αQ (r * E.B + b) : ℝ) * n b) _
    fun b hb ↦ Bl.mem_mul (ratBl_mem _) (hnb b (by rw [hnl]; exact hb)))) (Bl.mem_add ?_ ?_)
  · refine sumBl_mem _ (fun c ↦ (E.fQ r c : ℝ) * (∑ b ∈ range E.B, (E.wQ r c b : ℝ) * n b) ^ 2) _
      fun c hc ↦ Bl.mem_mul (ratBl_mem _) (Bl.mem_sq ?_)
    refine dotV_mem E.B _ _ 1 _ (fun b ↦ (E.wQ r c b : ℝ)) n (hWl c hc) (by simp [hDl]) (fun i hi ↦ by rw [Nat.cast_one]; exact hW c hc i hi) ?_
    intro b hb
    exact mids_err _ n hnb b (by rw [hnl]; exact hb)
  · refine sumBl_mem _ (fun c ↦ (E.fQ r c : ℝ) * ∑ b ∈ range E.B, (E.wQ r c b : ℝ) *
      ∑ b' ∈ range E.B, (E.wQ r c b' : ℝ) * Yr b b') _ fun c hc ↦ ?_
    refine Bl.mem_mul (ratBl_mem _) ?_
    have hIl : (Y.map fun Yb ↦ dotV (W.getD c []) (Yb.map Bl.m) 1 (maxR Yb)).length = E.B := by
      simp [hYl]
    have hI : ∀ b < (Y.map fun Yb ↦ dotV (W.getD c []) (Yb.map Bl.m) 1 (maxR Yb)).length,
        Bl.mem (∑ b' ∈ range E.B, (E.wQ r c b' : ℝ) * Yr b b')
          ((Y.map fun Yb ↦ dotV (W.getD c []) (Yb.map Bl.m) 1 (maxR Yb)).getD b Bl.zero) := by
      intro b hb
      rw [hIl] at hb
      rw [getD_map_lt Y _ b [] Bl.zero (by rw [hYl]; exact hb)]
      refine dotV_mem E.B _ _ 1 _ (fun b' ↦ (E.wQ r c b' : ℝ)) (Yr b) (hWl c hc)
        (by simp only [List.length_map]; exact hYbl b hb) (fun i hi ↦ by rw [Nat.cast_one]; exact hW c hc i hi) ?_
      intro b' hb'
      exact mids_err _ (Yr b) (fun i hi ↦ hY b hb i (by rw [← hYbl b hb]; exact hi)) b'
        (by rw [hYbl b hb]; exact hb')
    refine dotV_mem E.B _ _ 1 _ (fun b ↦ (E.wQ r c b : ℝ))
      (fun b ↦ ∑ b' ∈ range E.B, (E.wQ r c b' : ℝ) * Yr b b') (hWl c hc) (by simp only [List.length_map]; exact hYl) (fun i hi ↦ by rw [Nat.cast_one]; exact hW c hc i hi) ?_
    intro b hb
    exact mids_err _ _ hI b (by rw [hIl]; exact hb)

/-- Error data of one leaf: leaf entries `χ`, virtual projections `u0`, `u1` (lengths `n0`, `n1`),
occupation `nx`. -/
structure LDok (d : LD) (χ u0 u1 : ℕ → ℝ) (n0 n1 : ℕ) (nx : ℝ) : Prop where
  lL : d.L.length = E.N
  eL : ∀ p < E.N, |(eS : ℝ) * χ p - (d.L.getD p SN.zero).z| ≤ E.rL
  l0 : d.U0.length = n0
  e0 : ∀ a < n0, |(eS : ℝ) * u0 a - (d.U0.getD a SN.zero).z| ≤ d.r0
  l1 : d.U1.length = n1
  e1 : ∀ a < n1, |(eS : ℝ) * u1 a - (d.U1.getD a SN.zero).z| ≤ d.r1
  en : Bl.mem nx d.n

/-- Soundness of the pair ball. -/
theorem pairS_mem {d d' : LD} {χ u0 u1 χ' u0' u1' : ℕ → ℝ} {n0 n1 : ℕ} {nx nx' : ℝ}
    (h : E.LDok d χ u0 u1 n0 n1 nx) (h' : E.LDok d' χ' u0' u1' n0 n1 nx') :
    Bl.mem ((∑ p ∈ range E.N, χ p * χ' p - ∑ a ∈ range n0, u0 a * u0' a) *
        (∑ a ∈ range n0, u0 a * u0' a) +
      (∑ p ∈ range E.N, χ p * χ' p - ∑ a ∈ range n1, u1 a * u1' a) *
        (∑ a ∈ range n1, u1 a * u1' a)) (E.pairS d d') := by
  have hO := dotV_mem E.N d.L d'.L E.rL E.rL χ χ' h.lL h'.lL h.eL h'.eL
  have h0 := dotV_mem n0 d.U0 d'.U0 d.r0 d'.r0 u0 u0' h.l0 h'.l0 h.e0 h'.e0
  have h1 := dotV_mem n1 d.U1 d'.U1 d.r1 d'.r1 u1 u1' h.l1 h'.l1 h.e1 h'.e1
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact Bl.mem_add (Bl.mem_mul (Bl.mem_add hO (Bl.mem_flip h0)) h0)
    (Bl.mem_mul (Bl.mem_add hO (Bl.mem_flip h1)) h1)

/-- Real fixed-point leaf, extended by `0` past `N`. -/
noncomputable def leafR (k : ℕ → ℕ) (p : ℕ) : ℝ :=
  if h : p < E.N then givensLeaf 15 (fun q : Fin E.N ↦ ((k q.val : ℕ) : ℤ)) ⟨p, h⟩ else 0

/-- Virtual projection `Σ_p colR σ a p χ_p` of a leaf. -/
noncomputable def uR (colR : Fin 2 → ℕ → ℕ → ℝ) (σ : Fin 2) (k : ℕ → ℕ) (a : ℕ) : ℝ :=
  ∑ p ∈ range E.N, colR σ a p * E.leafR k p

/-- The fixed-point columns enclose the real columns `colR σ a p`. -/
structure ColsOK (colR : Fin 2 → ℕ → ℕ → ℝ) : Prop where
  len : ∀ σ a, a < (E.cols σ).length → ((E.cols σ).getD a []).length = E.N
  err : ∀ σ a p, a < (E.cols σ).length → p < E.N →
    |(eS : ℝ) * colR σ a p - (((E.cols σ).getD a []).getD p SN.zero).z| ≤ E.rQ

lemma leafGo_length (ks : List ℕ) : ∀ (pn : Bool) (pm : ℕ), (leafGo pn pm ks).length = ks.length := by
  induction ks with
  | nil => intro _ _; rfl
  | cons k rest ih =>
    intro pn pm
    rcases rest with _ | ⟨k2, ks⟩
    · rfl
    · rw [leafGo_cons_cons, List.length_cons, ih]; simp

lemma leafL_length (k : ℕ → ℕ) : (E.leafL k).length = E.N := by
  simp [leafL, leafEval, leafGo_length]

lemma leafL_err (k : ℕ → ℕ) : ∀ p < E.N,
    |(eS : ℝ) * E.leafR k p - ((E.leafL k).getD p SN.zero).z| ≤ E.rL := by
  intro p hp
  have hl : ((List.range E.N).map k).length = E.N := by simp
  have := leafEval_sound ((List.range E.N).map k) hl ⟨p, hp⟩
  have hk : (fun q : Fin E.N ↦ ((((List.range E.N).map k).getD q.val 0 : ℕ) : ℤ)) =
      fun q : Fin E.N ↦ ((k q.val : ℕ) : ℤ) := by
    funext q; rw [getD_map_range _ _ _ _ q.isLt]
  rw [hk] at this
  simp only [leafR, dif_pos hp, leafL, rL]
  refine le_trans this ?_
  push_cast
  have : (p : ℝ) + 1 ≤ E.N := by exact_mod_cast hp
  linarith

lemma uBls_mem (colR : Fin 2 → ℕ → ℕ → ℝ) (hc : E.ColsOK colR) (σ : Fin 2) (k : ℕ → ℕ) :
    ∀ a < (E.uBls σ (E.leafL k)).length,
      Bl.mem (E.uR colR σ k a) ((E.uBls σ (E.leafL k)).getD a Bl.zero) := by
  intro a ha
  have ha' : a < (E.cols σ).length := by simpa [uBls] using ha
  unfold uBls
  rw [getD_map_range _ _ _ _ ha']
  exact dotV_mem E.N _ _ E.rQ E.rL (colR σ a) (E.leafR k) (hc.len σ a ha') (E.leafL_length k)
    (fun p hp ↦ hc.err σ a p ha' hp) (E.leafL_err k)

/-- Soundness of the plain leaf data. -/
theorem leafS_ok (colR : Fin 2 → ℕ → ℕ → ℝ) (hc : E.ColsOK colR) (k : ℕ → ℕ) :
    E.LDok (E.leafS k) (E.leafR k) (E.uR colR 0 k) (E.uR colR 1 k) (E.cols 0).length
      (E.cols 1).length
      (2 - (∑ a ∈ range (E.cols 0).length, E.uR colR 0 k a * E.uR colR 0 k a +
        ∑ a ∈ range (E.cols 1).length, E.uR colR 1 k a * E.uR colR 1 k a)) := by
  have hl : ∀ σ, (E.uBls σ (E.leafL k)).length = (E.cols σ).length := by
    intro σ; simp [uBls]
  have hm : ∀ σ, ∀ a < (E.cols σ).length, |(eS : ℝ) * E.uR colR σ k a -
      (((E.uBls σ (E.leafL k)).map Bl.m).getD a SN.zero).z| ≤ maxR (E.uBls σ (E.leafL k)) := by
    intro σ a ha
    exact mids_err _ _ (E.uBls_mem colR hc σ k) a (by rw [hl]; exact ha)
  have h0 := dotV_mem _ _ _ _ _ (E.uR colR 0 k) (E.uR colR 0 k) (by simp [hl]) (by simp [hl])
    (hm 0) (hm 0)
  have h1 := dotV_mem _ _ _ _ _ (E.uR colR 1 k) (E.uR colR 1 k) (by simp [hl]) (by simp [hl])
    (hm 1) (hm 1)
  refine ⟨E.leafL_length k, E.leafL_err k, by simp [leafS, hl], hm 0, by simp [leafS, hl], hm 1, ?_⟩
  have h := Bl.mem_add (Bl.mem_ofNat 2) (Bl.mem_flip (Bl.mem_add h0 h1))
  simp only [leafS]
  unfold occB
  convert h using 1

end EvIn

end QC14.E8Eval
