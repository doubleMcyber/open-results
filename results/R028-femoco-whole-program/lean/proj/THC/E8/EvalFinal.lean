/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.EvalSound
public import THC.E8.EvalRot

/-!
# E8 Eval, main soundness theorem (QC14 P8)

`rotDetEnergy_le_evalUp`: for a THC factorization whose leaves are `givensLeaf 15` vectors of the
evaluator angles, whose `h1eMod` and `zeta` have the block forms below, and fixed-point virtual columns
enclosing `Q`, `2 eS · rotDetEnergy thc Q occ ≤ E.evalUp`.
-/

@[expose] public section

namespace QC14.E8Eval

open Finset Matrix QuantumComputation.Specs QC14.E8Generic
open scoped Matrix

lemma sum_range_mul (R B : ℕ) (h : ℕ → ℝ) :
    ∑ μ ∈ range (R * B), h μ = ∑ r ∈ range R, ∑ b ∈ range B, h (r * B + b) := by
  induction R with
  | zero => simp
  | succ R ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

lemma fin_sum_split {M R B : ℕ} (hM : M = R * B) (h : ℕ → ℝ) :
    ∑ μ : Fin M, h μ.val = ∑ r ∈ range R, ∑ b ∈ range B, h (r * B + b) := by
  rw [Fin.sum_univ_eq_sum_range h M, hM, sum_range_mul]

lemma div_mod_blk {r' b B : ℕ} (hb : b < B) : (r' * B + b) / B = r' ∧ (r' * B + b) % B = b := by
  have hB : 0 < B := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt hb, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

/-- Block indicator sums. -/
lemma ind_sum {M R B : ℕ} (hM : M = R * B) (r : ℕ) (hr : r < R) (w h : ℕ → ℝ) :
    ∑ μ : Fin M, (if μ.val / B = r then w (μ.val % B) else 0) * h μ.val =
      ∑ b ∈ range B, w b * h (r * B + b) := by
  rw [fin_sum_split hM (fun m ↦ (if m / B = r then w (m % B) else 0) * h m)]
  have : ∀ r' ∈ range R, ∑ b ∈ range B,
      (if (r' * B + b) / B = r then w ((r' * B + b) % B) else 0) * h (r' * B + b) =
      if r = r' then ∑ b ∈ range B, w b * h (r * B + b) else 0 := by
    intro r' _
    split_ifs with hrr
    · subst hrr
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      obtain ⟨h1, h2⟩ := div_mod_blk (r' := r) (List.mem_range.mp (by simpa using hb))
      rw [h1, h2, if_pos rfl]
    · refine Finset.sum_eq_zero fun b hb ↦ ?_
      obtain ⟨h1, _⟩ := div_mod_blk (r' := r') (B := B) (b := b) (by simpa using hb)
      rw [h1, if_neg (Ne.symm hrr), zero_mul]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hr)]

lemma fin_range {n : ℕ} (F : ℕ → ℝ) (G : Fin n → ℝ) (h : ∀ i : Fin n, G i = F i.val) :
    ∑ i, G i = ∑ i ∈ range n, F i := by
  rw [Finset.sum_range]; exact Finset.sum_congr rfl fun i _ ↦ h i

/-- Extension of `Q` by `0` to `ℕ × ℕ`. -/
noncomputable def Qe {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (p q : ℕ) : ℝ :=
  if h : p < N ∧ q < N then Q ⟨p, h.1⟩ ⟨q, h.2⟩ else 0

/-- Real virtual columns: entry `p` of column `a` of spin `σ` is `Q p (Vl σ)[a]`. -/
noncomputable def colQ {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (Vl : Fin 2 → List ℕ) :
    Fin 2 → ℕ → ℕ → ℝ := fun σ a p ↦ Qe Q p ((Vl σ).getD a 0)

lemma list_sum_getD (V : List ℕ) (F : ℕ → ℝ) :
    (V.map F).sum = ∑ a ∈ range V.length, F (V.getD a 0) := by
  induction V with
  | nil => simp
  | cons x V ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

lemma finset_list_sum {N : ℕ} (S : Finset (Fin N)) (V : List ℕ) (hnd : V.Nodup)
    (hmem : ∀ q : Fin N, q ∈ S ↔ q.val ∈ V) (hbnd : ∀ x ∈ V, x < N) (F : ℕ → ℝ) :
    ∑ q ∈ S, F q.val = ∑ a ∈ range V.length, F (V.getD a 0) := by
  have hS : S.map Fin.valEmbedding = V.toFinset := by
    ext x
    simp only [Finset.mem_map, Fin.valEmbedding_apply, List.mem_toFinset]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact (hmem q).mp hq
    · intro hx; exact ⟨⟨x, hbnd x hx⟩, (hmem _).mpr hx, rfl⟩
  have h1 : ∑ q ∈ S, F q.val = ∑ x ∈ S.map Fin.valEmbedding, F x := by
    rw [Finset.sum_map]; rfl
  rw [h1, hS, List.sum_toFinset F hnd, list_sum_getD]

namespace EvIn

variable (E : EvIn)

/-- Leaf vector of the angle function `k`. -/
noncomputable def chiK (k : ℕ → ℕ) : Fin E.N → ℝ := givensLeaf 15 (fun q ↦ ((k q.val : ℕ) : ℤ))

/-- Real occupation of a leaf. -/
noncomputable def nR (colR : Fin 2 → ℕ → ℕ → ℝ) (k : ℕ → ℕ) : ℝ :=
  2 - (∑ a ∈ range (E.cols 0).length, E.uR colR 0 k a * E.uR colR 0 k a +
    ∑ a ∈ range (E.cols 1).length, E.uR colR 1 k a * E.uR colR 1 k a)

/-- Real pair value `Σ_σ (χ·χ' - P_σ) P_σ`. -/
noncomputable def yR (colR : Fin 2 → ℕ → ℕ → ℝ) (k k' : ℕ → ℕ) : ℝ :=
  (∑ p ∈ range E.N, E.leafR k p * E.leafR k' p -
      ∑ a ∈ range (E.cols 0).length, E.uR colR 0 k a * E.uR colR 0 k' a) *
    (∑ a ∈ range (E.cols 0).length, E.uR colR 0 k a * E.uR colR 0 k' a) +
  (∑ p ∈ range E.N, E.leafR k p * E.leafR k' p -
      ∑ a ∈ range (E.cols 1).length, E.uR colR 1 k a * E.uR colR 1 k' a) *
    (∑ a ∈ range (E.cols 1).length, E.uR colR 1 k a * E.uR colR 1 k' a)

/-- Real value of block `r` (twice the block part of the energy). -/
noncomputable def blockR (colR : Fin 2 → ℕ → ℕ → ℝ) (r : ℕ) : ℝ :=
  2 * ∑ b ∈ range E.B, (E.αQ (r * E.B + b) : ℝ) * E.nR colR (E.kc (r * E.B + b)) +
    (∑ c ∈ range E.C, (E.fQ r c : ℝ) *
        (∑ b ∈ range E.B, (E.wQ r c b : ℝ) * E.nR colR (E.kc (r * E.B + b))) ^ 2 +
     ∑ c ∈ range E.C, (E.fQ r c : ℝ) * ∑ b ∈ range E.B, (E.wQ r c b : ℝ) *
       ∑ b' ∈ range E.B, (E.wQ r c b' : ℝ) *
         E.yR colR (E.kc (r * E.B + b)) (E.kc (r * E.B + b')))

/-- Real one-body value (twice the one-body part of the energy). -/
noncomputable def oneR (colR : Fin 2 → ℕ → ℕ → ℝ) : ℝ :=
  2 * ∑ j ∈ range E.J, (E.aQ j : ℝ) * E.nR colR (E.vc j)

lemma le_upOf {x : ℝ} {B : Bl} (h : Bl.mem x B) : (eS : ℝ) * x ≤ ((upOf B : ℤ) : ℝ) := by
  unfold upOf
  rw [forceBl_eq]
  unfold Bl.mem at h
  push_cast
  linarith [(abs_le.mp h).2]

theorem blockR_le (colR : Fin 2 → ℕ → ℕ → ℝ) (hc : E.ColsOK colR) (r : ℕ) :
    (eS : ℝ) * E.blockR colR r ≤ (E.blockUp r : ℝ) := by
  unfold blockUp
  rw [blockK_eq]
  refine le_upOf ?_
  have hD : ∀ b < E.B, (E.blockD r).getD b LD.dflt = E.leafS (E.kc (r * E.B + b)) := by
    intro b hb; unfold blockD; rw [getD_map_range _ _ _ _ hb]
  have hDl : (E.blockD r).length = E.B := by simp [blockD]
  have hPl : (E.pairM (E.blockD r)).length = E.B := by simp [pairM, hDl]
  have hP : ∀ b < E.B, (E.pairM (E.blockD r)).getD b [] =
      (E.blockD r).map fun d' ↦ E.pairS ((E.blockD r).getD b LD.dflt) d' := by
    intro b hb; unfold pairM; rw [getD_map_lt _ _ b LD.dflt [] (by rw [hDl]; exact hb)]
  have hWl : ∀ c < E.C, (((List.range E.C).map (E.Wm r)).getD c []).length = E.B := by
    intro c hc; rw [getD_map_range _ _ _ _ hc]; simp [Wm]
  have hW : ∀ c < E.C, ∀ b < E.B, |(eS : ℝ) * (E.wQ r c b : ℝ) -
      ((((List.range E.C).map (E.Wm r)).getD c []).getD b SN.zero).z| ≤ 1 := by
    intro c hc b hb
    rw [getD_map_range _ _ _ _ hc]
    unfold Wm
    rw [getD_map_range _ _ _ _ hb]
    have := ratBl_mem (E.wQ r c b)
    unfold Bl.mem at this
    exact le_trans this (by simp [ratBl])
  have := E.blockCore_mem r (E.blockD r) (E.pairM (E.blockD r)) ((List.range E.C).map (E.Wm r))
    (fun b ↦ E.nR colR (E.kc (r * E.B + b)))
    (fun b b' ↦ E.yR colR (E.kc (r * E.B + b)) (E.kc (r * E.B + b'))) hDl
    (fun b hb ↦ by rw [hD b hb]; exact (E.leafS_ok colR hc _).en) hPl
    (fun b hb ↦ by rw [hP b hb]; simp [hDl])
    (fun b hb b' hb' ↦ by
      rw [hP b hb, getD_map_lt _ _ b' LD.dflt Bl.zero (by rw [hDl]; exact hb'), hD b hb, hD b' hb']
      exact E.pairS_mem (E.leafS_ok colR hc _) (E.leafS_ok colR hc _))
    hWl hW
  exact this

theorem oneR_le (colR : Fin 2 → ℕ → ℕ → ℝ) (hc : E.ColsOK colR) :
    (eS : ℝ) * E.oneR colR ≤ (E.oneUp : ℝ) := by
  unfold oneUp
  rw [oneK_eq]
  refine le_upOf ?_
  unfold oneS oneR
  exact Bl.mem_dbl (sumBl_mem _ (fun j ↦ (E.aQ j : ℝ) * E.nR colR (E.vc j)) _
    fun j _ ↦ Bl.mem_mul (ratBl_mem _) (E.leafS_ok colR hc _).en)

/-- Hypotheses linking the virtual orbital lists `Vl` to `occ`. -/
structure VirtOK (occ : Fin 2 → Finset (Fin E.N)) (Vl : Fin 2 → List ℕ) : Prop where
  nd : ∀ σ, (Vl σ).Nodup
  mem : ∀ σ (q : Fin E.N), q ∈ (occ σ)ᶜ ↔ q.val ∈ Vl σ
  bnd : ∀ σ, ∀ x ∈ Vl σ, x < E.N
  len : ∀ σ, (E.cols σ).length = (Vl σ).length

lemma proj_eq (Q : Matrix (Fin E.N) (Fin E.N) ℝ) (k : ℕ → ℕ) (q : Fin E.N) :
    ∑ p, Q p q * E.chiK k p = ∑ p ∈ range E.N, Qe Q p q.val * E.leafR k p := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [Qe, leafR, chiK, p.isLt, q.isLt]

lemma dot_eq (k k' : ℕ → ℕ) :
    E.chiK k ⬝ᵥ E.chiK k' = ∑ p ∈ range E.N, E.leafR k p * E.leafR k' p := by
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp [leafR, chiK, p.isLt]

lemma projDot_eq (Q : Matrix (Fin E.N) (Fin E.N) ℝ) (occ : Fin 2 → Finset (Fin E.N))
    (Vl : Fin 2 → List ℕ) (hv : E.VirtOK occ Vl) (σ : Fin 2) (k k' : ℕ → ℕ) :
    projDot Q (occ σ)ᶜ (E.chiK k) (E.chiK k') =
      ∑ a ∈ range (E.cols σ).length, E.uR (colQ Q Vl) σ k a * E.uR (colQ Q Vl) σ k' a := by
  unfold projDot
  simp only [E.proj_eq Q]
  rw [finset_list_sum _ (Vl σ) (hv.nd σ) (hv.mem σ) (hv.bnd σ)
    (fun q ↦ (∑ p ∈ range E.N, Qe Q p q * E.leafR k p) * (∑ p ∈ range E.N, Qe Q p q * E.leafR k' p)),
    hv.len σ]
  rfl

lemma occNum_eq (Q : Matrix (Fin E.N) (Fin E.N) ℝ) (occ : Fin 2 → Finset (Fin E.N))
    (Vl : Fin 2 → List ℕ) (hv : E.VirtOK occ Vl) (hN : 0 < E.N) (k : ℕ → ℕ) :
    occNum Q occ (E.chiK k) = E.nR (colQ Q Vl) k := by
  have : NeZero E.N := ⟨by omega⟩
  unfold occNum nR
  rw [show ∑ p, E.chiK k p ^ 2 = 1 from givensLeaf_sum_sq 15 _, Fin.sum_univ_two,
    E.projDot_eq Q occ Vl hv 0, E.projDot_eq Q occ Vl hv 1]
  ring

/-- Main soundness theorem: `2 eS · rotDetEnergy ≤ evalUp`. -/
theorem rotDetEnergy_le_evalUp {M : ℕ} (thc : THCFactorization E.N M)
    (Q : Matrix (Fin E.N) (Fin E.N) ℝ) (hQ : Qᵀ * Q = 1) (occ : Fin 2 → Finset (Fin E.N))
    (Vl : Fin 2 → List ℕ) (hv : E.VirtOK occ Vl) (hc : E.ColsOK (colQ Q Vl)) (hN : 0 < E.N)
    (hM : M = E.R * E.B)
    (hchi : ∀ μ : Fin M, thc.chi μ = E.chiK (E.kc μ.val))
    (hh : thc.h1eMod = ∑ j : Fin E.J, (E.aQ j.val : ℝ) • vecMulVec (E.chiK (E.vc j.val))
        (E.chiK (E.vc j.val)) + ∑ μ : Fin M, (E.αQ μ.val : ℝ) • vecMulVec (thc.chi μ) (thc.chi μ))
    (hz : thc.zeta = ∑ r : Fin E.R, ∑ c : Fin E.C, (E.fQ r.val c.val : ℝ) •
        vecMulVec (fun μ : Fin M ↦ if μ.val / E.B = r.val then (E.wQ r.val c.val (μ.val % E.B) : ℝ) else 0)
          (fun μ : Fin M ↦ if μ.val / E.B = r.val then (E.wQ r.val c.val (μ.val % E.B) : ℝ) else 0)) :
    2 * (eS : ℝ) * rotDetEnergy thc Q occ ≤ (E.evalUp : ℝ) := by
  set colR := colQ Q Vl with hcolR
  set g : Fin E.R → Fin E.C → Fin M → ℝ := fun r c μ ↦
    if μ.val / E.B = r.val then (E.wQ r.val c.val (μ.val % E.B) : ℝ) else 0 with hg
  have hred := rotDetEnergy_eq_reduced thc Q hQ occ (fun j : Fin E.J ↦ (E.aQ j.val : ℝ))
    (fun j ↦ E.chiK (E.vc j.val)) (fun μ ↦ (E.αQ μ.val : ℝ)) (fun r c ↦ (E.fQ r.val c.val : ℝ)) g
    hh hz
  have hocc : ∀ μ : Fin M, occNum Q occ (thc.chi μ) = E.nR colR (E.kc μ.val) := by
    intro μ; rw [hchi]; exact E.occNum_eq Q occ Vl hv hN _
  -- one-body
  have hT1 : ∑ j : Fin E.J, (E.aQ j.val : ℝ) * occNum Q occ (E.chiK (E.vc j.val)) =
      ∑ j ∈ range E.J, (E.aQ j : ℝ) * E.nR colR (E.vc j) := by
    simp only [E.occNum_eq Q occ Vl hv hN]
    exact Fin.sum_univ_eq_sum_range (fun j ↦ (E.aQ j : ℝ) * E.nR colR (E.vc j)) E.J
  -- leaf weights
  have hT2 : ∑ μ : Fin M, (E.αQ μ.val : ℝ) * occNum Q occ (thc.chi μ) =
      ∑ r ∈ range E.R, ∑ b ∈ range E.B, (E.αQ (r * E.B + b) : ℝ) * E.nR colR (E.kc (r * E.B + b)) := by
    simp only [hocc]
    exact fin_sum_split hM (fun m ↦ (E.αQ m : ℝ) * E.nR colR (E.kc m))
  -- Coulomb
  have hgsum : ∀ (r : Fin E.R) (c : Fin E.C) (h : ℕ → ℝ),
      ∑ μ : Fin M, g r c μ * h μ.val = ∑ b ∈ range E.B, (E.wQ r c b : ℝ) * h (r * E.B + b) := by
    intro r c h
    exact ind_sum hM r.val r.isLt (fun b ↦ (E.wQ r.val c.val b : ℝ)) h
  have hT3 : ∑ r : Fin E.R, ∑ c : Fin E.C, (E.fQ r.val c.val : ℝ) *
      (∑ μ : Fin M, g r c μ * occNum Q occ (thc.chi μ)) ^ 2 =
      ∑ r ∈ range E.R, ∑ c ∈ range E.C, (E.fQ r c : ℝ) *
        (∑ b ∈ range E.B, (E.wQ r c b : ℝ) * E.nR colR (E.kc (r * E.B + b))) ^ 2 := by
    refine fin_range _ _ fun r ↦ ?_
    refine fin_range _ _ fun c ↦ ?_
    simp only [hocc]
    rw [hgsum r c (fun m ↦ E.nR colR (E.kc m))]
  -- exchange-like pair term
  have hpair : ∀ μ ν : Fin M, ∑ σ : Fin 2,
      ((thc.chi μ ⬝ᵥ thc.chi ν - projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) *
        projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) = E.yR colR (E.kc μ.val) (E.kc ν.val) := by
    intro μ ν
    rw [hchi μ, hchi ν, Fin.sum_univ_two, E.projDot_eq Q occ Vl hv 0, E.projDot_eq Q occ Vl hv 1,
      E.dot_eq]
    rfl
  have hζ : ∀ μ ν : Fin M, thc.zeta μ ν = ∑ r : Fin E.R, ∑ c : Fin E.C,
      (E.fQ r.val c.val : ℝ) * (g r c μ * g r c ν) := by
    intro μ ν
    rw [hz]
    simp only [Matrix.sum_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
    rfl
  have hT4 : ∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν *
      ((thc.chi μ ⬝ᵥ thc.chi ν - projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) *
        projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) =
      ∑ r ∈ range E.R, ∑ c ∈ range E.C, (E.fQ r c : ℝ) * ∑ b ∈ range E.B, (E.wQ r c b : ℝ) *
        ∑ b' ∈ range E.B, (E.wQ r c b' : ℝ) *
          E.yR colR (E.kc (r * E.B + b)) (E.kc (r * E.B + b')) := by
    have h1 : ∑ σ : Fin 2, ∑ μ : Fin M, ∑ ν : Fin M, thc.zeta μ ν *
        ((thc.chi μ ⬝ᵥ thc.chi ν - projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) *
          projDot Q (occ σ)ᶜ (thc.chi μ) (thc.chi ν)) =
        ∑ μ : Fin M, ∑ ν : Fin M, ∑ r : Fin E.R, ∑ c : Fin E.C, (E.fQ r.val c.val : ℝ) *
          (g r c μ * (g r c ν * E.yR colR (E.kc μ.val) (E.kc ν.val))) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [← Finset.mul_sum, hpair, hζ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      ring
    rw [h1, sum4_comm]
    refine fin_range _ _ fun r ↦ ?_
    refine fin_range _ _ fun c ↦ ?_
    simp only [← Finset.mul_sum]
    congr 1
    rw [← hgsum r c (fun m ↦ ∑ b' ∈ range E.B, (E.wQ r c b' : ℝ) *
      E.yR colR (E.kc m) (E.kc (r * E.B + b')))]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    exact hgsum r c (fun m ↦ E.yR colR (E.kc μ.val) (E.kc m))
  have hE : 2 * rotDetEnergy thc Q occ = E.oneR colR + ∑ r ∈ range E.R, E.blockR colR r := by
    rw [hred]
    rw [hT1, hT2, hT3, hT4]
    simp only [oneR, blockR, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hup : (E.evalUp : ℝ) = (E.oneUp : ℝ) + ∑ r ∈ range E.R, (E.blockUp r : ℝ) := by
    unfold evalUp
    rw [list_range_sum]
    push_cast
    rfl
  rw [hup, show 2 * (eS : ℝ) * rotDetEnergy thc Q occ = eS * (2 * rotDetEnergy thc Q occ) by ring,
    hE, mul_add, Finset.mul_sum]
  exact add_le_add (E.oneR_le colR hc) (Finset.sum_le_sum fun r _ ↦ E.blockR_le colR hc r)

/-- Corollary: `rotDetEnergy thc Q occ ≤ evalUp / (2 eS)`. -/
theorem rotDetEnergy_le_evalUp' {M : ℕ} (thc : THCFactorization E.N M)
    (Q : Matrix (Fin E.N) (Fin E.N) ℝ) (hQ : Qᵀ * Q = 1) (occ : Fin 2 → Finset (Fin E.N))
    (Vl : Fin 2 → List ℕ) (hv : E.VirtOK occ Vl) (hc : E.ColsOK (colQ Q Vl)) (hN : 0 < E.N)
    (hM : M = E.R * E.B)
    (hchi : ∀ μ : Fin M, thc.chi μ = E.chiK (E.kc μ.val))
    (hh : thc.h1eMod = ∑ j : Fin E.J, (E.aQ j.val : ℝ) • vecMulVec (E.chiK (E.vc j.val))
        (E.chiK (E.vc j.val)) + ∑ μ : Fin M, (E.αQ μ.val : ℝ) • vecMulVec (thc.chi μ) (thc.chi μ))
    (hz : thc.zeta = ∑ r : Fin E.R, ∑ c : Fin E.C, (E.fQ r.val c.val : ℝ) •
        vecMulVec (fun μ : Fin M ↦ if μ.val / E.B = r.val then (E.wQ r.val c.val (μ.val % E.B) : ℝ) else 0)
          (fun μ : Fin M ↦ if μ.val / E.B = r.val then (E.wQ r.val c.val (μ.val % E.B) : ℝ) else 0)) :
    rotDetEnergy thc Q occ ≤ (E.evalUp : ℝ) / (2 * eS) := by
  rw [le_div_iff₀ (mul_pos two_pos eS_posR), mul_comm]
  exact E.rotDetEnergy_le_evalUp thc Q hQ occ Vl hv hc hN hM hchi hh hz

/-- Virtual columns of `E` taken from `colsEval` (transposed to column-major). -/
def colsOfRot (N : ℕ) (V : List ℕ) (gs : List (Fin N × Fin N × ℚ)) : List (List SN) :=
  (List.range V.length).map fun a ↦ (List.range N).map fun p ↦ ((colsEval N V gs).getD p []).getD a SN.zero

/-- `ColsOK` from `colsEval_sound` when the columns are `colsOfRot` and `Q = pyGivensProd`. -/
theorem colsOK_of_rot (gs : List (Fin E.N × Fin E.N × ℚ)) (hne : ∀ g ∈ gs, g.1 ≠ g.2.1)
    (Vl : Fin 2 → List ℕ) (hbnd : ∀ σ, ∀ x ∈ Vl σ, x < E.N)
    (hcols : ∀ σ, E.cols σ = colsOfRot E.N (Vl σ) gs) (hr : E.rQ = 2 * gs.length) :
    E.ColsOK (colQ (pyGivensProd E.N gs) Vl) := by
  constructor
  · intro σ a ha
    rw [hcols σ] at ha ⊢
    unfold colsOfRot at ha ⊢
    rw [getD_map_range _ _ _ _ (by simpa using ha)]
    simp
  · intro σ a p ha hp
    rw [hcols σ] at ha ⊢
    unfold colsOfRot at ha ⊢
    have ha' : a < (Vl σ).length := by simpa using ha
    rw [getD_map_range _ _ _ _ ha', getD_map_range _ _ _ _ hp]
    have hq : (Vl σ).getD a 0 < E.N := hbnd σ _ (by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha', Option.getD_some]
      exact List.getElem_mem ha')
    have hsome : (Vl σ)[a]? = some ((⟨(Vl σ).getD a 0, hq⟩ : Fin E.N).val) := by
      simp [List.getD_eq_getElem?_getD, ha']
    have := colsEval_sound (Vl σ) gs hne ⟨p, hp⟩ a ⟨(Vl σ).getD a 0, hq⟩ hsome
    simp only [colQ, Qe, dif_pos (And.intro hp hq), hr]
    push_cast
    exact this

end EvIn

end QC14.E8Eval
