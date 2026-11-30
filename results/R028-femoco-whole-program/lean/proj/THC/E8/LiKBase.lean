/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.LiInst

/-!
# Li kernel check, base (QC14 P8)

Hand-written helpers for the generated checkpoint modules `THC.E8.LiK*`: decidable equality of the evaluator
data, short literal constructors, the kernel-form wrappers (`seg_of_loop`, `leafS_of_K`, `row_of_K`) that turn a
`decide +kernel` check of a continuation-form computation into an equation of the plain form, the symmetry of
`pairS` and the symmetric fill `symFill` of the pair matrix (only the upper triangle is computed).
-/

@[expose] public section

namespace QC14.E8.LiK

open QC14.E8Eval QC14.E8.LiInst QC14.E8.LiCert QC14.E8.LiSpec

deriving instance DecidableEq for SN
deriving instance DecidableEq for Bl
deriving instance DecidableEq for LD

/-- Nonnegative literal. -/
def sp (m : ℕ) : SN := ⟨false, m⟩

/-- Negative-sign literal. -/
def sn (m : ℕ) : SN := ⟨true, m⟩

/-- Ball literal. -/
def bl (m : SN) (r : ℕ) : Bl := ⟨m, r⟩

/-! ## List form of the one-body leaf weights

`liAlphaQ` sums over `Fin` through `Finset.univ`, which the kernel reduces slowly and with much memory. `alphaL`
is the same value with `List.range` sums. -/

lemma sum_range_list (f : ℕ → ℚ) : ∀ n, ∑ i ∈ Finset.range n, f i = ((List.range n).map f).sum
  | 0 => by simp
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_list f n, List.range_succ, List.map_append, List.sum_append]
    simp

lemma sum_fin_list (n : ℕ) (g : Fin n → ℚ) :
    ∑ c, g c = ((List.range n).map fun c ↦ if h : c < n then g ⟨c, h⟩ else 0).sum := by
  rw [← sum_range_list, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun c _ ↦ by simp

/-- `WTilde` with a list sum. -/
def WTildeL (r : Fin 15) (c : Fin 19) : ℚ :=
  wTilde r c 57 - ((List.range 57).map fun b ↦ if h : b < 57 then wTilde r c (Fin.castSucc ⟨b, h⟩) else 0).sum

lemma WTilde_eq (r : Fin 15) (c : Fin 19) : WTilde r c = WTildeL r c := by
  unfold WTilde WTildeL
  exact congrArg (wTilde r c 57 - ·) (sum_fin_list 57 _)

/-- `liAlphaQ` with list sums. -/
def alphaL (μ : ℕ) : ℚ :=
  if h : μ < 855 then
    ((List.range 19).map fun c ↦ if hc : c < 19 then
      fOuter ⟨μ / 57, by omega⟩ ⟨c, hc⟩ * WTildeL ⟨μ / 57, by omega⟩ ⟨c, hc⟩ *
        wTilde ⟨μ / 57, by omega⟩ ⟨c, hc⟩ ⟨μ % 57, by omega⟩ else 0).sum
  else 0

lemma alpha_eq : liAlphaQ = alphaL := by
  funext μ
  unfold liAlphaQ alphaL
  split_ifs with h
  · rw [sum_fin_list]
    simp only [WTilde_eq]
  · rfl

/-- Replacing the columns and the one-body leaf weights of an instance by equal ones. -/
lemma EvIn_ext_cols_alpha (E : EvIn) (c : Fin 2 → List (List SN)) (a : ℕ → ℚ) (hc : E.cols = c)
    (ha : E.αQ = a) : E = { E with cols := c, αQ := a } := by
  subst hc ha
  rfl

/-! ## Kernel-form wrappers -/

lemma seg_of_loop (N n : ℕ) (gs : List (Fin N × Fin N × ℚ)) (R R' : List (List SN))
    (h : loopK N n gs.reverse R (fun x ↦ decide (x = R')) = true) :
    gs.foldr (fun g R ↦ rotS N n g R) R = R' := by
  rw [loopK_eq, List.foldl_reverse] at h
  exact of_decide_eq_true h

lemma leafS_of_K (E : EvIn) (k : ℕ → ℕ) (d : LD) (h : E.leafK k (fun x ↦ decide (x = d)) = true) :
    E.leafS k = d := by
  rw [EvIn.leafK_eq] at h
  exact of_decide_eq_true h

lemma row_of_K (E : EvIn) (d : LD) (Ds : List LD) (U : List Bl)
    (h : mapK (fun d' c ↦ E.pairK d d' c) Ds (fun ys ↦ decide (ys = U)) = true) :
    Ds.map (E.pairS d) = U := by
  rw [mapK_eq _ (E.pairS d) (fun d' c ↦ E.pairK_eq d d' c)] at h
  exact of_decide_eq_true h

lemma onen_of_K (E : EvIn) (q : ℚ) (k : ℕ → ℕ) (b : Bl)
    (h : E.leafK k (fun d ↦ decide ((ratBl q).mul d.n = b)) = true) : (ratBl q).mul (E.leafS k).n = b := by
  rw [EvIn.leafK_eq] at h
  exact of_decide_eq_true h

lemma int_of_K (x y : ℤ) (h : decide (x = y) = true) : x = y := of_decide_eq_true h

/-! ## Lists -/

lemma getD_eq_get {α : Type*} (l : List α) (d : α) (i : ℕ) (h : i < l.length) : l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

lemma map_range_congr {α : Type*} (n : ℕ) (f g : ℕ → α) (h : ∀ i < n, f i = g i) :
    (List.range n).map f = (List.range n).map g :=
  List.map_congr_left fun i hi ↦ h i (List.mem_range.mp hi)

lemma map_range_getD {α : Type*} (l : List α) (d : α) : (List.range l.length).map (fun i ↦ l.getD i d) = l := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, h2]

/-! ## Symmetry of the pair balls -/

lemma dotGo_comm : ∀ (xs ys : List SN) (P Q la lb : ℕ) (k : ℕ → ℕ → ℕ → ℕ → Bl),
    dotGo xs ys P Q la lb k = dotGo ys xs P Q lb la (fun P Q la lb ↦ k P Q lb la)
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, _ => rfl
  | _ :: _, [], _, _, _, _, _ => rfl
  | x :: xs, y :: ys, P, Q, la, lb, k => by
    simp only [dotGo, strictNat_eq, Nat.mul_comm x.mag y.mag, Bool.xor_comm x.neg y.neg]
    cases Bool.xor y.neg x.neg <;> simp only [Bool.cond_true, Bool.cond_false, dotGo_comm xs ys]

lemma dotV_comm (xs ys : List SN) (ra rb : ℕ) (h : xs.length = ys.length) :
    dotV xs ys ra rb = dotV ys xs rb ra := by
  unfold dotV
  rw [dotGo_comm]
  congr 1
  funext P Q la lb
  rw [h]
  congr 2
  ring_nf

lemma pairS_comm (E : EvIn) (d d' : LD) (hL : d.L.length = d'.L.length) (h0 : d.U0.length = d'.U0.length)
    (h1 : d.U1.length = d'.U1.length) : E.pairS d d' = E.pairS d' d := by
  unfold EvIn.pairS
  rw [dotV_comm d.L d'.L _ _ hL, dotV_comm d.U0 d'.U0 _ _ h0, dotV_comm d.U1 d'.U1 _ _ h1]

/-- Pair matrix from its upper triangle: row `b` of `U` lists the entries `b' ≥ b`. -/
def symFill (U : List (List Bl)) (n : ℕ) : List (List Bl) :=
  (List.range n).map fun b ↦
    (List.range b).map (fun a ↦ (U.getD a []).getD (b - a) Bl.zero) ++ U.getD b []

lemma map_take_drop {α β : Type*} (f : α → β) (l : List α) (b : ℕ) :
    l.map f = (l.take b).map f ++ (l.drop b).map f := by
  rw [← List.map_append, List.take_append_drop]

lemma pairM_symFill (E : EvIn) (D : List LD) (U : List (List Bl)) (n nL n0 n1 : ℕ) (hn : D.length = n)
    (hlen : ∀ d ∈ D, d.L.length = nL ∧ d.U0.length = n0 ∧ d.U1.length = n1)
    (hU : ∀ b < n, (D.drop b).map (E.pairS (D.getD b LD.dflt)) = U.getD b []) :
    E.pairM D = symFill U n := by
  subst hn
  unfold EvIn.pairM symFill
  apply List.ext_getElem
  · simp
  intro b h1 h2
  have hb : b < D.length := by simpa using h1
  simp only [List.getElem_map, List.getElem_range]
  have hUb := hU b hb
  rw [getD_eq_get _ _ _ hb] at hUb
  show List.map (E.pairS D[b]) D = _
  rw [map_take_drop _ _ b, hUb]
  congr 1
  apply List.ext_getElem
  · simp; omega
  intro a ha1 ha2
  have hab : a < b := by simpa using ha2
  have haD : a < D.length := by omega
  simp only [List.getElem_map, List.getElem_take, List.getElem_range]
  have hUa := hU a haD
  rw [getD_eq_get _ _ _ haD] at hUa
  rw [← hUa]
  have hba : b - a < (D.drop a).length := by simp; omega
  rw [getD_eq_get _ _ _ (by simpa using hba), List.getElem_map, List.getElem_drop]
  have e : a + (b - a) = b := by omega
  simp only [e]
  obtain ⟨hL, h0, h1⟩ := hlen _ (List.getElem_mem hb)
  obtain ⟨hL', h0', h1'⟩ := hlen _ (List.getElem_mem haD)
  exact pairS_comm E _ _ (hL.trans hL'.symm) (h0.trans h0'.symm) (h1.trans h1'.symm)

/-! ## Block core with the leaf weight balls given as a list

The kernel evaluates `ratBl (αQ μ)` slowly (about 0.8 s each, and 57 in one declaration exceed 6 GB), so they are
checked one per declaration and passed to the block check as the literal `A`. -/

/-- `blockCore` with `ratBl (E.αQ (r * E.B + b))` read from `A`. -/
def blockCoreA (E : EvIn) (r : ℕ) (A : List Bl) (D : List LD) (Y : List (List Bl)) (W : List (List SN)) : Bl :=
  forceL forceBl (D.map LD.n) fun nb ↦ forceL forceSN (nb.map Bl.m) fun nm ↦ strictNat (maxR nb) fun nr ↦
  ((sumBl ((List.range E.B).map fun b ↦ (A.getD b Bl.zero).mul (nb.getD b Bl.zero))).dbl).add
  ((sumBl ((List.range E.C).map fun c ↦ (ratBl (E.fQ r c)).mul (dotV (W.getD c []) nm 1 nr).sq)).add
   (sumBl ((List.range E.C).map fun c ↦
      forceL forceBl (Y.map fun Yb ↦ dotV (W.getD c []) (Yb.map Bl.m) 1 (maxR Yb)) fun I ↦
      (ratBl (E.fQ r c)).mul (dotV (W.getD c []) (I.map Bl.m) 1 (maxR I)))))

lemma blockCore_A (E : EvIn) (r : ℕ) (A : List Bl) (D : List LD) (Y : List (List Bl)) (W : List (List SN))
    (hA : (List.range E.B).map (fun b ↦ ratBl (E.αQ (r * E.B + b))) = A) :
    E.blockCore r D Y W = blockCoreA E r A D Y W := by
  subst hA
  have h : ∀ nb : List Bl,
      (List.range E.B).map (fun b ↦ (ratBl (E.αQ (r * E.B + b))).mul (nb.getD b Bl.zero)) =
      (List.range E.B).map (fun b ↦ ((((List.range E.B).map fun b ↦ ratBl (E.αQ (r * E.B + b)))).getD b
        Bl.zero).mul (nb.getD b Bl.zero)) :=
    fun nb ↦ map_range_congr _ _ _ fun b hb ↦ by simp [List.getD_eq_getElem?_getD, hb]
  unfold EvIn.blockCore blockCoreA
  simp only [forceLBl_eq, forceLSN_eq, strictNat_eq]
  rw [h]

end QC14.E8.LiK
