/-
Copyright 2026 doubleMcyber. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.E8.EvalBall
public import THC.E8.EvalLeaf
public import THC.E8.EvalReduce

/-!
# E8 Eval, evaluator (QC14 P8)

Kernel-friendly ball evaluator of `rotDetEnergy` through `rotDetEnergy_eq_reduced`, split per block of
leaves (`μ = r B + b`). Inputs (`EvIn`): leaf angles `kc μ p`, one-body angles `vc j p`, rational weights
`aQ j`, `αQ μ`, `fQ r c`, `wQ r c b`, fixed-point virtual columns `cols σ` (column `a` = list over rows `p`)
with uniform error `rQ`. `blockK r` is the ball of the block-`r` part of `2 E`, `oneK` the one-body part;
`blockUp r`, `oneUp` are the upper ends (at scale `eS`).

Each kernel function (`…K`) forces every shared intermediate to a literal (continuation style) and
equals its plain specification (`…S`) by the `…K_eq` lemmas.
-/

@[expose] public section

namespace QC14.E8Eval

open Finset Matrix QuantumComputation.Specs QC14.E8Generic
open scoped Matrix

/-- Evaluator inputs. -/
structure EvIn where
  N : ℕ
  R : ℕ
  B : ℕ
  C : ℕ
  J : ℕ
  kc : ℕ → ℕ → ℕ
  vc : ℕ → ℕ → ℕ
  aQ : ℕ → ℚ
  αQ : ℕ → ℚ
  fQ : ℕ → ℕ → ℚ
  wQ : ℕ → ℕ → ℕ → ℚ
  cols : Fin 2 → List (List SN)
  rQ : ℕ

/-- Per-leaf data: leaf midpoints, virtual projections per spin (uniform radii), occupation ball. -/
structure LD where
  L : List SN
  U0 : List SN
  r0 : ℕ
  U1 : List SN
  r1 : ℕ
  n : Bl

/-- Default leaf data. -/
def LD.dflt : LD := ⟨[], [], 0, [], 0, Bl.zero⟩

/-- Projection list of spin `σ`. -/
def LD.U (d : LD) (σ : Fin 2) : List SN := if σ.val = 0 then d.U0 else d.U1

/-- Projection radius of spin `σ`. -/
def LD.r (d : LD) (σ : Fin 2) : ℕ := if σ.val = 0 then d.r0 else d.r1

/-- Largest radius of a list of balls. -/
def maxR (bs : List Bl) : ℕ := bs.foldr (fun b acc ↦ max b.r acc) 0

/-- Square of a ball (argument forced once). -/
def Bl.sq (A : Bl) : Bl := forceBl A fun A ↦ A.mul A

lemma Bl.mem_sq {x : ℝ} {A : Bl} (hx : Bl.mem x A) : Bl.mem (x ^ 2) A.sq := by
  simp only [Bl.sq, forceBl_eq]; rw [pow_two]; exact Bl.mem_mul hx hx

lemma forceLSN_eq {β : Sort*} (xs : List SN) (k : List SN → β) : forceL forceSN xs k = k xs :=
  forceL_eq _ (fun x k ↦ forceSN_eq x k) xs k

lemma forceLBl_eq {β : Sort*} (xs : List Bl) (k : List Bl → β) : forceL forceBl xs k = k xs :=
  forceL_eq _ (fun x k ↦ forceBl_eq x k) xs k

namespace EvIn

variable (E : EvIn)

/-- Uniform leaf radius. -/
def rL : ℕ := 3 * E.N

/-- Leaf midpoints for the angle function `k`. -/
noncomputable def leafL (k : ℕ → ℕ) : List SN := leafEval ((List.range E.N).map k)

/-- Balls of the virtual projections `Σ_p Q p q_a χ_p` of a leaf. -/
def uBls (σ : Fin 2) (L : List SN) : List Bl :=
  (List.range (E.cols σ).length).map fun a ↦ dotV ((E.cols σ).getD a []) L E.rQ E.rL

/-- Occupation ball `2 - Σ_σ ‖P_σ χ‖²`. -/
def occB (U0 : List SN) (r0 : ℕ) (U1 : List SN) (r1 : ℕ) : Bl :=
  (Bl.ofNat 2).add (((dotV U0 U0 r0 r0).add (dotV U1 U1 r1 r1)).flip)

/-- Leaf data, plain form. -/
noncomputable def leafS (k : ℕ → ℕ) : LD :=
  ⟨E.leafL k, (E.uBls 0 (E.leafL k)).map Bl.m, maxR (E.uBls 0 (E.leafL k)),
    (E.uBls 1 (E.leafL k)).map Bl.m, maxR (E.uBls 1 (E.leafL k)),
    occB ((E.uBls 0 (E.leafL k)).map Bl.m) (maxR (E.uBls 0 (E.leafL k)))
      ((E.uBls 1 (E.leafL k)).map Bl.m) (maxR (E.uBls 1 (E.leafL k)))⟩

/-- Leaf data, kernel form. -/
noncomputable def leafK {β : Sort*} (k : ℕ → ℕ) (c : LD → β) : β :=
  forceL forceSN (E.leafL k) fun L ↦
  forceL forceBl (E.uBls 0 L) fun b0 ↦ forceL forceSN (b0.map Bl.m) fun U0 ↦ strictNat (maxR b0) fun r0 ↦
  forceL forceBl (E.uBls 1 L) fun b1 ↦ forceL forceSN (b1.map Bl.m) fun U1 ↦ strictNat (maxR b1) fun r1 ↦
  forceBl (occB U0 r0 U1 r1) fun n ↦ c ⟨L, U0, r0, U1, r1, n⟩

lemma leafK_eq {β : Sort*} (k : ℕ → ℕ) (c : LD → β) : E.leafK k c = c (E.leafS k) := by
  simp only [leafK, leafS, forceLSN_eq, forceLBl_eq, forceBl_eq, strictNat_eq]

/-- Pair ball `Σ_σ (χ·χ' - P_σ) P_σ`, plain form. -/
def pairS (d d' : LD) : Bl :=
  (((dotV d.L d'.L E.rL E.rL).add (dotV d.U0 d'.U0 d.r0 d'.r0).flip).mul
      (dotV d.U0 d'.U0 d.r0 d'.r0)).add
    (((dotV d.L d'.L E.rL E.rL).add (dotV d.U1 d'.U1 d.r1 d'.r1).flip).mul
      (dotV d.U1 d'.U1 d.r1 d'.r1))

/-- Pair ball, kernel form. -/
def pairK {β : Sort*} (d d' : LD) (c : Bl → β) : β :=
  forceBl (dotV d.L d'.L E.rL E.rL) fun O ↦ forceBl (dotV d.U0 d'.U0 d.r0 d'.r0) fun P0 ↦
  forceBl (dotV d.U1 d'.U1 d.r1 d'.r1) fun P1 ↦
  forceBl (((O.add P0.flip).mul P0).add ((O.add P1.flip).mul P1)) c

lemma pairK_eq {β : Sort*} (d d' : LD) (c : Bl → β) : E.pairK d d' c = c (E.pairS d d') := by
  simp only [pairK, pairS, forceBl_eq]

/-- Midpoints of the weight balls `w_rcb`, `b < B`. -/
def Wm (r c : ℕ) : List SN := (List.range E.B).map fun b ↦ (ratBl (E.wQ r c b)).m

/-- Block core from leaf data `D` (list over `b`), pair matrix `Y` (`Y[b][b']`) and weight
midpoints `W` (list over `c`, each a list over `b`): the block-`r` ball of
`2 Σ_b α n_b + Σ_c f_c (Σ_b w_cb n_b)² + Σ_c f_c Σ_b w_cb Σ_b' w_cb' Y_bb'`. -/
def blockCore (r : ℕ) (D : List LD) (Y : List (List Bl)) (W : List (List SN)) : Bl :=
  forceL forceBl (D.map LD.n) fun nb ↦ forceL forceSN (nb.map Bl.m) fun nm ↦ strictNat (maxR nb) fun nr ↦
  ((sumBl ((List.range E.B).map fun b ↦ (ratBl (E.αQ (r * E.B + b))).mul (nb.getD b Bl.zero))).dbl).add
  ((sumBl ((List.range E.C).map fun c ↦ (ratBl (E.fQ r c)).mul (dotV (W.getD c []) nm 1 nr).sq)).add
   (sumBl ((List.range E.C).map fun c ↦
      forceL forceBl (Y.map fun Yb ↦ dotV (W.getD c []) (Yb.map Bl.m) 1 (maxR Yb)) fun I ↦
      (ratBl (E.fQ r c)).mul (dotV (W.getD c []) (I.map Bl.m) 1 (maxR I)))))

/-- Leaf data of block `r`, plain. -/
noncomputable def blockD (r : ℕ) : List LD := (List.range E.B).map fun b ↦ E.leafS (E.kc (r * E.B + b))

/-- Pair matrix of a list of leaf data, plain. -/
def pairM (D : List LD) : List (List Bl) := D.map fun d ↦ D.map fun d' ↦ E.pairS d d'

/-- Block ball, kernel form: leaves, pair matrix and weights are forced once. -/
noncomputable def blockK (r : ℕ) : Bl :=
  mapK (fun b c ↦ E.leafK (E.kc (r * E.B + b)) c) (List.range E.B) fun D ↦
  mapK (fun d c ↦ mapK (fun d' c' ↦ E.pairK d d' c') D c) D fun Y ↦
  mapK (fun c k ↦ forceL forceSN (E.Wm r c) k) (List.range E.C) fun W ↦
  E.blockCore r D Y W

/-- One-body ball `2 Σ_j a_j n(v_j)`, plain. -/
noncomputable def oneS : Bl :=
  (sumBl ((List.range E.J).map fun j ↦ (ratBl (E.aQ j)).mul (E.leafS (E.vc j)).n)).dbl

/-- One-body ball, kernel form. -/
noncomputable def oneK : Bl :=
  (sumBl ((List.range E.J).map fun j ↦ E.leafK (E.vc j) fun d ↦ (ratBl (E.aQ j)).mul d.n)).dbl

/-- Upper end of a ball (scale `eS`). -/
def upOf (B : Bl) : ℤ := forceBl B fun B ↦ B.m.z + B.r

/-- Upper end of block `r` (scale `eS`). -/
noncomputable def blockUp (r : ℕ) : ℤ := upOf (E.blockK r)

/-- Upper end of the one-body part (scale `eS`). -/
noncomputable def oneUp : ℤ := upOf E.oneK

/-- The evaluator: `2 eS E ≤ evalUp` (sum of the per-block upper ends and the one-body upper end). -/
noncomputable def evalUp : ℤ := E.oneUp + ((List.range E.R).map E.blockUp).sum

/-- Same evaluator with the virtual columns forced to literals first (kernel entry point). -/
noncomputable def evalUpK : ℤ :=
  forceL (forceL forceSN) (E.cols 0) fun c0 ↦ forceL (forceL forceSN) (E.cols 1) fun c1 ↦
    evalUp { E with cols := fun σ ↦ if σ.val = 0 then c0 else c1 }

lemma getD_map_range {α : Type*} (f : ℕ → α) (n a : ℕ) (d : α) (h : a < n) :
    ((List.range n).map f).getD a d = f a := by
  simp [List.getD_eq_getElem?_getD, h]

lemma oneK_eq : E.oneK = E.oneS := by
  simp only [oneK, oneS, leafK_eq]

lemma blockDK_eq {β : Sort*} (r : ℕ) (k : List LD → β) :
    mapK (fun b c ↦ E.leafK (E.kc (r * E.B + b)) c) (List.range E.B) k = k (E.blockD r) :=
  mapK_eq _ (fun b ↦ E.leafS (E.kc (r * E.B + b))) (fun b c ↦ E.leafK_eq _ c) _ k

lemma pairMK_eq {β : Sort*} (D : List LD) (k : List (List Bl) → β) :
    mapK (fun d c ↦ mapK (fun d' c' ↦ E.pairK d d' c') D c) D k = k (E.pairM D) :=
  mapK_eq _ (fun d ↦ D.map fun d' ↦ E.pairS d d')
    (fun d c ↦ mapK_eq _ (fun d' ↦ E.pairS d d') (fun d' c' ↦ E.pairK_eq d d' c') D c) D k

lemma WK_eq {β : Sort*} (r : ℕ) (k : List (List SN) → β) :
    mapK (fun c k ↦ forceL forceSN (E.Wm r c) k) (List.range E.C) k =
      k ((List.range E.C).map (E.Wm r)) :=
  mapK_eq _ (E.Wm r) (fun c k ↦ forceLSN_eq _ k) _ k

lemma blockK_eq (r : ℕ) :
    E.blockK r = E.blockCore r (E.blockD r) (E.pairM (E.blockD r)) ((List.range E.C).map (E.Wm r)) := by
  simp only [blockK, blockDK_eq, pairMK_eq, WK_eq]

lemma evalUpK_eq : E.evalUpK = E.evalUp := by
  unfold evalUpK
  rw [forceL_eq _ (fun x k ↦ forceLSN_eq x k), forceL_eq _ (fun x k ↦ forceLSN_eq x k)]
  congr 1
  cases E with
  | mk N R B C J kc vc aQ αQ fQ wQ cols rQ =>
    simp only [EvIn.mk.injEq, true_and, and_true]
    funext σ
    fin_cases σ <;> rfl

end EvIn

end QC14.E8Eval
