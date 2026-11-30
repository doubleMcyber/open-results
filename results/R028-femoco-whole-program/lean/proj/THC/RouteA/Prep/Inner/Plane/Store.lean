/-
QC14 route A, unit U6 phase 4: store-free dynamic circuits and the clean bridge.
-/
module

public import THC.RouteA.Prep.Inner.Bank.Tree
public import THC.RouteA.Engine.CleanDyn
public import THC.RouteA.Select.PrefixStep

/-!
# Li inner PREP, phase 4: store-free bridge

`StoreFree v P`: on assertions that ignore `v`, `wp P` acts pointwise on the post value. Circuits,
X-measured unloads and the class-bank compute and erase are store free. A Toffoli-free store-free
circuit that steps the clean projector `P0` to `embed U * P0` realizes `U` cleanly.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QC14.RouteA.Select.Prefix (SubspaceStepU)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder Circuit.Notation

local instance (priority := 1000000) instNeZeroTwoPowP12U6DStore (k : ℕ) : NeZero (2 ^ k) :=
  ⟨(Nat.two_pow_pos k).ne'⟩

/-- On `v`-invariant assertions `wp P` is a pointwise map of the post value. -/
def StoreFree {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (P : DynamicCircuit Var n) : Prop :=
  ∃ F : Observable (Fin (2 ^ n)) → Observable (Fin (2 ^ n)),
    ∀ Θ : QCAssertion Var (2 ^ n), (∀ σ val, Θ (Function.update σ v val) = Θ σ) →
      ∀ σ, wp P.compile Θ σ = F (Θ σ)

theorem StoreFree.circuit {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (c : Circuit n) : StoreFree v (.circuit c : DynamicCircuit Var n) :=
  ⟨qcQAssignObsMap c.eval, fun Θ _ σ ↦ by simp [qcWpQAssign]⟩

theorem StoreFree.identity {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var) :
    StoreFree v (.identity : DynamicCircuit Var n) :=
  ⟨id, fun _ _ _ ↦ rfl⟩

theorem StoreFree.seq {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} {v : Var}
    {P₁ P₂ : DynamicCircuit Var n} (h₁ : StoreFree v P₁) (h₂ : StoreFree v P₂) :
    StoreFree v (.seq P₁ P₂) := by
  obtain ⟨F₁, hF₁⟩ := h₁
  obtain ⟨F₂, hF₂⟩ := h₂
  refine ⟨F₁ ∘ F₂, fun Θ hΘ σ ↦ ?_⟩
  have hinv : ∀ σ val, wp P₂.compile Θ (Function.update σ v val) = wp P₂.compile Θ σ :=
    fun σ val ↦ by rw [hF₂ Θ hΘ, hF₂ Θ hΘ, hΘ]
  rw [DynamicCircuit.compile_seq, wp_qSeq, hF₁ _ hinv, hF₂ Θ hΘ]
  rfl

theorem StoreFree.remeasure {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} {v : Var}
    (q : Wire n) {P : DynamicCircuit Var n} (h : StoreFree v P) :
    StoreFree v (XMeasCircuit.remeasureIfDyn v q P) := by
  obtain ⟨F, hF⟩ := h
  refine ⟨fun M ↦ wp (XMeasCircuit.remeasureIfDyn v q P).compile (fun _ ↦ M) (fun _ ↦ 0),
    fun Θ hΘ σ ↦ ?_⟩
  apply Subtype.ext
  dsimp only
  rw [XMeasCircuit.wp_remeasureIfDyn_apply, XMeasCircuit.wp_remeasureIfDyn_apply, hΘ,
    hF Θ hΘ, hF (fun _ ↦ Θ σ) (fun _ _ ↦ rfl), hΘ]

theorem StoreFree.xMeasUnload {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (q : Wire n) (c : Circuit n) :
    StoreFree v (XMeasCircuit.xMeasUnloadWireDyn v q (.circuit c) : DynamicCircuit Var n) :=
  StoreFree.seq (StoreFree.circuit v _)
    (StoreFree.remeasure q (StoreFree.seq (StoreFree.circuit v _) (StoreFree.circuit v _)))

theorem StoreFree.splitsEnc {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ} (v : Var)
    (A : Fin w → Wire n) (S : ℕ → Wire n) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (r : ℕ), StoreFree v (splitsEnc (Var := Var) A S r l)
  | [], _ => StoreFree.identity v
  | (p, d, _) :: t, r => by
    refine StoreFree.seq ?_ (StoreFree.splitsEnc v A S t (r + 2))
    unfold splitDyn
    split_ifs
    · exact StoreFree.seq (StoreFree.circuit v _) (StoreFree.circuit v _)
    · exact StoreFree.identity v
    · exact StoreFree.identity v

theorem StoreFree.splitsDec {Var : Type} [Fintype Var] [DecidableEq Var] {n w : ℕ} (v : Var)
    (A : Fin w → Wire n) (S : ℕ → Wire n) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (r : ℕ), StoreFree v (splitsDec (Var := Var) v A S r l)
  | [], _ => StoreFree.identity v
  | (p, d, _) :: t, r => by
    refine StoreFree.seq (StoreFree.splitsDec v A S t (r + 2)) ?_
    unfold unsplitDyn
    split_ifs
    · exact StoreFree.seq (StoreFree.circuit v _) (StoreFree.xMeasUnload v _ _)
    · exact StoreFree.identity v
    · exact StoreFree.identity v

theorem StoreFree.encDyn {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n) :
    StoreFree v (B.encDyn (Var := Var) A S) :=
  StoreFree.seq (StoreFree.circuit v _)
    (StoreFree.seq (StoreFree.splitsEnc v A S _ _) (StoreFree.circuit v _))

theorem StoreFree.decDyn {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} (v : Var)
    (B : ClassBank) (A : Fin B.w → Wire n) (S : ℕ → Wire n) :
    StoreFree v (B.decDyn v A S) :=
  StoreFree.seq (StoreFree.circuit v _)
    (StoreFree.seq (StoreFree.splitsDec v A S _ _) (StoreFree.circuit v _))

/-- Clean bridge: a Toffoli-free store-free circuit stepping the clean projector to
`U * clean projector` realizes `U` cleanly. -/
theorem cleanRealizes_of_step {Var : Type} [Fintype Var] [DecidableEq Var] {N k s : ℕ}
    (v : Var) (rAct : QRegister k N) (rScr : QRegister s N) (hdisj : rAct.DisjointWires rScr)
    (U : Unitary (2 ^ k)) (P : DynamicCircuit Var N) (htoff : P.count .TOFF = 0)
    (hsf : StoreFree v P)
    (hstep : SubspaceStepU (rScr.basisOutcomeProjector 0)
      ((rAct.embedUnitary U).1 * rScr.basisOutcomeProjector 0) P) :
    Solution.CleanDyn.CleanRealizes v rAct rScr U P := by
  obtain ⟨F, hF⟩ := hsf
  refine Solution.CleanDyn.CleanRealizes.mk_of_disjoint v rAct rScr hdisj U P htoff
    (fun Θ hΘ σ val ↦ by rw [hF Θ hΘ, hF Θ hΘ, hΘ]) (fun Θ hΘ ↦ ?_)
  funext σ
  obtain ⟨M', hM', hR⟩ := hstep (Θ σ)
  have hM'F : F (Θ σ) = M' := by
    have := congrFun hM' σ
    rwa [hF (fun _ ↦ Θ σ) (fun _ _ ↦ rfl)] at this
  apply Subtype.ext
  rw [restrictAssertionToZeroAncilla_coe, restrictAssertionToZeroAncilla_coe, hF Θ hΘ σ, hM'F]
  apply Subtype.ext
  have hP0 : (rScr.basisOutcomeProjector 0)ᴴ = rScr.basisOutcomeProjector 0 :=
    QRegister.basisOutcomeProjector_conjTranspose _ 0
  have hQ : (qcWpQAssign (rAct.embedUnitary U) Θ σ).1.1 =
      (rAct.embedUnitary U).1ᴴ * (Θ σ).1.1 * (rAct.embedUnitary U).1 := by
    simp [qcWpQAssign, qcQAssignObsMap, Matrix.star_eq_conjTranspose]
  change rScr.basisOutcomeProjector 0 * M'.1.1 * (rScr.basisOutcomeProjector 0)ᴴ =
    rScr.basisOutcomeProjector 0 * (qcWpQAssign (rAct.embedUnitary U) Θ σ).1.1 *
      (rScr.basisOutcomeProjector 0)ᴴ
  rw [hQ]
  rw [Matrix.conjTranspose_mul, hP0] at hR
  rw [hP0, hR]
  simp only [Matrix.mul_assoc]

end QC14.RouteA.Prep.Inner
