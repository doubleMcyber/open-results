/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f,
Balanced160Core145.lean (`liftUnitVar`, `wp_liftUnitVar`) and CleanDyn.lean (`wp_measure_coe`),
for the Li SELECT slice.  Unit U7 phase J.
-/
module

public import THC.RouteA.Select.Slice
public import THC.RouteA.Engine.CleanDyn

/-!
# `SliceReloc`: clean transport of the Li pass to general registers

`liRelocDyn v P D` equals `liLiftUnit v (D.onRegister P)`.  Register relocation preserves
`CleanRealizes` (`CleanDyn.CleanRealizes.onRegister`) and so does the Unit-to-`Var` lift
(`cleanRealizes_liLiftUnit`, by the generalized weakest-precondition identity `wp_liLiftUnit`).
Together with scratch extension this gives `cleanRealizesSet_liSelectSlice_of`: every clean
realization of `liCanonicalSelectPass` on `(liPassMain, liPassScratch)` transports to
`liSelectSlice` on `(rMain, rScrUb)` with the witness placed through `liUBEmbed`.
-/

@[expose] public section

namespace QC14.RouteA.Select.Slice

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (CleanRealizesSet cleanRealizes_iff_set)
open QC14.RouteA.Select.Pass
open Operator QProg Matrix HermitianMat
open scoped Matrix ComplexOrder MatrixOrder

/-- Lift a `Unit`-variable dynamic circuit to `Var`: every measurement writes `v` and every guard
reads `v`. -/
def liLiftUnit {Var : Type} {n : ℕ} (v : Var) : DynamicCircuit Unit n → DynamicCircuit Var n :=
  DynamicCircuit.qcFold
    .circuit
    (fun _ r ↦ .measure v r)
    (fun cond t f ↦ DynamicCircuit.qcRawQIf (cond.pull (fun σ _ ↦ σ v)) t f)
    .seq

@[simp]
theorem liLiftUnit_circuit {Var : Type} {n : ℕ} (v : Var) (c : Circuit n) :
    liLiftUnit v (.circuit c) = .circuit c :=
  DynamicCircuit.qcFold_circuit _ _ _ _ c

@[simp]
theorem liLiftUnit_measure {Var : Type} {n : ℕ} (v : Var) (u : Unit) (r : QRegister 1 n) :
    liLiftUnit v (.measure u r) = .measure v r :=
  DynamicCircuit.qcFold_measure _ _ _ _ u r

@[simp]
theorem liLiftUnit_qIf {Var : Type} {n : ℕ} (v : Var) (cond : QCRawGuard Unit)
    (t f : DynamicCircuit Unit n) :
    liLiftUnit v (DynamicCircuit.qcRawQIf cond t f) =
      DynamicCircuit.qcRawQIf (cond.pull (fun σ _ ↦ σ v)) (liLiftUnit v t) (liLiftUnit v f) :=
  DynamicCircuit.qcFold_qIf _ _ _ _ cond t f

@[simp]
theorem liLiftUnit_seq {Var : Type} {n : ℕ} (v : Var) (p₁ p₂ : DynamicCircuit Unit n) :
    liLiftUnit v (.seq p₁ p₂) = .seq (liLiftUnit v p₁) (liLiftUnit v p₂) :=
  DynamicCircuit.qcFold_seq _ _ _ _ p₁ p₂

@[simp]
theorem count_liLiftUnit {Var : Type} {n a : ℕ} (v : Var) (g : PrimitiveGate a)
    (P : DynamicCircuit Unit n) :
    (liLiftUnit v P).count g = P.count g := by
  induction P using DynamicCircuit.qcInd with
  | circuit _ => simp
  | measure _ _ => simp
  | qIf _ _ _ iht ihf => simp [iht, ihf]
  | seq _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- `liRelocDyn` is relocation followed by the Unit-to-`Var` lift. -/
theorem liRelocDyn_eq_liLiftUnit {Var : Type} {n N : ℕ} (v : Var) (P : QRegister n N)
    (D : DynamicCircuit Unit n) :
    liRelocDyn v P D = liLiftUnit v (D.onRegister P) := by
  induction D using DynamicCircuit.qcInd with
  | circuit c => simp [liRelocDyn]
  | measure u r => simp [liRelocDyn]
  | qIf g t f iht ihf =>
      rw [DynamicCircuit.onRegister_qIf, liLiftUnit_qIf, ← iht, ← ihf]
      rcases g with ⟨b, inst⟩
      rfl
  | seq p q ihp ihq => simp [liRelocDyn, ihp, ihq]

/-- Public copy of the private `CleanDyn.wp_measure_coe`. -/
theorem liWp_measure_coe {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    [NeZero (2 ^ n)] (v : Var) (q : QRegister 1 n) (A : QCAssertion Var (2 ^ n))
    (σ : Store Var) :
    (wp (DynamicCircuit.measure v q).compile A σ).1 =
      ∑ o : Fin 2,
        (A (Store.subst σ v (Int.ofNat o.val))).1.conj (q.basisOutcomeProjector o)ᴴ := by
  rw [DynamicCircuit.compile_measure, QProg.measureRegister, qc_wp_qMeasure',
    qc_wp_qMeasure_apply, qc_qMeasure_obs_map_coe]
  simp [qc_qMeasure_outcome_herm_eq_conj]

/-- Weakest precondition of the Unit-to-`Var` lift, for every postcondition. -/
theorem wp_liLiftUnit {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ} [NeZero (2 ^ n)]
    (v : Var) (D : DynamicCircuit Unit n) (Θ : QCAssertion Var (2 ^ n)) (σ : Store Var) :
    wp (liLiftUnit v D).compile Θ σ =
      wp D.compile (fun τ ↦ Θ (Function.update σ v (τ ()))) (fun _ ↦ σ v) := by
  induction D using DynamicCircuit.qcInd generalizing Θ σ with
  | circuit c =>
      simp only [liLiftUnit_circuit, DynamicCircuit.compile_circuit,
        DynamicCircuit.qc_wp_circuit_compile, qcWpQAssign, Function.update_eq_self]
  | measure u r =>
      apply Subtype.ext
      rw [liLiftUnit_measure, liWp_measure_coe, liWp_measure_coe]
      refine Finset.sum_congr rfl fun o _ ↦ ?_
      simp [Store.subst_eq_update]
  | qIf cond t f iht ihf =>
      by_cases h0 : cond.holds (fun _ ↦ σ v) <;> simp [h0, iht, ihf]
  | seq p q ihp ihq =>
      simp only [liLiftUnit_seq, DynamicCircuit.compile_seq, wp]
      rw [ihp]
      have h2 : (fun τ : Store Unit ↦
            wp (liLiftUnit v q).compile Θ (Function.update σ v (τ ()))) =
          wp q.compile (fun τ ↦ Θ (Function.update σ v (τ ()))) := by
        funext τ
        rw [ihq]
        have hτ : (fun _ : Unit ↦ Function.update σ v (τ ()) v) = τ := by
          funext u
          cases u
          simp
        have hΦ : (fun τ' : Store Unit ↦
            Θ (Function.update (Function.update σ v (τ ())) v (τ' ()))) =
              fun τ' ↦ Θ (Function.update σ v (τ' ())) := by
          funext τ'
          rw [Function.update_idem]
        rw [hτ, hΦ]
      rw [h2]

/-- The Unit-to-`Var` lift preserves clean realization. -/
theorem cleanRealizes_liLiftUnit {Var : Type} [Fintype Var] [DecidableEq Var] {N k s : ℕ}
    [NeZero (2 ^ N)] (v : Var) {rAct : QRegister k N} {rScr : QRegister s N}
    {U : Unitary (2 ^ k)} {D : DynamicCircuit Unit N}
    (h : CleanDyn.CleanRealizes () rAct rScr U D) :
    CleanDyn.CleanRealizes v rAct rScr U (liLiftUnit v D) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by simp [h1], ?_, ?_, ?_⟩
  · intro Θ hΘ σ val
    rw [wp_liLiftUnit, wp_liLiftUnit]
    have hΦ : (fun τ : Store Unit ↦ Θ (Function.update (Function.update σ v val) v (τ ()))) =
        fun τ ↦ Θ (Function.update σ v (τ ())) := by
      funext τ
      rw [Function.update_idem]
    rw [hΦ]
    have hinv : ∀ (τ : Store Unit) (x : ℤ),
        (fun τ : Store Unit ↦ Θ (Function.update σ v (τ ()))) (Function.update τ () x) =
          (fun τ : Store Unit ↦ Θ (Function.update σ v (τ ()))) τ := by
      intro τ x
      simp only [hΘ]
    have hst : (fun _ : Unit ↦ Function.update σ v val v) =
        Function.update (fun _ : Unit ↦ σ v) () val := by
      funext u
      cases u
      simp
    rw [hst]
    exact h2 _ hinv (fun _ ↦ σ v) val
  · intro Θ hΘ
    funext σ
    apply Subtype.ext
    rw [restrictAssertionToZeroAncilla_coe, restrictAssertionToZeroAncilla_coe, wp_liLiftUnit]
    have hΦ : (fun τ : Store Unit ↦ Θ (Function.update σ v (τ ()))) = fun _ ↦ Θ σ := by
      funext τ
      exact hΘ σ (τ ())
    rw [hΦ]
    have := congrArg (fun A ↦ (A (fun _ : Unit ↦ σ v)).1) (h3 (fun _ ↦ Θ σ) (fun _ _ ↦ rfl))
    simp only [restrictAssertionToZeroAncilla_coe] at this
    rw [this]
    rfl
  · intro Θ
    funext σ
    apply Subtype.ext
    rw [restrictAssertionToZeroAncilla_coe, restrictAssertionToZeroAncilla_coe, wp_liLiftUnit,
      wp_liLiftUnit]
    have hΦ : (fun τ : Store Unit ↦
          restrictAssertionToZeroAncilla Θ rScr (Function.update σ v (τ ()))) =
        restrictAssertionToZeroAncilla (fun τ ↦ Θ (Function.update σ v (τ ()))) rScr := by
      funext τ
      apply Subtype.ext
      simp only [restrictAssertionToZeroAncilla_coe]
    rw [hΦ]
    have := congrArg (fun A ↦ (A (fun _ : Unit ↦ σ v)).1)
      (h4 (fun τ ↦ Θ (Function.update σ v (τ ()))))
    simpa only [restrictAssertionToZeroAncilla_coe] using this

theorem liSlicePlace_compose_main {N sUb : ℕ} (wOuter wInner2 : ℕ) (hs : 4096 ≤ sUb)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    (hdisj : rMain.DisjointWires rScrUb) :
    (liSlicePlace wOuter wInner2 hs rMain rScrUb hdisj).compose liPassMain =
      rMain.compose (liUBEmbed wOuter wInner2) := by
  apply QRegister.ext
  apply Function.Embedding.ext
  intro i
  have hi : liPassMain i = Fin.castAdd 4096 i := Fin.ext (by rw [liPassMain_val]; rfl)
  show liSlicePlace wOuter wInner2 hs rMain rScrUb hdisj (liPassMain i) = _
  rw [hi, liSlicePlace, QRegister.concat_apply_left]

theorem liSlicePlace_compose_scratch {N sUb : ℕ} (wOuter wInner2 : ℕ) (hs : 4096 ≤ sUb)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    (hdisj : rMain.DisjointWires rScrUb) :
    (liSlicePlace wOuter wInner2 hs rMain rScrUb hdisj).compose liPassScratch =
      rScrUb.compose (QRegister.block 0 4096 hs) := by
  apply QRegister.ext
  apply Function.Embedding.ext
  intro j
  have hj : liPassScratch j = Fin.natAdd (nUB 0 0 + 11) j := Fin.ext (by simp [liPassScratch])
  show liSlicePlace wOuter wInner2 hs rMain rScrUb hdisj (liPassScratch j) = _
  rw [hj, liSlicePlace, QRegister.concat_apply_right]

theorem disjointWires_compose_liUBEmbed {N sUb : ℕ} (wOuter wInner2 : ℕ)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    (hdisj : rMain.DisjointWires rScrUb) :
    (rMain.compose (liUBEmbed wOuter wInner2)).DisjointWires rScrUb := by
  rw [QRegister.disjoint_iff]
  intro i j
  rw [QRegister.compose_apply]
  exact hdisj.ne _ _

/-- Clean transport: a clean realization of the accepted pass gives one of `liSelectSlice`, with
witness `(liUBEmbed wOuter wInner2).embedUnitary U` on `rMain`. -/
theorem cleanRealizesSet_liSelectSlice_of {Var : Type} [Fintype Var] [DecidableEq Var]
    {N sUb : ℕ} (oddPass : Bool) (hs : 4096 ≤ sUb) (v : Var) (wOuter wInner2 : ℕ)
    (hGiPos : 0 < wInner2) (rMain : QRegister (nUB wOuter wInner2 + 11) N)
    (rScrUb : QRegister sUb N) (hdisj : rMain.DisjointWires rScrUb)
    {U : Unitary (2 ^ (nUB 0 0 + 11))}
    (h : CleanRealizesSet () liPassScratch.image (liPassMain.embedUnitary U)
      (liCanonicalSelectPass oddPass)) :
    CleanRealizesSet v rScrUb.image
      (rMain.embedUnitary ((liUBEmbed wOuter wInner2).embedUnitary U))
      (liSelectSlice oddPass hs v wOuter wInner2 hGiPos rMain rScrUb) := by
  have h0 : CleanDyn.CleanRealizes () liPassMain liPassScratch U
      (liCanonicalSelectPass oddPass) :=
    (cleanRealizes_iff_set () liPassMain liPassScratch U _).mpr h
  have h1 := CleanDyn.CleanRealizes.onRegister
    (liSlicePlace wOuter wInner2 hs rMain rScrUb hdisj) h0
  have h2 := cleanRealizes_liLiftUnit v h1
  rw [liSlicePlace_compose_main, liSlicePlace_compose_scratch] at h2
  have h3 := CleanDyn.CleanRealizes.extend_scr
    (disjointWires_compose_liUBEmbed wOuter wInner2 rMain rScrUb hdisj)
    (rScrUb.image_compose_subset _) h2
  have h4 := (cleanRealizes_iff_set v _ _ U _).mp h3
  rw [QRegister.embedUnitary_compose] at h4
  unfold liSelectSlice
  rw [dif_pos hdisj, liRelocDyn_eq_liLiftUnit]
  exact h4

end QC14.RouteA.Select.Slice
