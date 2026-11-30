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

QC14 route A, unit U6 phase 5.

Modified 2026 (QC14 route A, unit U6 phase 5): `liProj_mul_ite` and the mux product proof are
adapted from DeepMind lean-discoveries a88de8f, BellPrelim.lean (`muxUnitary`).
-/
module

public import THC.RouteA.Prep.Inner.Legs.Count

/-!
# Li inner PREP, phase 5: mux algebra and lifted parts for the forward leg

Building blocks for `liInnerFwd_wp` (not proved in phase 5): products and constants of
computational-basis muxes, the initializer and the route as clean realizers on the full walk
register `rUB` with scratch `rScrUb`, and the right-factor rule for subspace steps.
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore (muxUnitary)
open QC14.RouteA.Select (mMidUB nUB rMidUB)
open Operator Matrix QProg

theorem liProj_mul_ite {k n : ℕ} (r : QRegister k n) (a b : Fin (2 ^ k)) :
    r.basisOutcomeProjector a * r.basisOutcomeProjector b =
      if a = b then r.basisOutcomeProjector a else 0 := by
  by_cases hab : a = b
  · subst hab; simp [r.basisOutcomeProjector_mul_self]
  · rw [ite_eq_right hab, QRegister.basisOutcomeProjector_eq_diagonal,
      QRegister.basisOutcomeProjector_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases ha : r.extractIndex i = a <;> simp [ha, hab]
    · simp [Matrix.diagonal_apply_ne _ hij]

/-- Muxes with the same control and target multiply pointwise. -/
theorem liMux_mul {n k_c k_t : ℕ} (rC : QRegister k_c n) (rT : QRegister k_t n)
    (hd : rC.DisjointWires rT) (F G : Fin (2 ^ k_c) → Unitary (2 ^ k_t)) :
    muxUnitary rC rT hd F * muxUnitary rC rT hd G = muxUnitary rC rT hd (fun c ↦ F c * G c) := by
  have hcomm (c : Fin (2 ^ k_c)) (A : Operator (2 ^ k_t)) :
      rC.basisOutcomeProjector c * rT.embedMatrix A =
        rT.embedMatrix A * rC.basisOutcomeProjector c :=
    rC.embedMatrix_comm_of_disjoint rT hd (compProj c) A
  apply Subtype.ext
  show (∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F c).1) *
      (∑ d, rC.basisOutcomeProjector d * rT.embedMatrix (G d).1) =
    ∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F c * G c).1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single c]
  · calc (rC.basisOutcomeProjector c * rT.embedMatrix (F c).1) *
          (rC.basisOutcomeProjector c * rT.embedMatrix (G c).1)
        = rC.basisOutcomeProjector c *
            (rT.embedMatrix (F c).1 * rC.basisOutcomeProjector c) * rT.embedMatrix (G c).1 := by
          simp only [Matrix.mul_assoc]
      _ = (rC.basisOutcomeProjector c * rC.basisOutcomeProjector c) *
            (rT.embedMatrix (F c).1 * rT.embedMatrix (G c).1) := by
          rw [← hcomm]; simp only [Matrix.mul_assoc]
      _ = rC.basisOutcomeProjector c * rT.embedMatrix (F c * G c).1 := by
          rw [rC.basisOutcomeProjector_mul_self, ← rT.embedMatrix_mul]; rfl
  · intro d _ hne
    calc (rC.basisOutcomeProjector c * rT.embedMatrix (F c).1) *
          (rC.basisOutcomeProjector d * rT.embedMatrix (G d).1)
        = rT.embedMatrix (F c).1 *
            (rC.basisOutcomeProjector c * rC.basisOutcomeProjector d) * rT.embedMatrix (G d).1 := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = 0 := by rw [liProj_mul_ite, ite_eq_right hne.symm, mul_zero, zero_mul]
  · simp

/-- A mux with a constant family is the plain embedding on the target. -/
theorem liMux_const {n k_c k_t : ℕ} (rC : QRegister k_c n) (rT : QRegister k_t n)
    (hd : rC.DisjointWires rT) (A : Unitary (2 ^ k_t)) :
    muxUnitary rC rT hd (fun _ ↦ A) = rT.embedUnitary A := by
  apply Subtype.ext
  show ∑ c, rC.basisOutcomeProjector c * rT.embedMatrix A.1 = rT.embedMatrix A.1
  rw [← Finset.sum_mul, rC.sum_basisOutcomeProjector, one_mul]

/-- Subspace steps are stable under a common right factor. -/
theorem liStep_mul_right {Var : Type} [Fintype Var] [DecidableEq Var] {n : ℕ}
    {R₀ R₁ : Operator (2 ^ n)} {d : DynamicCircuit Var n} (V : Operator (2 ^ n))
    (h : Select.Prefix.SubspaceStepU R₀ R₁ d) :
    Select.Prefix.SubspaceStepU (R₀ * V) (R₁ * V) d := fun M ↦ by
  obtain ⟨M', h1, h2⟩ := h M
  refine ⟨M', h1, ?_⟩
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc Vᴴ * R₀ᴴ * M'.1.1 * (R₀ * V) = Vᴴ * (R₀ᴴ * M'.1.1 * R₀) * V := by
        simp only [Matrix.mul_assoc]
    _ = Vᴴ * (R₁ᴴ * M.1.1 * R₁) * V := by rw [h2]
    _ = Vᴴ * R₁ᴴ * M.1.1 * (R₁ * V) := by simp only [Matrix.mul_assoc]

section
variable {Var : Type} [Fintype Var] [DecidableEq Var] {N wOuter sUb : ℕ} [NeZero (2 ^ N)]
  (v : Var) (rUB : QRegister (nUB wOuter 18) N) (rScrUb : QRegister sUb N) (h : 768 ≤ sUb)
  (hDisj : rUB.DisjointWires rScrUb)
include hDisj

/-- The forward initializer realizes `liInnerInit11` on the mid wires of `rUB`. -/
theorem liLegInitFwd_cleanUB :
    CleanDyn.CleanRealizes v rUB rScrUb ((rMidUB wOuter 18).embedUnitary
      (liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21))))
      (liLegInitFwd v rUB rScrUb h) :=
  (liInnerInitFwd_clean v liInnerWord21 (liLegMid rUB) (liLegAux rScrUb h) (by omega)
    (liLegMid_aux_disj rUB rScrUb h hDisj)).subregister hDisj
    (QRegister.image_compose_subset _ _)

/-- The backward initializer realizes the inverse. -/
theorem liLegInitBwd_cleanUB :
    CleanDyn.CleanRealizes v rUB rScrUb ((rMidUB wOuter 18).embedUnitary
      (liInnerInit11Loc.embedUnitary (liInnerInit11 (liInnerUniformWord liInnerWord21)))⁻¹)
      (liLegInitBwd v rUB rScrUb h) :=
  (liInnerInitBwd_clean v liInnerWord21 (liLegMid rUB) (liLegAux rScrUb h) (by omega)
    (liLegMid_aux_disj rUB rScrUb h hDisj)).subregister hDisj
    (QRegister.image_compose_subset _ _)

/-- The route realizes the involutive swap on the mid wires of `rUB`. -/
theorem liLegRoute_cleanUB :
    CleanDyn.CleanRealizes v rUB rScrUb ((rMidUB wOuter 18).embedUnitary
      (liSwap24Loc.embedUnitary liInnerSwap)) (liLegRoute v rUB rScrUb h) :=
  (liInnerRoute_clean v (liLegMid rUB) (liLegAux rScrUb h) (by omega)
    (liLegMid_aux_disj rUB rScrUb h hDisj)).subregister hDisj
    (QRegister.image_compose_subset _ _)

end

end QC14.RouteA.Prep.Inner
