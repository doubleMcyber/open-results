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
-/
module

public import THC.RouteA.Prep.Inner.Legs.Ideal

/-!
# Li inner PREP, phase 5: the spin-cancel mux commutes with the embedded swap
-/

@[expose] public section

namespace QC14.RouteA.Prep.Inner
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.BlockEncodingCore (muxUnitary)
open QC14.RouteA.Select (mMidUB nUB rMidUB rXo9UB asymMidMux liSpinCancelUBMux rOutUB rXoLoc
  rSigInLoc disjoint_rOutUB_rMidUB)
open Operator Matrix QProg

/-- A computational-basis mux commutes with an embedding disjoint from its control and target. -/
theorem liMux_comm_embed {n k_c k_t k_s : ℕ} (rC : QRegister k_c n) (rT : QRegister k_t n)
    (hd : rC.DisjointWires rT) (F : Fin (2 ^ k_c) → Unitary (2 ^ k_t)) (rS : QRegister k_s n)
    (hC : rC.DisjointWires rS) (hT : rT.DisjointWires rS) (A : Unitary (2 ^ k_s)) :
    muxUnitary rC rT hd F * rS.embedUnitary A = rS.embedUnitary A * muxUnitary rC rT hd F := by
  apply Subtype.ext
  show (∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F c).1) * rS.embedMatrix A.1 =
    rS.embedMatrix A.1 * ∑ c, rC.basisOutcomeProjector c * rT.embedMatrix (F c).1
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hc : rC.basisOutcomeProjector c * rS.embedMatrix A.1 =
      rS.embedMatrix A.1 * rC.basisOutcomeProjector c :=
    rC.embedMatrix_comm_of_disjoint rS hC (compProj c) A.1
  rw [Matrix.mul_assoc, rT.embedMatrix_comm_of_disjoint rS hT, ← Matrix.mul_assoc, hc,
    Matrix.mul_assoc]

/-- Disjoint inner registers stay disjoint under a common outer register. -/
theorem liCompose_disj {k a b n : ℕ} (outer : QRegister k n) {ra : QRegister a k}
    {rb : QRegister b k} (h : ra.DisjointWires rb) :
    (outer.compose ra).DisjointWires (outer.compose rb) :=
  QRegister.disjoint_iff.mpr fun i j hij ↦ h.ne i j (outer.wires.injective hij)

/-- `σ_in` (mid wire 24) is outside the 24 swapped mid wires. -/
theorem liSigIn_swap_disj : (rSigInLoc 18).DisjointWires liSwap24Loc :=
  QRegister.disjoint_iff.mpr fun i j hij ↦ by
    have hv := congrArg Fin.val hij
    have hj := j.isLt
    simp only [rSigInLoc, liSwap24Loc, QRegister.block_apply_val] at hv
    omega

/-- The spin-cancel mux commutes with the embedded swap. -/
theorem liSpinMux_comm_swap (wOuter : ℕ) :
    liSpinCancelUBMux wOuter 18 * (rMidUB wOuter 18).embedUnitary (liSwap24Loc.embedUnitary liInnerSwap) =
      (rMidUB wOuter 18).embedUnitary (liSwap24Loc.embedUnitary liInnerSwap) *
        liSpinCancelUBMux wOuter 18 := by
  rw [← QRegister.embedUnitary_compose, liSpinCancelUBMux]
  exact liMux_comm_embed _ _ _ _ _
    (((disjoint_rOutUB_rMidUB wOuter 18).compose_left _).compose_right _)
    (liCompose_disj _ liSigIn_swap_disj) _

end QC14.RouteA.Prep.Inner
