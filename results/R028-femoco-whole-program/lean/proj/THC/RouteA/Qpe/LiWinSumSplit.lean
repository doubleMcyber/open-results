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


Modified 2026 (QC14 route A): splitting of `checkTwoGearRest` into separate kernel declarations.
-/
module

public import THC.RouteA.Qpe.LiWinRestSplit

/-!
# Chunking of `sumHiErrSq`
-/

@[expose] public section

set_option exponentiation.threshold 256

namespace QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Qpe.DihedralWalkQPE QC14.RouteA.Qpe.DihedralWalkQPE.SineWindowFlexM
  QC14.RouteA.Qpe.DihedralWalkQPE.PhaseSwar
open QC14.RouteA.Qpe.OuterWeights.SineWindowPrep (TrigCert withForcedNat withForcedNat_eq)

/-- The `k`-th term of `sumHiErrSq`. -/
def termHi (D : ℕ) (a0 a1 : AmpCert) (ampsHi : List AmpCert) (hiTrigs : List TrigCert)
    (k : ℕ) : ℕ :=
  let aEv := ampsHi.getD (2 * k) zeroAmpCert
  let aOd := ampsHi.getD (2 * k + 1) zeroAmpCert
  if k < D then
    let tr := hiTrigs.getD k zeroTrigCert
    let d0 := ampDiffBound aEv (mulAmpScalar a0 tr.sMid tr.eUlps)
    let d1 := ampDiffBound aOd (mulAmpScalar a1 tr.cMid tr.eUlps)
    d0 * d0 + d1 * d1
  else
    let d0 := ampZeroBound aEv
    let d1 := ampZeroBound aOd
    d0 * d0 + d1 * d1

/-- `f 0 + ... + f (n - 1)`. -/
def sumTerms (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => f n + sumTerms f n

theorem sumHiErrSq_eq (D : ℕ) (a0 a1 : AmpCert) (A : List AmpCert) (T : List TrigCert)
    (n acc : ℕ) : sumHiErrSq D a0 a1 A T n acc = acc + sumTerms (termHi D a0 a1 A T) n := by
  induction n generalizing acc with
  | zero => simp [sumHiErrSq, sumTerms]
  | succ k ih =>
      simp only [sumHiErrSq, withForcedNat_eq, ih, sumTerms, termHi]
      omega

theorem sumTerms_add (f : ℕ → ℕ) (a b : ℕ) :
    sumTerms f (a + b) = sumTerms f a + sumTerms (fun i ↦ f (a + i)) b := by
  induction b with
  | zero => simp [sumTerms]
  | succ k ih =>
      rw [← Nat.add_assoc]
      simp only [sumTerms, ih]
      omega

end QC14.RouteA.Qpe.TwoGearQPEPhase5.LiSplit
