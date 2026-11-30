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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, TwoGearCheck.lean, for the Li instance.
-/
module

public import THC.RouteA.Qpe.TwoGearCheck

/-!
# Split lemmas for `checkTwoGearRegime`

`checkTwoGearRegime d` evaluated by one `decide +kernel` exceeds the 4 GB module cap at Li. This
module rewrites it as tree-by-tree Möttönen steps plus `checkTwoGearRest`, a verbatim copy of the
checker body with the two cascade results as parameters, so each kernel check is a separate
declaration.
-/

@[expose] public section

set_option exponentiation.threshold 256

namespace QC14.RouteA.Qpe.TwoGearQPEPhase5
open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open Operator QProg Matrix HermitianMat Circuit Real
open QC14.RouteA.Qpe.DihedralWalkQPE
open QC14.RouteA.Qpe.DihedralWalkQPE.PhaseSwar
open QC14.RouteA.Qpe.DihedralWalkQPE.SineWindowFlexM

open OuterWeights.SineWindowPrep (
  SInt TrigCert VecApprox addTrig addTrig_valid count_wordToCircuit1_t count_wordToCircuit1_toff
  evolve_CNOT_ket evolve_H_ket evolve_X_ket evolve_Z_ket iterDoubleTrig iterDoubleTrig_valid
  ket_basisBits mkStrictSInt mkStrictSInt_eq qubitX_mul_ryUnitary_mul_qubitX ryUnitary
  ryUnitary_mul scale24 su2RealUnitary withForcedBool withForcedBool_eq withForcedNat
  withForcedNat_eq withForcedTrigRes withForcedTrigRes_eq wordToCircuit1)
open scoped Matrix BigOperators Matrix.Norms.L2Operator

deriving instance DecidableEq for OuterWeights.SineWindowPrep.TrigCert
deriving instance DecidableEq for AmpCert

namespace LiSplit

/-- `checkTwoGearRegime` with the high and low cascade results `rHi`, `rLo` as parameters. -/
def checkTwoGearRest (d : TwoGearRegimeData) (rHi rLo : Bool × List AmpCert × ℕ × ℕ) : Bool :=
  let S := OuterWeights.SineWindowPrep.scale24
  let L := d.M + 1
  decide (2 ≤ d.mLow ∧ d.mLow ≤ 14 ∧ d.mHi = 17 - d.mLow ∧
    1 ≤ d.D ∧ d.D ≤ 2 ^ d.mHi ∧ L = d.D * 2 ^ d.mLow ∧
    2 * S ≤ d.a0Nat * d.b0Nat ∧ 2 * S ≤ d.a1Nat * d.b1Nat ∧
    (d.a0Nat * d.b0Nat - 2 * S) ^ 2 * L ≤ (2 * S * S) ^ 2 ∧
    (2 * S * S) ^ 2 ≤ (d.a0Nat * d.b0Nat + 2 * S) ^ 2 * L ∧
    (d.a1Nat * d.b1Nat - 2 * S) ^ 2 * L ≤ (2 * S * S) ^ 2 ∧
    (2 * S * S) ^ 2 ≤ (d.a1Nat * d.b1Nat + 2 * S) ^ 2 * L ∧
    d.D * (d.a0Nat * d.a0Nat) ≤ 2 * (S * S) ∧
    d.D * (d.a1Nat * d.a1Nat) ≤ 2 * (S * S) ∧
    d.hiTrees.length = d.mHi + 1 ∧ d.loTrees.length = d.mLow - 1) &&
  checkBaseTrigNatSC L d.c0Mid d.s0Mid &&
  let t0 : OuterWeights.SineWindowPrep.TrigCert := ⟨.ofNat d.c0Mid, .ofNat d.s0Mid, e0SC⟩
  withForcedTrigRes (iterDoubleTrig d.mLow t0)
    fun tHi0 okDbl ↦
    okDbl &&
    Prod.casesOn (buildOddTrigGrid d.D tHi0) fun hiTrigsRaw okGHi ↦
    OuterWeights.SineWindowPrep.withForcedNat (2 ^ (d.mLow - 1)) fun halfLo ↦
    Prod.casesOn (buildOddTrigGrid halfLo t0) fun loTrigsRaw okGLo ↦
    okGHi && okGLo &&
    withForcedList hiTrigsRaw fun hiTrigs ↦
    withForcedList loTrigsRaw.reverse fun loTrigs ↦
    Prod.casesOn rHi fun okRHi rHi1 ↦
    Prod.casesOn rHi1 fun ampsHi rHi2 ↦
    Prod.casesOn rHi2 fun nlHi tcHi ↦
    Prod.casesOn rLo
      fun okRLo rLo1 ↦
    Prod.casesOn rLo1 fun ampsLo rLo2 ↦
    Prod.casesOn rLo2 fun nlLo tcLo ↦
    okRHi && okRLo &&
    let a0 : AmpCert := ⟨.ofNat d.a0Nat, 0⟩
    let a1 : AmpCert := ⟨.ofNat d.a1Nat, 0⟩
    let b0 : AmpCert := ⟨.ofNat d.b0Nat, 0⟩
    let b1 : AmpCert := ⟨.ofNat d.b1Nat, 0⟩
    OuterWeights.SineWindowPrep.withForcedNat (sumHiErrSq d.D a0 a1 ampsHi hiTrigs (2 ^ d.mHi) 0)
      fun errSqHi ↦
    OuterWeights.SineWindowPrep.withForcedNat (sumLoErrSq 0 b0 false ampsLo loTrigs halfLo 0)
      fun errSqLo0 ↦
    OuterWeights.SineWindowPrep.withForcedNat (sumLoErrSq halfLo b1 true ampsLo loTrigs halfLo 0)
      fun errSqLo1 ↦
    let nlTot := nlHi + nlLo
    let tcTot := tcHi + tcLo
    decide (errSqHi ≤ d.eHiNum * d.eHiNum ∧
      errSqLo0 ≤ d.eLo0Num * d.eLo0Num ∧
      errSqLo1 ≤ d.eLo1Num * d.eLo1Num ∧
      tcTot = d.tWin ∧
      nlTot * dRzLeafNum + d.eHiNum + 2 * (d.eLo0Num + d.eLo1Num) + 1449 ≤ 5 * 10 ^ 15)

theorem checkTwoGearRegime_of_parts (d : TwoGearRegimeData) (rHi rLo : Bool × List AmpCert × ℕ × ℕ)
    (hHi : evalMottonenAmps (d.mHi + 1) d.hiTrees = rHi)
    (hLo : evalMottonenAux d.mLow (d.mLow - 1) d.loTrees
      [⟨.ofNat OuterWeights.SineWindowPrep.scale24, 0⟩,
        ⟨.ofNat OuterWeights.SineWindowPrep.scale24, 0⟩] 0 0 = rLo)
    (h : checkTwoGearRest d rHi rLo = true) : checkTwoGearRegime d = true := by
  subst hHi hLo
  exact h

/-- One Möttönen level on the suffix `trs.drop j`, given the value of tree `j`. -/
theorem evalMottonenAux_drop_step (q s : ℕ) (trs : List WordPairTree) (n j : ℕ)
    (hn : trs.length = n) (hj : j < n) (amps : List AmpCert) (nl tc : ℕ)
    (trigs : List OuterWeights.SineWindowPrep.TrigCert) (nl1 tc1 : ℕ)
    (h1 : evalWordPairTree (q - (s + 1)) (trs.getD j .skip) = (true, trigs, nl1, tc1)) :
    evalMottonenAux q (s + 1) (trs.drop j) amps nl tc =
      evalMottonenAux q s (trs.drop (j + 1)) (expandAmpStep amps trigs) (nl + nl1) (tc + tc1) := by
  have hj' : j < trs.length := hn ▸ hj
  rw [List.drop_eq_getElem_cons hj']
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some] at h1
  have heval_step :
      evalMottonenAux q (s + 1) (trs[j] :: trs.drop (j + 1)) amps nl tc =
        if !(evalWordPairTree (q - (s + 1)) trs[j]).1 then (false, [], 0, 0)
        else evalMottonenAux q s (trs.drop (j + 1))
          (expandAmpStep amps (evalWordPairTree (q - (s + 1)) trs[j]).2.1)
          (nl + (evalWordPairTree (q - (s + 1)) trs[j]).2.2.1)
          (tc + (evalWordPairTree (q - (s + 1)) trs[j]).2.2.2) := by
    dsimp only [evalMottonenAux]
    simp only [OuterWeights.SineWindowPrep.withForcedNat_eq, withForcedList_eq]
  rw [heval_step, h1]
  rfl

/-- The cascade ends once the suffix is empty. -/
theorem evalMottonenAux_drop_nil (q : ℕ) (trs : List WordPairTree) (n : ℕ) (hn : trs.length = n)
    (amps : List AmpCert) (nl tc : ℕ) :
    evalMottonenAux q 0 (trs.drop n) amps nl tc = (true, amps, nl, tc) := by
  rw [List.drop_of_length_le (by omega)]
  rfl

/-- Value of a branch node from the values of its children and of the two zips. -/
theorem evalWordPairTree_branch_of (k : ℕ) (tP tM : WordPairTree)
    (trP trM trL trR : List OuterWeights.SineWindowPrep.TrigCert) (nlP tcP nlM tcM : ℕ)
    (hP : evalWordPairTree k tP = (true, trP, nlP, tcP))
    (hM : evalWordPairTree k tM = (true, trM, nlM, tcM))
    (hL : zipAddTrig trP trM = (true, trL)) (hR : zipSubTrig trP trM = (true, trR)) :
    evalWordPairTree (k + 1) (.branch tP tM) = (true, trL ++ trR, nlP + nlM, tcP + tcM) := by
  simp only [evalWordPairTree, hP, hM, hL, hR, OuterWeights.SineWindowPrep.withForcedBool_eq,
    OuterWeights.SineWindowPrep.withForcedNat_eq, withForcedList_eq, Bool.and_self]

end LiSplit

end QC14.RouteA.Qpe.TwoGearQPEPhase5
