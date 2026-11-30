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

Modified 2026 (QC14 route A): forward outer PREP leg of unit U5 phase F (counts and
clean realization).
-/
module

public import THC.RouteA.Prep.Column.Defs
public import THC.RouteA.Prep.Route.FrameSemTop
public import THC.RouteA.Prep.Route.ESpec

/-!
# U5 phase F: forward outer PREP leg

`liPrepOutFwd` = initializer, tag load, shift, decode. It uses no Toffoli, `660 + 3 t` T gates
and cleanly realizes `rOut.embedUnitary (liPrepOutWordImpl rotWord)`.
-/

@[expose] public section

namespace QC14.RouteA.Prep

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QC14.RouteA.Select
open QC14.RouteA.Prep.OuterWeights.GroverUniform
open QC14.RouteA.Qpe.OuterWeights.GroverUniform QC14.RouteA.Qpe.OuterWeights.SineWindowPrep
open QC14.RouteA.Prep.Route
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (CleanRealizesSet CleanUnloadsSet xorLoadUnitary)
open QC14.RouteA.Qpe.TopIntegrationBridge (PulledSOSBlockEncoding)
open Operator Matrix QProg
open scoped Matrix ComplexOrder MatrixOrder

/-! ## Placement helpers -/

theorem support_placeWithScratchPrefix_subset {Var : Type} {k m s N : ℕ}
    (pLoc : DynamicCircuit Var (k + m)) (rAct : QRegister k N) (rScr : QRegister s N) :
    (placeWithScratchPrefix pLoc rAct rScr).support ⊆ rAct.image ∪ rScr.image := by
  dsimp only [placeWithScratchPrefix]
  split_ifs with hm hd
  · refine (DynamicCircuit.support_onRegister_subset _ _).trans ?_
    intro q hq
    rw [QRegister.mem_image] at hq
    obtain ⟨i, rfl⟩ := hq
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · exact Finset.mem_union_left _ ((QRegister.mem_image _ _).2 ⟨j, by simp⟩)
    · refine Finset.mem_union_right _ ((QRegister.mem_image _ _).2 ⟨QRegister.block 0 m (by omega) j, ?_⟩)
      simp
  all_goals simp

/-- A program supported on `(rOut.compose loc).image ∪ rScr.image` avoids `S_ext \ rScr.image`. -/
theorem disjoint_support_sdiff {Var : Type} {N k sScr : ℕ} {P : DynamicCircuit Var N}
    {rOut : QRegister (mOutUB 9) N} {loc : QRegister k (mOutUB 9)} {rScr : QRegister sScr N}
    {S_ext : Finset (Wire N)} (hDisjOut : Disjoint rOut.image S_ext)
    (hP : P.support ⊆ (rOut.compose loc).image ∪ rScr.image) :
    Disjoint P.support (S_ext \ rScr.image) := by
  refine Finset.disjoint_of_subset_left hP ?_
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [Finset.mem_sdiff] at hq'
  rcases Finset.mem_union.mp hq with h | h
  · exact Finset.disjoint_left.mp hDisjOut (QRegister.image_compose_subset _ _ h) hq'.1
  · exact hq'.2 h

/-- A local clean program on `k` active wires and an `m`-wire scratch prefix, placed on
`rOut.compose loc` and `rScr`, realizes `rOut.embedUnitary (loc.embedUnitary U)` relative to any
`S_ext ⊇ rScr.image` disjoint from `rOut`. -/
theorem placed_cleanRealizesSet {Var : Type} [Fintype Var] [DecidableEq Var] {N k m sScr : ℕ}
    (v : Var) (U : Unitary (2 ^ k)) (pLoc : DynamicCircuit Var (k + m))
    (rOut : QRegister (mOutUB 9) N) (loc : QRegister k (mOutUB 9)) (rScr : QRegister sScr N)
    (hm : m ≤ sScr) (hOutScr : rOut.DisjointWires rScr)
    (S_ext : Finset (Wire N)) (hScrSub : rScr.image ⊆ S_ext)
    (hDisjOut : Disjoint rOut.image S_ext)
    (hclean : CleanDyn.CleanRealizes v (QRegister.block 0 k (by omega))
      (QRegister.block k m (by omega)) U pLoc) :
    CleanRealizesSet v S_ext (rOut.embedUnitary (loc.embedUnitary U))
      (placeWithScratchPrefix pLoc (rOut.compose loc) rScr) := by
  have h1 := (cleanRealizes_placeWithScratchPrefix v U pLoc (rOut.compose loc) rScr hm
    (hOutScr.compose_left _) hclean).subregister hOutScr (Finset.Subset.refl _)
  refine ((SelectSwapQROM.cleanRealizes_iff_set v rOut rScr _ _).mp h1).extend hScrSub ?_
  exact disjoint_support_sdiff hDisjOut (support_placeWithScratchPrefix_subset _ _ _)

theorem block14_one_eq_singleton :
    (QRegister.block 14 1 (by omega) : QRegister 1 (14 + 1)) = QRegister.singleton 14 := by
  ext i
  fin_cases i
  rfl

theorem liShiftCirc_cleanRealizes_block {Var : Type} [Fintype Var] [DecidableEq Var] (v : Var) :
    CleanDyn.CleanRealizes v (QRegister.block 0 14 (by omega) : QRegister 14 (14 + 1))
      (QRegister.block 14 1 (by omega)) liShiftUnitary (liShiftCirc v) := by
  rw [block14_one_eq_singleton]
  exact liShiftCirc_cleanRealizes v

/-! ## Forward leg -/

/-- Forward leg: initializer, tag load (`liPreSwap`, 112 scratch), shift (1 scratch), decode
(76 scratch). -/
noncomputable def liPrepOutFwd {Var : Type} {N sScr : ℕ}
    (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 112 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) : DynamicCircuit Var N :=
  .seq (liInitFwd v rotWord rOut rScr)
    (.seq (placeWithScratchPrefix (k := 18) (m := 112) (liPreSwap v)
        (rOut.compose liIdxTag18Loc) rScr)
      (.seq (placeWithScratchPrefix (k := 14) (m := 1) (liShiftCirc v)
          (rOut.compose liAddrTag14Loc) rScr)
        (placeWithScratchPrefix (k := 9) (m := 76) (liDecodeCirc v)
          (rOut.compose liAddr9Loc) rScr)))

theorem liPrepOutFwd_count_toff {Var : Type} {N sScr : ℕ}
    (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 112 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    (liPrepOutFwd rotWord v rOut rScr hs hOutScr).count .TOFF = 0 := by
  simp only [liPrepOutFwd, DynamicCircuit.count]
  rw [liInitFwd_count_toff,
    count_placeWithScratchPrefix_toff (k := 18) (m := 112) (liPreSwap_toff v),
    count_placeWithScratchPrefix_toff (k := 14) (m := 1) (liShiftCirc_count_toff v),
    count_placeWithScratchPrefix_toff (k := 9) (m := 76) (liDecodeCirc_count_toff v)]

theorem liPrepOutFwd_count_t {Var : Type} {N sScr : ℕ}
    (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 112 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    (liPrepOutFwd rotWord v rOut rScr hs hOutScr).count .T = 660 + 3 * wordCountT rotWord := by
  have h1 := liInitFwd_count_t v rotWord rOut rScr (by omega) hOutScr
  have h2 : (placeWithScratchPrefix (k := 18) (m := 112) (liPreSwap v)
      (rOut.compose liIdxTag18Loc) rScr).count .T = 294 := by
    rw [count_placeWithScratchPrefix_t_eq _ _ _ (by omega) (hOutScr.compose_left _)]
    exact liPreSwap_t v
  have h3 : (placeWithScratchPrefix (k := 14) (m := 1) (liShiftCirc v)
      (rOut.compose liAddrTag14Loc) rScr).count .T = 4 := by
    rw [count_placeWithScratchPrefix_t_eq _ _ _ (by omega) (hOutScr.compose_left _)]
    exact liShiftCirc_count_t v
  have h4 : (placeWithScratchPrefix (k := 9) (m := 76) (liDecodeCirc v)
      (rOut.compose liAddr9Loc) rScr).count .T = 282 := by
    rw [count_placeWithScratchPrefix_t_eq _ _ _ (by omega) (hOutScr.compose_left _)]
    exact liDecodeCirc_count_t v
  simp only [liPrepOutFwd, DynamicCircuit.count]
  rw [h1, h2, h3, h4]
  omega

theorem liPrepOutFwd_clean {Var : Type} [Fintype Var] [DecidableEq Var]
    {N sScr : ℕ} (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N)
    (rScr : QRegister sScr N) (hs : 112 ≤ sScr) (hOutScr : rOut.DisjointWires rScr)
    (S_ext : Finset (Wire N)) (hScrSub : rScr.image ⊆ S_ext)
    (hDisjOut : Disjoint rOut.image S_ext) :
    CleanRealizesSet v S_ext (rOut.embedUnitary (liPrepOutWordImpl rotWord))
      (liPrepOutFwd rotWord v rOut rScr hs hOutScr) := by
  have hI : CleanRealizesSet v S_ext
      (rOut.embedUnitary (liNonTag14Loc.embedUnitary (liInit14Unitary (liUnifWord rotWord))))
      (liInitFwd v rotWord rOut rScr) := by
    refine ((SelectSwapQROM.cleanRealizes_iff_set v rOut rScr _ _).mp
      (liInitFwd_clean v rotWord rOut rScr (by omega) hOutScr)).extend hScrSub ?_
    exact disjoint_support_sdiff (loc := liNonTag14Loc) hDisjOut
      (support_placeWithScratchPrefix_subset _ _ _)
  have hX := placed_cleanRealizesSet (k := 18) (m := 112) v (xorLoadUnitary 13 5 8192 liTagTable) (liPreSwap v) rOut
    liIdxTag18Loc rScr (by omega) hOutScr S_ext hScrSub hDisjOut (liPreSwap_clean v)
  have hS := placed_cleanRealizesSet (k := 14) (m := 1) v liShiftUnitary (liShiftCirc v) rOut liAddrTag14Loc rScr
    (by omega) hOutScr S_ext hScrSub hDisjOut (liShiftCirc_cleanRealizes_block v)
  have hD := placed_cleanRealizesSet (k := 9) (m := 76) v liDecodeUnitary (liDecodeCirc v) rOut
    liAddr9Loc rScr (by omega) hOutScr S_ext hScrSub hDisjOut (liDecodeCirc_cleanRealizes v)
  have h := hI.seq (hX.seq (hS.seq hD))
  simp only [liPrepOutWordImpl, liPrepOutUnit, QRegister.embedUnitary_mul]
  exact h

end QC14.RouteA.Prep
