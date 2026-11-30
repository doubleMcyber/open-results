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

Modified 2026 (QC14 route A): backward outer PREP leg of unit U5 phase F (counts,
unload and wp contract).
-/
module

public import THC.RouteA.Prep.OuterFwd
public import THC.RouteA.Prep.Route.XErase
public import THC.RouteA.Engine.Comparators

/-!
# U5 phase F: backward outer PREP leg

`liPrepOutBwd` = encode, shift, X-measured tag erasure with the phase leaves, initializer
inverse. It uses no Toffoli, `566 + 3 t` T gates and unloads
`rOut.embedUnitary (liPrepOutWordImpl rotWord)` on the measured tag.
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

/-! ## Helpers -/

theorem qcWpQAssign_one' {Var : Type} [Fintype Var] {N : ℕ} (Θ : QCAssertion Var (2 ^ N)) :
    qcWpQAssign (1 : Unitary (2 ^ N)) Θ = Θ := by
  funext σ
  apply Subtype.ext
  simp [qcWpQAssign]

/-- A clean realization of `V` with `V * W = 1` unloads `W`, when `W` commutes with the zero
projector of `S`. -/
theorem cleanUnloadsSet_of_realizes {Var : Type} [Fintype Var] [DecidableEq Var] {N : ℕ}
    [NeZero (2 ^ N)] {v : Var} {S : Finset (Wire N)} {V W : Unitary (2 ^ N)}
    {P : DynamicCircuit Var N} (h : CleanRealizesSet v S V P) (hVW : V * W = 1)
    (hcomm : W.1 * SelectSwapQROM.zeroProjOn S = SelectSwapQROM.zeroProjOn S * W.1) :
    CleanUnloadsSet v S ∅ W 1 P := by
  have hAdj : SelectSwapQROM.zeroProjOn S * W.1ᴴ = W.1ᴴ * SelectSwapQROM.zeroProjOn S := by
    have h' := congrArg conjTranspose hcomm
    simpa only [conjTranspose_mul, SelectSwapQROM.zeroProjOn_conjTranspose] using h'
  have hComm (Ψ : QCAssertion Var (2 ^ N)) :
      SelectSwapQROM.restrictZeroSet (qcWpQAssign W Ψ) S =
        qcWpQAssign W (SelectSwapQROM.restrictZeroSet Ψ S) := by
    funext σ
    apply Subtype.ext
    simp only [SelectSwapQROM.restrictZeroSet_coe, qcWpQAssign, qcQAssignObsMap,
      Observable.conj_coe, Unitary.coe_star, Matrix.star_eq_conjTranspose, HermitianMat.conj_conj]
    rw [hAdj]
  refine ⟨h.1, h.2.1, ?_, ?_⟩
  · intro Θ hΘ
    rw [hComm, h.2.2.1 Θ hΘ, ← hComm, qc_wp_qAssign_comp, hVW]
  · intro Θ
    simpa only [Finset.sdiff_empty] using h.2.2.2 Θ

theorem embedUnitary_comm_zeroProjOn {N k : ℕ} (r : QRegister k N) (S : Finset (Wire N))
    (hdisj : Disjoint r.image S) (U : Unitary (2 ^ k)) :
    (r.embedUnitary U).1 * SelectSwapQROM.zeroProjOn S =
      SelectSwapQROM.zeroProjOn S * (r.embedUnitary U).1 :=
  Comparators.embedMatrix_comm_zeroProjOn_of_disjoint r S hdisj U.1

theorem unitary_mul_comm_zeroProjOn {N : ℕ} {S : Finset (Wire N)} {A B : Unitary (2 ^ N)}
    (hA : A.1 * SelectSwapQROM.zeroProjOn S = SelectSwapQROM.zeroProjOn S * A.1)
    (hB : B.1 * SelectSwapQROM.zeroProjOn S = SelectSwapQROM.zeroProjOn S * B.1) :
    (A * B).1 * SelectSwapQROM.zeroProjOn S = SelectSwapQROM.zeroProjOn S * (A * B).1 := by
  change A.1 * B.1 * _ = _ * (A.1 * B.1)
  rw [Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]

theorem compose_image_disjoint {N k m : ℕ} (rOut : QRegister (mOutUB 9) N)
    {a : QRegister k (mOutUB 9)} {b : QRegister m (mOutUB 9)} (h : a.DisjointWires b) :
    Disjoint (rOut.compose a).image (rOut.compose b).image := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rw [QRegister.mem_image] at hq hq'
  obtain ⟨i, rfl⟩ := hq
  obtain ⟨j, hj⟩ := hq'
  exact h.ne i j (rOut.wires.injective hj).symm

theorem compose_disjointWires {N k m : ℕ} (rOut : QRegister (mOutUB 9) N)
    {a : QRegister k (mOutUB 9)} {b : QRegister m (mOutUB 9)} (h : a.DisjointWires b) :
    (rOut.compose a).DisjointWires (rOut.compose b) := by
  rw [QRegister.disjoint_iff]
  intro i j hij
  exact h.ne i j (rOut.wires.injective hij)

theorem liIdx13Loc_disjoint_tag : liIdx13Loc.DisjointWires liTag5Loc := by
  rw [QRegister.disjoint_iff]
  decide +kernel

theorem compose_idx_tag_concat {N : ℕ} (rOut : QRegister (mOutUB 9) N)
    (h : (rOut.compose liIdx13Loc).DisjointWires (rOut.compose liTag5Loc)) :
    (rOut.compose liIdx13Loc).concat (rOut.compose liTag5Loc) h = rOut.compose liIdxTag18Loc := by
  ext i
  fin_cases i <;> rfl

/-- Extension of a realization from `S_ext` to `S_ext ∪ tag` for programs avoiding the tag. -/
theorem cleanRealizesSet_extend_tag {Var : Type} [Fintype Var] [DecidableEq Var] {N k sScr : ℕ}
    {v : Var} {U : Unitary (2 ^ N)} {P : DynamicCircuit Var N}
    {rOut : QRegister (mOutUB 9) N} {loc : QRegister k (mOutUB 9)} {rScr : QRegister sScr N}
    {S_ext : Finset (Wire N)} (h : CleanRealizesSet v S_ext U P)
    (hP : P.support ⊆ (rOut.compose loc).image ∪ rScr.image)
    (hloc : loc.DisjointWires liTag5Loc) (hOutScr : rOut.DisjointWires rScr) :
    CleanRealizesSet v (S_ext ∪ (rOut.compose liTag5Loc).image) U P := by
  refine h.extend Finset.subset_union_left ?_
  refine Finset.disjoint_of_subset_left hP ?_
  rw [Finset.disjoint_left]
  intro q hq hq'
  have hqT : q ∈ (rOut.compose liTag5Loc).image := by
    rw [Finset.mem_sdiff, Finset.mem_union] at hq'
    tauto
  rcases Finset.mem_union.mp hq with h1 | h1
  · exact Finset.disjoint_left.mp (compose_image_disjoint rOut hloc) h1 hqT
  · rw [QRegister.mem_image] at h1 hqT
    obtain ⟨i, rfl⟩ := h1
    obtain ⟨j, hj⟩ := hqT
    exact hOutScr.ne _ i hj

theorem liShiftUnitary_mul_self : liShiftUnitary * liShiftUnitary = 1 := by
  apply Subtype.ext
  apply SelectSwapQROM.matrix_ext_ket
  intro β
  change (liShiftUnitary.1 * liShiftUnitary.1).mulVec _ =
    (1 : Matrix (Fin (2 ^ 14)) (Fin (2 ^ 14)) ℂ).mulVec _
  rw [← Matrix.mulVec_mulVec, liShiftUnitary, BijectiveBitMap.toUnitary_mulVec_ket,
    BijectiveBitMap.toUnitary_mulVec_ket, Matrix.one_mulVec]
  change SelectSwapQROM.ket (liShiftBits14 (liShiftBits14 β)) = _
  rw [liShiftBits14_involutive β]

/-! ## Backward leg -/

/-- Backward leg: encode (76 scratch), shift, measured tag erasure with the phase leaves (96
scratch), initializer inverse. -/
noncomputable def liPrepOutBwd {Var : Type} {N sScr : ℕ}
    (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 96 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) : DynamicCircuit Var N :=
  .seq (placeWithScratchPrefix (k := 9) (m := 76) (liEncodeCirc v)
      (rOut.compose liAddr9Loc) rScr)
    (.seq (placeWithScratchPrefix (k := 14) (m := 1) (liShiftCirc v)
        (rOut.compose liAddrTag14Loc) rScr)
      (.seq (SelectSwapQROM.measureXResetAndBranch v 5 (rOut.compose liTag5Loc)
          (fun m ↦ placeWithScratchPrefix (k := 13) (m := 96) (liPhaseLeaf v m)
            (rOut.compose liIdx13Loc) rScr))
        (liInitBwd v rotWord rOut rScr)))

theorem liPrepOutBwd_count_toff {Var : Type} {N sScr : ℕ}
    (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 96 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    (liPrepOutBwd rotWord v rOut rScr hs hOutScr).count .TOFF = 0 := by
  simp only [liPrepOutBwd, DynamicCircuit.count]
  rw [count_placeWithScratchPrefix_toff (k := 9) (m := 76) (liEncodeCirc_count_toff v),
    count_placeWithScratchPrefix_toff (k := 14) (m := 1) (liShiftCirc_count_toff v),
    SelectSwapQROM.count_measureXResetAndBranch_toff v 5 _ _
      (fun m ↦ count_placeWithScratchPrefix_toff (k := 13) (m := 96) (liLeaf_toff v m) _ _),
    liInitBwd_count_toff]

theorem liPrepOutBwd_count_t {Var : Type} {N sScr : ℕ}
    (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N) (rScr : QRegister sScr N)
    (hs : 96 ≤ sScr) (hOutScr : rOut.DisjointWires rScr) :
    (liPrepOutBwd rotWord v rOut rScr hs hOutScr).count .T = 566 + 3 * wordCountT rotWord := by
  have h1 : (placeWithScratchPrefix (k := 9) (m := 76) (liEncodeCirc v)
      (rOut.compose liAddr9Loc) rScr).count .T = 282 := by
    rw [count_placeWithScratchPrefix_t_eq _ _ _ (by omega) (hOutScr.compose_left _)]
    exact liEncodeCirc_count_t v
  have h2 : (placeWithScratchPrefix (k := 14) (m := 1) (liShiftCirc v)
      (rOut.compose liAddrTag14Loc) rScr).count .T = 4 := by
    rw [count_placeWithScratchPrefix_t_eq _ _ _ (by omega) (hOutScr.compose_left _)]
    exact liShiftCirc_count_t v
  have hleaf (m : Fin (2 ^ 5)) : (placeWithScratchPrefix (k := 13) (m := 96) (liPhaseLeaf v m)
      (rOut.compose liIdx13Loc) rScr).count .T = if m = 0 then 98 else 200 := by
    rw [count_placeWithScratchPrefix_t_eq _ _ _ (by omega) (hOutScr.compose_left _)]
    exact liLeaf_t v m
  have h3 : (SelectSwapQROM.measureXResetAndBranch v 5 (rOut.compose liTag5Loc)
      (fun m ↦ placeWithScratchPrefix (k := 13) (m := 96) (liPhaseLeaf v m)
        (rOut.compose liIdx13Loc) rScr)).count .T = 200 := by
    refine count_measureXResetAndBranch_t_max v 5 200 _ _ (fun m ↦ ?_) 1 ?_
    · rw [hleaf m]
      split <;> omega
    · rw [hleaf 1, if_neg (by decide)]
  have h4 := liInitBwd_count_t v rotWord rOut rScr (by omega) hOutScr
  simp only [liPrepOutBwd, DynamicCircuit.count]
  rw [h1, h2, h3, h4]
  omega

theorem liPrepOutBwd_unloads {Var : Type} [Fintype Var] [DecidableEq Var]
    {N sScr : ℕ} (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N)
    (rScr : QRegister sScr N) (hs : 96 ≤ sScr) (hOutScr : rOut.DisjointWires rScr)
    (S_ext : Finset (Wire N)) (hScrSub : rScr.image ⊆ S_ext)
    (hDisjOut : Disjoint rOut.image S_ext) :
    CleanUnloadsSet v (S_ext ∪ (rOut.compose liTag5Loc).image) (rOut.compose liTag5Loc).image
      (rOut.embedUnitary (liPrepOutWordImpl rotWord)) 1
      (liPrepOutBwd rotWord v rOut rScr hs hOutScr) := by
  set T := (rOut.compose liTag5Loc).image with hTdef
  have hTsub : T ⊆ rOut.image := QRegister.image_compose_subset _ _
  have hST : (S_ext ∪ T) \ T = S_ext := by
    ext q
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h h'
    · intro h
      exact ⟨Or.inl h, fun hT ↦ Finset.disjoint_left.mp hDisjOut (hTsub hT) h⟩
  have hcommExt (U : Unitary (2 ^ mOutUB 9)) :
      (rOut.embedUnitary U).1 * SelectSwapQROM.zeroProjOn S_ext =
        SelectSwapQROM.zeroProjOn S_ext * (rOut.embedUnitary U).1 :=
    embedUnitary_comm_zeroProjOn rOut S_ext hDisjOut U
  -- encode
  have hE := placed_cleanRealizesSet (k := 9) (m := 76) v liEncodeUnitary (liEncodeCirc v) rOut
    liAddr9Loc rScr (by omega) hOutScr S_ext hScrSub hDisjOut (liEncodeCirc_cleanRealizes v)
  have uE : CleanUnloadsSet v S_ext ∅ (rOut.embedUnitary (liAddr9Loc.embedUnitary liDecodeUnitary))
      1 (placeWithScratchPrefix (k := 9) (m := 76) (liEncodeCirc v) (rOut.compose liAddr9Loc)
        rScr) :=
    cleanUnloadsSet_of_realizes hE (by
      rw [← QRegister.embedUnitary_mul, ← QRegister.embedUnitary_mul,
        liEncodeUnitary_mul_liDecodeUnitary, QRegister.embedUnitary_one,
        QRegister.embedUnitary_one]) (hcommExt _)
  -- shift
  have hS := placed_cleanRealizesSet (k := 14) (m := 1) v liShiftUnitary (liShiftCirc v) rOut
    liAddrTag14Loc rScr (by omega) hOutScr S_ext hScrSub hDisjOut
    (liShiftCirc_cleanRealizes_block v)
  have uS : CleanUnloadsSet v S_ext ∅
      (rOut.embedUnitary (liAddrTag14Loc.embedUnitary liShiftUnitary)) 1
      (placeWithScratchPrefix (k := 14) (m := 1) (liShiftCirc v) (rOut.compose liAddrTag14Loc)
        rScr) :=
    cleanUnloadsSet_of_realizes hS (by
      rw [← QRegister.embedUnitary_mul, ← QRegister.embedUnitary_mul, liShiftUnitary_mul_self,
        QRegister.embedUnitary_one, QRegister.embedUnitary_one]) (hcommExt _)
  -- initializer inverse
  have hI0 : CleanRealizesSet v S_ext
      (rOut.embedUnitary (liNonTag14Loc.embedUnitary (liInit14Unitary (liUnifWord rotWord)))⁻¹)
      (liInitBwd v rotWord rOut rScr) := by
    refine ((SelectSwapQROM.cleanRealizes_iff_set v rOut rScr _ _).mp
      (liInitBwd_clean v rotWord rOut rScr (by omega) hOutScr)).extend hScrSub ?_
    exact disjoint_support_sdiff (loc := liNonTag14Loc) hDisjOut
      (support_placeWithScratchPrefix_subset _ _ _)
  have hI := cleanRealizesSet_extend_tag (loc := liNonTag14Loc) hI0
    (support_placeWithScratchPrefix_subset _ _ _) liNonTag14Loc_disjoint_tag hOutScr
  have hInitDisj : Disjoint (rOut.compose liNonTag14Loc).image (S_ext ∪ T) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_of_subset_left (QRegister.image_compose_subset _ _) hDisjOut,
      compose_image_disjoint rOut liNonTag14Loc_disjoint_tag⟩
  have uI : CleanUnloadsSet v (S_ext ∪ T) ∅
      (rOut.embedUnitary (liNonTag14Loc.embedUnitary (liInit14Unitary (liUnifWord rotWord)))) 1
      (liInitBwd v rotWord rOut rScr) := by
    refine cleanUnloadsSet_of_realizes hI (by
      rw [← QRegister.embedUnitary_mul, inv_mul_cancel, QRegister.embedUnitary_one]) ?_
    rw [← QRegister.embedUnitary_compose]
    exact embedUnitary_comm_zeroProjOn _ _ hInitDisj _
  -- measured tag erasure
  have hIdxTag := compose_disjointWires rOut liIdx13Loc_disjoint_tag
  have hk (m : Fin (2 ^ 5)) : CleanRealizesSet v (S_ext ∪ T)
      (1 * (rOut.compose liIdx13Loc).embedUnitary
        (SelectSwapQROM.diagPhaseUnitary 13 8192 (SelectSwapQROM.parityPhaseTable 5 liTagTable m)))
      (placeWithScratchPrefix (k := 13) (m := 96) (liPhaseLeaf v m) (rOut.compose liIdx13Loc)
        rScr) := by
    rw [one_mul, QRegister.embedUnitary_compose]
    exact cleanRealizesSet_extend_tag (loc := liIdx13Loc)
      (placed_cleanRealizesSet (k := 13) (m := 96) v _ (liPhaseLeaf v m) rOut liIdx13Loc rScr
        (by omega) hOutScr S_ext hScrSub hDisjOut (liLeaf_clean v m))
      (support_placeWithScratchPrefix_subset _ _ _) liIdx13Loc_disjoint_tag hOutScr
  have uX := tagErase_cleanUnloadsSet v (S_ext ∪ T) 5 8192 liTagTable (rOut.compose liIdx13Loc)
    (rOut.compose liTag5Loc) hIdxTag Finset.subset_union_right 1 _ hk
  rw [compose_idx_tag_concat, QRegister.embedUnitary_compose] at uX
  -- composition
  have hXI := CleanUnloadsSet.seq (M₂ := ∅) (Finset.empty_subset _)
    (by rw [Finset.sdiff_empty]; exact uX) uI
    (by rw [Finset.sdiff_empty, ← QRegister.embedUnitary_compose]
        exact embedUnitary_comm_zeroProjOn _ _ hInitDisj _)
  rw [Finset.union_empty] at hXI
  have hSXI := CleanUnloadsSet.seq (Finset.subset_union_right) (by rw [hST]; exact uS) hXI
    (by rw [hST, ← QRegister.embedUnitary_mul]; exact hcommExt _)
  rw [Finset.empty_union] at hSXI
  have hAll := CleanUnloadsSet.seq (Finset.subset_union_right) (by rw [hST]; exact uE) hSXI
    (by rw [hST, ← QRegister.embedUnitary_mul, ← QRegister.embedUnitary_mul]; exact hcommExt _)
  rw [Finset.empty_union] at hAll
  simp only [liPrepOutWordImpl, liPrepOutUnit, QRegister.embedUnitary_mul, mul_assoc]
  exact hAll

theorem liPrepOutBwd_wp {Var : Type} [Fintype Var] [DecidableEq Var]
    {N sScr : ℕ} (rotWord : List Gate1) (v : Var) (rOut : QRegister (mOutUB 9) N)
    (rScr : QRegister sScr N) (hs : 96 ≤ sScr) (hOutScr : rOut.DisjointWires rScr)
    (S_ext : Finset (Wire N)) (hScrSub : rScr.image ⊆ S_ext)
    (hDisjOut : Disjoint rOut.image S_ext) : CleanUnloadsWp v
      (S_ext ∪ (rOut.compose (liOutZeroPrefixReg 9 5 (by decide))).image)
      (rOut.embedUnitary (liPrepOutWordImpl rotWord))
      (liPrepOutBwd rotWord v rOut rScr hs hOutScr) := by
  have h := liPrepOutBwd_unloads rotWord v rOut rScr hs hOutScr S_ext hScrSub hDisjOut
  refine ⟨h.1, h.2.1, fun Θ hΘ ↦ ?_⟩
  rw [h.2.2.1 Θ hΘ, qcWpQAssign_one']

end QC14.RouteA.Prep
