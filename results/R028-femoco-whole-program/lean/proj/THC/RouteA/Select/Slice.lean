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

Modified 2026 (QC14 route A): adapted from DeepMind lean-discoveries a88de8f, Pi145Select24.lean
(:256, :264, :389, :436, :1174, :1188) and OuterAliasPrep.lean (:119), for the Li instance.
Stage-2 proof module of unit U7 phase J; statements frozen in
`Spec_frozen.lean`.
-/
module

public import THC.RouteA.Select.PassWit
public import THC.RouteA.Select.PassCount
public import THC.RouteA.Select.PassBranches
public import THC.RouteA.Select.PassComm
public import THC.RouteA.Qpe.DWBase

/-!
# `Slice`: U7 phase J (Li SELECT slice, run and counts)

`liSelectSlice` places the accepted Li pass `liCanonicalSelectPass` (fixed `liPassN` wires,
`Var = Unit`) on general registers: main wires through `liUBEmbed` (skipping the `g_out` and
`g_in` auxiliary fields), scratch on the first `4096` wires of `rScrUb`, and the classical
variable `()` on `v`.  `liSelectRun` is the `K`-step run on general registers with the inner
reflection `pReflIn` as a parameter (the A6 version on `combQubitsAt` does not elaborate before the
Li width fix in `Qpe`).
-/

@[expose] public section

namespace QC14.RouteA.Select.Slice

open QuantumComputationSpecs QuantumComputationSpecs.Algorithms
  QuantumComputationSpecs.Algorithms.P450GroundEnergy
  QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution
open QuantumComputation.Specs QuantumComputation.Specs.P450
open QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.SelectSwapQROM
  (CleanRealizesSet)
open QC14.RouteA.Select.Pass
open QC14.RouteA.Qpe.DihedralWalkQPE.BlockReflection (iterBinDyn count_iterBinDyn)
open Operator Matrix

/-- Wire index of main wire `i` of the `(0, 0)` layout in the `(wOuter, wInner2)` layout:
system and `x_o` unchanged, `σ_out` and `b` shifted by `wOuter`, `σ_in` and the catalyst by
`wOuter + wInner2`. -/
def liUBWireNat (wOuter wInner2 i : ℕ) : ℕ :=
  if i < 161 then i else if i < 168 then i + wOuter else i + wOuter + wInner2

/-- The `(0, 0)` main layout (`nUB 0 0 + 11` wires) inside the `(wOuter, wInner2)` one. -/
def liUBEmbed (wOuter wInner2 : ℕ) : QRegister (nUB 0 0 + 11) (nUB wOuter wInner2 + 11) where
  wires :=
    ⟨fun i ↦ ⟨liUBWireNat wOuter wInner2 i.val, by
        have := i.isLt
        dsimp only [liUBWireNat, nUB, mAncUB, mOutUB, mMidUB] at this ⊢
        split_ifs <;> omega⟩,
      fun a b h ↦ by
        have h' := congrArg Fin.val h
        have ha := a.isLt
        have hb := b.isLt
        dsimp only [liUBWireNat, nUB, mAncUB, mOutUB, mMidUB] at h' ha hb
        apply Fin.ext
        split_ifs at h' <;> omega⟩

/-- Placement of the `liPassN` pass wires on `(rMain, rScrUb)`. -/
def liSlicePlace {N sUb : ℕ} (wOuter wInner2 : ℕ) (hs : 4096 ≤ sUb)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    (hdisj : rMain.DisjointWires rScrUb) : QRegister liPassN N :=
  (rMain.compose (liUBEmbed wOuter wInner2)).concat (rScrUb.compose (QRegister.block 0 4096 hs))
    (QRegister.disjoint_iff.mpr fun _ _ ↦ hdisj.ne _ _)

/-- Relocation of a `Unit`-variable dynamic circuit along a register placement, with the
classical variable `()` renamed to `v`. -/
noncomputable def liRelocDyn {Var : Type} {n N : ℕ} (v : Var) (P : QRegister n N) :
    DynamicCircuit Unit n → DynamicCircuit Var N
  | .circuit c => .circuit (c.onRegister P)
  | .measure _ r => .measure v (P.compose r)
  | @DynamicCircuit.qIf _ _ b inst t f =>
      @DynamicCircuit.qIf Var N (fun σ ↦ b (fun _ ↦ σ v)) (fun σ ↦ inst (fun _ ↦ σ v))
        (liRelocDyn v P t) (liRelocDyn v P f)
  | .seq p q => .seq (liRelocDyn v P p) (liRelocDyn v P q)

/-- Matrix `A` preserves computational-basis wire values on `T`. -/
def PreservesWires {N : ℕ} (A : Operator (2 ^ N)) (T : Finset (Wire N)) : Prop :=
  ∀ i j : Fin (2 ^ N), (∃ w ∈ T, basisBits N i w ≠ basisBits N j w) → A i j = 0

@[simp] theorem count_liRelocDyn {Var : Type} {n N a : ℕ} (g : PrimitiveGate a) (v : Var)
    (P : QRegister n N) (p : DynamicCircuit Unit n) : (liRelocDyn v P p).count g = p.count g := by
  induction p <;> simp_all [liRelocDyn]

/-- Single Li SELECT pass on general registers (`4096 ≤ sUb` scratch, `0 < wInner2`). -/
noncomputable def liSelectSlice {Var : Type} {N sUb : ℕ} (oddPass : Bool) (hs : 4096 ≤ sUb)
    (v : Var) (wOuter wInner2 : ℕ) (hGiPos : 0 < wInner2)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N) :
    DynamicCircuit Var N :=
  open Classical in
  if hdisj : rMain.DisjointWires rScrUb then
    liRelocDyn v (liSlicePlace wOuter wInner2 hs rMain rScrUb hdisj) (liCanonicalSelectPass oddPass)
  else .identity

theorem count_liSelectSlice_toff {Var : Type} {N sUb : ℕ} (oddPass : Bool) (hs : 4096 ≤ sUb)
    (v : Var) (wOuter wInner2 : ℕ) (hGiPos : 0 < wInner2)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N) :
    (liSelectSlice oddPass hs v wOuter wInner2 hGiPos rMain rScrUb).count .TOFF = 0 := by
  unfold liSelectSlice
  split
  · rw [count_liRelocDyn]; exact count_liCanonicalSelectPass_toff _
  · rfl

theorem count_liSelectSlice_t {Var : Type} {N sUb : ℕ} (oddPass : Bool) (hs : 4096 ≤ sUb)
    (v : Var) (wOuter wInner2 : ℕ) (hGiPos : 0 < wInner2)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    (hdisj : rMain.DisjointWires rScrUb) :
    (liSelectSlice oddPass hs v wOuter wInner2 hGiPos rMain rScrUb).count .T = 19832 := by
  rw [liSelectSlice, dif_pos hdisj, count_liRelocDyn, count_liCanonicalSelectPass_t]

/-- `K`-step Li SELECT run on general registers: `pOutFwd, P_1, slice false, pTurn, slice true,
P_4, pOutBwd`, then `K - 1` repeats each preceded by the inner reflection `pReflIn`. -/
noncomputable def liSelectRun {Var : Type} {N sUb : ℕ} (wOuter wInner2 K : ℕ)
    (hGiPos : 0 < wInner2) (hs : 4096 ≤ sUb) (v : Var)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    (pReflIn pOutFwd pOutBwd P_1 pTurn P_4 : DynamicCircuit Var N) : DynamicCircuit Var N :=
  let pStep := DynamicCircuit.seq pOutFwd (.seq P_1
    (.seq (liSelectSlice false hs v wOuter wInner2 hGiPos rMain rScrUb) (.seq pTurn
      (.seq (liSelectSlice true hs v wOuter wInner2 hGiPos rMain rScrUb) (.seq P_4 pOutBwd)))))
  .seq pStep (iterBinDyn (K - 1) (.seq pReflIn pStep))

theorem count_liSelectRun_toff {Var : Type} {N sUb : ℕ} (wOuter wInner2 K : ℕ)
    (hGiPos : 0 < wInner2) (hs : 4096 ≤ sUb) (v : Var)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    {pReflIn pOutFwd pOutBwd P_1 pTurn P_4 : DynamicCircuit Var N}
    (hRefl0 : pReflIn.count .TOFF = 0) (hFwd0 : pOutFwd.count .TOFF = 0)
    (hBwd0 : pOutBwd.count .TOFF = 0) (h10 : P_1.count .TOFF = 0)
    (hTurn0 : pTurn.count .TOFF = 0) (h40 : P_4.count .TOFF = 0) :
    (liSelectRun wOuter wInner2 K hGiPos hs v rMain rScrUb pReflIn pOutFwd pOutBwd P_1 pTurn
      P_4).count .TOFF = 0 := by
  simp [liSelectRun, count_iterBinDyn, count_liSelectSlice_toff, hRefl0, hFwd0, hBwd0, h10,
    hTurn0, h40]

theorem count_liSelectRun_t {Var : Type} {N sUb : ℕ} (wOuter wInner2 K : ℕ) (hK : 1 ≤ K)
    (hGiPos : 0 < wInner2) (hs : 4096 ≤ sUb) (v : Var)
    (rMain : QRegister (nUB wOuter wInner2 + 11) N) (rScrUb : QRegister sUb N)
    (hdisj : rMain.DisjointWires rScrUb)
    (pReflIn pOutFwd pOutBwd P_1 pTurn P_4 : DynamicCircuit Var N) :
    (liSelectRun wOuter wInner2 K hGiPos hs v rMain rScrUb pReflIn pOutFwd pOutBwd P_1 pTurn
      P_4).count .T = K * (pOutFwd.count .T + P_1.count .T +
    liSelectStepTCount + pTurn.count .T + P_4.count .T + pOutBwd.count .T) +
      (K - 1) * pReflIn.count .T := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [liSelectRun, DynamicCircuit.count, count_iterBinDyn,
    count_liSelectSlice_t (hdisj := hdisj), liSelectStepTCount, Nat.add_sub_cancel]
  ring

end QC14.RouteA.Select.Slice

end
