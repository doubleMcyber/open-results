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

Modified 2026 (QC14 route A): copied from DeepMind lean-discoveries, branch
`discoveries`, commit a88de8f, file `QuantumComputationSpecs/Algorithms/P450GroundEnergy.lean`.
`PhaseDecoder`, `PhaseDecoder.energy` and `MeasuresLowEnergies` are copied verbatim (moved into the
namespace `QC14.RouteA`); the instance section is changed from `P450.dfthc` (63 electrons, 58
orbitals) to the rounded FeMoco Li operator `liDfthc` (113 electrons, 76 orbitals), and the cost
theorem bounds the `T` count instead of qubits times `T` count.
-/
module

public import THC.E8.LiSpec
public import THC.RouteA.Top.Skel

/-!
# Ground-State Energy of FeMoco, Li et al. active space (QC14 route A, frozen spec)

FROZEN 2026-11-27.

Route A: DeepMind's engine extended to FeMoco by us. The target is DeepMind's P450 statement
(`QuantumComputation.Specs.p450GroundEnergy_correctness`) restated at the rounded DFTHC operator of
the Li et al. FeMoco active space: `113` electrons in `76` spatial orbitals, `152` Jordan–Wigner
qubits. Energies are eigenvalues of `thcHamiltonian liDfthc` (`THC.E8.LiSpec`), which omits the
constant `liEcore`, as DeepMind's `thcHamiltonian dfthc` omits a constant. `ε = 1` mHa and
`Δ = 0.1` Ha are DeepMind's values.

* `liGroundEnergy_correctness`: DeepMind's correctness statement with `dfthc, 63` replaced by
  `liDfthc, 113` and `systemQubits = 2 * 76`.
* `liGroundEnergy_t_cost`: the program has no `TOFF` gates and at most `liGroundEnergyTCost` `T`
  gates (measurements cost `0`, a `qIf` costs its worse branch).
* `liGroundEnergyTCost_lt_target`: the target `T` count, below `4 * 900,281,788`, four `T` gates
  per Toffoli of the Fu and Shang baseline `900,281,788` Toffolis at Li.

The holes (`sorry`) are exactly the holes of DeepMind's spec: the ancilla count, the program, the
decoder, the claimed cost and the proofs.
-/

@[expose] public section

namespace QC14.RouteA

open Operator QuantumComputation.Specs QC14.E8.LiSpec
open scoped Matrix

-- Solution: the challenge environment has no `ZMod.instField`; erased so that
-- `MeasuresLowEnergies` elaborates exactly as in the challenge.
attribute [-instance] ZMod.instField

/-! ## Copied verbatim from DeepMind's `P450GroundEnergy` spec (a88de8f) -/

/-- Phase-estimation decoder of `m` ancillas, for a walk with eigenphases `±φ` that is applied
forwards or backwards depending on the phase register, so that the register `register` holds `y`,
an estimate of `±2φ`. With `θ = 2π y / 2 ^ bits` the decoded energy is
`offset + scale * |cos (θ / 2)|`. For the spectral-amplification walk of Low et al. (2025), with
`E = E_LB + Λ (1 + cos φ)` and `φ ∈ [π/2, π]` at low energy, `offset = E_LB + Λ` and
`scale = -Λ`. -/
structure PhaseDecoder (m : ℕ) where
  /-- Number of qubits of the phase register. -/
  bits : ℕ
  /-- The phase register, within the ancillas. -/
  register : QRegister bits m
  /-- Energy where the cosine is `0`. -/
  offset : ℝ
  /-- Energy per unit of the cosine. -/
  scale : ℝ

open Real in
/-- Energy that `d` decodes from the ancilla outcome `a`. -/
noncomputable def PhaseDecoder.energy {m : ℕ} (d : PhaseDecoder m) (a : Fin (2 ^ m)) : ℝ :=
  let θ := 2 * π * (d.register.extractIndex a).val / 2 ^ d.bits
  d.offset + d.scale * |cos (θ / 2)|

/-- `W` measures the energies of `H` within `Δ` of its ground-state energy on the `η`-electron
sector with root-mean-square error `ε`, decoded by `decoder`: for every `T` at most `Δ` above that
ground-state energy and every unit eigenvector `ψ` of `H` with `η` electrons and eigenvalue `E`,
measuring the ancillas of `W (ψ ⊗ |0⟩)` and decoding the outcome estimates `min E T` with mean
squared error at most `ε²` once the estimate is capped at `T`. For `E ≤ T` this bounds the error in
`E`; for `E > T` the estimate may not fall below `T` by more than `ε` in root mean square. -/
def MeasuresLowEnergies {k m : ℕ} (H : Operator (2 ^ k)) (η : ℕ) (Δ ε : ℝ)
    (decoder : PhaseDecoder m) (W : Unitary (2 ^ (k + m))) : Prop :=
  let sys : QRegister k (k + m) := .block 0 k (by omega)
  let anc : QRegister m (k + m) := .block k m le_rfl
  -- `ψ ≠ 0` is needed: without it every `E'` is an eigenvalue of `0`, no `T` qualifies and the
  -- predicate holds vacuously.
  let IsEigen (E : ℝ) (ψ : Fin (2 ^ k) → ℂ) :=
    H *ᵥ ψ = (E : ℂ) • ψ ∧ electronSectorProjector k η *ᵥ ψ = ψ ∧ ψ ≠ 0
  ∀ T : ℝ, (∀ E' φ, IsEigen E' φ → T ≤ E' + Δ) →
    ∀ E ψ, IsEigen E ψ → ∑ i, Complex.normSq (ψ i) = 1 →
    let out := W.1 *ᵥ sys.tensorState ψ (Pi.single 0 1)
    ∑ a, anc.basisOutcomeProbability a out * (min (decoder.energy a) T - min E T) ^ 2 ≤ ε ^ 2

/-! ## Li instance (changed from DeepMind's P450 instance) -/

/-- Width `2N = 152` of the system register; wire `2p + σ` holds spin orbital `(p, σ)`. -/
abbrev FemocoLi.systemQubits : ℕ := 2 * 76

open FemocoLi

/-! ## Candidate Program & Correctness / Cost Theorems -/

/-- By default we allow only a single variable. -/
inductive LiGroundEnergy.Var where | v deriving DecidableEq, Inhabited

open LiGroundEnergy (Var)
open LiGroundEnergy.Var (v)

/-- Number of clean ancilla qubits `liGroundEnergyProgram` uses, including the
phase-estimation register. -/
def liGroundEnergyAncillas : ℕ :=
  QC14.RouteA.Qpe.TwoGearQPEPhase5.combAncillasB 10 19 5 14 Top.liSRem

/-- Energy estimation circuit on system wires `rSys` and clean ancilla wires `rAnc`. -/
noncomputable def liGroundEnergyProgram {n : ℕ} (rSys : QRegister systemQubits n)
    (rAnc : QRegister liGroundEnergyAncillas n) : DynamicCircuit Var n :=
  Top.liSkelProg v rSys rAnc

/-- Decoder of the ancillas of `liGroundEnergyProgram`. Fractions in it are written as
`((a / b : ℚ) : ℝ)`, since division in `ℝ` is noncomputable. -/
def liGroundEnergyDecoder : PhaseDecoder liGroundEnergyAncillas where
  bits := 17
  register :=
    (QRegister.block 0
      (QC14.RouteA.Qpe.TopIntegrationBridge.actAncillas 17 11
        (QC14.RouteA.Qpe.BlockEncodingCore.mOutUB 10) (QC14.RouteA.Qpe.BlockEncodingCore.mMidUB 19))
      (by decide)).compose
      (QC14.RouteA.Qpe.TopIntegrationBridge.rQPEInAnc 17 11
        (QC14.RouteA.Qpe.BlockEncodingCore.mOutUB 10) (QC14.RouteA.Qpe.BlockEncodingCore.mMidUB 19))
  offset := ((-95331919033920414686649507 / 2800224973761146790084608 : ℚ) : ℝ)
  scale := ((-1580918079225663 / 8796093022208 : ℚ) : ℝ)

/-- `liGroundEnergyProgram`, started with clean ancillas, realizes a unitary from which
`liGroundEnergyDecoder` decodes the energy of every `113`-electron eigenstate of
`thcHamiltonian liDfthc` within `0.1` Ha of the ground state with root-mean-square error `10⁻³` Ha,
and places no higher eigenstate below that window. With no catalyst, phase-gradient states are
prepared within the run. -/
theorem liGroundEnergy_correctness {n : ℕ}
    (rSys : QRegister systemQubits n) (rAnc : QRegister liGroundEnergyAncillas n)
    (hdisj : rSys.DisjointWires rAnc) :
    ∃ W, MeasuresLowEnergies (thcHamiltonian liDfthc) 113 0.1 0.001 liGroundEnergyDecoder W ∧
      RealizesUnitaryFromBasisOutcomesAndZeroWorkspace rSys Finset.univ rAnc hdisj W
        (liGroundEnergyProgram rSys rAnc).compile := by
  letI : Fintype LiGroundEnergy.Var := ⟨{.v}, fun | .v => Finset.mem_singleton_self _⟩
  haveI instNeZeroTwoPowLiSol (k : ℕ) : NeZero (2 ^ k) := ⟨(Nat.two_pow_pos k).ne'⟩
  have hdec : liGroundEnergyDecoder.energy =
      QC14.RouteA.Qpe.TailShiftThreeGear.p450TailShiftEst liLowerBound liLambda 10 19 5 14
        Top.liSRem := by
    funext a
    dsimp only [PhaseDecoder.energy, liGroundEnergyDecoder,
      QC14.RouteA.Qpe.TailShiftThreeGear.p450TailShiftEst,
      QuantumComputationSpecs.Algorithms.P450GroundEnergy.Solution.qpeEstimate]
    rw [QRegister.extractIndex_compose, ← Top.qpeDecodeEnergy_li_eq]
    rfl
  have h := Top.Perm.realizesEst_liGear_of_liBox Top.liSRem v (Top.liSkelWalk v)
    Top.liHBlocked (thcHamiltonian liDfthc) Top.liMainUB liGroundEnergyDecoder.energy rSys rAnc hdisj
    (by norm_num [Top.liSRem]) threeGearWin_Li_11_8_toCirc norm_fastIqft17Circuit_sub_le
    (tailShiftBox_Li_68095_11_8_dh1e5 (by norm_num) (by norm_num))
    Top.liGap_le Top.liEff_le (Top.liSkelWalk_ok_gear v)
    (hdec ▸ Top.liEstTransferHyp Top.liSRem)
    (fun a ↦ by rw [hdec]; exact Top.Perm.p450TailShiftEst_liPerm _ _ _ a)
  exact h

/-- Claimed `T` count of `liGroundEnergyProgram`. -/
def liGroundEnergyTCost : ℕ := 3296386866

/-- Over Clifford + `T` with measurements, `liGroundEnergyProgram` has no `TOFF` gates and at most
`liGroundEnergyTCost` `T` gates. `TOFF` gates are excluded, so each Toffoli is costed by the
Clifford + `T` construction the program uses, such as `4` `T` gates with an ancilla and a
measurement; measurements cost `0` and a `qIf` costs its worse branch. -/
theorem liGroundEnergy_t_cost {n : ℕ} (rSys : QRegister systemQubits n)
    (rAnc : QRegister liGroundEnergyAncillas n) :
    (liGroundEnergyProgram rSys rAnc).count PrimitiveGate.TOFF = 0 ∧
      (liGroundEnergyProgram rSys rAnc).count PrimitiveGate.T ≤ liGroundEnergyTCost := by
  exact ⟨Top.liSkelProg_count_toff v rSys rAnc, Top.liSkelProg_count_t v rSys rAnc⟩

/-- Target: the claimed `T` count is below four times the Fu and Shang Li baseline
(`900,281,788` Toffolis, `68,572` walk calls of `13,129` Toffolis). -/
theorem liGroundEnergyTCost_lt_target : liGroundEnergyTCost < 4 * 900281788 := by
  unfold liGroundEnergyTCost
  norm_num

end QC14.RouteA
