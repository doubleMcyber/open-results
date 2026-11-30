# A comparator-accepted T count for a whole FeMoco ground-energy program (Li active space): at most 3,296,386,866 T, 0.915x Fu and Shang's count at 4 T per Toffoli

## What is proved

The spec is [lean/proj/THC/RouteA/LiGroundEnergySpec.lean](lean/proj/THC/RouteA/LiGroundEnergySpec.lean) (157 lines, sha256 2f8b4607f737f20d3bf2dfe3735f0ec905b2ebea41e43c2744cd82a2bef880b9). We wrote it. It takes the statement of Google DeepMind's P450 ground-energy spec (`QuantumComputationSpecs/Algorithms/P450GroundEnergy.lean` in formal-quantum-computation, branch `discoveries`, commit a88de8f) and changes only the instance: the rounded DFTHC operator `liDfthc` of Li et al.'s FeMoco active space (113 electrons in 76 spatial orbitals, 152 Jordan-Wigner qubits) replaces DeepMind's P450 operator (63 electrons, 58 orbitals), and the cost theorem bounds the T count instead of qubits times T count. The definitions `PhaseDecoder`, `PhaseDecoder.energy` and `MeasuresLowEnergies` are copied verbatim. ε = 0.001 Ha and Δ = 0.1 Ha are DeepMind's values. In short, this is DeepMind's engine extended to Li's 76-orbital, 113-electron FeMoco instance by us. It is not a DeepMind challenge.

The solution is [lean/proj/THC/RouteA/Solution/LiGroundEnergy.lean](lean/proj/THC/RouteA/Solution/LiGroundEnergy.lean) (194 lines, sha256 1d3803c43344b233cbe36b792301545162d8541eb465b46cf2df013536094764; the checked file, sha256 09db6230fb57599507e1798644fa646d0ea637607b1e40f8b467f25817f43fdd, differs from it in comments only). It fills the spec's seven holes (the ancilla count, the program, the decoder, the claimed cost and the three proofs) Outside the holes it adds one import, marks the program `noncomputable`, and removes one instance (`ZMod.instField`) that the challenge environment does not have; the comparator checks that the statements still match. Its three theorems say:

- `liGroundEnergy_correctness`: the program, started with clean ancillas, realises a unitary W such that, for every 113-electron unit eigenvector of `thcHamiltonian liDfthc` with eigenvalue E and every threshold T at most 0.1 Ha above the ground-state energy, measuring the ancillas and decoding gives an estimate whose mean squared error against min(E, T), after capping the estimate at T, is at most (0.001 Ha)².
- `liGroundEnergy_t_cost`: the program has no Toffoli gates and at most `liGroundEnergyTCost` = 3,296,386,866 T gates. Measurements cost nothing and a classically controlled branch costs its worse branch.
- `liGroundEnergyTCost_lt_target`: 3,296,386,866 < 4 × 900,281,788 = 3,601,127,152.

## Where the T gates go

The program is a qubitised walk with spectral amplification inside a 17-bit phase estimation with three gears (68,095 walk steps). The T bound is `liGearTCount 48314 92` (`THC/RouteA/Top/GearProg.lean`, line 84):

180,704 + 68,095 × 48,314 + 68,077 × 92 + 13 × (92 + 4) = 180,704 + 3,289,941,830 + 6,263,084 + 1,248 = 3,296,386,866.

So 3,289,941,830 T (99.80%) is the walk and 6,445,036 T is the walk reflections (92 T each) and the rest of the phase estimation. One walk step costs 48,314 T and no Toffoli (`liSkelWalkAt_count_t`, `THC/RouteA/Top/Skel.lean`, line 148). Its six legs are proved separately:

| Leg | Theorem | T |
|---|---|---|
| outer PREPARE, forward | `liPrepOutFwd_count_t` | 708 |
| inner PREPARE, forward | `liInnerFwd_t` | 2,421 |
| SELECT | `count_liSelectRun_t` | 39,664 |
| inner PREPARE, turn | `liInnerTurn_t` | 3,326 |
| inner PREPARE, backward | `liInnerBwd_t` | 1,581 |
| outer PREPARE, backward | `liPrepOutBwd_count_t` | 614 |
| total | | 48,314 |

## Comparison with Fu and Shang (2026)

The lowest published count we know of for the Li instance is Fu and Shang's (arXiv:2610.37847, Table IV, p. 9): 900,281,788 Toffoli gates, which is 68,572 walk calls of 13,129 Toffolis each. Their design uses DFTHC with BLISS and the spectrum-amplified walk of Low, King et al. (arXiv:2502.15882), with a phase-estimation error of 1.0 mHa.

To compare a Toffoli count with a T count we charge 4 T per Toffoli, the lowest Clifford+T price for a Toffoli (a temporary AND uncomputed by measurement; a Toffoli kept coherent costs 7 T). That gives 3,601,127,152 T. The proved bound is 0.91538 times that, 304,740,286 T or 8.46% fewer. Per walk call the figures are 48,314 T against 52,516 T (13,129 × 4), and the number of calls is 68,095 against 68,572.

Read this comparison with four limits:

1. Their count is a resource estimate in a paper. Ours is a proved upper bound on a specific program. Neither number is a lower bound.
2. In cost models that distil Toffoli (CCZ) states directly, a Toffoli can cost less than four T gates. We did not compare in such a model.
3. The two designs share the active space and a 1 mHa phase-estimation target, but the operators and error budgets are not identical: ours is the rounded DFTHC operator `liDfthc` as fixed in the spec, with the 0.001 Ha bound in the form stated below.
4. We count T gates only. Logical qubits are not compared; the ancilla count is a filled hole of the spec and was not evaluated to a number for this entry.

## Status

Settled, unreviewed. The claim is what the comparator checked: the three theorems have the statements of our frozen spec, with the seven holes filled, and their proofs use only propext, Quot.sound and Classical.choice. The comparator run was made without its sandbox (see below). No human expert has reviewed the spec or the proof, and Google DeepMind has not reviewed either.

## How it was checked

`lake comparator` with `--challenge-from-export` on a Linux cluster node (job 2038520, Lean 4.35.0, 2026-11-29, 8 h 09 min). The challenge was exported from the untouched spec, and the solution file was placed at the spec's module path in a separate tree, following DeepMind's convention that the solution module is the challenge module. The result was "Your solution is okay!". The run used `--inadvisably-no-sandbox`, and the log's first line is the tool's own warning: "WARNING: Sandbox disabled, this run is not trustworthy." The sandbox protects against a solution that tampers with the checker while it is built; without it, the verdict rests on the kernel replay together with our inspection of the solution sources. Two negative controls were run the same way on a separate machine: a copy with one proof replaced by `sorry` was rejected for `sorryAx`, and a copy with the target changed from 900,281,788 to 900,281,789 was rejected with a statement mismatch. A separate cluster build of the whole source tree (jobs 2038519 and 2039078) passed, with all 1,557 axiom prints in its first phase standard. [VERIFY.md](VERIFY.md) has the commands, excerpts and timing.

## Caveats

1. The 0.001 Ha bound is a root-mean-square bound on estimates capped at the threshold T. For an eigenstate above the window it says only that the estimate does not fall below T by more than 0.001 Ha in root mean square. It is not a per-shot guarantee that no higher eigenstate is ever reported below the window. The spec's docstring sentence "places no higher eigenstate below that window" says more than the formal statement and should be read through it.
2. The input is assumed to be an eigenstate of the operator. Preparing a state with good overlap on the ground state is outside the statement and its cost is not counted.
3. The operator is the rounded DFTHC Hamiltonian `liDfthc`, not the unrounded electronic-structure integrals. The factorisation and rounding error is not bounded here.
4. `thcHamiltonian liDfthc` omits a constant. Total energies need the core energy `liEcore` added.

Also not covered: logical-qubit count, magic-state distillation, surface-code overhead, runtime and any state-preparation cost.

## Lean files

[lean/](lean/) holds the spec, the solution and every non-DeepMind Lean file the build needs: 815 Lean files in all, of which 789 are included and 26 (the copied engine modules under `THC/RouteA/Engine/`) are regenerated from DeepMind's repository by [lean/fetch_engine.py](lean/fetch_engine.py), byte for byte. [lean/SHA256SUMS](lean/SHA256SUMS) lists the sha256 of all 815 plus the Lake files and the comparator config. DeepMind's package itself is not included; [VERIFY.md](VERIFY.md) says how to fetch it at a88de8f. The Lean files are Apache-2.0 ([lean/LICENSE](lean/LICENSE), [lean/NOTICE](lean/NOTICE)), not MIT like the rest of this repository's code. Their comments were edited for publication (author name, internal process notes, private paths) in 440 of the 789 files; with comments removed, every file is identical to the checked one, as [VERIFY.md](VERIFY.md) describes. A sandboxed rerun on the published files is running.

## Relation to R025

[R025](../R025-thc-femoco-walk-step/) is the per-step predecessor: a verified walk step for Google's `THCFactorization` spec (66,728 T per step at Li's parameters in its current version), with no phase estimation and a whole-run total above Lee et al.'s. This entry is a whole program, with phase estimation and its own walk, on a different spec.

The construction and proofs were written by AI agents and checked by Lean's kernel and the comparator.
