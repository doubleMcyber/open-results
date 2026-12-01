# Verification record for R029

This entry was assembled on 2026-12-01 by reading files, extracting Git objects, checking hashes and recomputing scalar arithmetic. No Lean build, Lake command, PySCF calculation or cluster submission was performed. The comparator evidence is from the historical P6 runs below.

## Revisions and custody

| Item | Revision in the QC14 source repository |
|---|---|
| Frozen statements | `2fee8d84329ed00b8ca2bd51703a379e55329723` |
| Proofs, challenge copy and comparator config | `e1727d1fa82cd661508ff62a8db67e6472922a23` |
| Initial budget proposal, subsequently superseded | `dd3fbbdf7109e26744a77efa6c59fb588a9de0a5` |
| Final D1 accounting amendment | `4bf1e18c8e717a4528668bf93114583dc1b88488` |
| Implemented-operator resolution and P6 JSON evidence | `50eefc008897fd4f0884b11f031e0de56ffed828` |

The proof module and frozen challenge used in job 2028834 have these original hashes, copied from the comparator logs and checked against Git:

```text
26b843b4655fd76e6408dba6b9d93985f2d4c18f072f6c147f5dd822dfa66d7d  THC/Core/SpectrumAmp.lean
25a69ef9421bdfdad29829f768e64e72133b5a1c4e9468ac0e6c19180376421a  THC/Challenge/SpectrumAmp.lean
4dddbddc0ce47a1a4f0768b991a972eaa3cd94f5f71ae30f0e5bfd35ec740493  comparator/SpectrumAmp.json
```

All 84 local Lean modules extracted at the proof revision match both the retained job staging tree and the job's original bundle checksum manifest. [job-2028834-lean-original.sha256](evidence/job-2028834-lean-original.sha256) records that subset, with paths relabelled to the publication layout. The frozen challenge copy matches `2fee8d8` byte for byte before comment sanitization. [lean/SOURCES.json](lean/SOURCES.json) records original and staged hashes, source paths, revisions and transformations.

To remove personal attribution and private locations from the publication copy, comments were edited in some Lean files. No Lean code or theorem type was changed. A scanner that handles nested Lean comments and skips strings compared all non-comment text with its Git source. The Lake dependency path was changed to `../disc` and local comments removed; dependency revisions, Lean options and comparator config were preserved. Therefore the published Lean-file hashes differ from the historical run where comments changed. The publication copies have not been type-checked or run through the comparator.

The JSON copies in [evidence/runs/](evidence/runs/) preserve the numerical fields and reduce `fcidump` and `factors` locations to basenames. [evidence/SOURCES.json](evidence/SOURCES.json) maps each archived evidence copy to its original source and hash. Comparator excerpts omit host-bearing headers and private locations, without changing any retained verdict line.

## Historical environment

Sandboxed job 2028834, 2026-11-26, Linux x86_64, 8 allocated CPUs. The job log records Ubuntu 24.04.5 LTS, kernel 7.0.0-38-generic, Lean 4.35.0 and Lake 5.0.0-src+eb6cafb. The Lean build identifies commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Bubblewrap was version 0.9.0. The dependency was Google DeepMind's `formal-quantum-computation`, discoveries revision `a88de8ff65d78af564b2373088ca369dc95f6547`. The pinned Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`, in the manifest.

The runner builds `THC.Core.Walk` and `THC.Core.Energy` and their dependencies outside the sandbox as trusted imports. The comparator builds the challenge and solution modules inside the sandbox. This is not a claim that every dependency was sandbox-built.

## Exact comparator invocations

The comparator logs do not echo their full invocation. The sandbox invocation is recovered from the cluster runner `sandbox_run_v17.sbatch` at `e1727d1`, whose original SHA-256 is `f37799b06d376d160a596300d6a3795779ce320b167bf7832f1bf54aa6f00571`. Its exact command line is:

```sh
( cd $W/sol && lake comparator --config comparator/SpectrumAmp.json ) 2>&1; local rc=$?
```

The script runs this same command on each of the positive, `negH` and `negT` solution copies. The sandbox flag is not disabled. P6 uses separate challenge and solution modules and does not use `--challenge-from-export`. The config names all eight `QC14.CoreSA` theorems, compares `lamEff` and `saCalls`, allows only `propext`, `Quot.sound` and `Classical.choice`, and sets `allow_disproofs` to false.

The macOS runner is `lean/scripts/run_lock.sh` at `e1727d1`, original SHA-256 `e35f80a50161419afd41f819ebbfa6a1bc976f254a873cf23e3b988e3cc1cd35`. Its exact command line is:

```sh
lake comparator --inadvisably-no-sandbox --config comparator/$cfg.json; c=$?
```

For the P6 config this expands to `lake comparator --inadvisably-no-sandbox --config comparator/SpectrumAmp.json`. The expansion is reconstructed from the runner and config, not a command copied from the log. The Mac log labels its then-current Git HEAD as `4bf1e18`; the proof was committed later as `e1727d1`.

## Verbatim verdicts

From `logs/cluster/cmp_pos_2028834.log`, also in the [positive excerpt](evidence/logs/cmp_pos_2028834.excerpt.txt):

```text
sandbox self-test ok
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
comparator exit 0 wall 154 s end 2026-11-26T21:38:12-08:00
bwrap command lines sampled: 12
```

From `logs/cluster/cmp_negH_2028834.log`, a proof of `li_calls_below` replaced by `sorry` ([excerpt](evidence/logs/cmp_negH_2028834.excerpt.txt)):

```text
sandbox self-test ok
error: Illegal axiom detected: 'sorryAx'
comparator exit 1 wall 89 s end 2026-11-26T21:39:41-08:00
bwrap command lines sampled: 10
```

The negative solution's original SHA-256 is `6e4969e8944e95c3ef756fbfde8aa70c0412dcb9b77b11b4bc38eead88080248`.

From `logs/cluster/cmp_negT_2028834.log`, the comparison bound in `li_calls_below` changed from `900281788` to `900281789` ([excerpt](evidence/logs/cmp_negT_2028834.excerpt.txt)):

```text
sandbox self-test ok
error: Challenge and solution theorem statement do not match: 'QC14.CoreSA.li_calls_below'
comparator exit 1 wall 88 s end 2026-11-26T21:41:09-08:00
bwrap command lines sampled: 10
```

Its original SHA-256 is `8e18b7543844c2b164f662b14485faee34c7b26db3bc68f0880e8b0f905bf5f5`.

The job wrapper `logs/cluster/sp-qc14-sa-2028834.log` reports ([excerpt](evidence/logs/job_2028834.excerpt.txt)):

```text
VERDICT pos ACCEPTED
VERDICT negH REJECTED
VERDICT negT REJECTED
SUMMARY pos=ACCEPTED negH=REJECTED negT=REJECTED (expect ACCEPTED REJECTED REJECTED)
```

From `logs/p6cmp_1126_2119.log`, the earlier unsandboxed Mac run ([excerpt](evidence/logs/mac-comparator.excerpt.txt)):

```text
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
comparator exit 0 end Thu Nov 26 21:23:47 PST 2026
```

The sandboxed result above supplies the stronger historical comparator evidence. Neither result certifies the empirical premises or authorship of a new circuit.

## Axioms and unchanged statements

`logs/p6sa_ax_1126_2114.log` separately reports the same axiom list for each of the eight frozen theorems. [The excerpt](evidence/logs/axioms.excerpt.txt) retains all eight lines, including:

```text
info: THC/Debug/P6TmpAx.lean:3:0: 'QC14.CoreSA.sa_walk_sq_eigen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: THC/Debug/P6TmpAx.lean:8:0: 'QC14.CoreSA.li_calls_below' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Assembly also compared the eight theorem declarations and both definition declarations with the frozen file. Only proof bodies and helper lemmas differ. The two challenge copies intentionally retain the eight placeholder `sorry` proofs. They are statements for comparison, not accepted solutions. No fresh constructive-hole audit is claimed: `saCalls` is a noncomputable real ceiling, and this entry is not a new circuit-hole solution.

## Reproduction recipe, not executed here

Use a Linux machine with adequate resources and the pinned Lean toolchain. From `lean/`, fetch the external package at the recorded revision:

```sh
git clone https://github.com/google-deepmind/formal-quantum-computation disc
git -C disc checkout a88de8ff65d78af564b2373088ca369dc95f6547
cd proj
lake build THC.Core.Walk THC.Core.Energy
lake comparator --config comparator/SpectrumAmp.json
```

Use the supplied manifest without `lake update`. The first build follows the historical trusted-import setup. A reproduction needs the pinned external packages and may populate their caches. The staged files are sufficient for the local import closure, but this recipe has not been tested from a clean environment during assembly. No command in this recipe was run here.

To repeat the two controls, make separate copies of the project, replace the `li_calls_below` proof body with `sorry` in one, and change only its final comparison bound to `900281789` in the other, leaving the challenge unchanged. Run the same comparator command separately in each copy. Expected verdicts are rejection for `sorryAx` and rejection for a statement mismatch. No control was rerun for this entry.

## File hashes and assembly checks

From the entry root, `sha256sum -c SHA256SUMS` checks every staged entry file except `SHA256SUMS` itself; on macOS use `shasum -a 256 -c SHA256SUMS`. A checksum file cannot contain its own hash. The worker delivery manifest outside the entry also hashes the entry's `SHA256SUMS` and `REPORT.md`.

The standard-library command `python3 -I evidence/check_numbers.py` was run here. It validates the archived energy differences and convergence flags, regenerates the margin table, and reproduces the scalar counts, totals and curvature. [arithmetic-recheck.txt](evidence/arithmetic-recheck.txt) records its output. It neither imports PySCF nor validates any chemistry result. Declaration comparison, provenance checks, local-link checks, privacy scanning and manifest verification were also performed; see the worker report.

Not rerun: Lean type checking, comparator positive or negative controls, axiom printing, electronic-structure calculations, fit extraction, the rounding distribution, a fresh literature-priority search or any human expert review. The independent Li report is included as a report, not newly reproduced raw data. No claim of independent-machine chemistry validation is made.
