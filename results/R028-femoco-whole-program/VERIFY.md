# Verification record for R028

## Published files and the checked files

The checked run, job 2038520, used the files as they stood before publication (the pre-scrub files). Before publication the comments of 440 of the 789 Lean files were edited: the author's name was replaced by `doubleMcyber`, and notes about our internal process and private file paths were removed or reworded. The other 349 Lean files and every non-Lean file are byte-identical to the checked ones. No code was changed.

This was checked with a short script (not included in this entry). It removes the comments from a Lean file, keeping string and character literals as they are, then drops trailing spaces and empty lines while keeping indentation. For each of the 789 files the result is identical for the checked and the published version. The script was tested on copies of the solution file: changing one number in the code (`900281788` to `900281789`) or the indentation of one code line was reported as a difference, and changing the text of a comment was not.

Because comments were edited, the published files have different sha256 values from the checked ones. [lean/SHA256SUMS](lean/SHA256SUMS) lists the published files. The hashes below are those of the checked run.

## Revision and environment

- Source revision of the checked run: 4263242685b3dfb58e58c8d6cf2276ee2d4e4232 (our working repository). The job checked every source file against a sha256 list before building and printed "sources match the bundle". The published copies are in [lean/proj/](lean/proj/).
- Spec `THC/RouteA/LiGroundEnergySpec.lean`, as checked: sha256 2f8b4607f737f20d3bf2dfe3735f0ec905b2ebea41e43c2744cd82a2bef880b9. Published: fec594c513ddd368e9e38ff526c9705fc04fad66cf92189a7b06bbef8c7c2a47.
- Solution `THC/RouteA/Solution/LiGroundEnergy.lean`, as checked: sha256 09db6230fb57599507e1798644fa646d0ea637607b1e40f8b467f25817f43fdd. Published: 1d3803c43344b233cbe36b792301545162d8541eb465b46cf2df013536094764.
- Comparator config `comparator/LiGroundEnergy.json` (unchanged): sha256 5f8c8537acb775da6079c782634c6552f576e315fc59d8507096f22656c68361. It names the three theorems and the four definitions, permits propext, Quot.sound and Classical.choice, and sets `allow_disproofs` to false.
- Engine: Google DeepMind formal-quantum-computation, branch `discoveries`, commit a88de8ff65d78af564b2373088ca369dc95f6547, Apache-2.0. Its Lake manifest pins Mathlib and the other dependencies.
- Lean: "Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)". The toolchain ships `leanexport` and `lake comparator`.
- Machine: one Linux x86_64 cluster node, job 2038520, 2 CPUs, `LEAN_NUM_THREADS=2`. The operating system version was not recorded.

## Commands

Set up, from the `lean/` folder of this entry. The Lake file expects DeepMind's repository at `../disc` relative to `proj`.

```
git clone https://github.com/google-deepmind/formal-quantum-computation disc
git -C disc checkout a88de8ff65d78af564b2373088ca369dc95f6547
python3 -I fetch_engine.py disc proj      # writes the 26 engine files; prints "26 of 26 engine files match SHA256SUMS"
sha256sum -c SHA256SUMS                   # macOS: shasum -a 256 -c SHA256SUMS
cd proj
lake exe cache get                        # optional: Mathlib build cache
```

Build the untouched spec and export the challenge (the export list is the one the checked run used):

```
lake build THC.RouteA.LiGroundEnergySpec
lake env leanexport THC.RouteA.LiGroundEnergySpec -- Quot Quot.mk Quot.lift Quot.ind \
  QC14.RouteA.liGroundEnergy_correctness QC14.RouteA.liGroundEnergy_t_cost \
  QC14.RouteA.liGroundEnergyTCost_lt_target propext Quot.sound Classical.choice \
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor \
  Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char \
  optParam autoParam semiOutParam outParam QC14.RouteA.liGroundEnergyAncillas \
  QC14.RouteA.liGroundEnergyProgram QC14.RouteA.liGroundEnergyDecoder QC14.RouteA.liGroundEnergyTCost \
  > ../challenge.ndjson
```

Make a second tree in which the solution text sits at the spec's module path (DeepMind's convention: the solution module is the challenge module), build it and run the comparator:

```
cd .. && cp -a proj sol && cd sol
rm -f .lake/build/lib/lean/THC/RouteA/LiGroundEnergySpec.* .lake/build/ir/THC/RouteA/LiGroundEnergySpec.*
cp THC/RouteA/Solution/LiGroundEnergy.lean THC/RouteA/LiGroundEnergySpec.lean
rm -rf THC/RouteA/Solution
lake build THC.RouteA.LiGroundEnergySpec
lake comparator --inadvisably-no-sandbox --config comparator/LiGroundEnergy.json \
  --challenge-from-export ../challenge.ndjson
```

The checked run, job 2038520, was unsandboxed: it used `--inadvisably-no-sandbox`. Where the comparator's sandbox is available, a reproduction should leave that flag out. The checked run's tree also had a few modules outside the solution's import closure (a top-level aggregator and debug files); it deleted them in the second tree, and they are not included here.

## Verdict

From the job log (`logs/fs_g3li_2038520.log` in our working repository, not published):

```
startup-complete 2026-11-29T10:06:16-08:00 host wheat-03 job 2038520 cpus 2 f1 2038519
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
proj rev 4263242685b3dfb58e58c8d6cf2276ee2d4e4232
sources match the bundle
spec sha256 2f8b4607f737f20d solution sha256 09db6230fb575995
challenge build exit 0 at 29 s
challenge export exit 0; 242977082 bytes; sha256 932cdba9dac2a1ab (Mac run: 242977082 bytes, 932cdba9dac2a1ab)
sol spec-module sha256 09db6230fb575995 config sha256 5f8c8537acb775da
solution build exit 0 rssKB 1590588; THC modules Built (not replayed): 1
...
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
RESULT comparator exit 0 rssKB 5893832 comparator 29055 s total 29228 s
end 2026-11-29T18:15:21-08:00
```

The comparator's own output (`logs/fs_g3li_cmp_2038520.out`, 17,247 lines, not published) begins with the tool's warning and ends with the verdict:

```
WARNING: Sandbox disabled, this run is not trustworthy.
Resolving dependencies
Building THC.RouteA.LiGroundEnergySpec
...
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
```

The challenge export was made twice, once on the cluster and once on a separate macOS machine, with the same size (242,977,082 bytes) and the same leading sha256 digits. The scheduler recorded the job as COMPLETED, exit 0:0, elapsed 08:09:10.

## Sandboxed rerun

The sandboxed rerun finished on 2026-11-30 and gave the expected verdicts: accepted, rejected, rejected.

| Run | Comparator result | Verdict |
|---|---|---|
| published solution | "Lean default kernel accepts the solution", "Your solution is okay!", exit 0 | ACCEPTED |
| one proof replaced by `sorry` | "Illegal axiom detected: 'sorryAx'", exit 1 | REJECTED |
| target changed to `4 * 900281789` | "Challenge and solution theorem statement do not match: 'QC14.RouteA.liGroundEnergyTCost_lt_target'", exit 1 | REJECTED |

Job 2043213 built the 810 THC modules inside the sandbox (exit 0, about 2 h 52 min). Job 2043214 ran on one node with Lean 4.35.0 and bubblewrap 0.9.0; the solution and challenge sources matched the build job's file list, and the challenge export had SHA-256 d466e3375214ec9668afc0f438315be8b2ba73621c3df511d02a345d4dd7b9bf. The accepted run took 18,627 s. One difference from a plain run: a small wrapper around bwrap adds LEAN_NUM_THREADS=2 inside the sandbox to fit the node's memory; it changes no file and no comparator argument.

Job 2043214 starts after job 2043213, which builds the published solution tree inside the same sandbox arguments the comparator uses. Job 2043214 then runs `lake comparator` without `--inadvisably-no-sandbox` three times: on the published solution, on a copy with one proof replaced by `sorry`, and on a copy with the target changed to `4 * 900281789`. The expected verdicts are accepted, rejected and rejected.

## Axioms

The comparator permits only propext, Quot.sound and Classical.choice (config above), and it accepted the solution. Separately, `#print axioms` on the macOS machine, importing the solution module, printed:

```
'QC14.RouteA.liGroundEnergy_correctness' depends on axioms: [propext, Classical.choice, Quot.sound]
'QC14.RouteA.liGroundEnergy_t_cost' depends on axioms: [propext, Classical.choice, Quot.sound]
'QC14.RouteA.liGroundEnergyTCost_lt_target' depends on axioms: [propext, Classical.choice, Quot.sound]
```

A fresh cluster build of the same sources (jobs 2038519 and 2039078) built every module with exit 0, and all 1,557 `#print axioms` lines of its first phase listed only these three axioms.

## Negative controls

Run on the macOS machine with the same commands (unsandboxed, `--challenge-from-export`), on copies of the checked (pre-scrub) solution that differ from it in one line each:

- `sorry` in place of one proof (line 187 of the checked file, line 186 of the published one): "error: Illegal axiom detected: 'sorryAx'", exit 1 (2026-11-28, 22:23 to 22:26 PST).
- The target changed from `4 * 900281788` to `4 * 900281789`: "error: Challenge and solution theorem statement do not match: 'QC14.RouteA.liGroundEnergyTCost_lt_target'", exit 1 (22:26 to 22:29 PST).

## Timing

The job started at 10:06:16 PST and ended at 18:15:21 PST on 2026-11-29. The challenge build took 29 s (prebuilt tree), the comparator 29,055 s (8 h 04 min), and the whole script 29,228 s. Peak resident memory of the comparator was 5,893,832 KB (about 5.6 GiB). A positive run on the macOS machine was stopped after 3 h without a verdict.

## Numbers

- 3,296,386,866 = `liGroundEnergyTCost` (published solution, line 176) = `liGearTCount 48314 92` = 180,704 + 68,095 × 48,314 + 68,077 × 92 + 13 × 96 (`THC/RouteA/Top/GearProg.lean`, line 84; `THC/RouteA/Top/Skel.lean`, theorem `liSkelProg_count_t`).
- 48,314 = 708 + 2,421 + 39,664 + 3,326 + 1,581 + 614 (`liSkelWalkAt_count_t`, `Top/Skel.lean`, line 148).
- 3,601,127,152 = 4 × 900,281,788 = 4 × 68,572 × 13,129 (published spec, line 154; Fu and Shang, arXiv:2610.37847, Table IV).
- 3,601,127,152 − 3,296,386,866 = 304,740,286; 304,740,286 / 3,601,127,152 = 8.46%; ratio 0.91538.

## Not run

- The public recipe above was not executed on a local machine when this entry was assembled. The 26 engine hashes and the 349 unchanged Lean files match the source list of the checked run; the other 440 Lean files differ from it in comments only (see above).
- `fetch_engine.py` was run on a copy of `lean/` against a local clone of DeepMind's repository at a88de8f. It reproduced all 26 engine files byte for byte, and `shasum -a 256 -c SHA256SUMS` then reported 819 of 819 files OK.
- The only comparator verdict on record is from the unsandboxed job 2038520 on the pre-scrub files. The sandboxed rerun on the published files has not finished (see above).
- The `lakefile.toml` here differs from the checked run's only in comments (local paths removed).
