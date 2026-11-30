"""Regenerate proj/THC/RouteA/Engine/*.lean from Google DeepMind's formal-quantum-computation.

The 26 engine modules the proof imports are DeepMind's P450 ground-energy solution modules
(QuantumComputationDiscoveries/Algorithms/P450GroundEnergy/Solution/*.lean, branch `discoveries`,
commit a88de8f, Apache-2.0) under new module names. Only two things change: the import prefix
`QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution.` becomes `THC.RouteA.Engine.`,
and a "Modified 2026" note is added to the licence header. This script makes exactly those two
changes and checks every output against SHA256SUMS, so the files used in the accepted run are
reproduced byte for byte.

Usage, from this folder:
    git clone https://github.com/google-deepmind/formal-quantum-computation disc
    git -C disc checkout a88de8ff65d78af564b2373088ca369dc95f6547
    python3 -I fetch_engine.py disc proj
"""
import hashlib
import os
import sys

MODULES = """AliasBase AliasComparator AliasPrep AliasTreeSwap CatalystAndQFT CatalystCleanBridge
CleanAncillaToffoli CleanDyn CliffordTSynthesis CoherentAlias Comparators Defs FermionPerm GroupUnary
JordanWignerOrbitalAlgebra MeasuresLowEnergiesAux ModularDefs PerturbedQPEClosure PhaseGradAdder
PhaseGradRaySliceBridge QubitisedWalk SeamAdapters SelectSwapQROM SineQPE SpinSegregationGivens
XMeasCircuit""".split()

SRC_PREFIX = "QuantumComputationDiscoveries.Algorithms.P450GroundEnergy.Solution."
DST_PREFIX = "THC.RouteA.Engine."
HEADER_END = "limitations under the License.\n-/\n"


def note(module):
    return (
        "limitations under the License.\n\n"
        "Modified 2026 (QC14 route A): copied from DeepMind lean-discoveries, branch `discoveries`,\n"
        f"commit a88de8f, module `{SRC_PREFIX}{module}`; only the module paths in the\n"
        "imports are changed (to `THC.RouteA.Engine.*`).\n-/\n"
    )


def main(disc, proj):
    here = os.path.dirname(os.path.abspath(__file__))
    sums = {}
    with open(os.path.join(here, "SHA256SUMS"), encoding="utf-8") as f:
        for line in f:
            h, p = line.split(None, 1)
            sums[p.strip()] = h
    bad = 0
    for m in MODULES:
        src = os.path.join(disc, *SRC_PREFIX.split(".")[:-1], m + ".lean")
        with open(src, encoding="utf-8", newline="") as f:
            text = f.read()
        if text.count(HEADER_END) != 1:
            sys.exit(f"unexpected header in {src}")
        text = text.replace(SRC_PREFIX, DST_PREFIX).replace(HEADER_END, note(m))
        rel = f"proj/THC/RouteA/Engine/{m}.lean"
        dst = os.path.join(proj, "THC", "RouteA", "Engine", m + ".lean")
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        data = text.encode("utf-8")
        with open(dst, "wb") as f:
            f.write(data)
        ok = hashlib.sha256(data).hexdigest() == sums.get(rel)
        bad += not ok
        print(("ok      " if ok else "MISMATCH"), rel)
    print(f"{len(MODULES) - bad} of {len(MODULES)} engine files match SHA256SUMS")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit(__doc__)
    main(sys.argv[1], sys.argv[2])
