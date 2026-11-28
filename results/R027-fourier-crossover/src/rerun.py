"""Rerun a set of R027 calculators in a scratch folder and compare their output with the published data/.

    python3 -I src/rerun.py crossovers      round-2 calculators A and B (both crossovers), about 5 minutes
    python3 -I src/rerun.py round1          round-1 calculators A and B (the v1 rule, kept on record)
    python3 -I src/rerun.py viability       viability lane, standard-library scripts (R1 to R6 counts)
    python3 -I src/rerun.py viability-numpy viability lane scripts that need numpy (G2' toy, codelets, CKKS,
                                            predictor-only, distributed FFT); 35 minutes or more
    python3 -I src/rerun.py toy             the m = 3 exact toy

The published files are never overwritten: each script runs in a copy of its folder under a temporary directory.
A JSON output passes if it equals the published file after dropping timing and interpreter fields and treating
floating-point error fields (keys ending in 'err') below 1e-9 as equal (for the
codelets, whose search is time-budgeted, only the kill verdict per size is compared). Exit status 0
means every comparison passed.
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

SRC = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(SRC, '..', 'data')
VOLATILE = ('time', 'seconds', 'cpu', 'python', 'platform', 'elapsed', 'date')

# target -> list of (folder, script and arguments, [(output file, published file[, key compared])])
TARGETS = {
    'crossovers': [
        ('A', ['calc_v2.py'], [('results_v2.json', 'round2/A_results_v2.json')]),
        ('B', ['calc_v2.py'], [('results_v2.json', 'round2/B_results_v2.json')]),
    ],
    'round1': [
        ('A', ['calc.py'], [('results.json', 'round1/A_results.json')]),
        ('B', ['calc.py'], [('results.json', 'round1/B_results.json')]),
    ],
    'viability': [
        ('v3A', ['calc.py'], [('results.json', 'v3/v3A_results.json')]),
        ('v3A', ['stage.py'], [('stage.json', 'v3/stage.json'), ('stage_detail.json', 'v3/stage_detail.json')]),
        ('v3A', ['repair_check.py'], []),
        ('v3B', ['calc.py'], [('results.json', 'v3/v3B_results.json')]),
        ('v3B', ['verify.py'], []),
        ('v3fhe', ['ntt.py'], [('ntt.json', 'v3/ntt.json')]),
        ('v3misc', ['r6_gf2.py'], [('r6_gf2.json', 'v3/r6_gf2.json')]),
        ('v3misc', ['r6_parity.py'], [('r6_parity.json', 'v3/r6_parity.json')]),
        ('v3misc', ['r6_swap.py'], [('r6_swap.json', 'v3/r6_swap.json')]),
    ],
    'viability-numpy': [
        ('v3toy', ['toy.py'], []),
        ('v3misc', ['r4.py'], [('r4.json', 'v3/r4.json')]),
        ('v3misc', ['r6_fft.py'], [('r6_fft.json', 'v3/r6_fft.json')]),
        ('v3fhe', ['fhe.py'], [('fhe.json', 'v3/fhe.json')]),
        ('v3codelet', ['codelet.py', '16'], []),
        ('v3codelet', ['codelet.py', '64'], []),
        ('v3codelet', ['codelet.py', 'merge'], [('codelet.json', 'v3/codelet.json', 'verdict')]),
    ],
    'toy': [
        ('toy', ['check.py'], []),
    ],
}


def strip(x):
    if isinstance(x, dict):
        # floating-point error fields vary in the last digits with the numpy version: values below 1e-9 compare
        # equal to each other; larger values must match exactly
        return {k: ('below 1e-9' if k.endswith('err') and isinstance(v, float) and abs(v) < 1e-9 else strip(v))
                for k, v in x.items() if not any(w in k.lower() for w in VOLATILE)}
    if isinstance(x, list):
        return [strip(v) for v in x]
    return x


def main():
    if len(sys.argv) != 2 or sys.argv[1] not in TARGETS:
        print(__doc__)
        sys.exit(2)
    failed = []
    with tempfile.TemporaryDirectory() as tmp:
        for folder, cmd, outputs in TARGETS[sys.argv[1]]:
            script = ' '.join(cmd)
            work = os.path.join(tmp, folder)
            if not os.path.exists(work):
                shutil.copytree(os.path.join(SRC, folder), work)
            if folder == 'v3A' and cmd == ['stage.py'] and not os.path.exists(os.path.join(work, 'results.json')):
                shutil.copy(os.path.join(DATA, 'v3', 'v3A_results.json'), os.path.join(work, 'results.json'))
            if folder == 'v3B' and cmd == ['verify.py'] and not os.path.exists(os.path.join(work, 'results.json')):
                shutil.copy(os.path.join(DATA, 'v3', 'v3B_results.json'), os.path.join(work, 'results.json'))
            t0 = time.time()
            r = subprocess.run([sys.executable, '-I'] + cmd, cwd=work, capture_output=True, text=True)
            ok = r.returncode == 0
            print('%-4s %s/%s (exit %d, %.0f s)' % ('ok' if ok else 'FAIL', folder, script, r.returncode,
                                                    time.time() - t0))
            if not ok:
                failed.append(folder + '/' + script)
                print(r.stdout[-2000:], r.stderr[-2000:])
                continue
            tail = [x for x in r.stdout.strip().splitlines() if x.strip()][-1:] or ['']
            print('     last line: ' + tail[0][:150])
            for out, pub, *key in outputs:
                with open(os.path.join(work, out)) as fh:
                    new = json.load(fh)
                with open(os.path.join(DATA, pub)) as fh:
                    old = json.load(fh)
                if key:      # codelets: the search is time-budgeted, so compare only the kill verdict per size
                    print('     best counts now: ' + json.dumps({n: {k: v['count'] for k, v in new[key[0]][n].items()
                                                                  if k.startswith('best')} for n in ('16', '64')}))
                    new = {n: new[key[0]][n]['result'] for n in ('16', '64')}
                    old = {n: old[key[0]][n]['result'] for n in ('16', '64')}
                same = strip(new) == strip(old)
                print('%-4s %s/%s equals data/%s%s' % ('ok' if same else 'FAIL', folder, out, pub,
                                                      ' (key %s)' % key[0] if key else ''))
                if not same:
                    failed.append(pub)
    print('ALL PASS' if not failed else 'FAILED: ' + ', '.join(failed))
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
