"""Recheck archived scalar arithmetic using the standard library only.
Run from this directory with python3 -I check_numbers.py. No chemistry or Lean is run.
"""
import csv
import json
import math
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIMIT = 1.6 - math.hypot(1.2, 0.830)
rows = []
for name in ['li_h', 'li_tight', 'li_walk', 'li_walk_tight', 'li_walk_1e',
             'reiher_h', 'reiher_tight', 'reiher_walk']:
    data = json.loads((HERE / 'runs' / (name + '.json')).read_text())
    assert data['H']['cc_converged'] and data['H']['scf_converged']
    for key in ['K_plain', 'K_normal', 'K_walk']:
        if key not in data:
            continue
        r = data[key]
        assert r['cc_converged'] and r['scf_converged']
        error = r['delta_corr_mHa']
        assert abs(error - 1000 * (r['e_corr'] - data['H']['e_corr'])) < 1e-10
        margin = LIMIT - abs(error)
        rows.append([name + '.json', key, f'{error:.9f}', f'{margin:.9f}'])
with (HERE / 'margins.csv').open('w', newline='') as f:
    writer = csv.writer(f)
    writer.writerow(['source', 'variant', 'signed_error_mHa', 'D1_margin_at_1.2_mHa_before_curvature'])
    writer.writerows(rows)
print(f'D1 residual at sigma_PEA = 1.2 mHa: {LIMIT:.12f} mHa')
for label, lam, gap, cost in [('Li', 179.72964, 5.382034968, 13129),
                              ('Reiher Table IV fit', 58.344006, 4.05352563, 9143)]:
    slope = math.sqrt(gap * (2 * lam - gap))
    for sigma in [0.001, 0.0012]:
        calls = math.ceil(math.pi * slope / (2 * sigma))
        curvature = 1000 * lam * sigma * sigma / (2 * slope * slope)
        print(f'{label}: sigma {sigma * 1000:g} mHa; calls {calls}; cost {cost}; total {calls * cost}; curvature {curvature:.12f} mHa')
assert 57143 * 13129 == 750230447 < 900281788 == 68572 * 13129
print(f'Li baseline/result = {900281788 / 750230447:.12f}; result/baseline = {750230447 / 900281788:.12f}')
print(f'Li Toffolis saved = {900281788 - 750230447}; percent saved = {100 * (1 - 750230447 / 900281788):.9f}')
r = json.loads((HERE / 'runs/reiher_walk.json').read_text())['K_walk']['delta_corr_mHa']
sigma_max = math.sqrt((1.6 - abs(r)) ** 2 - 0.830 ** 2)
calls = math.ceil(math.pi * math.sqrt(4.05352563 * (2 * 58.344006 - 4.05352563)) / (2 * sigma_max / 1000))
print(f'Reiher optimistic cap before curvature = {sigma_max:.12f} mHa; calls {calls}; total {calls * 9143}')
assert calls == 45913 and calls * 9143 == 419782559
assert 24066 * 11870 == 285663420
print('Scalar checks PASS. These calculations do not validate empirical errors or physical premises.')
