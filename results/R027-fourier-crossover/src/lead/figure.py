"""QC29 Unit 4 figure. Data: lead/envelope_{i,ii}.csv from lead/envelope.py (PREREG v2 conventions), which
reproduces worker A's v2 calls on all 20 shared sets to 3e-11 relative. Each sample is one template (best L, q for
its m) at its own natural size k = A + m (f = 1, s = m, pad = 1). The exact agreed crossovers are added as points."""
import csv
import os
import sys
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

plt.rcParams.update({'font.size': 15, 'font.family': 'DejaVu Sans', 'svg.fonttype': 'none'})


# Usage: python3 figure.py [csv-folder]; reads envelope_{i,ii}.csv (default: the entry's data/round2/) and writes
# crossover.png and crossover.svg to the current folder. Needs matplotlib.
CSV = sys.argv[1] if len(sys.argv) > 1 else os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'round2')


def load(fn):
    return sorted((float(r['log2N']), float(r['ratio'])) for r in csv.DictReader(open(os.path.join(CSV, fn))))


KI, RI = 6147, 0.999675           # agreed: m = 2049, mode (i)
KII = 3678112681945490815392964531846932031265069  # agreed: mode (ii), L = 7, q = 2^27; ratio below 1 by ~5e-43
ei = [p for p in load('envelope_i.csv') if p[0] < KI] + [(KI, RI)]
eii = [p for p in load('envelope_ii.csv') if p[0] < KII] + [(float(KII), 1.0)]

BLUE, ORANGE, INK, MUTED, GRID = '#257de0', '#f47230', '#191919', '#666666', '#e6e6e6'
fig, ax = plt.subplots(figsize=(10, 8), dpi=150)
for env, col, lab in [(ei, BLUE, 'Routing free: 2 axis calls per stage'),
                      (eii, ORANGE, "Paper's routing formula, constant C = 1")]:
    ax.plot([x for x, _ in env], [y for _, y in env], color=col, lw=2.2, label=lab)
    ax.plot([env[-1][0]], [1.0], 'o', ms=11, color=col, markeredgecolor='white', markeredgewidth=2, zorder=5)
ax.axhline(1.0, color=MUTED, lw=1.2, ls='--')
ax.text(3e14, 0.62, 'below 1 = fewer gates than the butterfly', color=MUTED, fontsize=12)
ax.annotate('first win\nN = 2^6147', xy=(KI, 1.0), xytext=(KI * 6, 0.25), color=INK, fontsize=14,
            ha='left', arrowprops=dict(arrowstyle='-', color=MUTED, lw=1))
ax.annotate('first win\nN = 2^(3.7 x 10^42)', xy=(KII, 1.0), xytext=(KII / 2e8, 0.25), color=INK,
            fontsize=14, ha='right', arrowprops=dict(arrowstyle='-', color=MUTED, lw=1))
ax.set_xscale('log')
ax.set_yscale('log')
ax.set_ylim(0.15, 3e4)
ax.set_xlabel('log2 N, where N = 2^k is the transform size', color=INK)
ax.set_ylabel('gates per entry: construction / butterfly', color=INK)
ax.set_title('When does the November construction first use\nfewer gates than the radix-2 butterfly?',
             color=INK, fontsize=17, loc='left')
ax.grid(True, which='major', color=GRID, lw=0.8)
ax.set_axisbelow(True)
for s in ('top', 'right'):
    ax.spines[s].set_visible(False)
for s in ('left', 'bottom'):
    ax.spines[s].set_color(MUTED)
ax.tick_params(colors=MUTED)
ax.legend(loc='upper right', frameon=False, fontsize=13)
fig.text(0.01, 0.012, 'Walsh-Hadamard transform, weighted two-input gates. Every gate outside the axis calls is '
         'free and the batch\nis the floor 2^m rows, so both crossovers are lower bounds. Each curve point is one '
         'template at its own size.\nSource: openai/math preprint, Nov 24 2026 (commit 92b516e). Two independent '
         'counts agree.', fontsize=10, color=MUTED)
fig.tight_layout(rect=(0, 0.07, 1, 1))
fig.savefig('crossover.png')
fig.savefig('crossover.svg')
print('ok', len(ei), len(eii))
