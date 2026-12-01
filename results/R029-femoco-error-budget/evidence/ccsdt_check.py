"""P6 step 1: the baseline's CCSD(T) correlation-energy check of the DFTHC factorization error, reimplemented.

Usage: python -I ccsdt_check.py <fcidump> <factor_dir> <nalpha> <nbeta> <out.json> [--k-guess=h|1e] [--tight]

<factor_dir> holds the params_best.*.npy arrays of one deposit pickle (Zenodo 17066718), extracted with QC11's
restricted reader (scripts/safe_load_dfthc.py), plus values.error_h2.npy and ccsdt.*.npy for comparison.

The compressed Hamiltonian K follows the deposit's recover_hamiltonian.SOS_Hamiltonian(undo_shifts=True) and
df_thc.Compute_H2_sqrt / Compute_H2_full (read, never run):
  Un = U / ||U|| (last axis);  X[t,l,p,q] = sum_j Un[t,j,p] Un[t,j,q] W[t,j,l];  g~[p,q,r,s] = sum_{t,l} X[t,l,q,p] X[t,l,r,s]
  h2_K = g~ - 0.5 (delta_pq Hsym_rs + Hsym_pq delta_rs)          (symmetry shift undone)
  one-body coefficient of the E_pq E_rs form kept from H:  H1_THC = Hcore - 0.5 K[g],  K[g]_ps = sum_q g_pqqs
so the standard (normal) one-body integral of K is  hcore_K = Hcore - 0.5 K[g] + 0.5 K[h2_K], and ecore is unchanged.
Variant 'plain' (hcore_K = Hcore) is also reported, because the deposit does not ship the CCSD driver.
Variant 'walk' (--walk): the operator whose one-body term the walk block-encodes. Low et al. Eq. (36) with the replacement
sum_r h'(2)_pqrr <- sum_r h(2)_pqrr below Eq. (39), and the deposit's lambda code (read_utils.py H1_DF = Hcore + J[g] - K[g]/2,
df_thc_sga.Compute_H1_shifted_by_Hsym_lower) take the J contraction of the exact tensor, so the E_pq E_rs one-body
coefficient is Hcore - K[g]/2 + J[g - g~_shifted], i.e. hcore_K = normal + J[g - h2_K] (J[T]_pq = sum_r T_pqrr).

The SCF and CC settings copy the deposit logs (seedscan .out files): ROHF (high spin, nalpha - nbeta = ndiff) with
internal-stability following and a Newton fallback, converted to UHF for UCCSD, conv_tol 1e-7, conv_tol_normt 5e-6,
max_cycle 400, diis_space 20; closed shell (nalpha == nbeta) uses RHF and RCCSD. --tight uses conv_tol 1e-9 and
conv_tol_normt 1e-7 as a convergence check. The error is E_corr(K) - E_corr(H), E_corr = E_CCSD(T) - E_SCF.
"""
import json, os, sys, time
import numpy as np
from pyscf import gto, scf, cc, ao2mo
from pyscf.tools import fcidump as fcd


def h2_norm(delta, n):
    """df_thc.Compute_H2_norm on the lower pair matrix of a full symmetric tensor."""
    tr = np.tril_indices(n)
    diag = np.array([i * (i + 3) // 2 for i in range(n)])
    P = delta[tr[0], tr[1]][:, tr[0], tr[1]]
    d2 = P ** 2
    return float(np.sqrt(4.0 * d2.sum() - 4.0 * d2[diag, :].sum() + d2[:, diag][diag, :].sum()))


def build_K(fdir, g):
    L = lambda k: np.load(os.path.join(fdir, k + ".npy"), allow_pickle=False).astype(np.float64)
    U, W, Hs = L("params_best.U"), L("params_best.W"), L("params_best.Hsym_lower")
    n = g.shape[0]
    Un = U / np.linalg.norm(U, axis=2, keepdims=True)
    X = np.einsum("tjp,tjq,tjl->tlpq", Un, Un, W)
    Xf = X.reshape(-1, n * n)
    gt = (Xf.T @ Xf).reshape(n, n, n, n)
    gt = gt.transpose(1, 0, 2, 3)  # g~[p,q,r,s] = sum X[q,p] X[r,s]; X symmetric so this is a no-op, kept for fidelity
    tr = np.tril_indices(n)
    Hm = np.zeros((n, n)); Hm[tr] = Hs; Hm = Hm + Hm.T - np.diag(np.diag(Hm))
    I = np.eye(n)
    shift = 0.5 * (np.einsum("pq,rs->pqrs", I, Hm) + np.einsum("pq,rs->pqrs", Hm, I))
    return gt - shift


def make_mf(h1, g8, ecore, n, na, nb, verbose):
    mol = gto.M(verbose=verbose)
    mol.nelectron = na + nb
    mol.spin = na - nb
    mol.incore_anyway = True
    mol.nao_nr = lambda *a: n
    mol.energy_nuc = lambda *a: ecore
    mf = scf.RHF(mol) if na == nb else scf.ROHF(mol)
    mf.get_hcore = lambda *a: h1
    mf.get_ovlp = lambda *a: np.eye(n)
    mf._eri = g8
    mf.max_cycle = 200
    mf.conv_tol = 1e-9
    mf.max_memory = 4000
    return mf


def run_scf(mf, dm0, log):
    """Converge, follow internal instabilities (up to 6 rounds), Newton fallback; return the lowest stable result."""
    mf.kernel(dm0)
    for it in range(6):
        mo = mf.stability()[0]
        if np.allclose(mo, mf.mo_coeff):
            break
        dm = mf.make_rdm1(mo, mf.mo_occ)
        mf.kernel(dm)
    if not mf.converged:
        mf = mf.newton(); mf.kernel(mf.make_rdm1())
    log(f"SCF E {mf.e_tot:.10f} converged {mf.converged}")
    return mf


def run_cc(mf, tight, log):
    if mf.mol.spin != 0:
        umf = scf.addons.convert_to_uhf(mf)
        mycc = cc.UCCSD(umf)
    else:
        mycc = cc.CCSD(mf)
    mycc.max_cycle, mycc.diis_space = 400, 20
    mycc.conv_tol, mycc.conv_tol_normt = (1e-9, 1e-7) if tight else (1e-7, 5e-6)
    mycc.max_memory = 6000
    mycc.kernel()
    et = mycc.ccsd_t()
    log(f"CCSD conv {mycc.converged} E_corr(CCSD) {mycc.e_corr:.10f} (T) {et:.10f}")
    return {"e_scf": float(mf.e_tot), "e_ccsd_corr": float(mycc.e_corr), "e_t": float(et),
            "e_corr": float(mycc.e_corr + et), "cc_converged": bool(mycc.converged), "scf_converged": bool(mf.converged)}


def main():
    fdump, fdir, na, nb, out = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    opts = sys.argv[6:]
    kguess = "1e" if "--k-guess=1e" in opts else "h"
    tight = "--tight" in opts
    variants = ["normal", "plain"] if "--plain" in opts else ["normal"]
    if "--walk" in opts:
        variants = ["walk"]
    t0 = time.time()
    logf = open(out + ".log", "w")
    def log(s):
        line = f"[{time.time() - t0:7.1f}s] {s}"; print(line, flush=True); logf.write(line + "\n"); logf.flush()
    d = fcd.read(fdump, molpro_orbsym=False)
    n, ecore, h1 = d["NORB"], float(d["ECORE"]), np.asarray(d["H1"], dtype=np.float64)
    g = ao2mo.restore(1, d["H2"], n)
    log(f"fcidump {os.path.basename(fdump)} norb {n} nelec {d['NELEC']} ms2 {d['MS2']} ecore {ecore}; using ({na},{nb})")
    h2K = build_K(fdir, g)
    err = h2_norm(h2K - g, n)
    stored_err = float(np.load(os.path.join(fdir, "values.error_h2.npy")))
    log(f"error_h2 recomputed {err:.8f} stored {stored_err:.8f} (relative diff {abs(err - stored_err) / stored_err:.2e})")
    Kop = lambda T: np.einsum("pqqs->ps", T)
    res = {"fcidump": fdump, "factors": fdir, "nalpha": na, "nbeta": nb, "error_h2": err, "error_h2_stored": stored_err,
           "k_guess": kguess, "tight": tight}
    for k in ("hi", "hc", "diff"):
        p = os.path.join(fdir, f"ccsdt.{k}.npy")
        if os.path.exists(p):
            res[f"stored_{k}"] = np.load(p).tolist()

    mfH = make_mf(h1, ao2mo.restore(8, g, n), ecore, n, na, nb, 3)
    mfH.init_guess = "1e"
    mfH = run_scf(mfH, None, log)
    res["H"] = run_cc(mfH, tight, log)
    dmH = mfH.make_rdm1()
    for var in variants:
        Jop = lambda T: np.einsum("pqrr->pq", T)
        hK = {"normal": h1 - 0.5 * Kop(g) + 0.5 * Kop(h2K), "plain": h1,
              "walk": h1 - 0.5 * Kop(g) + 0.5 * Kop(h2K) + Jop(g) - Jop(h2K)}[var]
        mfK = make_mf(hK, ao2mo.restore(8, h2K, n), ecore, n, na, nb, 3)
        if kguess == "1e":
            mfK.init_guess = "1e"; mfK = run_scf(mfK, None, log)
        else:
            mfK = run_scf(mfK, dmH, log)
        r = run_cc(mfK, tight, log)
        r["delta_corr_mHa"] = 1000 * (r["e_corr"] - res["H"]["e_corr"])
        r["delta_scf_Ha"] = r["e_scf"] - res["H"]["e_scf"]
        res["K_" + var] = r
        log(f"K[{var}] delta E_corr = {r['delta_corr_mHa']:.4f} mHa, delta E_SCF = {r['delta_scf_Ha']:.6f} Ha")
    res["seconds"] = time.time() - t0
    json.dump(res, open(out, "w"), indent=1)


if __name__ == "__main__":
    main()
