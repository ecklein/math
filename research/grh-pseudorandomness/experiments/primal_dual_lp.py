"""Exploratory primal/dual numerics for the finite-window constant (plan Phase 1, steps 1-3).  UNCERTIFIED.

Window [-L/2, L/2] (centred; c is translation invariant), c(K) = e^{L/4} (1/2pi) int |K^| / int K e^{u/2}.
  C_+(L)    = inf c(K) over K >= 0,        C_free(L) = inf over real K,        C_+ >= C_free.
Korevaar's constant at height y = L/(4 pi) (BCOS 2024, (9.1)):  C_free(L) = 1 / (2 K_1(y) (1 - e^{-L/2})),
so beating convolution squares (c = 1/(1 - e^{-L/2})) is the same as K_1(y) > 1/2.

PRIMAL (upper bound for the discretized problem). K piecewise linear, step h, interior node values k_j. By periodization
(paper Lemma 16), (1/2pi) int |K^| = mean over the circle of |P|, P(theta) = sum_j k_j e^{ij theta}. Midpoint rule on G
angles; |P(theta_g)| >= Re(e^{-i phi} P(theta_g)) with cutting planes: at each round add, for every g, the direction
phi = arg P(theta_g) of the current solution. Stop when the LP value (a lower bound for the gridded problem) and the
true gridded objective of the LP solution (an upper bound) agree to `tol`. Reported: the upper value.

DUAL (lower bound, by Parseval). For real W with W(u) = e^{u/2} on the window,
    int K e^{u/2} = int K W = (1/2pi) int K^(t) W^(-t) dt  <=  (1/2pi) int |K^| * sup |W^|,
so C_free(L) >= e^{L/4} / sup_t |W^(t)|.  W = e^{u/2} 1_window + g, g piecewise linear with step h' on
[L/2, L/2 + R] and its mirror (g vanishing at the ends of each piece); W^(t) = F(t) + g^(t),
F(t) = int_window e^{u/2 + itu} du, plus point masses at u = +-L/2 (allowed: K is continuous and vanishes there). Minimize rho subject to Re(e^{-i phi_l} W^(t_m)) <= rho for L_dir directions and
t on a grid in [0, T] (W real, so t >= 0 suffices); then sup |W^| on the grid <= rho / cos(pi / L_dir).
Off-grid values and |t| > T are NOT controlled: the dual numbers are heuristic values, not certified lower bounds, even after the
a posteriori check on a grid 8x finer and up to 4T (gaps between points and the tail beyond 4T are unchecked). A certified dual
bound at L = 4 is in experiments/dual_certificate.py. Likewise the "discretized LP lower" value bounds only the gridded,
piecewise-linear (step h) problem, not the continuous extremal problem.

CACHE (fixed 2026-11-29 after review 4): every result line in experiments/out/primal_dual_sweep.log is a JSON record with the job's
full configuration and a hash of the solver source; a cached result is reused only if both match. Older lines in the form
"('kind', L) (values)" carry no configuration; they are reused only with --accept-legacy, and the output table then says so.
"""
import math
import sys
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog


def primal(L, signed=False, h=None, G=4096, tol=1e-7, max_rounds=40):
    h = h or L / 80
    n = int(round(L / h))
    U = -L / 2 + h * np.arange(1, n)
    nk = U.size
    th = 2 * np.pi * (np.arange(G) + 0.5) / G
    E = np.exp(1j * np.outer(th, np.arange(nk)))           # P = E @ k
    mass = np.exp(U / 2) * h * (math.sinh(h / 4) / (h / 4)) ** 2
    cost = np.hstack([np.zeros(nk), np.full(G, 1.0 / G)])
    Aeq = np.hstack([mass, np.zeros(G)])[None, :]
    phis = [2 * np.pi * l / 8 * np.ones(G) for l in range(8)]
    kb = (None, None) if signed else (0, None)
    I = sp.identity(G, format="csr")
    best = None
    for rnd in range(max_rounds):
        blocks = [sp.hstack([sp.csr_matrix((np.cos(p)[:, None] * E.real + np.sin(p)[:, None] * E.imag)), -I])
                  for p in phis]
        A = sp.vstack(blocks, format="csr")
        res = linprog(cost, A_ub=A, b_ub=np.zeros(A.shape[0]), A_eq=Aeq, b_eq=[1.0],
                      bounds=[kb] * nk + [(0, None)] * G, method="highs")
        assert res.status == 0, res.message
        k = res.x[:nk]
        P = E @ k
        true = np.mean(np.abs(P))
        best = (true, k) if best is None or true < best[0] else best
        if true - res.fun < tol * true:
            break
        phis.append(np.angle(P))
    true, k = best
    return math.exp(L / 4) * true, math.exp(L / 4) * res.fun, k, rnd + 1


def Fhat(t, L):
    z = 0.5 + 1j * t
    return (np.exp(z * L / 2) - np.exp(-z * L / 2)) / z


def What(t, L, hp, g, d=(0.0, 0.0)):
    """W^(t) for W = e^{u/2} 1_[-L/2,L/2] + g(u) + g(-u - ... ) (right piece nodes L/2 + j hp, left piece mirrored)."""
    m = g.size // 2
    j = np.arange(1, m + 1)
    uR, uL = L / 2 + hp * j, -L / 2 - hp * j
    env = hp * np.sinc(t * hp / (2 * np.pi)) ** 2
    return (Fhat(t, L) + env * (np.exp(1j * np.outer(t, uR)) @ g[:m] + np.exp(1j * np.outer(t, uL)) @ g[m:])
            + d[0] * np.exp(1j * t * L / 2) + d[1] * np.exp(-1j * t * L / 2))


def dual(L, hp=None, R=None, T=150.0, Ldir=24, over=3):
    hp = hp or L / 80
    R = R or 3 * L
    m = int(round(R / hp)) - 1
    dt = 1 / (over * (L / 2 + R))          # resolve the fastest phase e^{itu}, |u| <= L/2 + R
    t = np.arange(0, T + dt / 2, dt)
    Mt = t.size
    j = np.arange(1, m + 1)
    env = hp * np.sinc(t * hp / (2 * np.pi)) ** 2
    BR = env[:, None] * np.exp(1j * np.outer(t, L / 2 + hp * j))
    BL = env[:, None] * np.exp(1j * np.outer(t, -L / 2 - hp * j))
    D = np.stack([np.exp(1j * t * L / 2), np.exp(-1j * t * L / 2)], axis=1)   # point masses at the window edges
    B = np.hstack([BR, BL, D])                               # W^ - F = B @ (g, d)
    F = Fhat(t, L)
    rows, rhs = [], []
    for l in range(Ldir):
        c, s = math.cos(2 * np.pi * l / Ldir), math.sin(2 * np.pi * l / Ldir)
        rows.append(np.hstack([c * B.real + s * B.imag, -np.ones((t.size, 1))]))
        rhs.append(-(c * F.real + s * F.imag))
    A = np.vstack(rows)
    b = np.concatenate(rhs)
    nv = 2 * m + 2
    cost = np.zeros(nv + 1); cost[-1] = 1
    res = linprog(cost, A_ub=A, b_ub=b, bounds=[(None, None)] * nv + [(0, None)], method="highs")
    assert res.status == 0, res.message
    g, d = res.x[:2 * m], res.x[2 * m:nv]
    tf = np.linspace(0, 4 * T, 8 * 4 * Mt)
    sup_f = max(np.max(np.abs(What(tc, L, hp, g, d))) for tc in np.array_split(tf, 64))
    sup_grid = res.x[-1] / math.cos(math.pi / Ldir)
    return math.exp(L / 4) / max(sup_f, sup_grid), math.exp(L / 4) / sup_grid


def job_config(kind, L):
    """The full configuration a job runs with (keep in sync with the defaults of primal and dual)."""
    if kind == "dual":
        return dict(hp=L / 80, R=3 * L, T=150.0, Ldir=24, over=3, check_T=4 * 150.0, check_factor=8)
    return dict(signed=(kind == "signed"), h=L / 80, G=4096, tol=1e-7, max_rounds=40)


def source_hash():
    import hashlib, inspect
    src = "".join(inspect.getsource(f) for f in (primal, Fhat, What, dual, job_config))
    return hashlib.sha256(src.encode()).hexdigest()[:16]


def _job(arg):
    kind, L = arg
    if kind == "dual":
        return arg, tuple(float(x) for x in dual(L))
    c, lo, k, r = primal(L, signed=(kind == "signed"))
    return arg, (float(c), float(lo), float(k.min() / abs(k).max()), r)


if __name__ == "__main__":
    import ast, json, os, re
    from multiprocessing import Pool
    accept_legacy = "--accept-legacy" in sys.argv
    argv = [a for a in sys.argv[1:] if not a.startswith("--")]
    Ls = [float(x) for x in argv] or [2, 3, 4, 5, 6, 8, 10]
    LOG = "experiments/out/primal_dual_sweep.log"      # resume cache: JSON records keyed by (kind, L, config, source hash)
    SRC = source_hash()
    res, legacy_used = {}, set()
    if os.path.exists(LOG):
        for line in open(LOG):
            line = line.strip()
            if line.startswith("{"):
                rec = json.loads(line)
                key = (rec["kind"], float(rec["L"]))
                if rec["src"] == SRC and rec["config"] == job_config(*key):
                    res[key] = tuple(rec["result"])
                continue
            m = re.match(r"^\('(\w+)', ([\d.]+)\) (.*)$", line)
            if m and accept_legacy:
                key = (m.group(1), float(m.group(2)))
                if key not in res:
                    res[key] = ast.literal_eval(re.sub(r"np\.float64\(([^)]*)\)", r"\1", m.group(3)))
                    legacy_used.add(key)
    jobs = [(kind, L) for L in Ls for kind in ("nonneg", "signed", "dual") if (kind, L) not in res]
    print(f"resuming: {len(res)} cached ({len(legacy_used)} legacy), {len(jobs)} to run; source {SRC}", flush=True)
    if jobs:
        with Pool(max(1, min(8, len(jobs)))) as pool, open(LOG, "a") as log:
            for arg, val in pool.imap_unordered(_job, jobs):
                res[arg] = val
                rec = dict(kind=arg[0], L=arg[1], config=job_config(*arg), src=SRC, result=list(val))
                log.write(json.dumps(rec) + "\n")
                log.flush()
                print(arg, val, flush=True)
    out = []
    if legacy_used:
        out.append(f"# {len(legacy_used)} of these results are legacy cache records whose configuration was not recorded; they were"
                   " produced by earlier versions of this script (assumed, not verified, to match the current defaults).")
    out.append("# All values are exploratory and UNCERTIFIED. 'discretized LP lower' bounds the gridded piecewise-linear problem only;"
               " 'heuristic dual' values are not certified lower bounds (see the module docstring).")
    out.append("# L\ty=L/4pi\tC_sq\tC_+ primal (nonneg)\tdiscretized LP lower\tsigned primal\tmin k/max|k| signed\t"
               "heuristic dual (fine-grid check)\theuristic dual (LP grid)\t2K_1(y) range [C_sq/C_+, C_sq/heuristic dual]")
    for L in Ls:
        csq = 1 / (1 - math.exp(-L / 2))
        cp, cpl, _, _ = res[("nonneg", L)]
        cs, _, mn, _ = res[("signed", L)]
        dl, dg = res[("dual", L)]
        out.append(f"{L}\t{L/(4*math.pi):.4f}\t{csq:.6f}\t{cp:.6f}\t{cpl:.6f}\t{cs:.6f}\t{mn:.2e}\t{dl:.6f}\t{dg:.6f}\t"
                   f"[{csq/cp:.5f}, {csq/dl:.5f}]")
    tag = "" if not argv else "_" + "_".join(argv)
    with open(f"experiments/out/primal_dual_lp{tag}.tsv", "w") as fh:
        fh.write("\n".join(out) + "\n")
    print("\n".join(out))
