"""EXPLORATORY, UNCERTIFIED: does a better (K, M) pair beat the formal cutoff X = 48400 (Cor 11)?

Model of the full explicit bias bound for a pair (K, M):
  K >= 0 on a window [-L, 0] (twisted so the top of the support is x = e^y),
  M even, positive definite, M^ >= |K^| on R, supp M in [-S, S].
It follows the structure of `Conv.numB` / `Conv.denB` (`Sharp/ConvAssembly.lean`, mirrored by
`convsq_formal_params.py`); every term is linear in (K, M):
  Num = M(0) log q + SP + G(5) + G(1/2) + U
  Den = sqrt(x) * mass - pole - G(5 + log pi) - G(1/2) + P_M - U
with
  mass = int K e^{u/2}                   (pole of the K-twisted zeta sum at s = 1; the s = 0 pole is dropped, >= 0)
  pole = 2 int M e^{u/2}                 (both poles of M's zeta explicit formula; = 2 F+ F- for M = f*f~)
  SP   = sum_{n <= e^S} Lambda(n)/sqrt n (|M(log n)| + |M(-log n)|)   (prime side of M for chi, bounded by |.|)
  P_M  = sum_{n <= e^S} Lambda(n)/sqrt n (M(log n) + M(-log n))       (prime side of M for zeta; exact.
         Lean drops it because M >= 0 there; a general M may be negative, so it is kept exactly)
  G(B) = gamma-side bound, (1/2pi) int M^(r) (log(4 + |r|) + B) dr, in one of two forms:
         "exact": the integral itself (computed numerically; would need a new Lean lemma);
         "lean":  the form of `Ilog_div_le_sharp`, (log(4+R) + B) M(0) + 4 C^2/(pi R), C^2 >= sup r^2 M^(r);
                  for the general pair C^2 := TV(M') (|r^2 M^| <= ||M''||_TV), for the mirror C^2 = 9 as in Lean.
  U    = e^{-y/2} log q floor(log2(floor(e^y) + 1)) sup_u K(u) e^{-u/2}  (non-units; Lean: sup <= A).
Bias <= Num/Den; we report the least X = e^y with Num/Den <= eps (q = 2^64 is the worst case, q <= 2^64).
log(q/pi) is replaced by log q, as in the Python mirror (conservative).

Pairs:
  * "mirror": the exact Lean closed form for the conv-square pair (A, R), smoothing 1/64 included. Reproduces
    Cor 11 (A = 9/4, R = 12, x = 48400 = 220^2, bias 0.4519 <= 0.4566).
  * "convsq": the same conv-square pair f = e^{t/2} 1_[-A,0], evaluated in the general model (exact SP, P_M,
    and either gamma form), unsmoothed but with the smoothing loss factor e^{-eps_s/2} applied to `mass`.
  * "lp": K = sum c_i Lam_h(u - u_i) (c_i >= 0, nodes on (-L, 0)), M = sum_{|j|<=n} d_|j| Lam_h(u - jh)
    (S = (n+1) h). Then M^ >= |K^| on R  <=>  Q(theta) >= |P(theta)| on the circle (paper, Prop 18), with
    Q = d_0 + 2 sum d_j cos(j theta), P = sum c_i e^{i i theta}. One LP (HiGHS) minimises
    (1/eps) Num + (Den costs), including the non-unit term U at a trial cutoff y (outer iteration on y,
    `lp_pair_iter`; fixed 2026-11-30 after review: U was previously left out of the objective), subject to mass = 1, |P| <= Q imposed only on a theta grid with a polygonal model
    of |P| refined by cutting planes along arg P (on a 4x finer theta grid); afterwards d_0 is raised by the largest violation of
    Q >= |P| found on a much finer grid ("repair"). Smoothing of the PL pair to C^2 (needed by the Lean
    explicit formula) is modelled only by the loss factor e^{-eps_s/2} on mass (paired smoothing, window +eps_s).
Nothing here is certified: grids, quadratures and the smoothing model are all uncertified.
Output: experiments/out/pd_majorant_cutoff.tsv.
"""
import math
import sys

import numpy as np
from scipy.optimize import linprog

LQ = 64 * math.log(2)
EPS = 0.5
EPS_S = 1 / 16          # paired smoothing width; mass loss e^{-EPS_S/2} = e^{-1/32}, the same loss as the
                        # 1/64 transitions of the Lean conv-square kernel (Fp^2 ~ e^{-1/32}(1 - e^{-A})^2)
LOGPI = math.log(math.pi)
OMEGA = {64: 15, 1024: 131}


def von_mangoldt_upto(N):
    lam = np.zeros(N + 1)
    sieve = np.ones(N + 1, bool); sieve[:2] = False
    for p in range(2, N + 1):
        if sieve[p]:
            sieve[p * p::p] = False
            pk = p
            while pk <= N:
                lam[pk] = math.log(p); pk *= p
    return lam


# ---------------------------------------------------------------- cutoff from the terms
def nonunit(t, y, lq, umode):
    """U: weight of n <= x not coprime to q. "lean": lq * floor(log2(cutoff)) prime powers (as in Conv.UB);
    "window": only p^k in [x e^{-L}, x] carry weight, so sum_{p|q} log p * #k <= omega(q) L + log q, omega(q) <= 15
    for q <= 2^64 (the product of the first 16 primes exceeds 2^64; for 2^1024, omega <= 131)."""
    cnt = lq * (int(math.floor(math.exp(y)) + 1).bit_length() - 1) if umode == "lean" else \
        OMEGA[round(lq / math.log(2))] * t["L"] + lq
    return math.exp(-y / 2) * cnt * t["supKe"]


def min_y(t, y_lo, lq=LQ, eps=EPS, umode="lean"):
    """Least y >= y_lo (to 1e-4) with Num/Den <= eps; t holds the y-independent terms."""
    def ok(y):
        U = nonunit(t, y, lq, umode)
        num = t["M0"] * lq + t["SP"] + t["G5"] + t["Ghalf"] + U
        den = math.exp(y / 2) * t["mass"] - t["pole"] - t["G5pi"] - t["Ghalf"] + t["PM"] - U
        return den > 0 and num <= eps * den
    lo, hi = y_lo, y_lo
    while not ok(hi):
        hi += 0.25
        if hi > 80: return float("inf")
    if ok(lo): return lo
    while hi - lo > 1e-4:
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if ok(mid) else (mid, hi)
    return hi


def breakdown(t, y, lq=LQ, umode="lean"):
    U = nonunit(t, y, lq, umode)
    num = t["M0"] * lq + t["SP"] + t["G5"] + t["Ghalf"] + U
    den = math.exp(y / 2) * t["mass"] - t["pole"] - t["G5pi"] - t["Ghalf"] + t["PM"] - U
    s = t["mass"]  # normalise all terms by mass so pairs are comparable
    return dict(c=t["M0"] / s, M0lq=t["M0"] * lq / s, SP=t["SP"] / s, Gnum=(t["G5"] + t["Ghalf"]) / s,
                U=U / s, pole=t["pole"] / s, Gden=(t["G5pi"] + t["Ghalf"]) / s, PM=t["PM"] / s,
                num=num / s, den=den / s, bias=num / den)


# ---------------------------------------------------------------- the Lean mirror (Conv.numB / denB)
def mirror_terms(A, R):
    n2 = 1 - math.exp(-A); C1 = 3.0
    G = lambda B: (math.log(4 + R) + B) * n2 + 4 * C1 ** 2 / (math.pi * R)
    Fp = math.exp(-1 / 64) - math.exp(-A + 1 / 64)
    return dict(M0=n2, SP=2 / math.e * (math.floor(math.exp(A)) + 1), G5=G(5), Ghalf=G(0.5),
                G5pi=G(5 + LOGPI), mass=Fp ** 2, pole=2 * A, PM=0.0, supKe=A, L=2 * A)


def check_mirror():
    t = mirror_terms(2.25, 12.0)
    y = 2 * math.log(220)
    b = breakdown(t, y)
    num, den = b["num"] * t["mass"], b["den"] * t["mass"]
    assert abs(num - 65.640) < 1e-3 and abs(den - 145.257) < 1e-3, (num, den)
    return t, y, b


# ---------------------------------------------------------------- gamma-side integrals
def gamma_log_coeffs(h, nmax, N=8192, Mm=20000):
    """G_j = (1/2pi) int sinc^2(theta/2) cos(j theta) log(4 + |theta|/h) d theta, j = 0..nmax, via periodization:
    G_j are the Fourier coefficients of W(phi) = sum_m 4 sin^2(phi/2) log(4+|phi+2pi m|/h)/(phi+2pi m)^2."""
    phi = 2 * np.pi * (np.arange(N) + 0.5) / N
    W = np.zeros(N)
    for m0 in range(-Mm, Mm + 1, 2000):
        m = np.arange(m0, min(m0 + 2000, Mm + 1))
        th = phi[:, None] + 2 * np.pi * m[None, :]
        W += np.sum(np.log(4 + np.abs(th) / h) / th ** 2, axis=1)
    Mp = Mm + 0.5  # tail |m| > Mm, both signs
    W += 2 * (math.log(2 * math.pi * Mp / h) + 1) / (4 * math.pi ** 2 * Mp)
    W *= 4 * np.sin(phi / 2) ** 2
    # check: with log -> 1 the sum is 1 identically
    return np.array([np.mean(W * np.cos(j * phi)) for j in range(nmax + 1)])


# ---------------------------------------------------------------- conv-square pair in the general model
def convsq_terms(A, gamma="exact", R=None):
    M = lambda u: np.where(np.abs(u) <= A, np.exp(-np.abs(u) / 2) - np.exp(np.abs(u) / 2 - A), 0.0)
    lam = von_mangoldt_upto(int(math.exp(A)) + 1)
    ns = np.nonzero(lam)[0]; ns = ns[np.log(ns) <= A]
    Mv = M(np.log(ns))
    SP = float(np.sum(2 * lam[ns] / np.sqrt(ns) * np.abs(Mv)))
    PM = float(np.sum(2 * lam[ns] / np.sqrt(ns) * Mv))
    M0 = 1 - math.exp(-A)
    if gamma == "exact":
        # Mhat(r) = |1 - e^{-A(1/2 + ir)}|^2/(1/4 + r^2); (1/2pi) int Mhat log(4+|r|)
        T = 20000.0
        r = np.linspace(0, T, 4_000_001)
        Mh = (1 - 2 * math.exp(-A / 2) * np.cos(A * r) + math.exp(-A)) / (0.25 + r ** 2)
        I = np.trapezoid(Mh * np.log(4 + r), r) / math.pi
        I += (1 + math.exp(-A)) * (math.log(4 + T) + 1) / (math.pi * T)
        G = lambda B: B * M0 + I
    else:
        # C^2 = TV(M'): jump 1 + e^{-A} at 0, e^{-A/2} at each end, plus int |M''|
        u = np.linspace(0, A, 200001)
        tv = (1 + math.exp(-A)) + 2 * math.exp(-A / 2) + 2 * np.trapezoid(
            np.abs(np.exp(-u / 2) - np.exp(u / 2 - A)) / 4, u)
        G = lambda B: (math.log(4 + R) + B) * M0 + 4 * tv / (math.pi * R)
    mass = (1 - math.exp(-A)) ** 2 * math.exp(-EPS_S / 2)
    return dict(M0=M0, SP=SP, G5=G(5), Ghalf=G(0.5), G5pi=G(5 + LOGPI), mass=mass,
                pole=2 * A * (1 - math.exp(-A)), PM=PM, supKe=A, L=2 * A)


# ---------------------------------------------------------------- LP pair
_GC = {}


def lp_pair(L, h, n, gamma="exact", R=None, lq=LQ, eps=EPS, Gth=512, Ld=8, cuts=12, ucoef=0.0):
    """ucoef = e^{-y/2} * (non-unit count) at a trial y: the LP then also charges the non-unit term U = ucoef * supKe
    (in Num and, with the opposite sign, in Den), through an epigraph variable z >= c_i e^{-u_i/2} e^{h/2}."""
    m = int(round(L / h)); h = L / m
    U = -L + h * np.arange(1, m)            # K nodes (open window)
    nk = U.size
    S = (n + 1) * h
    sf = (math.sinh(h / 4) / (h / 4)) ** 2
    lam = von_mangoldt_upto(int(math.exp(S)) + 1)
    ns = np.nonzero(lam)[0]; ns = ns[np.log(ns) < S]
    ns_n = ns.size
    # M(log n) = Bm @ d
    v = np.log(ns) / h; j0 = np.floor(v).astype(int); fr = v - j0
    Bm = np.zeros((ns_n, n + 1))
    for k in range(ns_n):
        if j0[k] <= n: Bm[k, j0[k]] += 1 - fr[k]
        if j0[k] + 1 <= n: Bm[k, j0[k] + 1] += fr[k]
    wn = 2 * lam[ns] / np.sqrt(ns)          # both signs of log n
    # gamma coefficients
    if gamma == "exact":
        key = (round(h, 12), n)
        if key not in _GC: _GC[key] = gamma_log_coeffs(h, n)
        g = _GC[key].copy(); g[1:] *= 2
    # pole coefficients: 2 int M e^{u/2} = 2 h sf (d0 + 2 sum d_j cosh(jh/2))
    pc = 2 * h * sf * np.concatenate([[1.0], 2 * np.cosh(h * np.arange(1, n + 1) / 2)])
    mass_c = np.exp(U / 2) * h * sf * math.exp(-EPS_S / 2)
    # variable layout: c (nk) | d (n+1) | s (ns_n) | w (n+2, |second differences|, lean only) | z (sup K e^{-u/2})
    nw = n + 2 if gamma == "lean" else 0
    nv = nk + (n + 1) + ns_n + nw + 1
    ic, id_, is_, iw = 0, nk, nk + n + 1, nk + n + 1 + ns_n
    iz = nv - 1
    cost = np.zeros(nv)
    e0 = np.zeros(n + 1); e0[0] = 1
    a = 1 / eps
    if gamma == "exact":
        # Num: d0 lq + SP + (5 + 1/2) d0 + 2 g.d ; Den costs: pole + (5 + log pi + 1/2) d0 + 2 g.d - P_M
        cost[id_:id_ + n + 1] = a * (lq + 5.5) * e0 + a * 2 * g + pc + (5.5 + LOGPI) * e0 + 2 * g
    else:
        lr = math.log(4 + R)
        cost[id_:id_ + n + 1] = a * (lq + 2 * lr + 5.5) * e0 + pc + (2 * lr + 5.5 + LOGPI) * e0
        # C^2 = TV(M') = (1/h)(|D_0| + 2 sum_{j=1}^{n+1} |D_j|); each G carries 4 C^2/(pi R)
        tvw = np.concatenate([[1.0], 2 * np.ones(n + 1)]) / h
        cost[iw:iw + nw] = (a * 2 + 2) * 4 / (math.pi * R) * tvw
    cost[is_:is_ + ns_n] = a * wn
    cost[iz] = (a + 1) * ucoef             # U in Num (weight 1/eps) and -U in Den
    cost[id_:id_ + n + 1] -= wn @ Bm       # + P_M in Den
    rows, rhs = [], []
    # |P| <= Q on a theta grid (theta in [0, pi] suffices: Q even, c real). Start from Ld directions, then add
    # cutting planes Re(e^{-i arg P} P) <= Q at violated points of a finer grid (no direction loss).
    th = np.pi * (np.arange(Gth) + 0.5) / Gth
    Cq = np.hstack([np.ones((Gth, 1)), 2 * np.cos(np.outer(th, np.arange(1, n + 1)))])
    for p in 2 * np.pi * np.arange(Ld) / Ld:
        blk = np.zeros((Gth, nv))
        blk[:, ic:ic + nk] = np.cos(np.outer(th, np.arange(nk)) - p)
        blk[:, id_:id_ + n + 1] = -Cq
        rows.append(blk); rhs.append(np.zeros(Gth))
    # s >= |M(log n)|
    for sg in (1, -1):
        blk = np.zeros((ns_n, nv)); blk[:, id_:id_ + n + 1] = sg * Bm; blk[:, is_:is_ + ns_n] = -np.eye(ns_n)
        rows.append(blk); rhs.append(np.zeros(ns_n))
    if gamma == "lean":
        # D_j = d_{j+1} - 2 d_j + d_{j-1} (d_{-1} = d_1, d_{n+1} = d_{n+2} = 0), j = 0..n+1
        D = np.zeros((n + 2, n + 1))
        for j in range(n + 2):
            for jj, cf in ((j - 1, 1), (j, -2), (j + 1, 1)):
                jj = abs(jj)
                if jj <= n: D[j, jj] += cf
        for sg in (1, -1):
            blk = np.zeros((n + 2, nv)); blk[:, id_:id_ + n + 1] = sg * D; blk[:, iw:iw + nw] = -np.eye(n + 2)
            rows.append(blk); rhs.append(np.zeros(n + 2))
    # z >= c_i e^{-u_i/2} e^{h/2}  (the supKe of pair_terms)
    blk = np.zeros((nk, nv)); blk[:, ic:ic + nk] = np.diag(np.exp(-U / 2) * math.exp(h / 2)); blk[:, iz] = -1
    rows.append(blk); rhs.append(np.zeros(nk))
    Aeq = np.zeros((1, nv)); Aeq[0, ic:ic + nk] = mass_c
    bounds = [(0, None)] * nk + [(None, None)] * (n + 1) + [(0, None)] * (ns_n + nw + 1)
    thc = np.pi * np.arange(4 * Gth + 1) / (4 * Gth)
    Ec = np.exp(1j * np.outer(thc, np.arange(nk)))
    Cc = np.hstack([np.ones((thc.size, 1)), 2 * np.cos(np.outer(thc, np.arange(1, n + 1)))])
    for _ in range(cuts + 1):
        res = linprog(cost, A_ub=np.vstack(rows), b_ub=np.concatenate(rhs), A_eq=Aeq, b_eq=[1.0],
                      bounds=bounds, method="highs")
        if res.status != 0:
            return None
        Pc = Ec @ res.x[ic:ic + nk]; Qc = Cc @ res.x[id_:id_ + n + 1]
        bad = np.nonzero(np.abs(Pc) - Qc > 1e-7 * np.max(np.abs(Pc)))[0]
        if bad.size == 0:
            break
        blk = np.zeros((bad.size, nv))
        ph = np.angle(Pc[bad])
        blk[:, ic:ic + nk] = np.cos(np.outer(thc[bad], np.arange(nk)) - ph[:, None])
        blk[:, id_:id_ + n + 1] = -Cc[bad]
        rows.append(blk); rhs.append(np.zeros(bad.size))
    c = res.x[ic:ic + nk]; d = res.x[id_:id_ + n + 1].copy()
    # repair: raise d0 by the worst violation of Q >= |P| on a fine grid
    thf = np.linspace(0, np.pi, 40001)
    P = np.abs(np.exp(1j * np.outer(thf, np.arange(nk))) @ c)
    Q = d[0] + 2 * np.cos(np.outer(thf, np.arange(1, n + 1))) @ d[1:]
    viol = max(0.0, float(np.max(P - Q)))
    d[0] += viol
    return pair_terms(c, d, U, h, n, gamma, R, lam, ns, Bm, wn), dict(c=c, d=d, U=U, h=h, S=S, viol=viol)


def pair_terms(c, d, U, h, n, gamma, R, lam, ns, Bm, wn):
    sf = (math.sinh(h / 4) / (h / 4)) ** 2
    Mv = Bm @ d
    SP = float(wn @ np.abs(Mv)); PM = float(wn @ Mv)
    if gamma == "exact":
        g = _GC[(round(h, 12), n)].copy(); g[1:] *= 2
        I = float(g @ d)
        G = lambda B: B * d[0] + I
    else:
        dd = np.concatenate([[0.0, 0.0], d[::-1][:-1], d, [0.0, 0.0]])
        tv = float(np.sum(np.abs(np.diff(dd, 2)))) / h
        G = lambda B: (math.log(4 + R) + B) * d[0] + 4 * tv / (math.pi * R)
    pole = 2 * h * sf * (d[0] + 2 * float(np.sum(d[1:] * np.cosh(h * np.arange(1, n + 1) / 2))))
    mass = float(np.sum(c * np.exp(U / 2))) * h * sf * math.exp(-EPS_S / 2)
    supKe = float(np.max(c * np.exp(-U / 2))) * math.exp(h / 2)
    return dict(M0=float(d[0]), SP=SP, G5=G(5), Ghalf=G(0.5), G5pi=G(5 + LOGPI), mass=mass,
                pole=pole, PM=PM, supKe=supKe, L=float(-U[0] + h))


# ---------------------------------------------------------------- driver
COLS = ["bits", "pair", "gamma", "U", "L", "S", "h", "R", "X", "y", "c", "M0lq", "SP", "Gnum", "Unonunit", "pole",
        "Gden", "PM", "num", "den", "bias", "viol"]
AS = np.arange(1.5, 6.01, 0.125)
SMAX = 10.0             # cap on supp M (the prime sum runs over n <= e^S)
RS = (4, 6, 8, 10, 12, 15, 20, 30, 50)


def row(bits, pair, gamma, umode, L, S, h, R, y, b, viol=0.0):
    r = dict(bits=bits, pair=pair, gamma=gamma, U=umode, L=f"{L:.4g}", S=f"{S:.4g}", h=f"{h:.4g}" if h else "-",
             R=f"{R:g}" if R else "-", X=f"{math.exp(y):.0f}", y=f"{y:.4f}", viol=f"{viol:.1e}")
    b = dict(b); b["Unonunit"] = b["U"]
    r.update({k: f"{b[k]:.4f}" for k in COLS[10:21]})
    return r


def ladder_terms(A, R, step):
    """Conv-square pair: start from the Lean mirror and switch on one sharpening at a time.
    step 0 mirror; 1 SP exact; 2 + C^2 = TV(M') instead of 9; 3 + P_M kept in Den; 4 = 3 with exact gamma."""
    t = mirror_terms(A, R)
    if step >= 1:
        e = convsq_terms(A, "lean", R)
        t["SP"] = e["SP"]
    if step >= 2:
        n2 = t["M0"]
        for k, B in (("G5", 5), ("Ghalf", 0.5), ("G5pi", 5 + LOGPI)):
            t[k] = e[k]
    if step >= 3:
        t["PM"] = e["PM"]
    if step >= 4:
        g = convsq_terms(A, "exact")
        for k in ("G5", "Ghalf", "G5pi"): t[k] = g[k]
    return t


LADDER = ["mirror (Lean Conv.numB/denB)", "+SP exact", "+C^2=TV(M')", "+P_M in Den", "+gamma exact"]


def best_conv(bits, step, umode):
    lq = bits * math.log(2); best = None
    for A in AS:
        for R in (RS if step < 4 else (12,)):
            tt = ladder_terms(A, R, step); yy = min_y(tt, 2 * A + 0.01, lq, umode=umode)
            if best is None or yy < best[0]: best = (yy, A, R if step < 4 else None, tt)
    return best


def lp_pair_iter(L, h, n, gamma, R, lq, umode, iters=3):
    """Optimise the full bound including the non-unit term U, which depends on the cutoff y: solve at a trial y
    (first with U = 0), recompute the least y for that solution, re-solve with U charged at that y, and keep the
    solution with the smallest y. Returns (y, terms, info) or None."""
    best, ucoef = None, 0.0
    for _ in range(iters):
        r = lp_pair(L, h, n, gamma, R, lq=lq, ucoef=ucoef)
        if r is None:
            break
        tt, info = r
        yy = min_y(tt, L + EPS_S, lq, umode=umode)
        if best is None or yy < best[0]:
            best = (yy, tt, info)
        if not math.isfinite(yy):
            break
        ucoef = nonunit(dict(supKe=1.0, L=tt["L"]), yy, lq, umode)
    return best


def _lp_job(args):
    L, h, n, gamma, R, lq, umode = args
    return args, lp_pair_iter(L, h, n, gamma, R, lq, umode)


def best_lp(bits, gamma, umodes, Ls, ratios, h0=0.125, log=True):
    from concurrent.futures import ProcessPoolExecutor
    lq = bits * math.log(2); best = {u: None for u in umodes}
    jobs = []
    for L in Ls:
        m = int(round(L / h0)); h = L / m
        for rt in ratios:
            n = max(0, int(round(rt * L / h)) - 1)
            if (n + 1) * h > SMAX: continue
            for R in ((4, 6, 10) if gamma == "lean" else (None,)):
                for u in umodes:
                    jobs.append((L, h, n, gamma, R, lq, u))
    with ProcessPoolExecutor(max_workers=10) as ex:
        for (L, h, n, gamma_, R, _, u), r in ex.map(_lp_job, jobs):
            if r is None:
                print(f"  LP failed L={L} S={(n+1)*h} R={R} U={u}"); continue
            yy, tt, info = r
            if best[u] is None or yy < best[u][0]: best[u] = (yy, L, info, R, tt)
            if log:
                print(f"  lp bits={bits} {gamma} L={L} S={info['S']:.3f} R={R}: X[{u}]={math.exp(yy):.0f} "
                      f"c={tt['M0']/tt['mass']:.4f} viol={info['viol']:.1e}", flush=True)
    return best


def refine(bits, gamma, umode, b):
    """Halve h at the best (L, S, R)."""
    lq = bits * math.log(2)
    yy, L, info, R, tt = b
    hr = L / round(L / 0.0625); n = max(0, int(round(info["S"] / hr)) - 1)
    r = lp_pair_iter(L, hr, n, gamma, R, lq, umode)
    if r is None: return None
    yy2, tt2, inf2 = r
    return (yy2, L, inf2, R, tt2)


def main(quick=False):
    out = []
    t, y, b = check_mirror()
    print(f"mirror check (A=9/4, R=12, y=2 log 220): numB={b['num']*t['mass']:.3f}, denB={b['den']*t['mass']:.3f}, "
          f"bias={b['bias']:.4f}  [Lean Cor 11: <= 65.7, >= 143.9, <= 0.4566]")
    out.append(row(64, "convsq@Cor11", LADDER[0], "lean", 4.5, 2.25, None, 12, y, b))
    ym = min_y(t, 4.5)
    out.append(row(64, "convsq(A=9/4,R=12)", LADDER[0], "lean", 4.5, 2.25, None, 12, ym, breakdown(t, ym)))
    print(f"mirror, A=9/4, R=12: least X = {math.exp(ym):.0f} (Cor 11 rounds up to 220^2 = 48400)")

    for bits in (64, 1024):
        lq = bits * math.log(2)
        # conv-square ladder
        for umode in ("lean", "window"):
            for step, name in enumerate(LADDER):
                yy, A, R, tt = best_conv(bits, step, umode)
                out.append(row(bits, "convsq", name, umode, 2 * A, A, None, R, yy, breakdown(tt, yy, lq, umode)))
                print(f"bits={bits} convsq [{name}, U={umode}]: X = {math.exp(yy):.4g} at A={A}, R={R}", flush=True)
        # LP pairs, in the two general models (Lean-form gamma = ladder step 3, exact gamma = step 4)
        if bits == 64:
            Ls = (4.0, 5.0, 6.0) if quick else (3.5, 4.0, 4.5, 5.0, 5.5, 6.0, 6.5, 7.0)
            ratios = (1.0, 1.5) if quick else (0.75, 1.0, 1.25, 1.5, 2.0)
        else:
            Ls = (8.0, 10.0) if quick else (7.0, 8.0, 9.0, 10.0)
            ratios = (1.0,) if quick else (1.0, 1.25)
        for gamma, name in (("lean", LADDER[3]), ("exact", LADDER[4])):
            bl = best_lp(bits, gamma, ("lean", "window"), Ls, ratios)
            for umode in ("lean", "window"):
                bb = refine(bits, gamma, umode, bl[umode]) if bits == 64 else None
                for tag, b_ in (("lp", bl[umode]), ("lp(h/2)", bb)):
                    if b_ is None: continue
                    yy, L, info, R, tt = b_
                    out.append(row(bits, tag, name, umode, L, info["S"], info["h"], R, yy,
                                   breakdown(tt, yy, lq, umode), info["viol"]))
                    print(f"bits={bits} {tag} [{name}, U={umode}]: X = {math.exp(yy):.4g} at L={L}, "
                          f"S={info['S']:.3f}, h={info['h']:.4f}, R={R}", flush=True)

    with open("experiments/out/pd_majorant_cutoff.tsv", "w") as fh:
        fh.write("# EXPLORATORY, UNCERTIFIED model (experiments/pd_majorant_cutoff.py); bias target 1/2, all q <= 2^bits.\n")
        fh.write("# X = least e^y with Num/Den <= 1/2; terms (c .. den) normalised by mass = int K e^{u/2}. "
                 "Rows 1-2 are the Lean mirror (Cor 11: X = 48400). gamma column = model rung (see docstring); "
                 "U: lean = Conv.UB count, window = omega(q) L + log q.\n")
        fh.write("\t".join(COLS) + "\n")
        for r in out:
            fh.write("\t".join(str(r[k]) for k in COLS) + "\n")


if __name__ == "__main__":
    main(quick="--quick" in sys.argv)
