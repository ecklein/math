"""Computer-assisted lower bound for C_free(4) by an explicit dual witness (plan Phase 3B).  Interval arithmetic (mpmath.iv).

Setting (window [-2, 2], L = 4, e^{L/4} = e). For every real K that is continuous, supported in [-2, 2], with K^ integrable
(K^(t) = int K(u) e^{itu} du) and int K e^{u/2} > 0, and for every finite real measure mu on R that equals e^{u/2} du on (-2, 2):
    int K e^{u/2} du = int K dmu = (1/2pi) int K^(t) mu^(-t) dt <= (1/2pi) ||K^||_1 sup_t |mu^(t)|
(Fourier inversion for K, Fubini; K(+-2) = 0, so mu may carry point masses at +-2). Hence
    c(K) = e (1/2pi) ||K^||_1 / int K e^{u/2}  >=  e / sup |mu^|,   i.e.   C_free(4) >= e / sup_R |mu^|.

Witness: mu = e^{u/2} 1_(-2,2) du + sum_j g_j Delta_j(u) du + d_+ delta_2 + d_- delta_{-2}, Delta_j the hat of half-width hp
centred at u_j = +-(2 + j hp), j = 1..m. Coefficients: an LP on a t-grid (as in primal_dual_lp.dual), then rounded to decimals;
the rounded witness is the one certified (stored in experiments/out/dual_witness_L4.tsv).

Certificate for sup |mu^| <= rho over all real t (mu real, so t >= 0 suffices):
  * cells [t_k - delta/2, t_k + delta/2] covering [0, T0]: |mu^(t_k + s)| <= max_{s = +-delta/2} |A_k + s B_k| + delta^2/8 * M2,
    A_k = mu^(t_k), B_k = mu^'(t_k) (interval enclosures), M2 = int u^2 d|mu| >= sup |mu^''| (the max of |A + sB| over an
    interval of s is at an endpoint, by convexity);
  * tail t >= T0: |mu^| <= |d_+ + e/z| + |d_- - e^{-1}/z| + (4/(hp t^2)) sum |g_j|, z = 1/2 + it, using
    F(t) = (e^{2z} - e^{-2z})/z and hp sinc^2(t hp/2) <= 4/(hp t^2); |d + c/z|^2 = d^2 + (2 d c Re(1/z) + c^2)/|z|^2 is bounded at
    t = T0 by monotonicity in |z| (checked: the bracket's sign is handled by taking the max over |z| >= |z(T0)|).
Exact inputs (fixed 2026-11-29 after review 4): every parameter (L, hp, delta) and every witness coefficient is a decimal
string, turned directly into an enclosing interval (iv.mpf(str)); nothing passes through binary floats, so the certified
witness is exactly the stored decimal one. Cell centres (k + 1/2) delta and the tail start N delta are interval enclosures of the
exact rationals; the tail bound is evaluated at the lower end of N delta. Reported numbers are rounded outward (upper bounds up,
lower bounds down), and the script asserts e/rho > the requested rational threshold.
Reported: the certified rho and the lower bound e/rho (upper end of rho used).
UNCERTIFIED parts: none in the inequality chain above except that mpmath.iv correctly encloses exp/cos/sin (standard). Not Lean.
Usage: python experiments/dual_certificate.py HP R T0 DELTA [THRESHOLD], e.g. 0.2 20 400 0.004 1.0921.
"""
import math
import sys
from fractions import Fraction
import numpy as np
from mpmath import iv, mp

iv.prec = 96


def solve_dual(L, hp, R, T=150.0, Ldir=24, over=3):
    from scipy.optimize import linprog
    sys.path.insert(0, "experiments")
    import primal_dual_lp as pd
    m = int(round(R / hp)) - 1
    dt = 1 / (over * (L / 2 + R))
    t = np.arange(0, T + dt / 2, dt)
    j = np.arange(1, m + 1)
    env = hp * np.sinc(t * hp / (2 * np.pi)) ** 2
    B = np.hstack([env[:, None] * np.exp(1j * np.outer(t, L / 2 + hp * j)),
                   env[:, None] * np.exp(1j * np.outer(t, -L / 2 - hp * j)),
                   np.stack([np.exp(1j * t * L / 2), np.exp(-1j * t * L / 2)], axis=1)])
    F = pd.Fhat(t, L)
    rows, rhs = [], []
    for l in range(Ldir):
        c, s = math.cos(2 * np.pi * l / Ldir), math.sin(2 * np.pi * l / Ldir)
        rows.append(np.hstack([c * B.real + s * B.imag, -np.ones((t.size, 1))]))
        rhs.append(-(c * F.real + s * F.imag))
    nv = 2 * m + 2
    cost = np.zeros(nv + 1)
    cost[-1] = 1
    res = linprog(cost, A_ub=np.vstack(rows), b_ub=np.concatenate(rhs), bounds=[(None, None)] * nv + [(0, None)],
                  method="highs")
    assert res.status == 0, res.message
    return res.x[:2 * m], res.x[2 * m:nv]


# ---- interval complex helpers: (re, im) pairs of iv.mpf ----
def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def cscale(r, a):
    return (r * a[0], r * a[1])


def cabs_hi(a):
    return iv.sqrt(a[0] ** 2 + a[1] ** 2).b


def cis(x):
    return (iv.cos(x), iv.sin(x))


def transform(t, L, hp, g, d):
    """Enclosures of mu^(t) and mu^'(t) at a point t > 0 (t an iv.mpf point)."""
    a = iv.mpf(L) / 2
    z = (iv.mpf(0.5), t)
    zz = cmul(z, z)
    nz2 = zz[0] ** 2 + zz[1] ** 2
    inv = lambda w: (w[0] / (w[0] ** 2 + w[1] ** 2), -w[1] / (w[0] ** 2 + w[1] ** 2))
    iz, izz = inv(z), inv(zz)
    ep = cscale(iv.exp(a / 2), cis(t * a))          # e^{z a}
    em = cscale(iv.exp(-a / 2), cis(-t * a))        # e^{-z a}
    diff = (ep[0] - em[0], ep[1] - em[1])
    summ = (ep[0] + em[0], ep[1] + em[1])
    F = cmul(diff, iz)
    Fp_inner = cadd(cscale(a, cmul(summ, iz)), cscale(-1, cmul(diff, izz)))
    Fp = (-Fp_inner[1], Fp_inner[0])                # i * inner
    H = iv.mpf(hp)
    c1, s1 = iv.cos(t * H), iv.sin(t * H)
    env = (2 - 2 * c1) / (H * t * t)
    envp = 2 * s1 / (t * t) - 2 * env / t
    m = len(g) // 2
    w = cis(t * H)
    A, Bv = F, Fp
    for side, sgn in ((g[:m], 1), (g[m:], -1)):
        rot = w if sgn == 1 else (w[0], -w[1])
        e_ = cis(sgn * t * a)                          # e^{i t (+-a)}
        S0, S1 = (iv.mpf(0), iv.mpf(0)), (iv.mpf(0), iv.mpf(0))  # sum g e^{itu}, sum g u e^{itu}
        for j, gj in enumerate(side, start=1):
            e_ = cmul(e_, rot)
            uj = sgn * (a + j * H)
            S0 = cadd(S0, cscale(iv.mpf(gj), e_))
            S1 = cadd(S1, cscale(iv.mpf(gj) * uj, e_))
        A = cadd(A, cscale(env, S0))
        Bv = cadd(Bv, cadd(cscale(envp, S0), cscale(env, (-S1[1], S1[0]))))
    dp, dm = iv.mpf(d[0]), iv.mpf(d[1])
    ea, eb = cis(t * a), cis(-t * a)
    A = cadd(A, cadd(cscale(dp, ea), cscale(dm, eb)))
    Bv = cadd(Bv, cadd(cscale(dp * a, (-ea[1], ea[0])), cscale(-dm * a, (-eb[1], eb[0]))))
    return A, Bv


def M2_bound(L, hp, g, d):
    a = iv.mpf(L) / 2
    # int_{-a}^{a} u^2 e^{u/2} du = [e^{u/2}(2u^2 - 8u + 16)]_{-a}^{a}
    win = iv.exp(a / 2) * (2 * a * a - 8 * a + 16) - iv.exp(-a / 2) * (2 * a * a + 8 * a + 16)
    m = len(g) // 2
    H = iv.mpf(hp)
    ext = iv.mpf(0)
    for j in range(1, m + 1):
        u = a + j * H
        ext += H * (abs(iv.mpf(g[j - 1])) + abs(iv.mpf(g[m + j - 1]))) * (u * u + H * H / 6)
    return (win + ext + a * a * (abs(iv.mpf(d[0])) + abs(iv.mpf(d[1])))).b


def tail_bound(L, hp, g, d, T0):
    a = iv.mpf(L) / 2
    c_p, c_m = iv.exp(a / 2), -iv.exp(-a / 2)
    T0 = iv.mpf(iv.mpf(T0).a)                       # lower end of the (exact-rational) tail start: conservative
    z2 = iv.mpf(0.25) + T0 ** 2                     # |z|^2 >= z2 for t >= T0
    tot = iv.mpf(0)
    for dd, c in ((iv.mpf(d[0]), c_p), (iv.mpf(d[1]), c_m)):
        # |d + c/z|^2 = d^2 + (d c + c^2)/|z|^2   (2 Re(1/z) = 1/|z|^2); bracket <= 0 => <= d^2
        br = dd * c + c * c
        tot += iv.sqrt(dd * dd + (br / z2 if br.b > 0 else 0))
    G = sum(abs(iv.mpf(x)) for x in g)
    tot += 4 * G / (iv.mpf(hp) * T0 ** 2)
    return tot.b


def certify(L, hp, g, d, T0, delta, progress=True):
    """All arguments are decimal strings (g, d lists of strings); T0 is rounded up to a whole number of cells."""
    D = iv.mpf(delta)
    M2 = M2_bound(L, hp, g, d)
    corr = (D ** 2 / 8 * iv.mpf(M2)).b
    hd = D / 2
    N = math.ceil(Fraction(T0) / Fraction(delta))    # exact
    worst, tworst = iv.mpf(0).b, None
    for k in range(N):
        t = D * (2 * k + 1) / 2                       # encloses the exact centre (k + 1/2) delta
        A, B = transform(t, L, hp, g, d)
        v = max(cabs_hi(cadd(A, cscale(hd, B))), cabs_hi(cadd(A, cscale(-hd, B))))
        v = (iv.mpf(v) + corr).b
        if v > worst:
            worst, tworst = v, (k + 0.5) * float(delta)
        if progress and k % 2000 == 0:
            print(f"  cell {k}/{N}  running max {up(worst)} at t = {tworst}", flush=True)
    Tend = D * N                                      # the last cell ends exactly at N delta; the tail starts there
    tail = tail_bound(L, hp, g, d, Tend)
    rho = max(worst, tail)
    return dict(M2=M2, cells=N, T0=Tend, grid_max=worst, t_at=tworst, tail=tail, rho=rho, lower=(iv.e / iv.mpf(rho)).a)


def up(x, digits=6):
    """Decimal string >= x (x an mpf or interval upper end), rounded outward."""
    q = iv.mpf(x) * 10 ** digits
    n = int(mp.ceil(q.b))
    return f"{n // 10**digits}.{n % 10**digits:0{digits}d}"


def down(x, digits=6):
    """Decimal string <= x, rounded outward."""
    q = iv.mpf(x) * 10 ** digits
    n = int(mp.floor(q.a))
    return f"{n // 10**digits}.{n % 10**digits:0{digits}d}"


if __name__ == "__main__":
    import os
    args = sys.argv[1:]
    hp_s, R_s = (args + ["0.2", "6"])[:2]
    T0_s, delta_s = (args[2:] + ["300", "0.015"])[:2]
    thr_s = args[4] if len(args) > 4 else None
    L_s = "4"
    out = f"experiments/out/dual_witness_L4_hp{float(hp_s)}_R{float(R_s)}.tsv"
    if os.path.exists(out):                            # re-certify the stored witness (delete the file to re-solve the LP)
        rows = [l.rstrip("\n").split("\t") for l in open(out) if not l.startswith("#")]
        g = [c for u, c in rows if not u.startswith("mass")]   # decimal strings, never floats
        d = [c for u, c in rows if u.startswith("mass")]
        print(f"loaded witness {out}")
    else:
        gf, df = solve_dual(float(L_s), float(hp_s), float(R_s))
        g = [f"{x:.10f}" for x in gf]                  # the certified witness is the rounded decimal one
        d = [f"{x:.10f}" for x in df]
        m = len(g) // 2
        H = float(hp_s)
        with open(out, "w") as fh:
            fh.write(f"# L={L_s} hp={hp_s} R={R_s}; rows: u, coefficient (hat of half-width hp at u, or point mass at u=+-2)\n")
            for j in range(1, m + 1):
                fh.write(f"{2 + j*H:.6f}\t{g[j-1]}\n")
            for j in range(1, m + 1):
                fh.write(f"{-2 - j*H:.6f}\t{g[m+j-1]}\n")
            fh.write(f"mass 2.0\t{d[0]}\nmass -2.0\t{d[1]}\n")
    r = certify(L_s, hp_s, g, d, T0_s, delta_s)
    print(f"cells {r['cells']} on [0, {down(r['T0'], 3)}], M2 <= {up(r['M2'])}, cell max <= {up(r['grid_max'])} "
          f"(near t = {r['t_at']:.3f}), tail <= {up(r['tail'])}")
    print(f"CERTIFIED (computer-assisted, interval arithmetic): sup|mu^| <= {up(r['rho'])}, C_free(4) >= {down(r['lower'])}")
    if thr_s is not None:
        assert r["lower"] > iv.mpf(thr_s).b, f"threshold {thr_s} NOT certified"
        print(f"ASSERTED: e / sup|mu^| > {thr_s}")
