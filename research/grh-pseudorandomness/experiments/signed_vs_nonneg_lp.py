"""Exploratory: does the constraint K >= 0 change the finite-window optimum?  (C_+(L) vs C_free(L))

Same discretization as kernel_lp.py (K piecewise linear, step h = a/20, 79 interior nodes on [-2a, 2a]), but the
objective uses the periodization identity (paper Lemma 16), (1/2pi) int |K^| = mean over the circle of |P|,
P(theta) = sum_j k_j e^{ij theta}, so there is no t-truncation. |P| is replaced by a polygonal lower model on G
equally spaced angles (L directions), and the mass constraint int K e^{u/2} = 1 is exact. The same model is used
with k_j >= 0 and with k_j free, so the two LP values are directly comparable; neither is certified.
Output: experiments/out/signed_vs_nonneg_lp.tsv.  EXPLORATORY NUMERICS ONLY.
"""
import math
import numpy as np
from scipy.optimize import linprog


def lp(a, signed, G=1024, L=24, n=80):
    h = 4 * a / n
    U = -2 * a + h * np.arange(1, n)
    nk = U.size
    th = 2 * np.pi * (np.arange(G) + 0.5) / G
    C = np.cos(np.outer(th, np.arange(nk)))
    S = np.sin(np.outer(th, np.arange(nk)))
    phi = 2 * np.pi * np.arange(L) / L
    A = np.vstack([np.hstack([c * C + s * S, -np.eye(G)]) for c, s in zip(np.cos(phi), np.sin(phi))])
    mass = np.exp(U / 2) * h * (math.sinh(h / 4) / (h / 4)) ** 2
    Aeq = np.hstack([mass, np.zeros(G)])[None, :]
    cost = np.hstack([np.zeros(nk), np.full(G, 1.0 / G)])
    kb = (None, None) if signed else (0, None)
    res = linprog(cost, A_ub=A, b_ub=np.zeros(A.shape[0]), A_eq=Aeq, b_eq=[1.0],
                  bounds=[kb] * nk + [(0, None)] * G, method="highs")
    assert res.status == 0, res.message
    k = res.x[:nk]
    return math.exp(a) * res.fun, k.min() / abs(k).max()


if __name__ == "__main__":
    rows = ["# a\twindow\tc_nonneg\tc_signed\tmin k / max|k| (signed LP)"]
    for a in (0.5, 0.75, 1.0, 1.5, 2.0):
        cp, _ = lp(a, False)
        cf, mn = lp(a, True)
        rows.append(f"{a}\t{4*a}\t{cp:.6f}\t{cf:.6f}\t{mn:.3e}")
        print(rows[-1], flush=True)
    with open("experiments/out/signed_vs_nonneg_lp.tsv", "w") as fh:
        fh.write("\n".join(rows) + "\n")
