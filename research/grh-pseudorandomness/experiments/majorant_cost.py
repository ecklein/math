"""Exploratory: the cost of a compact majorant (plan Phase 1, step 4).  UNCERTIFIED.

For K piecewise linear with step h (node values k_j), a positive-definite majorant M, even and piecewise linear with the
same step and degree n (supp M in [-(n+1)h, (n+1)h]), satisfies M^ >= |K^| iff Q >= |P| on the circle, with M(0) = q_0
(paper Prop. 18). The excess is
    delta(n) = q_0(n) - mean |P|   (>= 0),   and the positivity constant is c_major = c(K) * q_0 / mean|P|.
We solve min q_0 s.t. Q >= |P| on a grid of [0, pi] (LP), then make Q a true majorant on a 16x finer grid by adding
max(0, -min(Q - |P|)) to q_0 (still not a certificate: between fine-grid points nothing is checked).
Questions: does delta(n) decay like 1/n (|P| with near-kinks: P has zeros close to the circle) or exponentially, and how
does forcing |P| >= eta (zeros kept away from the circle) trade c(K) against delta?
Output: experiments/out/majorant_cost.tsv.
"""
import math
import numpy as np
from scipy.optimize import linprog


def excess(k, n, Mg=6001):
    th = np.linspace(0, np.pi, Mg)
    absP = np.abs(np.exp(1j * np.outer(th, np.arange(k.size))) @ k)
    C = np.hstack([np.ones((th.size, 1)), 2 * np.cos(np.outer(th, np.arange(1, n + 1)))])
    res = linprog(np.eye(n + 1)[0], A_ub=-C, b_ub=-absP, bounds=[(None, None)] * (n + 1), method="highs")
    assert res.status == 0, res.message
    q = res.x
    tf = np.linspace(0, np.pi, 16 * Mg)
    Pf = np.abs(np.exp(1j * np.outer(tf, np.arange(k.size))) @ k)
    Qf = q[0] + 2 * np.cos(np.outer(tf, np.arange(1, n + 1))) @ q[1:]
    q0 = q[0] + max(0.0, -(Qf - Pf).min())
    tm = 2 * np.pi * (np.arange(1 << 16) + 0.5) / (1 << 16)
    meanP = np.mean(np.abs(np.exp(1j * np.outer(tm, np.arange(k.size))) @ k))
    return q0, meanP


def kernel_with_floor(a, eta, G=2048, n=80):
    """Periodized LP (polygonal model, 24 directions) for K >= 0 on [-2a, 2a] with |P| >= eta * max on the grid,
    enforced in the linear form Re(e^{-i phi_g} P(theta_g)) >= eta, phi_g = arg of the unconstrained optimum."""
    h = 4 * a / n
    U = -2 * a + h * np.arange(1, n)
    nk = U.size
    th = 2 * np.pi * (np.arange(G) + 0.5) / G
    Cc, Ss = np.cos(np.outer(th, np.arange(nk))), np.sin(np.outer(th, np.arange(nk)))
    mass = np.exp(U / 2) * h * (math.sinh(h / 4) / (h / 4)) ** 2

    def solve(extra_A=None, extra_b=None):
        phi = 2 * np.pi * np.arange(24) / 24
        A = np.vstack([np.hstack([c * Cc + s * Ss, -np.eye(G)]) for c, s in zip(np.cos(phi), np.sin(phi))])
        b = np.zeros(A.shape[0])
        if extra_A is not None:
            A, b = np.vstack([A, extra_A]), np.concatenate([b, extra_b])
        cost = np.hstack([np.zeros(nk), np.full(G, 1.0 / G)])
        res = linprog(cost, A_ub=A, b_ub=b, A_eq=np.hstack([mass, np.zeros(G)])[None, :], b_eq=[1.0],
                      bounds=[(0, None)] * (nk + G), method="highs")
        assert res.status == 0, res.message
        return res.x[:nk]

    k0 = solve()
    if eta == 0:
        return k0, h, U
    ph = np.angle(Cc @ k0 + 1j * Ss @ k0)
    rowsP = np.cos(ph)[:, None] * Cc + np.sin(ph)[:, None] * Ss       # Re(e^{-i ph} P)
    scale = np.max(np.abs(Cc @ k0 + 1j * Ss @ k0))
    k = solve(np.hstack([-rowsP, np.zeros((G, G))]), -eta * scale * np.ones(G))
    return k, h, U


def c_of(k, h, U, a):
    mass = np.sum(k * np.exp(U / 2)) * h * (math.sinh(h / 4) / (h / 4)) ** 2
    tm = 2 * np.pi * (np.arange(1 << 16) + 0.5) / (1 << 16)
    return math.exp(a) * np.mean(np.abs(np.exp(1j * np.outer(tm, np.arange(k.size))) @ k)) / mass


if __name__ == "__main__":
    a = 1.0
    out = ["# kernel\teta\tc(K)\tmin|P|/max|P|\tn\tS=(n+1)h\texcess delta/mean|P|\tc_major"]
    d = np.loadtxt("experiments/out/kernel_lp_a1.0.tsv")
    cases = [("LP witness a=1", 0.0, d[:, 1], d[1, 0] - d[0, 0], d[:, 0])]
    # kernel_with_floor (phase-fixed floor |P| >= eta) is infeasible already at eta = 0.01; not used.
    for name, eta, k, h, U in cases:
        cK = c_of(k, h, U, a)
        th = np.linspace(0, 2 * np.pi, 100001)
        aP = np.abs(np.exp(1j * np.outer(th, np.arange(k.size))) @ k)
        for n in (20, 30, 40, 60, 80, 100, 120, 160, 200, 240, 320, 400):
            q0, mP = excess(k, n)
            row = f"{name}\t{eta}\t{cK:.5f}\t{aP.min()/aP.max():.2e}\t{n}\t{(n+1)*h:.2f}\t{q0/mP-1:.3e}\t{cK*q0/mP:.5f}"
            out.append(row)
            print(row, flush=True)
    with open("experiments/out/majorant_cost.tsv", "w") as fh:
        fh.write("\n".join(out) + "\n")
