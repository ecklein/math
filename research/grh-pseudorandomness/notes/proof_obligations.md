# Proof obligations

Each obligation lists: statement, informal proof sketch, inputs, Lean status.
Status legend: `open`, `informal-done`, `lean-stated`, `lean-done` (no `sorry`, axioms audited).

## A. Analytic layer: from zero location to a uniform prime character-sum bound

The GRH dependency gives only `L(s, χ) ≠ 0` for `Re s > 1/2`. Every pseudorandomness statement
needs a bound uniform in the modulus. The route below avoids the explicit formula, zero
counting, Hadamard products and the functional equation. It uses only nonvanishing, a crude
polynomial upper bound for `|L|`, Borel–Carathéodory, and one contour shift.

### A1. Crude upper bound (unconditional)
For `χ ≠ χ₀ mod q`, `σ = Re s > 0`: `|L(s, χ)| ≤ q |s| / σ`.
*Proof.* `A(t) = Σ_{n ≤ t} χ(n)` satisfies `|A(t)| ≤ q` (sum over a full period vanishes).
Partial summation gives `L(s, χ) = s ∫_1^∞ A(t) t^{-s-1} dt` for `σ > 0`, where the right side is
analytic in `σ > 0` and agrees with the Dirichlet series for `σ > 1`. Identity theorem.
*Lean:* **lean-done** for `σ ≥ 1/2` with constant `1 + 4q|s|`: `GRHPseudo.norm_LFunction_le_linear`
(`lean/GRHPseudo/AnalyticNumberTheory/LGrowth.lean`), adapted from the readable GRH edition.

### A2. Value at the centre (unconditional)
For `Re s ≥ 2`: `|log L(s, χ)| ≤ log ζ(2) < 1/2` and `|L'/L(s, χ)| ≤ -ζ'/ζ(2) < 0.57`.
Status: the needed lower bound `‖L(s, χ)‖ ≥ 1/2` on `Re s ≥ 2` is **lean-done**
(`GRHPseudo.one_half_le_norm_LFunction`, via `L(s,χ) L(s,χμ) = 1`).

### A3. Log-derivative bound right of 1/2 (uses GRH)
For `χ ≠ χ₀ mod q`, `0 < δ ≤ 1/2`, `1/2 + δ ≤ σ ≤ 2`, all real `t`:
`|L'/L(σ + i t, χ)| ≤ (c₁/δ²) (log q + log(|t| + 3) + c₂)`.
*Proof.* Take the disc centred at `s₀ = 2 + i t` of radius `R = 3/2 − δ/2`. Its closure lies in
`Re s > 1/2`, where `L` has no zeros (GRH, `χ ≠ 1`), so `f = log L` is holomorphic there with
`f(s₀)` the principal branch from A2. By A1, `Re f = log |L| ≤ log(q |s| / σ) ≤ M :=
log q + log(|t| + 3) + log 8` on the disc (there `σ ≥ 1/2`, `|s| ≤ |t| + 4`). Borel–Carathéodory
for the derivative: on `|s − s₀| ≤ r = 3/2 − δ`,
`|f'(s)| ≤ 2R (M − Re f(s₀)) / (R − r)² ≤ 12 (M + 1/2) / δ²`.
*Variant (A3').* Borel–Carathéodory for `f` itself gives `|log L(s)| ≤ (6/δ)(M + 1)`, losing
only `1/δ`. This is the version to use if the sampler weights primes by `1` rather than `log p`.
*Lean:* **lean-done (conditional on `GRHHyp`)** with explicit constant:
`GRHPseudo.norm_logDeriv_LFunction_le : ‖L'/L(s,χ)‖ ≤ 48/ε² · log(2(1 + 4N(|Im s|+4)))` for
`1/2 + ε ≤ Re s ≤ 2`, `0 < ε ≤ 1`. Uses Mathlib's `Complex.borelCaratheodory` through the vendored
rh-prime-error lemma. Axioms: propext, Classical.choice, Quot.sound.

### A4. Smoothed Perron identity (unconditional)
*Formal route:* weight `(1 − n/N)`, kernel `N^s (1/s − 1/(s+1))`, via schoenfeld-rh-lean's
Mathlib-only `perron_weighted_mu`, vendored in `lean/GRHPseudo/Vendor/Schoenfeld/`. **lean-done.**
For `k ≥ 2`, `c > 1`, `x ≥ 1`, and `a_n` with `Σ |a_n| n^{-c} < ∞`:
`Σ_{n ≤ x} a_n log^k(x/n) = (k!/2πi) ∫_{(c)} F(s) x^s s^{-k-1} ds`, `F(s) = Σ a_n n^{-s}`.
The integral converges absolutely for `k ≥ 1`; `k = 2` makes the contour shift clean.
*Proof.* Termwise, from `(1/2πi) ∫_{(c)} y^s s^{-k-1} ds = log^k(y)/k!` for `y ≥ 1` and `0` for
`y < 1`, by shifting left/right respectively (residue at `s = 0`). Status: open.

### A5. Contour shift (uses A3)
With `a_n = Λ(n) χ(n)`, `F = −L'/L`, shift from `Re s = 2` to `Re s = 1/2 + δ`. No poles in the
strip because `χ ≠ 1` and GRH. Horizontal segments vanish (`|F| ≪ log(q|t|)/δ²`, kernel `|s|^{-3}`).
Result, for `χ ≠ χ₀ mod q`, `x ≥ 3`, `δ = 1/log x`:
`|Σ_{n ≤ x} Λ(n) χ(n) log²(x/n)| ≤ C √x (log x)² (log q + 1)`
with `C` explicit (≈ `e · 12 · ∫ (log(|t|+3)+…) |1/2+δ+it|^{-3} dt / π`, to be computed).
**lean-done (conditional on `GRHHyp`)** in the formal weight:
`GRHPseudo.norm_sum_vonMangoldt_char_le`:
`‖Σ_{0<n<N} χ(n)Λ(n)(1 − n/N)‖ ≤ (48e/π) log²N √N (π log(2+8q) + J)` for all `q ≥ 1`, `χ ≠ 1`,
`N ≥ 3`; `J = ∫ log(4+|t|)/(1+t²) dt ≈ 5.6262` (numerical). The contour shift is
`GRHPseudo.integral_vertical_eq` (from Mathlib's rectangle theorem).

### A6. Main term (unconditional, elementary)
`Σ_{n ≤ x, (n,q)=1} Λ(n) log²(x/n) ≥ 2x − C' √x log² x − log² x · log q` for `x ≥ x₀`.
This needs a Chebyshev-type lower bound `ψ(y) ≥ y − O(√y log² y)` only in integrated form. The
Schoenfeld repository proves `|ψ(x) − x| < √x log² x / (8π)` for `x ≥ 73.2` from RH; a weaker
unconditional `ψ(y) ≥ c y` suffices if we accept constant-factor losses.
**lean-done (elementary):** `massLower_le_mass`, with
`massLower q N = (⌊N/2⌋ log 2 − log(⌊N/2⌋+1))/2 − log q · log₂N`, from Mathlib's `Chebyshev.psi_ge`.
Non-units cost ≤ `log q · log₂N` (`sum_vonMangoldt_nonunit_le`).

## B. Pseudorandomness layer (finite, GRH-independent)

B1. Bias of a weighted measure from A5 + A6. **lean-done (conditional):**
`GRHPseudo.bias_primeMeasure_le`; unconditional form `GRHPseudo.Main.bias_primeMeasure` (pending
the GRH build).
B2. Bias ⇒ second eigenvalue of the weighted Cayley graph on `G_q`. **lean-done** (eigenvector
half): `charSum_eq_eigenvalue`. Completeness of characters as an eigenbasis is not yet stated.
B3. Bias ⇒ density bounds for cosets of subgroups and for arbitrary sets (Parseval).
Status: open.

## C. Candidate-specific obligations
To be filled after candidate selection (see `conjectures.md`, `novelty_assessment.md`).

## D. Sharp route (explicit formula + positivity), for T1(a)

Inputs: zeta-23-lean's `EF_lit_chi_L` (primitive χ, q > 1) and `EF_lit_zetaZeroConfig`, ported
to our pin (`lean/Zeta23/`). grh-miller's `Ankeny.lean` supplies the positivity and gamma-side
lemmas. GRH enters via `DirichletLZerosOnLine` (`LFunction_eq_zero_re`), RH via `riemannHypothesis`.

D1. *Twist.* For `k_y(u) = k(u − y)`: `paperFT k_y z = exp(i z y) · paperFT k z`. **lean-done** (`Sharp.paperFT_twist`).
D2. *Two-sided positivity.* For primitive χ mod q > 1, real f ∈ C_c², supp f ⊆ [−a, a],
    k = weilTest f f, y > 2a, under GRH:
    `|Σ_n Λ(n) χ(n) k(log n − y)/√n| ≤ Re literatureRHSchi(k) + |twisted gamma term|`.
    Proof: EF at k_y; the χ̄-leg vanishes since −log n − y < −2a; `|Σ m e^{iγy}|f̂|²| ≤ Σ m|f̂|²`
    = EF at k. **lean-done (conditional on zeros-on-line)** (`Sharp.norm_primeSide_twist_le`).
D3. *Gamma side.* `Re literatureRHSchi(k) ≤ k(0) log(q/π) + 2 Σ_{n ≤ e^{2a}} Λ(n)|k(log n)|/√n
    + G(f)`, with G explicit via `integral_normSq_paperFT_mul_le`. **lean-done** (`Sharp.GammaBounds`: twisted side ≤ I(5)/2π with the log q part killed by Fourier inversion; untwisted ≤ k(0)log(q/π) + I(1/2)/2π; ζ analogues).
D4. *Main term from RH.* `Σ_n Λ(n) k(log n − y)/√n ≥ e^{y/2} ∫ k(u)e^{u/2} du − (lower order)`,
    via `EF_lit` for ζ, the same positivity, and the pole term `paperFT k_y (−i/2)`. **lean-done (conditional on RH)** (`Sharp.primeSideZeta_twist_eq`).
D5. *Imprimitive reduction.* On n coprime to q, χ = χ* (primitive inducing character, conductor
    q* | q, q* > 1). **lean-done** (inside `Sharp.bias_sharp`, via `primitiveCharacter_apply_of_isCoprime`).
D6. *Assembly.* Bias of μ(n) ∝ Λ(n) k(log(n/x))/√n on units mod q, with the cosh test function
    `testFnN a` (smoothed cutoff, transition width 1/64). **lean-done (Layer 1)**: `Sharp.bias_sharp` proves bias ≤ `sharpNum/sharpDen`.
D7. *Layer 2.* **lean-done.**
  - `KernelBounds`: ‖k_a(u)‖ ≤ sinh a + a cosh a on |u| ≤ 2a. A = F₊F₋ ≥ (sinh a′ + a′)², B = 2F₊F₋ ≤ 2(sinh a + a)², with a′ = a − 1/64.
  - `ConstBounds`: I(B) ≤ C(a)(6 + Bπ) (J ≤ 6); SP ≤ 2K(2/e)(⌊e^{2a}⌋+1); U ≤ K e^{a−y/2} log q log₂M.
  - `Certificate`: `bias_closed`, giving bias ≤ numB/denB in closed form.
  - `Certificate64`: bias ≤ 1/2 for every q ≤ 2⁶⁴, with a = 1 and y = 2 log 150 (support n ≤ 166253), using only Mathlib's certified bounds on e, π and log 2.

D8. *Convolution-square kernel* (added 2026-11-27). **lean-done.**
  - `Majorant`: positivity for any K ∈ C_c² with ‖K̂(r)‖ = ‖f̂(r)‖² (majorant M = f ⋆ f̃): two-sided bound, ζ main term, twisted gamma sides; `paperFT_convSq` (K = f ⋆ f ⇒ K̂ = f̂²).
  - `GammaSharp`: I(B)/2π ≤ (log(4+R) + B)·M(0) + 4C²/(πR) when |r|‖f̂(r)‖ ≤ C.
  - `ConvKernel`: f_A = e^{t/2}S(64(t+A))S(−64t); 0 ≤ K_A ≤ A e^{u/2}, supp K_A ⊆ [−2A, 0]; |M_A(u)| ≤ e^{−|u|/2}, M_A(0) ≤ 1 − e^{−A}; F₊ ∈ [e^{−1/64} − e^{−A+1/64}, 1], F₋ ≤ A; ∫|f_A'| ≤ 3.
  - `ConvAssembly`: `Conv.bias_sharp`. `ConvCertificate`: `Conv.bias_closed`; certificate A = 9/4, R = 12, y = 2 log 220.
D9. *Props 14–15* (Cauchy–Schwarz optimality of e^{t/2} among conv squares; the barrier c ≥ 1). **informal-done**, numerically checked (`experiments/barrier_check.py`).
D10. *Window-4 kernel separation* (added 2026-11-27, branch `kernel-window4-formal`). Module `KernelSeparation/`.
  - (a) `Poly`: integer list polynomials, autocorrelation identity |a(w)|² = cosForm(acf a)(w) on |w| = 1; certificate check
    `certOK` and its soundness `certOK_sound` (D|P| ≤ |R|² from |R²|² − D²|P|² − |G|² coefficient-dominated). **lean-done.**
  - (b) `Triangle`: Λ̂(z) = (2 − e^{iz} − e^{−iz})/z² (`paperFT_tri`); Fourier inversion in the paper convention
    (`integral_paperFT_mul_cexp`, from Mathlib's `Continuous.fourierInv_fourier_eq`); ∫Λ̂(τ)e^{inτ}dτ = 2π[n = 0]. **lean-done.**
  - (c) `Kernel`: K̂ = hΛ̂(hz)e^{izu₀}P(e^{izh}) (`paperFT_pwl`); Lemma 16 second identity (`integral_pwl_mul_exp`); majorant bound
    ∫|K̂| ≤ 2π Σr²/D (`integral_norm_paperFT_pwl_le`). **lean-done.**
  - (d) Lemma 16 first identity (∫|K̂| = ∫₀^{2π}|P|, needs Σ_m Λ̂(θ + 2πm) = 1). **informal-done**; not needed by (e)–(f).
  - (e) `Data`, `Window4`: certificate (deg R = 100, deg G = 200, D = 100) checked by `decide +kernel` (~10 s); Prop 17(1) with
    constant 9/8 (`kernel4_separation`, `window4_kernel_beats_convSq`; formal bound ≈ 1.1238 before rounding). **lean-done.**
  - (f) `Majorant4`: Prop 18 instance, even PD majorant, supp ⊆ [−101/20, 101/20], M̂ ≥ |K̂| on ℝ (`kernel4_majorant`). **lean-done.**
  - (g) Prop 17(2) (smoothing, C^∞) and the constants 1.1082 / 1.1180 / 1.1482. **computer-assisted only.**
D11. *Dual lower bound for the window-4 constant* (added 2026-11-29, branch `grh-structure`; plan Phase 3B).
  - (a) *Duality lemma.* Let K be real, continuous, supported in [−2, 2], with K̂ ∈ L¹, and let μ be a finite real measure with
    μ = e^{u/2}du on (−2, 2). Then ∫K e^{u/2} = ∫K dμ = (1/2π)∫K̂(t) μ̂(−t) dt ≤ (1/2π)‖K̂‖₁ sup|μ̂|. Proof: Fourier inversion for K
    (continuous, K, K̂ ∈ L¹) holds at every point; K = 0 off (−2, 2) (K(±2) = 0 by continuity), so point masses at ±2 and any
    mass outside cost nothing; Fubini applies since |K̂| ⊗ |μ| is finite. So c(K) ≥ e/sup|μ̂| for every such K with ∫K e^{u/2} > 0,
    with no sign condition on K. **informal-done.**
  - (b) *Witness and sup bound.* μ = e^{u/2}1_{(−2,2)} + Σ g_j Λ_j + d₊δ₂ + d₋δ₋₂ (hats of half-width h' outside the window),
    coefficients from the LP, rounded to 10 decimals. sup|μ̂| bounded on all of ℝ by a second-order cell argument on [0, T₀]
    (|μ̂''| ≤ ∫u² d|μ|) and an explicit tail bound for t ≥ T₀ (`experiments/dual_certificate.py`, mpmath interval arithmetic).
    **computer-assisted:** sup|μ̂| ≤ 2.48903 with (h′, R) = (0.2, 20), so c(K) ≥ 1.0921 (paper Prop 19).
  - (c) Lean: (a) should follow from the `Triangle`/`Kernel` inversion lemmas; (b) needs a verified interval checker (cos/sin only
    at N points of the circle if the cells are organized by θ = t h' mod 2π). **open.**
