# Research log

## 2026-11-26 — session 1

**Environment.**
- Installed elan 4.4.0 and Lean v4.35.0 (`eb6cafb7`, matches the pin).
- Cloned grh-lean @ `72fead10` and started a `lake build` of `grh-compact` (log: `vendor/grh-compact-build.log`).
- Created `lean/` with a path dependency on the compact edition. All ten package revisions match the compact edition's manifest exactly.

**Audit.**
- The GRH interface states zero location only (`notes/grh_audit.md`; this directory was called `research/` before the restructure below).
- No explicit prime/character-sum bound ships with it.

**Literature.**
- See `literature_review.md`. Key findings:
  - JMV is the closest result and has non-explicit constants.
  - SLP squareness (Gaillard–Jindal) is already known under GRH.
  - grh-miller formalizes Bach's constant 2 (one-sided), on the 4.33 toolchain line.
  - zeta-23-lean has the Weil explicit formula (Lean v4.33.0-rc2 / Mathlib `51e6992e`; closure 120 modules / 43k lines).
  - rh-prime-error, schoenfeld-rh-lean and PNT+ `a4fb6989` are all on our exact pin and provide Borel–Carathéodory glue, Perron and contour shift.
- Possible overlap to resolve: rh-prime-error's README cites jonhanke/analytic-number-theory-lean as formalizing a GRH bound in arithmetic progressions. The repository returns 404 (private or removed), so this is **unverified**. It is relevant to the novelty of T1-formal, though not of T1(b). Alpöge's archive reportedly has `riemann_hypothesis_of_power_bound` (a smoothed converse), which bears on T2.

**Experiments.**
- `prime_bias.py`: for typical prime q ≤ 10⁶ primes are as good as random multisets.
- `adversarial_q.py`: on record least-QNR moduli the max over characters is still a generic character.
- `cosh_kernel_check.py`: the T1(a) bound holds in 36/36 cases with ratio 0.50–0.74. The check exposed an error in the small-prime term (it is ≈ e^a, not 2a), now corrected.

**Candidates.**
- See `conjectures.md`.
- Selected T1: an explicit two-sided spectral bound, plus optimality of the cosh kernel within the positivity method.
- First formal target: T1-formal via Borel–Carathéodory, on the pin.

**Lean, done (axioms: propext, Classical.choice, Quot.sound; no sorry):**
- `norm_LFunction_le_linear` (A1).
- `one_half_le_norm_LFunction` (A2).
- `norm_logDeriv_LFunction_le` (A3, conditional on `GRHHyp`).
- `inner_mul_inner_le` (rank-two inequality behind T1(b)).
- `charSum_eq_eigenvalue` and `bias_le_of_bounds`.

**Next.**
- A4 (vendor Schoenfeld's `perron_weighted_mu`), A5 (line shift to Re s = 1/2 + 1/log N), A6 (main term).
- Then the bias theorem and its unconditional form via `GRHPseudo.grh` once the GRH build finishes.
- T1(b) concrete L² instance and its equality case.
- Resolve the Hanke-repository overlap question.

## 2026-11-26 — session 1, continued

**Lean, done (axioms: propext, Classical.choice, Quot.sound):**
- Vendored Schoenfeld's Mathlib-only weighted Perron formula.
- `integral_vertical_eq`: a vertical line shift from Mathlib's rectangle theorem, self-contained.
- `norm_sum_vonMangoldt_char_le` (Theorem A), conditional on `GRHHyp`: (48e/π) log²N √N (π log(2+8q) + J), uniform in q and in χ ≠ 1.
- `massLower_le_mass`: elementary mass lower bound via `Chebyshev.psi_ge`, plus a non-unit prime-power bound.
- `bias_primeMeasure_le` (Theorem B, T1-formal), conditional.
- `MainTheorems/Conditional.lean` and `MainTheorems/Unconditional.lean`; the latter needs the GRH build.

**Finding.**
- The formal constants are poor: certifying bias 1/2 at q = 2⁶⁴ needs N ≈ 10¹⁶.
- The sharp T1(a) route would need about 8·10⁴. This motivates porting zeta-23-lean's explicit formula, or a sharper log-derivative argument, e.g. Hadamard three-circles in place of the 1/ε² loss.
- J = ∫ log(4+|t|)/(1+t²) ≈ 5.6262 (numerical); π(log 4 + 1/√2) ≈ 6.577 is an easy analytic upper bound, not yet formalized.

## 2026-11-26 — sharpening the constants

**Diagnosis.** The ≈10¹² loss in Theorem B came mostly from Borel–Carathéodory's 1/ε² (a log²N factor), which is intrinsic to the pointwise L'/L route. The fix is the explicit formula with positivity.

**Port.** zeta-23-lean's 120-module explicit-formula closure moved from Mathlib 51e6992e to 56a00585 with about 20 local fixes, across four rebuild rounds:
- the removed `linear_combination'` tactic file (vendored from old Mathlib);
- `fun_prop` and `Nat.floor` measurability;
- `field_simp` normal forms;
- `Finset.prod_le_prod` → `prod_le_prod₀` and `prod_le_one` → `prod_le_one₀`;
- `logDeriv_mul` / `logDeriv_prod` on pointwise lambdas (fold first);
- `positivity` behind `id`;
- `autoImplicit` for this library.

Every fix is marked `-- port (Mathlib 56a00585)`. A whole-environment axiom listing shows only Lean core axioms.

**New formal results.** All are conditional only on zeros-on-line and RH; axioms are the standard three.
- `Sharp.norm_primeSide_twist_le`: two-sided positivity.
- `Sharp.primeSideZeta_twist_eq`: main term from RH.
- `Sharp.GammaBounds`: explicit gamma sides, including a two-sided digamma bound.
- `Sharp.FiniteSums`.
- `Sharp.bias_sharp`.

**Result.** Certified support drops by about 10¹¹ (numerically evaluated constants). A closed-form Layer 2 is still to be formalized.

## 2026-11-26 — Layer 2: closed-form constants and a machine-checked certificate

- **Refactor.** Layer 1 now exports `sharp_charSum_mass` (numerator and mass bounds separately).
- **New modules.**
  - `Sharp/KernelBounds.lean`: grh-miller's decay lemma, vendored. The factorization A = F₊F₋ comes from `paperFT_weilTest` at ∓i/2, and loses only about 2% against the true A, versus 4.4× for a pointwise bound.
  - `Sharp/ConstBounds.lean`.
  - `Sharp/Certificate.lean`: `bias_closed`.
  - `Sharp/Certificate64.lean`: numerics from Mathlib's `exp_one_gt_d9`/`lt_d9`, `pi_gt_d6`/`lt_d6` and `log_two_lt_d9`.
- **Certificate numbers.** numB ≤ 236.6 and denB ≥ 555.8, so bias ≤ 0.4257.
- **Unconditional statements.** `GRHPseudo.Main.bias_sharp_closed` and `GRHPseudo.Main.bias_le_half_of_le_two_pow_64`, discharged by `LFunction_eq_zero_re` and `riemannHypothesis` from the compact edition.
- **Audit.** 23 audited theorems use the standard three axioms only; the environment has no axioms outside Lean core.

## 2026-11-27 — repository restructure
The repository `math` is now a research monorepo. This project moved from the repository root to
`research/grh-pseudorandomness/`, and its former notes directory `research/` was renamed `notes/`. The Lean build was
unaffected: after the move, `lake build --no-build` reported all theorem and certificate targets up to date.
Two Lean docstrings that referenced `research/proof_obligations.md` now say `notes/proof_obligations.md`.

## 2026-11-27 — correction: the cosh kernel is not optimal within the positivity method
- Numerics (`experiments/kernel_lp.py`, `barrier_check.py`) showed nonnegative non-even kernels beat c* ≈ 1.2236.
- Convolution squares K = f ⋆ f have |K̂| = (f ⋆ f̃)^, so the positivity step applies with majorant f ⋆ f̃: c(L) = 1/(1 − e^{−L/2}).
- Barrier: for K supported in (−∞, 0], ∫K e^{u/2} = (1/2π)∫K̂(t)(1/2 − it)/(1/2 + it) dt, so c ≥ 1; equality for |u|e^{u/2}, the weight Λ(n) log(x/n).
- Paper corrected (abstract, intro, results Prop 8/Cor 9, Section 6 rewritten with Props 12–13, limitations, complexity, Table 2), with a dated correction note in Section 6. README numbering fixed (it had Thm 5/Cor 6/Prop 7/Cor 8; the paper numbers them 6/7/8/9).

## 2026-11-27 — convolution-square kernel formalized
- New modules `Sharp/{Majorant,GammaSharp,ConvKernel,ConvAssembly,ConvCertificate}` (~1400 lines).
- Thm 10 (`Main.bias_convSq_closed`) and Cor 11 (`Main.bias_le_half_of_le_two_pow_64_convSq`): for all q ≤ 2⁶⁴, bias ≤ 1/2 with support n ≤ 48400 (was 166253). numB ≤ 65.7, denB ≥ 143.9.
- Key ingredient besides the kernel: the sharper gamma bound (Plancherel + tail split at R), `Ilog_div_le_sharp`.
- Numerics: exact closed form 65.64/145.26 = 0.452 at q = 2⁶⁴; exact bias of the new measure 0.037–0.055 for q ∈ {10007, …, 4000037} (`experiments/convsq_certificate_check.py`).
- Audit: 31 theorems standard axioms; env core only; leanchecker over all 32 project modules (see `verification/leanchecker.log`).

## 2026-11-27 — sign correction (PR #3 review)
- The barrier identity was stated with the multiplier (1/2 − it)/(1/2 + it), which is right for K̂(t) = ∫K e^{−itu} but not for the paper's convention K̂(t) = ∫K e^{itu}. Under the paper's convention the multiplier is (1/2 + it)/(1/2 − it), and the extremal has K̂(t) = (1/2 + it)^{−2}. Corrected in Section 6, the introduction and CLAUDE.md; the entry above is left as written. The inequality c ≥ 1 is unaffected. Rechecked numerically with the paper's convention.

## 2026-11-27 — corrections after an external review of main @ 162027b
The Lean results were unaffected (the reviewer's build, axiom audit and replay passed). Fixed on branch `grh-paper-fixes`:
1. **Prop 8 was false as stated**: the denominator ∫k e^{u/2} can be negative (f = sinh(t/2) on [−1,1] gives −5.708 ≥ 0.460).
   Now stated as ∫k e^{u/2} ≤ (a + sinh a)k(0); the ratio form only when the left side is positive (e.g. f ≥ 0, f ≠ 0). Checked numerically.
2. **Rank-two lemma, equality case**: false when α/‖α‖ = −β/‖β‖ (then equality iff f ⊥ α). Fixed; the paper now labels only the
   inequality formal (Lean proves only the inequality).
3. **Prop 14**: wrote K̂(i/2) for ∫K e^{u/2}; correct is K̂(−i/2) under the paper's convention (Lean had it right). Added f ∈ L¹ ∩ L², f ≢ 0.
4. **LP numerics** were called "exact" but used truncated quadrature with a separately reported, very loose tail bound (2.89 at a = 1).
   `kernel_lp.py` now reports a truncated ratio (T = 4000) plus a TV(K′)/t² tail bound (≤ 0.0002); quadrature error unbounded.
   The paper labels the LP row exploratory and uncertified (values 1.104, 1.047, 1.025, 1.006, 1.001).
5. **Sampler** (§8): a q-independent table can return non-units. Now: a q-filtered renormalized table, or unfiltered sampling with
   rejection or a bounded number of attempts (explicit failure term 2π_q^r), plus an error budget η/(1 − η) for numerically computed weights.
6. **Cor 9 (achievability)**: the proof assumed X/log²q → ∞ but the conclusion used X ≍ log²q/ε². Restated (X ≥ (1+δ)log²q/ε²,
   q ≥ q₀(δ), uniform in ε ∈ (0,1]) with a proof covering that regime; the kernel is fixed in terms of δ only.
7. **Abstract, JMV**: attributed normalized eigenvalues O(x^{−1/2} log(qx)); JMV's Thm 1.1 is unnormalized O(x^{1/2} log(qx)) with
   degree ≈ 2 li(x), i.e. normalized O(x^{−1/2} log x log(qx)).
Also: cite the corrected LLS Lemma 6.1 (v3 + corrigendum, new bib entry `llscorr2017`) and LLS §6.1's limitation remark; mention LLS's
Γ(s + 1/2) kernel. Novelty framing narrowed (see `novelty_assessment.md`).
- Follow-up (PR #5 review): the TV(K′) tail bound omitted the slope jumps at the two end nodes (an underestimate by up to 2×).
  Fixed; the tail bounds are now ≤ 0.0004 (the "≤ 0.0002" above was too small); the truncated ratios are unchanged. The q-oblivious
  sampler paragraph now separates the ideal sampler from the finite-bit one and propagates the table error τ through conditioning,
  TV ≤ 3τ/(2(1 − π_q − τ)), and through the failure probability, π_q + τ per attempt.

## 2026-11-27 — second external review (main @ 9a9ae8a): a certified separation, and five more fixes
**New result (computer-assisted).** The reviewer observed that for piecewise-linear K on an equally spaced grid, periodizing
sinc² gives (1/2π)∫|K̂| = mean of |P(θ)| over [0, 2π) exactly (no tail), and supplied an integer-interval certificate that the
rounded a = 1 LP kernel has c(K) < 1.137621 < 1/(1 − e^{−2}) = 1.15652 (convolution-square optimum, window 4). Checked here:
read the script (pure integer/rational intervals; Lipschitz quadrature error πD/(2N) with midpoint cells; mass lower bound;
factor e for the top of the support) and re-ran it (reproduced). Wrote an independent certificate
(`experiments/kernel_certificate.py`, mpmath intervals, different rounding, N = 2¹⁸): **c(K) ≤ 1.10814**. Paper: Lemma
(periodization) and Prop (separation), labelled computer-assisted. Open: smoothing to C², zero-counting route, Lean check,
priority check.
**Fixes.** (1) limitations conflated cutoff with cardinality: now distinguishes cutoff / cardinality / seed length, and the
least-prime implication is phrased via the cutoff. (2) the seed-length "lower bound for any ε-biased set" had no ε range and was
miscited; removed, replaced by the Alon–Roichman upper bound for comparison. (3) the walk is not reversible in general; operator
norm via normality, and the cited Chernoff/hitting bounds applied to μ_sym = (μ + μ∘inv)/2. (4) exact uniform start cannot use a
fixed number of fair bits; now rejection (expected cost) or r attempts with explicit TV error. (5) Cor 9 converse: now an exact,
non-asymptotic inequality Num/Den ≥ log(q/π)/√X for every kernel with a PD majorant, restricted to bounds of the shape of Thms 4/10.
**Prior work.** Basu–Kothari–Meka–Tudose, arXiv:2607.08261 (v2), Thm 1.5: O(ε⁻² log|G|)-generator ε-sparsifiers of weighted abelian
Cayley graphs, randomized poly(|G|, ε⁻¹). Cited in related work: small cardinality alone is not distinctive.

## 2026-11-27 — closing the Prop 17 caveats (PR #7)
- **Priority check.** Read CMQR (arXiv:2404.08380 v2) EP1/EP2 and Thm 4: their A = ∞ problem allows sign-changing F̂ with no fixed
  window (Thm 4(i): C_c^∞ suffices, window not fixed); no nonnegative fixed-window version. Read BCOS (Brevig–Chirre–Ortega-Cerdà–
  Seip, J. Anal. Math. 153 (2024)) §9.2: point evaluation at iy in PW^p, posed following Korevaar; they prove the y → ∞ limit with
  the same H¹ bound and extremal (y − iz)^{−2}. Change of variables: without K ≥ 0, inf c(K) on a window L equals
  (2π)²/(L e^{L/4}) / C₁(π/L), C₁(y) = sup |h(iy)|/‖h‖₁ over PW¹. So Prop 15 is in BCOS §9.2 (now credited) and Prop 17 is an
  off-axis, nonnegative-spectrum instance of the Hörmander–Bernhardsson phenomenon (L¹ point evaluation not attained by squares).
  Modest; no statement of this instance found in CMQR, BCOS, LLS.
- **Smoothing (done).** K_ε = K * φ, φ ≥ 0 on [−ε, 0] (2026-11-28: take φ = ψ*ψ, see the third-review entry): c(K_ε) ≤ e^{ε/2} c(K), same top (cf. CMQR §2.2). LP on window 4 − 1/64
  certified c ≤ 1.10921; after smoothing, a C^∞ kernel on window exactly 4 has c ≤ 1.11791 < 1.15652.
- **Zero counting (avoided).** Positivity needs only a PD compactly supported M with M̂ ≥ |K̂|. With the same grid step, this is
  Q ≥ |P| on the circle for a cosine polynomial Q, and M(0) = q₀ → mean|P| (Fejér). Exploratory LP (`majorant_lp.py`): c_major =
  1.163, 1.110, 1.104, 1.104 for supp M ⊆ [−4, 4], [−8, 8], [−16, 16], [−32, 32]. Certified instance (n = 160, supp M ⊆ [−8.02, 8.02],
  2.5% slack, N = 2¹⁹, after smoothing): c ≤ 1.1482 < 1.1565. No zero counting needed; the payoff for the explicit certificate is at
  most ~9% in cutoff (1.162 → ~1.11) before the wider majorant's lower-order terms.
- **Lean (not done; assessed).** 2^18–2^19 interval evaluations are infeasible in the kernel without native_decide. Route: an exact
  algebraic certificate (cosine polynomial R ≥ |P| with a rational SOS/Fejér–Riesz certificate for R² − |P|²) plus a formal
  periodization lemma (needs Σ_m sinc²((θ + 2πm)/2) = 1). Proposed as a separate task.

## 2026-11-27 — window-4 separation made formal (branch `kernel-window4-formal`, stacked on `grh-review-2`)
- **Route.** Instead of formalizing the periodization identity and a 2¹⁸-point quadrature, bound ∫|K̂| from above by a majorant:
  with D|P| ≤ |R|² on the circle, |K̂(t)| = hΛ̂(th)|P| ≤ (h/D)Λ̂(th)|R(e^{ith})|² = M̂(t), and (1/2π)∫M̂ = M(0) = Σr²/D by Fourier
  inversion for Λ at the integers (Mathlib's inversion theorem). This needs no Mittag-Leffler identity and gives Prop 18's
  instance for free.
- **Certificate** (`experiments/kernel_sos_certificate.py`). LP majorant Q of degree 100 (+0.2% on q₀), spectral factor R (cepstral,
  FFT), rounded at scale σ = 10 (D = σ² = 100); T = |R²|² − D²|P|² computed exactly; spectral factor G of T − δ, rounded; residual
  E = T − |G|² coefficient-dominated (E₀ ≥ 2Σ|E_m|). Sizes: R 101 four-digit integers, G 201 eight-digit integers.
- **Cost.** `decide +kernel` evaluates the check (≈ 5·10⁴ big-integer multiply-adds over lists) in about 10 s; a wrong D (1000) is
  rejected. No `native_decide`.
- **Result (formal).** `window4_kernel_beats_convSq`: the a = 1 LP kernel (same 79 integers as `kernel_certificate.py`) has
  e·(1/2π)∫|K̂| ≤ (9/8)∫K e^{u/2}; 9/8 < 1/(1 − e^{−2}) ⟺ e² < 9. Formal numerics give ≈ 1.1238 (1% above the degree-160 LP value;
  the informal 1.1082 is sharper). `kernel4_majorant`: even PD majorant with supp ⊆ [−5.05, 5.05], M̂ ≥ |K̂| on ℝ.
- **Not done.** Lemma 16's first identity (needs Σ_m sinc²((θ + 2πm)/2) = 1; Mathlib has the cot series only on the upper half-plane
  via `iteratedDerivWithin_cot_pi_mul_eq_mul_tsum_div_pow`); Prop 17(2) smoothing; the sharper constants. None is needed for the
  formal statements.

## 2026-11-28 — third external review (branch `grh-review-3`)
Reviewer reproduced the integer certificate (dominance margin 639,677,819,475; c ≤ 1.123755024 < 9/8). Corrections:
- **Paley–Wiener scaling (wrong; corrected).** Centring the window and h(z) = K̂(−2πz/L) give ‖h‖₁ = (L/2π)‖K̂‖₁, h(iy) = K̂(−i/2) at
  y = L/(4π), so C_free(L) = e^{L/4}/(L·E(L/(4π))), E(y) = sup |h(iy)|/‖h‖₁ over PW¹ (type π). Earlier text: prefactor
  (2π)²/(L e^{L/4}) and y = π/L, so window 4 ↔ y = π/4. Now window 4 ↔ y = 1/π, large windows ↔ y → ∞. Check: for squares g² with
  g ∈ PW² of type π/2, |g(iy)|² ≤ sinh(πy)/(2πy)·‖g‖₂², giving e^{L/4}/(2 sinh(L/4)) = 1/(1 − e^{−L/2}) (Prop 14); at y = 0 squares give
  1/2 vs E(0) = 0.54092… (Hörmander–Bernhardsson). Verified by hand.
- **Paired smoothing (factor 2; corrected).** (K*φ*φ, M*φ*φ̃) with supp φ ⊆ [−ε, 0] enlarges the window by 2ε and loses e^{ε}; the
  script accounts ε and e^{ε/2}. Fix: φ = ψ*ψ, ψ of width ε/2; pair (K*ψ*ψ, M*ψ*ψ̃). Same smoothed kernel as Prop 17(2); certified
  numbers (1.1180, 1.1482) unchanged. Majorant support after smoothing ⊆ [−8.03, 8.03].
- **Prop 18 scope (overstated; narrowed).** The proof covers equally spaced triangle bases and their smoothings only, not every
  admissible K.
- **Exact support length.** Now ψ > 0 exactly on (−ε/2, 0) and the witness's end nodes are positive, so supp K_ε has length exactly 4.
- **Sampler.** μ_sym walk uses t(s+1) bits; q = 1 handled separately; assume τ < 1 − π_q; π_q (actual) vs its bound U_q/Den.
- **Exploratory (`experiments/signed_vs_nonneg_lp.py`, periodized objective, polygonal lower model with 24 directions on 1024 angles,
  uncertified).** Allowing signed node values does not change the LP optimum at windows 2, 3, 4, 6, 8 (c = 1.4736, 1.2088, 1.0966,
  1.0213, 1.0027); the signed optimum has no negative nodes. Suggests C_+(L) = C_free(L), i.e. K ≥ 0 is inactive. Not a proof.

## 2026-11-28 — structural plan, Phase 0–1 (branch `grh-structure`)
- **Phase 0.** BCOS §9.2 (full) gives only the first-order limit of off-axis evaluation; no dual, no sign information. BORS §7:
  φ̂ = Σ c_n(1 − ξ²)^n, sign not stated. Reformulation: C_free(L) = 1/(2K_1(y)(1 − e^{−L/2})), y = L/(4π), K_1(y) Korevaar's
  constant (BCOS (9.1)); squares ↔ K = 1/2. Prop 17 (formal) ⇒ K_1(1/π) > 0.514.
- **Majorant cost (`experiments/majorant_cost.py`, uncertified).** For the a = 1 LP witness, P has ~6 roots within 0.01 of the unit
  circle (min|P|/max|P| = 2.5e-4). Relative excess δ = q₀/mean|P| − 1 against degree n (S = (n+1)/20): 1.09 (20), 0.29 (40),
  0.053 (80), 0.0155 (100), 0.0056 (160), 0.0029 (200), 0.0012 (240), 3.5e-4 (320), 1.3e-4 (400). Local log-log slope ≈ 3.3–4.5
  between n = 80 and 400: roughly δ ∝ n^{−4} in this range — neither the 1/n kink rate nor a clean exponential. δ < 0.1% needs
  S ≈ 12. The zero-floor variant (|P| ≥ η with phases fixed at the optimum) is infeasible already at η = 0.01.
- **Refined primal (`experiments/primal_dual_lp.py`, cutting planes, G = 4096, h = L/80).** L = 4: C_+ ≤ 1.10340 (gridded
  objective; LP lower bound 1.103403). **Dual** (W = e^{u/2} on the window + piecewise-linear extension on R = 3L each side +
  point masses at ±L/2; t ∈ [0, 150]; heuristic): L = 4 lower bound 1.09564 (checked on a 8× finer grid to 4T). Without the
  point masses it was 1.0701. So C_free(4) ∈ [1.0956, 1.1034] (heuristic lower end).
- **Full sweep (2026-11-29, `experiments/out/primal_dual_lp.tsv`; uncertified).** Columns: C_+ primal / signed primal / dual
  (checked):
  L = 2: 1.477528 / 1.477528 / 1.2584 (dual fails the off-grid check: grid value 1.4606);
  L = 3: 1.214456 / 1.214456 / 1.19950;   L = 4: 1.103403 / 1.103403 / 1.09522;
  L = 5: 1.050729 / 1.050729 / 1.044208;  L = 6: 1.024783 / 1.024783 / 1.018343;
  L = 8: 1.005757 / 1.005758 / 0.99863;   L = 10: 1.001478 / 1.001478 / 0.99329.
  At L ≥ 8 the dual is below 1 (Prop 15), so it carries no information there: the extension W needs more room or a finer h'.
  **C_+ = C_free?** The signed optimum equals the nonnegative one to 6–7 digits at every L, and its smallest node is positive
  (min k/max|k| = 0.043 … 0.010, decreasing with L). The primal–dual gap is 0.6–0.8% for L = 3–6. Evidence, not proof.
  **Rate.** log(C_+ − 1) has local slopes −0.80, −0.73, −0.71, −0.72, −0.73, −0.68 (L = 2→3 … 8→10). A linear fit on L ≥ 3 gives
  C_+(L) − 1 ≈ 1.8·e^{−0.713 L}. Adding a log L term gives slope −0.68, with power L^{−0.18} (not identifiable from this data).
  Neither e^{−L/2} (squares) nor e^{−L} fits. The decay is between them, near e^{−0.7L} ≈ 2^{−L}. The last slope may be affected
  by discretization (h = L/80 = 0.125 at L = 10). Korevaar: 2K_1(y) ≥ C_sq/C_+ = 1.071, 1.060, 1.048, 1.037, 1.027, 1.013, 1.005
  at y = 0.159 … 0.796. This is decreasing in y, consistent with BCOS's speculation that K_1 decreases, and > 1/2 throughout.
- **Cutoff model (side session, branch `claude/sleepy-hawking-748d54`, commit d4dfa50; `experiments/pd_majorant_cutoff.py`).**
  Reproduces 48400 (Cor 11). For q ≤ 2⁶⁴ at bias 1/2, with conv-square kernels: 41592 → 35922 (exact SP) → 33854 (TV(M′)) → 24526
  (window non-unit count) → 21492 (all). The best LP kernel with its PD majorant gives 20834. So the kernel gain is 3–6%, below the
  10% gate; the bookkeeping refinements give ≈ 2×.

## 2026-11-29 — Phase 3B: computer-assisted dual lower bound at L = 4 (user chose "certified C_free(4) interval")
- **Duality lemma (informal-done, D11(a)).** For real continuous K supported in [−2, 2] with K̂ ∈ L¹, and any finite real measure μ
  equal to e^{u/2}du on (−2, 2): ∫K e^{u/2} ≤ (1/2π)‖K̂‖₁ sup|μ̂|. No sign condition on K.
- **Witness search.** Range R matters more than step h′. Grid-LP lower bounds: (h′, R) = (0.2, 4) 1.0659; (0.4, 6) 1.0820;
  (0.2, 6) 1.0877; (0.1, 6) 1.0894; (0.2, 12) 1.0914; earlier (0.05, 12) 1.0952. The point masses at ±2 are large
  (d₊ ≈ −2.27, d₋ ≈ −0.20, |d₊| + |d₋| ≈ 2.47, against sup ≈ 2.49), so the tail bound needs T₀ ≈ 200–400.
- **Certificates (`experiments/dual_certificate.py`, mpmath interval arithmetic, second-order cells plus an explicit tail;
  table `experiments/out/dual_certificate.tsv`).** (h′, R) = (0.2, 6): 1.08699; (0.2, 12): 1.09076; (0.25, 16): 1.09051;
  (0.2, 20): **1.09211** (10⁵ cells on [0, 400], sup|μ̂| ≤ 2.48903, tail bound 2.4666). The witnesses are stored in
  `experiments/out/dual_witness_L4_*.tsv`, and the script re-certifies a stored witness.
- **Result (computer-assisted):** C_free(4) ≥ 1.0921, so C_free(4), C_+(4) ∈ [1.0921, 1.1082] (computer-assisted) ⊂ [1.0921, 9/8]
  (upper end formal). Equivalently 0.6132 ≤ E(1/π) ≤ 0.6223. Paper: Prop 19 (`prop:dual`) in `optimality.tex`; limitations updated.
- **Lean route (not started; D11(c)).** The duality lemma should reuse the `Triangle`/`Kernel` inversion lemmas. The sup bound needs a
  verified interval checker. Organize the cells by θ = t h′ mod 2π, so cos/sin are needed only at the ~5·10³ points of the circle. Per cell,
  μ̂ = ω^{10}(d₊ + e/z) + ω^{−10}(d₋ − e^{−1}/z) + |1 − ω|²/(h′t²)·G(ω), which is polynomial in ω = e^{ith′} and rational in t. Estimate:
  ~10⁶ kernel big-integer operations (several minutes of `decide +kernel`), plus soundness proofs for rounded rational intervals.
  A multi-session project.

## 2026-11-29 — fourth external review (on `931d287`, branch `grh-review-4`)
No fatal error found in Prop 19. Reported by the reviewer, not re-checked by me: an independent replay of the stored decimal witness
in integer interval arithmetic with rational inputs and Taylor remainders gives sup|μ̂| < 2.488920, i.e. C_free(4) > 1.09215. That is
consistent with our 2.48903 / 1.0921. Fixes:
- **Exact certificate inputs (corrected).** `dual_certificate.py` converted decimal parameters and coefficients through binary floats,
  so it certified a slightly different witness from the stored decimal one, and its float printing could round a bound the wrong way.
  Now every input is a decimal string turned into an enclosing interval, cell centres and the tail start are enclosures of the exact
  rationals (cell count from `Fraction`), output is rounded outward, and a rational threshold is asserted. The paper's constant 1.0921
  was never in doubt: the margins are far larger than the float effects.
- **Labels (corrected).** The sweep's "dual lower (checked)" values are heuristic: neither the gaps between check points nor the tail
  beyond 4T are controlled. Renamed to "heuristic dual"; "primal LP lower" renamed to "discretized LP lower", since it bounds only the
  gridded problem.
- **Rate fit (overstated; narrowed).** C_+(L) − 1 ≈ 1.8 e^{−0.71L} is a finite-range fit at fixed h = L/80 with uncertified quadrature,
  not an asymptotic claim. `limitations.tex` reworded. To do before any conjecture: vary h, the frequency grid and the precision
  independently.
- **Sweep cache (fixed).** Records were keyed only by (kind, L). New records are JSON with the full job configuration and a source hash,
  and are reused only when both match. The 21 existing records carry no configuration; they are reused only with `--accept-legacy`, and
  the regenerated `primal_dual_lp.tsv` says so.
- Research directions from the review are in `notes/directions.md` (optimizer characterization, convergence of the hierarchy, K_1
  monotonicity, formalizing the duality lemma first).

## 2026-11-30 — cutoff model: non-unit term in the LP objective (Codex review on PR #16)
- **Corrected.** `lp_pair` minimised the bound without the non-unit term U = e^{−y/2}·count·sup K e^{−u/2}, which depends on the
  kernel; `min_y` then added U back. U is now charged at a trial cutoff through an epigraph variable for sup K e^{−u/2}, with an outer
  iteration on y (`lp_pair_iter`). The earlier entry above ("kernel gain 3–6%, below the 10% gate") is superseded.
- **New numbers (q ≤ 2⁶⁴, bias 1/2, h/2 refinement).** Lean non-unit count: +P_M rung 28440 (was 30630; conv squares 32240), exact gamma
  26240 (was 28360; conv squares 30060), i.e. ≈ 12–13% below conv squares. Window count: 22600 and 20620 (conv squares 23530, 21490),
  ≈ 4%. q ≤ 2¹⁰²⁴: 2.629e6 vs 2.731e6 (Lean, ≈ 4%), 2.370e6 vs 2.378e6 (window, ≈ 0.3%).
- **Decision-gate consequence.** The 10% gate for Phase 3C is passed only with the Lean-style non-unit count. Formalizing the window
  count (a pure bookkeeping change) gives most of the improvement for conv squares and leaves a ≈ 4% kernel gain.

## 2026-11-30 — fifth external review (on `64df78e`, branch `grh-review-5`)
The reviewer reports no new fatal proof or certificate error. Their checks, as reported and not re-checked by me: the Lean build, 42
audited declarations with standard axioms only, the Comparator definitions and solution compile (Comparator itself not run), an
independent exact replay of the dual witness (> 1.0921), the committed PDF matches a source rebuild, and the cutoff model
reproduces the certificate formula. Corrections (all wording and labelling):
- **Table 2 (overstated; corrected).** The caption called every row a sufficient support, but the last two rows are leading terms
  only. They are now a separate block, "asymptotic benchmarks, not sufficient cutoffs", and the caption says row six is quadrature
  (uncertified).
- **"A fixed measure" (ambiguous; corrected).** The base weights are fixed. The probability measure depends on q through the
  restriction to integers coprime to q and the normalization. Fixed in the abstract, §1 and the README (Cor 7, Cor 11).
- **Barrier scope (overstated; narrowed).** limitations.tex said "every prime-supported construction analysed through the explicit
  formula". Now it covers only the kernel-based absolute-value estimates studied here (c ≥ 1, Prop 15 / Cor 9), and says explicitly
  that this is a limitation of those estimates, not a lower bound on actual bias.
- **Verification labels (overstated; corrected).** The verification table's "all of Section 4" now reads "every result of §4 marked
  formal". The README status no longer says "all results below are proved in Lean"; informal and computer-assisted rows are named.
- **Reviewer's verdict:** fit to post as a preprint for specialist feedback after these corrections. Before journal submission: an
  expert review of the informal extremal arguments, and a Linux Comparator run.

## 2026-11-30 — sixth external review (on `b78876e`, branch `grh-review-6`)
The reviewer considers the paper ready for a public preprint and found no publication-blocking error. All four fifth-review concerns
are resolved. Their checks, as reported and not re-checked by me: the Lean build including `ComparatorCheck.Solution`; 42 declarations
with standard axioms only; an exact replay of the dual witness (> 1.0921); a paper rebuild identical in text to the committed PDF;
and visual inspection of the abstract, Table 2 and the verification pages. Comparator is still unrun (needs Linux). Editorial fixes:
- Introduction: the formal/informal note covered items 1–4 of a five-item list. Item 5 is now included (formal for 9/8 and one
  majorant; computer-assisted for the sharper constants and the dual bound).
- `paper/README.md`: "15 pages" corrected to 27.
Recommendation: preserve a versioned release of the paper and code, then circulate the preprint.
