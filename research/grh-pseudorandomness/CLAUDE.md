# CLAUDE.md — grh-pseudorandomness

Project state and working notes. The general process is in `../../CLAUDE.md`. **Update this file
whenever results, statements, commands, status or open tasks change.** Last updated: 2026-11-30
(PR #20 merged; preprint release `grh-pseudorandomness-v1.0` tagged at `4827ffb`, GitHub release with the 27-page PDF).

## What this project is
Explicit, formally verified bias bounds (equivalently, second-eigenvalue bounds) for prime Cayley graphs
on `(ℤ/qℤ)^×`, made unconditional by the Lean proof of GRH for Dirichlet L-functions. Results and layout
are in `README.md`; the paper is in `paper/main.pdf`.

## Pins and dependency
- Lean v4.35.0 (`eb6cafb7`), Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- GRH proof: `github.com/lsernau/grh-lean` @ `72fead102f663d5c7a407964a13dc0cf9d977207`, compact edition,
  at `vendor/grh-lean/grh-compact`. It is a path dependency in `lean/lakefile.toml`, fetched by
  `verification/fetch_deps.sh`. Its build takes about 1 h 46 min. Note: `vendor/ext/` holds reference
  clones (zeta-23-lean, grh-miller) and is not a build dependency.
- GRH enters **only** through two declarations:
  - `GRHPseudo.grh := LFunction_ne_zero_of_half_lt_re` (in `GRH/Discharge.lean`);
  - `GRHPseudo.Main.zerosOnLine := LFunction_eq_zero_re`, used with `riemannHypothesis`.
- The dependency proves zero location only. It is not GRH for Hecke L-functions, so the JMV class-group
  expanders stay conditional.

## Module map (`lean/`)
| Module | Role |
|---|---|
| `GRHPseudo/GRH/{Interface,Discharge}` | hypothesis `GRHHyp`; discharge |
| `AnalyticNumberTheory/{LGrowth,LogDerivBound,LogDerivGRH,Contour,PrimeCharSum}` | Borel–Carathéodory route; paper Thm 2 |
| `AnalyticNumberTheory/Sharp/{Twist,TwoSided,MainTerm,GammaBounds,FiniteSums,Assembly}` | explicit formula and positivity; Thm 4 (`bias_sharp`, `sharp_charSum_mass`) |
| `AnalyticNumberTheory/Sharp/{KernelBounds,ConstBounds,Certificate}` | closed form; Thm 6 (`bias_closed`) |
| `AnalyticNumberTheory/Sharp/Certificate64` | Cor 7, q ≤ 2⁶⁴ (`a = 1`, `y150 = 2 log 150`) |
| `AnalyticNumberTheory/Sharp/{Majorant,GammaSharp}` | positivity for any K with ‖K̂‖ = ‖f̂‖² (majorant f ⋆ f̃); sharper gamma bound `Ilog_div_le_sharp` |
| `AnalyticNumberTheory/Sharp/{ConvKernel,ConvAssembly,ConvCertificate}` (namespace `Sharp.Conv`) | conv-square kernel K_A = f_A ⋆ f_A; Thm 10 (`bias_closed`), Cor 11 (`A = 9/4`, `R = 12`, `y220 = 2 log 220`) |
| `Pseudorandomness/{Bias,RankTwo,PrimeMeasure}` | bias, eigenvalue identity, rank-two lemma, Cor 3 |
| `MainTheorems/{Conditional,Unconditional}` | headline statements |
| `KernelSeparation/{Poly,Triangle,Kernel,Data,Window4,Majorant4}` | window-4 separation: integer SOS certificate (`certOK`, `decide +kernel`), Λ̂ and inversion, Lemma 16(2), Prop 17(1) with 9/8 (`window4_kernel_beats_convSq`), Prop 18 instance (`kernel4_majorant`) |
| `Vendor/{Schoenfeld,GRHMiller}` | adapted code (see `ATTRIBUTION.md`) |
| `Zeta23/` (lean_lib) | Weil explicit formula, 120 modules ported from Mathlib `51e6992e` (`Zeta23/MODULES.txt`) plus the vendored tactic file `FromPNTPlus/Tactic/LinearCombinationPrime` (not in `MODULES.txt`); diff in `verification/zeta23-port.diff` |
| `ComparatorCheck/{Defs,Challenge,Solution}` (lean_lib, not default) | Mathlib-only restatement of Cor 7 / Cor 11 (`GRHChallenge.cor7`, `cor11`) for Comparator; `Challenge` has the two intended `sorry`s |

## Commands (from this directory)
```sh
export PATH=$HOME/.elan/bin:/Library/TeX/texbin:$PATH
(cd lean && lake build GRHPseudo GRHPseudo.MainTheorems.Unconditional)
(cd lean && lake build --no-build GRHPseudo.MainTheorems.Unconditional)   # staleness check
(cd lean && lake env lean ../verification/Axioms.lean > ../verification/axioms.log)
(cd lean && lake env lean ../verification/EnvAxioms.lean > ../verification/env-axioms.log)
(cd lean && sh ../verification/run_leanchecker.sh)   # 38 project + Zeta23 modules, ~1.5 h; run in background
(cd paper && pdflatex main && bibtex main && pdflatex main && pdflatex main)
../../.venv/bin/python experiments/closed_form_params.py
```
Replaying the `Zeta23` modules takes about an hour (run it in the background); rerun it only after touching `Zeta23/`. The script
loops over `MODULES.txt` and then replays the vendored `Zeta23.FromPNTPlus.Tactic.LinearCombinationPrime`, which is not listed there.
A fresh worktree has no `vendor/` or `lean/.lake/`: symlink `vendor` and `lean/.lake/packages` to the main checkout and copy
`lean/.lake/build` with `cp -Rc` (APFS clone); everything is then up to date without rebuilding GRH.
**Comparator** (`lake comparator`, bundled with Lean v4.35.0 together with `leanexport`, `lean4lean`, `nanoda_bin`) needs `bwrap`
(Linux namespaces), so it cannot run on this Mac; do not use `--inadvisably-no-sandbox` (refused by the permission check). Config:
`verification/comparator.json`; how to run it on Linux is in `verification/README.md`.

## Invariants to keep in sync
- **Paper ↔ Lean.** `paper/sections/results.tex` restates `sampleSpace`, `wt`, `cutoff`, `sharpNum`/`sharpDen`,
  `numB`/`denB`, `UB`, `Kc`, `Cc` and `y150`, and for the conv-square kernel `Conv.F`, `Conv.K`, `Conv.wt`,
  `Conv.sampleSpace`, `Conv.G`, `Conv.UB`, `Conv.numB`/`denB`, `y220` (Cor 11: numB ≤ 65.7, denB ≥ 143.9,
  bias ≤ 0.4566, support n ≤ 48400). After changing any of these, recheck the statement, the
  numbers in Cor 7 (numB ≤ 236.6, denB ≥ 555.8, bias ≤ 0.4257, support n ≤ 166253) and Table 2 in
  `experiments.tex`.
- **Numbering.** Paper numbering (Thm 2, Cor 3, Thm 4, Thm 6, Cor 7, Prop 8, Cor 9, Thm 10, Cor 11, Props 14–15, Lemma 16, Props 17–19; a remark takes number 5) is used in `README.md`. Corrected 2026-11-27: earlier docs said Thm 5/Cor 6/Prop 7/Cor 8.
  Update both if the numbering changes.
- **Audit list.** Every new headline theorem gets a `#print axioms` line in `verification/Axioms.lean`.
  Record the counts in `verification/README.md` (currently: 42 theorems, 38 project modules replayed,
  121 Zeta23 modules replayed (120 + the vendored tactic file), 2026-11-28). If a headline statement changes, update
  `ComparatorCheck/{Defs,Challenge,Solution}.lean` too.
- **Experiments.** `experiments/closed_form_params.py` mirrors `numB`/`denB` exactly, and
  `experiments/convsq_formal_params.py` / `convsq_certificate_check.py` mirror `Conv.numB`/`denB`; change them together.

## Facts that are easy to get wrong
- **Optimal constant (corrected 2026-11-27, paper fixed).** c* = 2/a*² ≈ 1.2236 is the optimum only among
  *positive-definite* kernels (the cosh kernel). Convolution squares f ⋆ f use the same positivity step and give
  c(L) = 1/(1 − e^{−L/2}) → 1 (Prop 14). c ≥ 1 holds for every kernel (Prop 15, via the identity
  ∫K e^{u/2} = (1/2π)∫K̂(t)(1/2 + it)/(1/2 − it) dt for supp K ⊆ (−∞, 0], with K̂(t) = ∫K e^{itu}); equality for |u|e^{u/2}, i.e. the
  classical weight Λ(n) log(x/n). Novelty of Prop 15: none claimed.
- **Small-prime term.** It is SP(a) ≈ e^a·k(0), not 2a·k(0).
- **Scope of kernel optimality.** Prop 8 holds among positive-definite kernels (k̂ ≥ 0) only.
- **Prior art.** LLS 2015, Lemma 6.1 already gives the leading term of Thm 4 asymptotically, per
  character, with a 1 + o(1) factor. Our claim is fully explicit constants plus the certificate and the
  formalization. Ernvall-Hytönen–Palojärvi 2022 give explicit, q-uniform ψ(x;q,a) bounds; a bias bound
  follows from theirs only with weak constants. Gaillard–Jindal (SLP squareness) is known under GRH, not ours.
- **Non-positive-definite kernels (exploratory, uncertified, `experiments/kernel_lp.py`).** LP solutions give
  c ≈ 1.104, 1.047, 1.025, 1.006, 1.001 at a = 1, a*, 1.5, 2, 3 (truncated quadrature at T = 4000 plus a TV(K′) tail bound
  ≤ 0.0004, end-node slope jumps included; quadrature error unbounded). Never call these "exact" or certified. For a < 1 the discretization is unreliable.
- **Certified separation (computer-assisted, 2026-11-27).** At window length 4 a nonnegative piecewise-linear kernel has
  c ≤ 1.10814 < 1/(1 − e^{−2}) (`experiments/kernel_certificate.py`, mpmath intervals; reviewer's integer certificate gives
  < 1.1377). Key tool: periodization, (1/2π)∫|K̂| = mean |P| exactly for triangle bases. Smoothed: C^∞ kernel on window
  exactly 4 with c ≤ 1.1180 (Prop 17(2)). Majorant route (Prop 18): positivity with a PD majorant M, M̂ ≥ |K̂|, ⇔ Q ≥ |P| on the
  circle; certified c ≤ 1.1482 with supp M ⊆ [−8.02, 8.02], so **no zero counting is needed** (Prop 18 proved only for equally spaced triangle bases and their smoothings). These constants are not Lean.
  Smoothing uses φ = ψ*ψ, ψ of width ε/2, paired as (K*ψ*ψ, M*ψ*ψ̃): window +ε, loss e^{ε/2} (corrected 2026-11-28; K*φ*φ would cost 2ε, e^ε).
  **Formal (2026-11-27):** for the same unsmoothed K, c ≤ 9/8 (formal numerics ≈ 1.1238) via an integer SOS certificate
  D|P| ≤ |R|² (deg R = 100, D = 100) and Fourier inversion for Λ; the degree-100 majorant (supp ⊆ [−5.05, 5.05]) is the Prop 18
  instance. Lemma 16's first identity is NOT formal (not needed). Regenerate `Data.lean` with `experiments/kernel_sos_certificate.py`. Priority: Prop 15 is in
  BCOS §9.2; Prop 17 is an off-axis, K ≥ 0 instance of Hörmander–Bernhardsson (modest). Uncertified LP numbers (`kernel_lp.py`,
  `majorant_lp.py`) stay labelled exploratory.
- **Paley–Wiener scaling (corrected 2026-11-28).** C_free(L) = e^{L/4}/(L·E(L/(4π))), E(y) = sup |h(iy)|/‖h‖₁ over PW¹ (type π); window 4 ↔
  y = 1/π, large L ↔ y → ∞. Not (2π)²/(L e^{L/4}) / E(π/L). Exploratory: signed and K ≥ 0 LP optima agree at L = 2–8
  (`signed_vs_nonneg_lp.py`), so C_+ = C_free is the open question.
  Korevaar form (BCOS (9.1)): C_free(L) = 1/(2K_1(y)(1 − e^{−L/2})); beating squares ⇔ K_1(y) > 1/2.
- **Primal/dual numerics (2026-11-29, `experiments/primal_dual_lp.py`, uncertified; `out/primal_dual_lp.tsv`).** C_+ = signed optimum
  to 6–7 digits at L = 2, 3, 4, 5, 6, 8, 10 (signed optimizer has positive nodes); finite-range fit C_+(L) − 1 ≈ 1.8 e^{−0.71L} on L ∈ [3, 10] at fixed h = L/80 —
  NOT an asymptotic claim until h, frequency grid and precision are varied (review 4, 2026-11-29). The sweep log
  `out/primal_dual_sweep.log` is the resume cache: JSON records keyed by (kind, L, full config, source hash); the 21 older
  records have no config and are reused only with `--accept-legacy`. Run under nohup; at L = 8 the dual LP uses
  ~10–20 GB, and running it alongside other jobs caused swapping and a silent stall (2026-11-29). At L ≥ 8 the grid dual is < 1 (useless).
- **Dual bound (computer-assisted, 2026-11-29; paper Prop 19).** For every real continuous K on [−2, 2] with K̂ ∈ L¹: c(K) ≥ 1.0921
  (`experiments/dual_certificate.py`, mpmath intervals; witness `out/dual_witness_L4_hp0.2_R20.0.tsv`: hats h′ = 0.2 to R = 20 plus
  point masses at ±2; 10⁵ cells on [0, 400] plus tail; exact decimal inputs, outward-rounded output, asserted threshold:
  `python experiments/dual_certificate.py 0.2 20 400 0.004 1.0921`). A reviewer's independent exact replay gives > 1.09215. So C_free(4), C_+(4) ∈ [1.0921, 1.1082]; 0.6132 ≤ E(1/π) ≤ 0.6223. Not Lean.
- **Cutoff model (`experiments/pd_majorant_cutoff.py`, exploratory; `out/pd_majorant_cutoff.tsv`; ~30 min, LP last digits vary
  between runs).** q ≤ 2⁶⁴, bias 1/2. Conv squares: 48400 (Cor 11) → ~21.5k with all bookkeeping refinements (window non-unit count).
  LP kernel + PD majorant, with the non-unit term U in the LP objective (corrected 2026-11-30; before, U was left out and the gain
  looked like 3–6%): with the Lean non-unit count 32240 → 28440 and 30060 → 26240 (≈ 12–13% gain); with the window count
  21490 → 20620 (≈ 4%). q ≤ 2¹⁰²⁴: ≈ 4% (Lean count), ≈ 0.3% (window). So a formal LP-kernel bias chain (Phase 3C) pays off only
  while the Lean-style non-unit count is kept; formalizing the window count first leaves a ≈ 4% kernel gain.
- **Comparator** needs Linux (bwrap); it cannot run on this Mac.
- **Wording rules (fifth review, 2026-11-30).** Say "fixed base weights, restricted to n coprime to q and normalized", not "a fixed
  measure" (the measure depends on q). The c ≥ 1 barrier limits the kernel-based absolute-value estimates studied here, not the
  actual bias. Leading-term rows of Table 2 are benchmarks, not sufficient cutoffs.
- **Cutoff vs cardinality.** Our barrier and certificates concern the cutoff X = max supp μ, not |supp μ| or seed length.
- **Prop 8 / rank-two lemma (fixed 2026-11-27).** State Prop 8 without dividing (∫k e^{u/2} ≤ (a + sinh a)k(0)); the ratio needs
  ∫k e^{u/2} > 0. The lemma's equality case needs α/‖α‖ ≠ −β/‖β‖, and only the inequality is formal.
- **JMV normalization.** Their Thm 1.1 is unnormalized: O(x^{1/2} log(xq)), degree ≈ 2 li(x).
- **LLS Lemma 6.1** was corrected (arXiv v3; corrigendum Math. Comp. 86 (2017)); cite the corrected version.
- **The formal kernels.** Both use transition width 1/64. Cosh kernel: leading coefficient 1.2626 at a*,
  1.2964 at a = 1. Conv-square kernel: (1 − e^{−A})/(e^{−1/64} − e^{−A+1/64})² = 1.162 at A = 9/4, normalized
  by the top x of its support (which is x itself, not x e^{2a}).
- **Gamma side.** The sharper bound `Ilog_div_le_sharp` (Plancherel + tail split at R) is what makes the conv-square
  certificate small; without it the conv-square closed form would give only ≈ 1.4e5. It is not yet used for the cosh
  closed form.

## Status
- **Formal, unconditional:** Thm 2, Cor 3, Thm 4, Thm 6, Cor 7, Thm 10, Cor 11 (and `bias_convSq_sharp`). Axioms
  are the standard three; the environment has core axioms only; `leanchecker` passes 38/38 project and 121/121
  Zeta23 modules (re-run 2026-11-28).
- **Formal, no GRH needed:** Lemma 16 (second identity), Prop 17(1) with constant 9/8, Prop 18 instance (`GRHPseudo.KernelSeparation`).
- **Formal core only:** Prop 8 (the abstract rank-two inequality `inner_mul_inner_le`).
- **Computer-assisted (not Lean):** Prop 19, c(K) ≥ 1.0921 for every real K on a window of length 4 (`experiments/dual_certificate.py`).
- **Informal:** the L²[−a,a] instance of Prop 8, the factorization theorem, Props 12–13 (convolution squares, barrier), Cor 9, and the
  sampling/complexity section.
- **Paper:** a complete 27-page draft that compiles cleanly; judged ready for a public preprint by the sixth external review
  (2026-11-30); before journal submission: expert review of the informal extremal arguments and a Linux Comparator run; optimality claims corrected 2026-11-27 (dated note in §6). Author: Ethan Klein.
  Reframed 2026-11-28 (abstract, §1, §3): "explicit, formally verified prime-power character-bias bounds, with certified finite-window
  improvements beyond convolution squares"; never "a new source of pseudorandomness"; small-prime bias under GRH is classical; JMV is
  narrow ray class groups under Hecke GRH, with K = Q discussed by them. Repository URL https://github.com/ecklein/math is in the abstract, §1.6, §9.
- **Git:** merged to `main` via PRs #1–#20 (2026-11-27/30). PR #3 (merge `e0bfa3d`): optimality correction, conv-square
  certificate, vendored sources, author name, Use of AI statement. PR #5 (merge `114d6b7`): fixes to informal claims after an
  external review (Prop 8, rank-two lemma, Prop 14, LP labels, sampler, Cor 9, JMV normalization, LLS corrigendum).
  PR #7 (merge `e846241`): second external review, certified separation at L = 4 (Props 17–18), smoothing, majorant
  route, priority check (BCOS, Hörmander–Bernhardsson). PR #8 (merge `3a1ad51`, into PR #7's branch): Lean
  `KernelSeparation` (Prop 17(1) with 9/8, Prop 18 instance). PR #10 (merge `da3de40`, 2026-11-28): third external review (PW scaling C_free(L) = e^{L/4}/(L·E(L/(4π))), paired smoothing
  φ = ψ*ψ, Prop 18 scope, exact support length, sampler details, BORS/BOS citations, `signed_vs_nonneg_lp.py`). PR #12 (merge `a8bf99f`, 2026-11-29): structural plan Phases 0–3B (primal/dual sweep,
  majorant cost, Prop 19 dual bound). PR #14 (merge `8b7cc7c`, 2026-11-29): fourth review (exact certificate inputs, re-certified
  ≥ 1.092107; heuristic-dual labels; config-hashed cache; rate fit narrowed to a finite-range fit). PR #16 (merge `64df78e`, 2026-11-30): cutoff model
  `pd_majorant_cutoff.py`, with the non-unit term charged in the LP objective after review. PR #17 (merge `25f13fc`, 2026-11-30):
  pre-publication checks (verification re-run, Comparator challenge, paper reframed with repository URL). PR #18 (merge `0dafa77`,
  2026-11-30): fifth review (Table 2 benchmarks, fixed-base-weights wording, barrier scope, verification labels). PR #20 (merge `4827ffb`, 2026-11-30):
  sixth review (intro item-5 note, paper README page count). PRs #4, #6, #9, #11, #13, #15 and #19 were CLAUDE.md status updates.
  **Release:** tag `grh-pseudorandomness-v1.0` (annotated, on `4827ffb`) and GitHub release
  https://github.com/ecklein/math/releases/tag/grh-pseudorandomness-v1.0 with the PDF attached. Retag only for a new version.

## Open tasks (most useful first)
See `notes/directions.md` for the ranked research directions.
1. Formalize Prop 8's L² instance (α = e^{t/2}, β = e^{−t/2} on [−a,a]; ‖α‖² = 2 sinh a, ⟨α,β⟩ = 2a)
   and its equality case.
2. Certify more instances, now best done with Thm 10 (conv-square), modelled on `ConvCertificate.lean`:
   q ≤ 2¹⁰²⁴ at ε = 1/2 (A ≈ 3.1, x ≈ 3e6), q ≤ 2⁶⁴ at ε = 0.01 (A ≈ 2.4, x ≈ 5.9e7); parameters from
   `experiments/convsq_formal_params.py`.
3. Tighten the closed forms further: apply `Ilog_div_le_sharp` to the cosh closed form too; a sharper SP bound
   using the actual Λ(n); formalize Props 14–15.
4. Run Comparator on Linux (challenge ready in `lean/ComparatorCheck/`, config `verification/comparator.json`); run
   nanoda/lean4lean on the `leanexport` export (both bundled with the toolchain; export 5.2 GB).
5. Paper: fill in CMQR's volume and pages once assigned (Math. Comp., doi:10.1090/mcom/4154; Crossref still had none on 2026-11-28).
6. Formalize Prop 19 (D11(c) in `notes/proof_obligations.md`: duality lemma plus a verified interval checker organized by
   θ = t h′ mod 2π). Optionally sharpen the dual (larger R; the full LP at h′ = 0.05 reached 1.0952 on the grid).
7. Research questions: the optimal nonnegative kernel on a finite window (LP beats conv squares, formal at L = 4; an explicit
   bias theorem needs positivity lemmas for a general PD majorant, no zero counting); optionally formalize Prop 17(2) smoothing
   and Lemma 16(1); extend to quotients of G_q and abelian Galois groups; nonabelian groups via zig-zag
   (`notes/directions.md`).
