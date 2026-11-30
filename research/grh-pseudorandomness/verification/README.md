# Verification record

Environment: macOS arm64, Lean v4.35.0 (`eb6cafb7`), Mathlib `56a00585`, grh-lean `72fead10`
(compact edition). Date: 2026-11-26; re-run 2026-11-27 after adding the convolution-square modules, and again after adding `KernelSeparation/` (6 modules).
**Full re-run 2026-11-28** (pre-publication check, at `main` 2e3d125 plus `ComparatorCheck/`): every row below was redone,
except the grh-compact build and its axiom log.

| Check | Result | Log |
|---|---|---|
| `lake build` of grh-compact (local reproduction) | 9843/9843 jobs, 0 errors, 1 h 46 min (2026-11-26) | `vendor/grh-compact-build.log` (not committed) |
| `#print axioms` on the five GRH theorems | `propext, Classical.choice, Quot.sound` | `grh-compact-axioms.log` |
| `lake build GRHPseudo GRHPseudo.MainTheorems.Unconditional ComparatorCheck.Solution` and all 120 `Zeta23` modules | success (2026-11-28) | — |
| `#print axioms` on 42 theorems incl. `KernelSeparation.window4_kernel_beats_convSq`, `kernel4_majorant` (`certOK_data`: no axioms at all), `GRHPseudo.Main.bias_le_half_of_le_two_pow_64`, `bias_le_half_of_le_two_pow_64_convSq`, `bias_convSq_closed`, `bias_sharp_closed`, `Sharp.bias_sharp`, `EF_lit_chi_L` | all `propext, Classical.choice, Quot.sound`; 2026-11-28 output identical to the previous log | `axioms.log` |
| Whole-environment axiom listing (`EnvAxioms.lean`) | only Lean core (`Init.Prelude`, `Init.Core`); 2026-11-28 output identical | `env-axioms.log` |
| `leanchecker` replay, every `GRHPseudo` module (38) | all 38 exit 0 (2026-11-28) | `leanchecker.log` |
| `leanchecker` replay, `Zeta23`: the 120 modules of `Zeta23/MODULES.txt` plus the vendored tactic file `Zeta23.FromPNTPlus.Tactic.LinearCombinationPrime` (imported, but not listed in `MODULES.txt`; first replayed 2026-11-28) | all 121 exit 0 (2026-11-28/29) | `leanchecker-zeta23.log` |
| `leanchecker` replay, `ComparatorCheck.Defs`, `ComparatorCheck.Solution` | both exit 0 | `leanchecker-comparatorcheck.log` |
| `#print axioms GRHChallenge.cor7`, `GRHChallenge.cor11` (the Comparator solution theorems) | both `propext, Classical.choice, Quot.sound` | — |
| Comparator (`lake comparator`, bundled with Lean v4.35.0) against the Mathlib-only challenge | **not run**: it sandboxes with `bwrap`, which needs Linux namespaces; on macOS it exits 2, also with `--challenge-from-export`/`--solution-from-export` | `comparator.log` |
| Port of zeta-23-lean to Mathlib 56a00585 | 4 rebuild rounds, final: 0 errors | `zeta23-port-build-{1..4}.log` |
| Source scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]` (2026-11-28) | none in `GRHPseudo` (one docstring mention of `native_decide` in `KernelSeparation/Data.lean`, saying it is not used; the certificate uses `decide +kernel`); in `Zeta23` only inside comments/docstrings (four `axiom` lines, in docstring code examples of the vendored tactic files `AdditiveCombination.lean` and `LinearCombinationPrime.lean`; confirmed by `env-axioms.log`); in `ComparatorCheck` only the two intended `sorry`s of `Challenge.lean` | — |

Scope of `leanchecker`: it replays the declarations of the named module. Imported modules,
including the GRH proof, are trusted via their `.olean` files, which were built locally from
source. Kernel replay of the GRH proof itself was done by third parties (see
`notes/grh_audit.md`), not here.

Replay loop: `run_leanchecker.sh` (run from `lean/`; records each module's own exit code). The
2026-11-28 Zeta23 replay was interrupted by a machine restart after 87 modules and resumed for the rest.

## Comparator setup (ready for a Linux run)

- `lean/ComparatorCheck/Defs.lean` imports only Mathlib and restates `bias`, the two kernels
  (`selfConv (coshTest a)` = f ⋆ f̃ and `convSq (expTest A)` = f ⋆ f, through `Real.smoothTransition`), the weights and
  the sample spaces. `Challenge.lean` states paper Cor 7 (`GRHChallenge.cor7`) and Cor 11 (`GRHChallenge.cor11`) with
  `sorry`; `Solution.lean` proves them from `GRHPseudo.Main.bias_le_half_of_le_two_pow_64{,_convSq}` (definitional
  unfolding, plus f̃̃ = f for the convolution square).
- `StmtDeps.lean` lists the non-Mathlib constants reachable from the headline statements (about 20 definitions), which
  is what `Defs.lean` had to restate.
- Config: `comparator.json`. On Linux with `bubblewrap`, from `lean/`:
  `lake comparator --config ../verification/comparator.json` (add `--paranoid` to also run the bundled
  `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`). The solution export
  (`lake env leanexport ComparatorCheck.Solution -- GRHChallenge.cor7 GRHChallenge.cor11`) is 5.2 GB and takes about
  7 min here; the challenge export is 175 MB.
- Not done: the Comparator run itself; nanoda / lean4lean replay (both are bundled with the toolchain and could be
  run on the export directly).

Theorem statements to compare against the paper: `lean/GRHPseudo/MainTheorems/Conditional.lean`
and `Unconditional.lean`.
