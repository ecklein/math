import ComparatorCheck.Defs

/-!
# Comparator challenge: the two headline certificates (Mathlib-only statements)

`cor7`: paper Corollary 7 (cosh kernel, `a = 1`, `y = 2 log 150`, support `n ≤ ⌊e^{y+2}⌋`).
`cor11`: paper Corollary 11 (convolution-square kernel, `A = 9/4`, `y = 2 log 220`, support `n ≤ ⌊e^y⌋`).
-/

namespace GRHChallenge

theorem cor7 {q : ℕ} [NeZero q] (hq : q ≤ 2 ^ 64) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    bias (units q (⌊Real.exp (2 * Real.log 150 + 2 * 1)⌋₊ + 1))
      (weight (selfConv (coshTest 1)) (2 * Real.log 150)) χ ≤ 1 / 2 := by
  sorry

theorem cor11 {q : ℕ} [NeZero q] (hq : q ≤ 2 ^ 64) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    bias (units q (⌊Real.exp (2 * Real.log 220)⌋₊ + 1))
      (weight (convSq (expTest (9 / 4))) (2 * Real.log 220)) χ ≤ 1 / 2 := by
  sorry

end GRHChallenge
