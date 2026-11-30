import ComparatorCheck.Defs
import GRHPseudo.MainTheorems.Unconditional

/-!
# Comparator solution: the two headline certificates (Mathlib-only statements)

`cor7`: paper Corollary 7 (cosh kernel, `a = 1`, `y = 2 log 150`, support `n ≤ ⌊e^{y+2}⌋`).
`cor11`: paper Corollary 11 (convolution-square kernel, `A = 9/4`, `y = 2 log 220`, support `n ≤ ⌊e^y⌋`).
-/

namespace GRHChallenge

open GRHPseudo

lemma bias_eq {q : ℕ} (S : Finset ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ q) :
    GRHPseudo.bias S w χ = bias S w χ := rfl

lemma sampleSpace_eq (q : ℕ) (a y : ℝ) :
    Sharp.sampleSpace q a y = units q (⌊Real.exp (y + 2 * a)⌋₊ + 1) := rfl

lemma wt_eq (a y : ℝ) : Sharp.wt a y = weight (selfConv (coshTest a)) y := rfl

lemma conv_sampleSpace_eq (q : ℕ) (y : ℝ) :
    Sharp.Conv.sampleSpace q y = units q (⌊Real.exp y⌋₊ + 1) := rfl

lemma conv_wt_eq (A y : ℝ) : Sharp.Conv.wt A y = weight (convSq (expTest A)) y := by
  have : Zeta23.EF.tilde (Zeta23.EF.tilde (Sharp.Conv.f A)) = expTest A := by
    funext u; simp [Zeta23.EF.tilde, Sharp.Conv.f, Sharp.Conv.F, Sharp.Conv.eta, expTest]
  unfold Sharp.Conv.wt Sharp.Conv.K Zeta23.EF.weilTest convSq
  rw [this]; rfl

theorem cor7 {q : ℕ} [NeZero q] (hq : q ≤ 2 ^ 64) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    bias (units q (⌊Real.exp (2 * Real.log 150 + 2 * 1)⌋₊ + 1))
      (weight (selfConv (coshTest 1)) (2 * Real.log 150)) χ ≤ 1 / 2 := by
  have h := GRHPseudo.Main.bias_le_half_of_le_two_pow_64 hq hχ
  rwa [bias_eq, sampleSpace_eq, wt_eq, Sharp.y150] at h

theorem cor11 {q : ℕ} [NeZero q] (hq : q ≤ 2 ^ 64) {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    bias (units q (⌊Real.exp (2 * Real.log 220)⌋₊ + 1))
      (weight (convSq (expTest (9 / 4))) (2 * Real.log 220)) χ ≤ 1 / 2 := by
  have h := GRHPseudo.Main.bias_le_half_of_le_two_pow_64_convSq hq hχ
  rwa [bias_eq, conv_sampleSpace_eq, conv_wt_eq, Sharp.Conv.y220] at h

end GRHChallenge
