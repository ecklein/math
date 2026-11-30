import Mathlib

/-!
# Mathlib-only definitions for the Comparator challenge

Independent restatements, using Mathlib only, of the objects in the two headline certificates
(paper Cor 7 and Cor 11). Nothing here imports the project or the GRH proof. `Solution.lean`
proves the challenge theorems from the project's theorems; Comparator checks that the statements
agree and that the proofs replay in the kernel with the standard axioms only.
-/

namespace GRHChallenge

open Finset
open scoped ComplexConjugate Convolution

variable {q : ℕ}

/-- Bias `‖Σ_{n∈S} w(n) χ(n)‖ / Σ_{n∈S} w(n)` of a weighted set of integers against `χ`. -/
noncomputable def bias (S : Finset ℕ) (w : ℕ → ℝ) (χ : DirichletCharacter ℂ q) : ℝ :=
  ‖∑ n ∈ S, (w n : ℂ) * χ n‖ / ∑ n ∈ S, w n

/-- The kernel `k = f ⋆ f̃` (`f̃(u) = conj f(−u)`), as a Mathlib convolution. -/
noncomputable def selfConv (f : ℝ → ℂ) : ℝ → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℂ] fun u => conj (f (-u))

/-- The convolution square `f ⋆ f`. -/
noncomputable def convSq (f : ℝ → ℂ) : ℝ → ℂ := f ⋆[ContinuousLinearMap.mul ℝ ℂ] f

/-- Cosh test function `f_a(t) = cosh(t/2) S(64(a − t)) S(64(a + t))`, `S` = `Real.smoothTransition`. -/
noncomputable def coshTest (a : ℝ) : ℝ → ℂ := fun t =>
  ((Real.cosh (t / 2) *
    (Real.smoothTransition (64 * (a - t)) * Real.smoothTransition (64 * (a + t))) : ℝ) : ℂ)

/-- Convolution-square test function `f_A(t) = e^{t/2} S(64(t + A)) S(−64 t)`. -/
noncomputable def expTest (A : ℝ) : ℝ → ℂ := fun t =>
  ((Real.exp (t / 2) *
    (Real.smoothTransition (64 * (t + A)) * Real.smoothTransition (-(64 * t))) : ℝ) : ℂ)

/-- Prime-power weights `w(n) = Λ(n) Re k(log n − y) / √n`. -/
noncomputable def weight (k : ℝ → ℂ) (y : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * (k (Real.log n - y)).re / Real.sqrt n

/-- Integers `0 ≤ n < M` coprime to `q`. -/
def units (q M : ℕ) : Finset ℕ := (range M).filter fun n => Nat.Coprime n q

end GRHChallenge
