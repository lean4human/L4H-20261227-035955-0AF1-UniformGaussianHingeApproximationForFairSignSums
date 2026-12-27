import Mathlib

open scoped BigOperators

def silvaHinge (b x : ℝ) : ℝ :=
  max (x - b) 0

noncomputable def silvaSpinSum (n : ℕ) (signs : Fin n → Bool) : ℝ :=
  (Real.sqrt (n : ℝ))⁻¹ * ∑ i : Fin n, if signs i then (1 : ℝ) else -1

noncomputable def silvaSpinHingeMean (n : ℕ) (b : ℝ) : ℝ :=
  (∑ signs : Fin n → Bool, silvaHinge b (silvaSpinSum n signs)) / (2 : ℝ) ^ n

noncomputable def silvaGaussianHingeMean (b : ℝ) : ℝ :=
  ∫ x, silvaHinge b x ∂(ProbabilityTheory.gaussianReal 0 1)

def wishpool_target_prop : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ b : ℝ,
    |silvaSpinHingeMean n b - silvaGaussianHingeMean b| ≤ C / (n : ℝ)
