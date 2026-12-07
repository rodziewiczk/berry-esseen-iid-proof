module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Moments of bounded independent centered noise

The moment inputs immediately before manuscript equation `dc:tail-loss`.
Independence is mutual independence of the actual summands on one probability
space. Pairwise independence is insufficient for the cubic estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Sharp.BoundedNoise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integrable_pow_of_abs_le {X : Ω → ℝ} {B : ℝ}
    (hX : Measurable X) (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (p : ℕ) :
    Integrable (fun ω => X ω ^ p) μ := by
  apply (integrable_const (B ^ p)).mono' (hX.pow_const p).aestronglyMeasurable
  filter_upwards [hB] with ω hω
  simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg (X ω)) hω p

private theorem integrable_mul_powers {X Y : Ω → ℝ} {B D : ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hD : ∀ᵐ ω ∂μ, |Y ω| ≤ D) (p q : ℕ) :
    Integrable (fun ω => X ω ^ p * Y ω ^ q) μ := by
  apply (integrable_pow_of_abs_le hY hD q).bdd_mul (hX.pow_const p).aestronglyMeasurable
  filter_upwards [hB] with ω hω
  simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg (X ω)) hω p

omit [IsProbabilityMeasure μ] in
private theorem integral_mul_powers {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ) (hX : Measurable X) (hY : Measurable Y) (p q : ℕ) :
    (∫ ω, X ω ^ p * Y ω ^ q ∂μ) =
      (∫ ω, X ω ^ p ∂μ) * (∫ ω, Y ω ^ q ∂μ) := by
  exact hXY.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
    (measurable_id.pow_const p).aestronglyMeasurable (measurable_id.pow_const q).aestronglyMeasurable

/-- Two-variable centered moment identities used in the finite-sum induction.
The two bounds may differ: a partial sum need not have a single summand's bound. -/
theorem independent_add_moments {X Y : Ω → ℝ} {B D : ℝ}
    (hXY : IndepFun X Y μ) (hX : Measurable X) (hY : Measurable Y)
    (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hD : ∀ᵐ ω ∂μ, |Y ω| ≤ D)
    (hX0 : (∫ ω, X ω ∂μ) = 0) (hY0 : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω + Y ω) ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) ∧
    (∫ ω, (X ω + Y ω) ^ 3 ∂μ) = (∫ ω, X ω ^ 3 ∂μ) + (∫ ω, Y ω ^ 3 ∂μ) ∧
    (∫ ω, (X ω + Y ω) ^ 4 ∂μ) = (∫ ω, X ω ^ 4 ∂μ) + (∫ ω, Y ω ^ 4 ∂μ) +
      6 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := by
  have hx := integrable_pow_of_abs_le hX hB
  have hy := integrable_pow_of_abs_le hY hD
  have hxy := integrable_mul_powers hX hY hB hD
  have hprod := integral_mul_powers hXY hX hY
  have h11 : (∫ ω, X ω * Y ω ∂μ) = 0 := by simpa [hX0, hY0] using hprod 1 1
  have h21 : (∫ ω, X ω ^ 2 * Y ω ∂μ) = 0 := by simpa [hY0] using hprod 2 1
  have h12 : (∫ ω, X ω * Y ω ^ 2 ∂μ) = 0 := by simpa [hX0] using hprod 1 2
  have h31 : (∫ ω, X ω ^ 3 * Y ω ∂μ) = 0 := by simpa [hY0] using hprod 3 1
  have h13 : (∫ ω, X ω * Y ω ^ 3 ∂μ) = 0 := by simpa [hX0] using hprod 1 3
  have hi11 : Integrable (fun ω => X ω * Y ω) μ := by simpa using hxy 1 1
  have hi21 : Integrable (fun ω => X ω ^ 2 * Y ω) μ := by simpa using hxy 2 1
  have hi12 : Integrable (fun ω => X ω * Y ω ^ 2) μ := by simpa using hxy 1 2
  have hi31 : Integrable (fun ω => X ω ^ 3 * Y ω) μ := by simpa using hxy 3 1
  have hi13 : Integrable (fun ω => X ω * Y ω ^ 3) μ := by simpa using hxy 1 3
  constructor
  · have hexp : (fun ω => (X ω + Y ω) ^ 2) =
        (fun ω => (X ω ^ 2 + Y ω ^ 2) + 2 * (X ω * Y ω)) := by funext ω; ring
    have hlin := integral_add ((hx 2).add (hy 2)) (hi11.const_mul 2)
    simp only [Pi.add_apply] at hlin
    rw [hexp, hlin,
      integral_add (hx 2) (hy 2), integral_const_mul, h11]
    ring

  constructor
  · have hexp : (fun ω => (X ω + Y ω) ^ 3) =
        (fun ω => (X ω ^ 3 + Y ω ^ 3) +
          (3 * (X ω ^ 2 * Y ω) + 3 * (X ω * Y ω ^ 2))) := by funext ω; ring
    have hlin := integral_add ((hx 3).add (hy 3)) ((hi21.const_mul 3).add (hi12.const_mul 3))
    simp only [Pi.add_apply] at hlin
    rw [hexp, hlin,
      integral_add (hx 3) (hy 3), integral_add (hi21.const_mul 3) (hi12.const_mul 3),
      integral_const_mul, integral_const_mul, h21, h12]
    ring
  · have hexp : (fun ω => (X ω + Y ω) ^ 4) =
        (fun ω => (X ω ^ 4 + Y ω ^ 4) +
          ((4 * (X ω ^ 3 * Y ω) + 4 * (X ω * Y ω ^ 3)) +
            6 * (X ω ^ 2 * Y ω ^ 2))) := by funext ω; ring
    have hlin := integral_add ((hx 4).add (hy 4))
      (((hi31.const_mul 4).add (hi13.const_mul 4)).add ((hxy 2 2).const_mul 6))
    have hlin2 := integral_add ((hi31.const_mul 4).add (hi13.const_mul 4)) ((hxy 2 2).const_mul 6)
    simp only [Pi.add_apply] at hlin hlin2
    rw [hexp, hlin, integral_add (hx 4) (hy 4), hlin2,
      integral_add (hi31.const_mul 4) (hi13.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, h31, h13, hprod 2 2]
    ring

end Sharp.BoundedNoise
