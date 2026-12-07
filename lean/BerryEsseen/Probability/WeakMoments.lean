module

public import BerryEsseen.Probability.MomentTails
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Moment preservation under weak convergence

A common third absolute moment ceiling does not give uniform integrability of
third moments. Portmanteau transfers upper bounds on continuous nonnegative
integrands. Applying it to coercive perturbations of the cubic controls the
first and second moments without assuming convergence of the cubic moments.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace BerryEsseen

/-- A weak limit inherits an eventual integral ceiling for a continuous,
nonnegative function. Finite integrability of that function at the limit is
part of the conclusion, rather than an implicit assumption. -/
theorem integrable_and_integral_le_of_weak_tendsto
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    {f : ℝ → ℝ} {C : ℝ} (hweak : Tendsto Ps atTop (𝓝 P))
    (hf : Continuous f) (hf_nonneg : ∀ x, 0 ≤ f x)
    (hfi : ∀ j, Integrable f (Ps j : Measure ℝ))
    (hbound : ∀ᶠ j in atTop, (∫ x, f x ∂(Ps j : Measure ℝ)) ≤ C) :
    Integrable f (P : Measure ℝ) ∧ (∫ x, f x ∂(P : Measure ℝ)) ≤ C := by
  have hC : 0 ≤ C := by
    obtain ⟨j, hj⟩ := hbound.exists
    exact (integral_nonneg hf_nonneg).trans hj
  have hport := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    hf hf_nonneg (fun G hG ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak hG)
  have hlim : atTop.liminf (fun j ↦ ∫⁻ x, ENNReal.ofReal (f x) ∂(Ps j : Measure ℝ))
      ≤ ENNReal.ofReal C := by
    refine liminf_le_of_frequently_le ?_ ⟨0, Filter.Eventually.of_forall (fun _ ↦ bot_le)⟩
    apply Filter.Eventually.frequently
    filter_upwards [hbound] with j hj
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi j) (Filter.Eventually.of_forall hf_nonneg)]
    exact ENNReal.ofReal_le_ofReal hj
  have hlin := hport.trans hlim
  have hint : Integrable f (P : Measure ℝ) :=
    ⟨hf.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hf_nonneg)).mpr
        (hlin.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf_nonneg)
    hf.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin

/-- Lower semicontinuity supplies a cubic-moment ceiling at a weak limit;
this statement does not assert equality or convergence of third moments. -/
theorem integrable_cube_and_thirdAbsoluteMoment_le_of_weak_tendsto
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} {M : ℝ}
    (hweak : Tendsto Ps atTop (𝓝 P))
    (hPs : ∀ j, StandardizedLaw (Ps j))
    (hbound : ∀ᶠ j in atTop, thirdAbsoluteMoment (Ps j) ≤ M) :
    Integrable (fun x : ℝ ↦ |x| ^ 3) (P : Measure ℝ) ∧ thirdAbsoluteMoment P ≤ M := by
  exact integrable_and_integral_le_of_weak_tendsto hweak (by fun_prop)
    (fun x ↦ by positivity) (fun j ↦ (hPs j).integrable_abs_cube) hbound

private theorem cubic_linear_test_nonneg (x a : ℝ) :
    0 ≤ |x| ^ 3 + a * x + (a ^ 2 + 1) := by
  nlinarith [square_le_abs_cube x, sq_nonneg (x + a), sq_nonneg x, sq_nonneg a]

private theorem cubic_quadratic_test_nonneg (x a : ℝ) :
    0 ≤ |x| ^ 3 + a * x ^ 2 + |a| ^ 3 := by
  rw [← sq_abs x]
  have ha : 0 ≤ a + |a| := by linarith [neg_abs_le a]
  have hax := mul_nonneg ha (sq_nonneg |x|)
  by_cases h : |x| ≤ |a|
  · have hsq := mul_nonneg (sub_nonneg.mpr h) (add_nonneg (abs_nonneg a) (abs_nonneg x))
    have hc := mul_nonneg (abs_nonneg a) (show 0 ≤ |a| ^ 2 - |x| ^ 2 by nlinarith)
    nlinarith [pow_nonneg (abs_nonneg x) 3]
  · have hc := mul_nonneg (show 0 ≤ |x| - |a| by linarith) (sq_nonneg |x|)
    nlinarith [pow_nonneg (abs_nonneg a) 3]

private theorem eq_zero_of_forall_mul_le {m B : ℝ} (h : ∀ a : ℝ, a * m ≤ B) : m = 0 := by
  by_contra hm
  have h' := h ((B + 1) / m)
  rw [div_mul_cancel₀ _ hm] at h'
  linarith

private theorem integral_cubic_linear_test (P : ProbabilityMeasure ℝ)
    (hc : Integrable (fun x : ℝ ↦ |x| ^ 3) (P : Measure ℝ))
    (hi : Integrable (fun x : ℝ ↦ x) (P : Measure ℝ)) (a : ℝ) :
    (∫ x : ℝ, |x| ^ 3 + a * x + (a ^ 2 + 1) ∂(P : Measure ℝ)) =
      thirdAbsoluteMoment P + a * (∫ x : ℝ, x ∂(P : Measure ℝ)) + (a ^ 2 + 1) := by
  rw [integral_add (f := fun x : ℝ ↦ |x| ^ 3 + a * x)
    (g := fun _ : ℝ ↦ a ^ 2 + 1) (hc.add (hi.const_mul a)) (integrable_const _),
    integral_add hc (hi.const_mul a), integral_const_mul a (fun x : ℝ ↦ x), integral_const]
  simp only [probReal_univ, one_smul, thirdAbsoluteMoment]

private theorem integral_cubic_quadratic_test (P : ProbabilityMeasure ℝ)
    (hc : Integrable (fun x : ℝ ↦ |x| ^ 3) (P : Measure ℝ))
    (hs : Integrable (fun x : ℝ ↦ x ^ 2) (P : Measure ℝ)) (a : ℝ) :
    (∫ x : ℝ, |x| ^ 3 + a * x ^ 2 + |a| ^ 3 ∂(P : Measure ℝ)) =
      thirdAbsoluteMoment P + a * (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) + |a| ^ 3 := by
  rw [integral_add (f := fun x : ℝ ↦ |x| ^ 3 + a * x ^ 2)
    (g := fun _ : ℝ ↦ |a| ^ 3) (hc.add (hs.const_mul a)) (integrable_const _),
    integral_add hc (hs.const_mul a), integral_const_mul a (fun x : ℝ ↦ x ^ 2), integral_const]
  simp only [probReal_univ, one_smul, thirdAbsoluteMoment]

/-- Mean zero survives weak convergence under a common third-moment ceiling.
For each real `a`, Portmanteau applied to `|x|³ + a*x + a²+1` bounds
`rho(P) + a*E_P x` independently of `a`; hence `E_P x = 0`. -/
theorem mean_zero_of_weak_tendsto
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} {M : ℝ}
    (hweak : Tendsto Ps atTop (𝓝 P))
    (hPs : ∀ j, StandardizedLaw (Ps j))
    (hbound : ∀ᶠ j in atTop, thirdAbsoluteMoment (Ps j) ≤ M) :
    (∫ x : ℝ, x ∂(P : Measure ℝ)) = 0 := by
  obtain ⟨hc, _⟩ := integrable_cube_and_thirdAbsoluteMoment_le_of_weak_tendsto hweak hPs hbound
  have hi := integrable_abs_of_integrable_abs_cube hc
  have hid : Integrable (fun x : ℝ ↦ x) (P : Measure ℝ) :=
    (integrable_norm_iff (measurable_id.aestronglyMeasurable)).mp
      (by simpa only [Real.norm_eq_abs, id_eq] using hi)
  apply eq_zero_of_forall_mul_le (B := M - thirdAbsoluteMoment P)
  intro a
  have hj (j : ℕ) := ((hPs j).integrable_abs_cube.add
    ((hPs j).integrable_id.const_mul a)).add (integrable_const (a ^ 2 + 1))
  have hb : ∀ᶠ j in atTop,
      (∫ x : ℝ, |x| ^ 3 + a * x + (a ^ 2 + 1) ∂(Ps j : Measure ℝ)) ≤ M + (a ^ 2 + 1) := by
    filter_upwards [hbound] with j h
    rw [integral_cubic_linear_test (Ps j) (hPs j).integrable_abs_cube (hPs j).integrable_id a,
      (hPs j).mean_zero, mul_zero, add_zero]
    linarith
  have h := (integrable_and_integral_le_of_weak_tendsto hweak (by fun_prop)
    (fun x ↦ cubic_linear_test_nonneg x a) hj hb).2
  rw [integral_cubic_linear_test P hc hid a] at h
  linarith

/-- The second moment remains exactly one. The nonnegative cubic test
`|x|³ + a*x² + |a|³` gives a bound on `a*(E_P x² - 1)` for every real `a`;
thus neither loss nor gain of second moment is possible. -/
theorem second_moment_one_of_weak_tendsto
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} {M : ℝ}
    (hweak : Tendsto Ps atTop (𝓝 P))
    (hPs : ∀ j, StandardizedLaw (Ps j))
    (hbound : ∀ᶠ j in atTop, thirdAbsoluteMoment (Ps j) ≤ M) :
    (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) = 1 := by
  obtain ⟨hc, _⟩ := integrable_cube_and_thirdAbsoluteMoment_le_of_weak_tendsto hweak hPs hbound
  have hs := integrable_sq_of_integrable_abs_cube hc
  have hz : (∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ)) - 1 = 0 := by
    apply eq_zero_of_forall_mul_le (B := M - thirdAbsoluteMoment P)
    intro a
    have hj (j : ℕ) := ((hPs j).integrable_abs_cube.add
      ((hPs j).integrable_sq.const_mul a)).add (integrable_const (|a| ^ 3))
    have hb : ∀ᶠ j in atTop,
        (∫ x : ℝ, |x| ^ 3 + a * x ^ 2 + |a| ^ 3 ∂(Ps j : Measure ℝ)) ≤ M + a + |a| ^ 3 := by
      filter_upwards [hbound] with j h
      rw [integral_cubic_quadratic_test (Ps j) (hPs j).integrable_abs_cube (hPs j).integrable_sq a,
        (hPs j).second_moment_one, mul_one]
      linarith
    have h := (integrable_and_integral_le_of_weak_tendsto hweak (by fun_prop)
      (fun x ↦ cubic_quadratic_test_nonneg x a) hj hb).2
    rw [integral_cubic_quadratic_test P hc hs a] at h
    nlinarith
  exact sub_eq_zero.mp hz

/-- The weak limit of standardized laws with a common eventual cubic ceiling
is itself standardized, and retains that ceiling. -/
theorem standardizedLaw_and_thirdAbsoluteMoment_le_of_weak_tendsto
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} {M : ℝ}
    (hweak : Tendsto Ps atTop (𝓝 P))
    (hPs : ∀ j, StandardizedLaw (Ps j))
    (hbound : ∀ᶠ j in atTop, thirdAbsoluteMoment (Ps j) ≤ M) :
    StandardizedLaw P ∧ thirdAbsoluteMoment P ≤ M := by
  obtain ⟨hc, hM⟩ := integrable_cube_and_thirdAbsoluteMoment_le_of_weak_tendsto hweak hPs hbound
  exact ⟨⟨hc, mean_zero_of_weak_tendsto hweak hPs hbound,
    second_moment_one_of_weak_tendsto hweak hPs hbound⟩, hM⟩

/-- When the cubic moments of the approximating laws converge to `b`, the
limit is standardized and its cubic moment is at most `b`. Equality requires
an additional argument, such as maximality of a positive score. -/
theorem standardizedLaw_and_thirdAbsoluteMoment_le_of_weak_tendsto_of_moment_tendsto
    {Ps : ℕ → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ} {b : ℝ}
    (hweak : Tendsto Ps atTop (𝓝 P))
    (hPs : ∀ j, StandardizedLaw (Ps j))
    (hrho : Tendsto (fun j ↦ thirdAbsoluteMoment (Ps j)) atTop (𝓝 b)) :
    StandardizedLaw P ∧ thirdAbsoluteMoment P ≤ b := by
  have hb : ∀ᶠ j in atTop, thirdAbsoluteMoment (Ps j) ≤ b + 1 :=
    hrho.eventually (eventually_le_nhds (by linarith : b < b + 1))
  refine ⟨(standardizedLaw_and_thirdAbsoluteMoment_le_of_weak_tendsto hweak hPs hb).1, ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  exact (integrable_cube_and_thirdAbsoluteMoment_le_of_weak_tendsto hweak hPs
    (hrho.eventually (eventually_le_nhds (by linarith : b < b + ε)))).2

end BerryEsseen
