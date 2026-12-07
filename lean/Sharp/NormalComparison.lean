module

public import BerryEsseen.Analysis.GaussianTailBounds

/-! Two estimates for the Gaussian reference at a binomial jump. Moving the
Bernoulli parameter to the right moves the standardized threshold to the
left. A rational lower bound on the density then transports a CDF evaluation
at one endpoint across a whole interval. -/

@[expose] public section
open MeasureTheory ProbabilityTheory BerryEsseen
namespace Sharp

/-- In odds coordinates the numerator is a decreasing sum, also when the
threshold is not integral. This justifies using the right end of a p-strip. -/
theorem binomial_coordinate_antitone {n t : ℝ} (hn : 0 < n) (ht : 0 ≤ t) (htn : t ≤ n) :
    AntitoneOn (fun p : ℝ => (t-n*p)/Real.sqrt (n*(p*(1-p)))) (Set.Ioo 0 1) := by
  let odds (p : ℝ) := Real.sqrt (p/(1-p))
  have pos {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) : 0 < odds p :=
    Real.sqrt_pos.mpr (div_pos hp.1 (sub_pos.mpr hp.2))
  have coord {p : ℝ} (hp : p ∈ Set.Ioo (0:ℝ) 1) :
      (t-n*p)/Real.sqrt (n*(p*(1-p))) = (t/odds p-(n-t)*odds p)/Real.sqrt n := by
    have hq := sub_pos.mpr hp.2
    have hp' := Real.sqrt_pos.mpr hp.1
    have hq' := Real.sqrt_pos.mpr hq
    rw [Real.sqrt_mul hn.le, Real.sqrt_mul hp.1.le]
    dsimp only [odds]
    rw [Real.sqrt_div hp.1.le]
    field_simp [hp'.ne', hq'.ne', (Real.sqrt_pos.mpr hn).ne']
    rw [Real.sq_sqrt hp.1.le, Real.sq_sqrt hq.le]
    ring
  intro p hp q hq hpq
  dsimp only
  rw [coord hp, coord hq]
  have h : odds p ≤ odds q := Real.sqrt_le_sqrt (by
    apply (div_le_div_iff₀ (sub_pos.mpr hp.2) (sub_pos.mpr hq.2)).2
    linarith only [hpq])
  exact div_le_div_of_nonneg_right
    (sub_le_sub (div_le_div_of_nonneg_left ht (pos hp) h)
      (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr htn))) (Real.sqrt_nonneg n)

/-- On the negative half-line, exp(-x²/2) ≥ 1-x²/2 gives a density floor.
Integrating it gives a lower line for the actual Gaussian CDF. -/
theorem gaussian_lower_line {a z density : ℝ} (haz : a ≤ z) (hz : z ≤ 0)
    (hd : density ≤ gaussianPDFReal 0 1 0*(1-a^2/2)) :
    gaussianCDF a + (z-a)*density ≤ gaussianCDF z := by
  have hmono := intervalIntegral.integral_mono_on (μ := volume) haz
    (f := fun _ : ℝ => density) (g := gaussianPDFReal 0 1) intervalIntegrable_const
    (integrable_gaussianPDFReal 0 1).intervalIntegrable (fun x hx => by
      rw [gaussianPDFReal_std_eq]
      apply hd.trans
      apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg 0 1 0)
      have hsq := mul_nonneg (sub_nonneg.mpr hx.1) (show 0 ≤ -a-x by linarith [hx.2])
      linarith only [hsq, Real.add_one_le_exp (-x^2/2)])
  rw [intervalIntegral.integral_const, ← gaussianCDF_sub_eq_integral] at hmono
  simpa only [smul_eq_mul] using (le_sub_iff_add_le'.mp hmono)

end Sharp
