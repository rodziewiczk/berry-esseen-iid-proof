module

public import BerryEsseen.Analysis.FourierClosedRouteActual
public import BerryEsseen.Analysis.GeometricExponentialBounds

/-!
# Uniform exponential majorants for Prawitz smoothing

These estimates retain the mixed geometric sum in the difference of two
characteristic-function powers. The resulting bounds depend on an upper bound
for `1/n`, rather than on a finite enumeration of sample sizes. They apply to
every standardized law with a finite third absolute moment; support and higher
moments are not assumed.

The results here are analytic inequalities. A numerical integral estimate for
the resulting scalar majorants is a separate obligation.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- A lower bound on the Fourier profile yields exponential decay. The
frequency zero is included, and the profile lower bound may be zero. -/
theorem StandardizedLaw.norm_marginalCharFun_le_exp_of_profile_lower
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {D q u : ℝ}
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hq : q ≤ fourierProfileQ (D * |u|)) :
    ‖marginalCharFun P u‖ ≤ Real.exp (-u ^ 2 * q) := by
  have hsq := hP.norm_marginalCharFun_sq_le_fourierProfileQ_of_le hD u
  have hline : ‖marginalCharFun P u‖ ^ 2 ≤ 1 - 2 * u ^ 2 * q := by
    nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hq)]
  have hexp : Real.exp (-u ^ 2 * q) ^ 2 = Real.exp (-2 * u ^ 2 * q) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsq' : ‖marginalCharFun P u‖ ^ 2 ≤ Real.exp (-u ^ 2 * q) ^ 2 := by
    rw [hexp]
    linarith [Real.add_one_le_exp (-2 * u ^ 2 * q)]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hsq'

/-- All-index exponential modulus bound from a certified profile floor. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_le_exp_of_profile_lower
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {D q u : ℝ}
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hq : q ≤ fourierProfileQ (D * |u|)) (n : ℕ) :
    ‖marginalCharFun P u ^ n‖ ≤ Real.exp (-(n : ℝ) * u ^ 2 * q) := by
  rw [norm_pow]
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (hP.norm_marginalCharFun_le_exp_of_profile_lower hD hq) n
  rw [← Real.exp_nat_mul] at h
  convert h using 1
  congr 1
  ring

/-- The finite mixed sum is replaced by its uniform exponential envelope.
`d` is any upper bound for `1/n`, and `q` is any profile lower bound in
`[0,1/2]`. Keeping the correction is essential to the useful numerical margin. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_sub_exp_le_uniform_geometric
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n)
    {D q r u d : ℝ} (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hr : thirdAbsoluteMoment P ≤ r) (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2)
    (hq : q ≤ fourierProfileQ (D * |u|)) (hnd : 1 / (n : ℝ) ≤ d) (hd1 : d ≤ 1) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      min
        ((n : ℝ) * (r * |u| ^ 3 / 6 + u ^ 4 / 8) *
          Real.exp (-(1 - d) * (n : ℝ) * u ^ 2 * q) *
          min 1 (exponentialAverageDecay ((n : ℝ) * u ^ 2 * (1 / 2 - q)) + d))
        (Real.exp (-(n : ℝ) * u ^ 2 * q) + Real.exp (-(n : ℝ) * u ^ 2 / 2)) := by
  have hm := hP.norm_marginalCharFun_le_exp_of_profile_lower hD hq
  have hE := hP.norm_marginalCharFun_sub_exp_le_cubic_quartic hr u
  have hE0 : 0 ≤ r * |u| ^ 3 / 6 + u ^ 4 / 8 := (norm_nonneg _).trans hE
  have hbase := norm_marginalCharFun_pow_sub_exp_le_min P n u hm hE
  have hsum := sum_mixed_exp_powers_le_floor_min hn
    (mul_nonneg (sq_nonneg u) hq0)
    (show u ^ 2 * q ≤ u ^ 2 / 2 by nlinarith [sq_nonneg u]) hnd hd1
  have hsum' :
      (∑ j ∈ Finset.range n, Real.exp (-u ^ 2 * q) ^ j *
        Real.exp (-u ^ 2 / 2) ^ (n - 1 - j)) ≤
      (n : ℝ) * Real.exp (-(1 - d) * (n : ℝ) * u ^ 2 * q) *
        min 1 (exponentialAverageDecay ((n : ℝ) * u ^ 2 * (1 / 2 - q)) + d) := by
    have harg : (n : ℝ) * (u ^ 2 / 2 - u ^ 2 * q) =
        (n : ℝ) * u ^ 2 * (1 / 2 - q) := by ring
    simpa only [neg_mul, neg_div, harg, mul_assoc] using hsum
  apply hbase.trans
  apply min_le_min
  · convert mul_le_mul_of_nonneg_left hsum' hE0 using 1
    ring
  · rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    apply le_of_eq
    congr 1 <;> congr 1 <;> ring

/-- A weaker bound discards the geometric correction but keeps exponential
decay. This form is useful for a closed Gaussian-moment estimate near `a=0`. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_sub_exp_le_uniform_weak
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n)
    {D q r u d : ℝ} (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hr : thirdAbsoluteMoment P ≤ r) (hq0 : 0 ≤ q) (hqhalf : q ≤ 1 / 2)
    (hq : q ≤ fourierProfileQ (D * |u|)) (hnd : 1 / (n : ℝ) ≤ d) (hd1 : d ≤ 1) :
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      (n : ℝ) * (r * |u| ^ 3 / 6 + u ^ 4 / 8) *
        Real.exp (-(1 - d) * (n : ℝ) * u ^ 2 * q) := by
  have hE := hP.norm_marginalCharFun_sub_exp_le_cubic_quartic hr u
  have hE0 : 0 ≤ r * |u| ^ 3 / 6 + u ^ 4 / 8 := (norm_nonneg _).trans hE
  apply ((hP.norm_marginalCharFun_pow_sub_exp_le_uniform_geometric hn hD hr hq0
    hqhalf hq hnd hd1).trans (min_le_left _ _)).trans
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

end BerryEsseen
