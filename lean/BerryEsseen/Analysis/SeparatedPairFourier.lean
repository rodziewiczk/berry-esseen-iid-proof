module

public import BerryEsseen.Probability.SeparatedPairEvent

/-!
# HIGH bounds before acquisition of a central support gap

The closed event `d ≤ |X - X'|` supplies all probabilistic event inputs to the
existing HIGH estimate from standardization and a genuine fourth moment cap.
The frequency parameters and every numerical floor gate remain explicit.
These coarse constants are not asserted to suffice for acquisition.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- Fixed-index HIGH bound with an actual separated event constructed from
the second and fourth moments. No event-mass or conditional-moment provider
and no central support gap is required. -/
theorem StandardizedLaw.sqrt_mul_fourierHighIntegral_le_separated_refined
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M d r : ℝ} (hM : fourthMoment P ≤ M) (hd : 0 < d) (hd2 : d ^ 2 < 2)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
      highRefinedSum M (separatedPairMassLower M d) d r
        (2 / separatedPairMassLower M d) (n : ℝ) :=
  hP.sqrt_mul_fourierHighIntegral_le_refined h4 hM
    (measurableSet_separatedPairEvent d)
    (hP.separatedPairMassLower_pos h4 hM hd2)
    (hP.separatedPairEvent_mass_lower h4 hM hd2) hd
    (ae_separation_separatedPairEvent P d) hr0 hr
    (hP.pairCondSqDist_separatedPairEvent_le h4 hM hd2) hn

/-- The refined floor-`N` HIGH bound with all actual event inputs discharged.
The same four basic and two refined numerical gates as in the general HIGH
theorem are retained, after substituting the explicit event mass lower bound. -/
theorem StandardizedLaw.sqrt_mul_fourierHighIntegral_le_separated_refined_floor
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M d r N : ℝ} (hM : fourthMoment P ≤ M) (hd : 0 < d) (hd2 : d ^ 2 < 2)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) {n : ℕ} (hNn : N ≤ (n : ℝ))
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (separatedPairMassLower M d * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (separatedPairMassLower M d * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤
      N * highHalfPeriodKappa (separatedPairMassLower M d) d * highCutoffB ^ 2) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
      highRefinedSum M (separatedPairMassLower M d) d r
        (2 / separatedPairMassLower M d) N :=
  hP.sqrt_mul_fourierHighIntegral_le_refined_floor h4 hM
    (measurableSet_separatedPairEvent d)
    (hP.separatedPairMassLower_pos h4 hM hd2)
    (hP.separatedPairEvent_mass_lower h4 hM hd2) hd
    (ae_separation_separatedPairEvent P d) hr0 hr
    (hP.pairCondSqDist_separatedPairEvent_le h4 hM hd2)
    hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt

end BerryEsseen
