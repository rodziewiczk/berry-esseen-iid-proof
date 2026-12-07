module

public import BerryEsseen.Analysis.SupportSensitiveK1
public import BerryEsseen.Analysis.SignedMomentFeasibility

/-!
# K1 cancellation on the actual support

The radial kernel bound uses the supplied support radius R instead of freezing
it at six. The radial density is nonnegative and has mass rho-1, so integration
preserves this improvement. Bounded support supplies the fourth integrability
needed by the exact radial identity. No central gap, sign of gamma, or exclusion
of a zero atom is assumed. The numerical support bound itself remains an input.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Support-sensitive K1 cancellation for the actual standardized law. The
lower radius guard is the domain of the scalar bound, not a support-acquisition
conclusion. No upper radius guard is required for this estimate. -/
theorem StandardizedLaw.abs_k1Moment_add_three_mul_le_support
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR : 41/20 ≤ R)
    (hrho : thirdAbsoluteMoment P ≤ 37/20) :
    |k1Moment P + 3*thirdAbsoluteMoment P*signedSecondMoment P| ≤
      supportK1Radius R (thirdAbsoluteMoment P) := by
  set r : ℝ := thirdAbsoluteMoment P
  have hr : r ∈ Icc (1 : ℝ) (37/20) := ⟨hP.thirdAbsoluteMoment_ge_one, hrho⟩
  have h4 := integrable_fourth_of_ae_abs_le hsupp
  rw [hP.k1Moment_add_three_mul_eq_radial_integral h4]
  set f : ℝ → ℝ := fun x =>
    (x*(|x|+2-(3/2 : ℝ)*r)/(|x|+1/2))*radialPricingDensity x
  set C : ℝ := R*(R+2-(3/2 : ℝ)*r)/(R+1/2)
  calc
    |∫ x : ℝ, f x ∂(P : Measure ℝ)| = ‖∫ x : ℝ, f x ∂(P : Measure ℝ)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : ℝ, ‖f x‖ ∂(P : Measure ℝ) := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, C*radialPricingDensity x ∂(P : Measure ℝ) := by
      refine integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun x => norm_nonneg (f x))
        (hP.integrable_radialPricingDensity.const_mul C) ?_
      filter_upwards [hsupp] with x hx
      rw [Real.norm_eq_abs]
      dsimp [f]
      rw [abs_mul, abs_of_nonneg (radialPricingDensity_nonneg x)]
      exact mul_le_mul_of_nonneg_right
        (abs_kCancelKernel_le_support hR hx hr) (radialPricingDensity_nonneg x)
    _ = supportK1Radius R r := by
      rw [integral_const_mul, hP.integral_radialPricingDensity]
      dsimp [C, r, supportK1Radius]

/-- Retain the actual signed center -3*rho*beta when using the support-sensitive
radius. Both endpoints concern the same original law. -/
theorem StandardizedLaw.k1Moment_mem_Icc_support_cancellation
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR : 41/20 ≤ R)
    (hrho : thirdAbsoluteMoment P ≤ 37/20) :
    k1Moment P ∈ Icc
      (-3*thirdAbsoluteMoment P*signedSecondMoment P-supportK1Radius R (thirdAbsoluteMoment P))
      (-3*thirdAbsoluteMoment P*signedSecondMoment P+supportK1Radius R (thirdAbsoluteMoment P)) := by
  have h := abs_le.mp (hP.abs_k1Moment_add_three_mul_le_support hsupp hR hrho)
  constructor <;> linarith only [h.1, h.2]

/-- Outward signed K1 interval for a closed rho/beta cell. The radius is frozen
at the upper rho endpoint only after its monotonicity has been proved. -/
theorem StandardizedLaw.k1Moment_mem_Icc_of_support_signed_cell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r₀ r₁ b₀ b₁ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR : 41/20 ≤ R)
    (hr₀ : 0 ≤ r₀) (hrlo : r₀ ≤ thirdAbsoluteMoment P)
    (hrup : thirdAbsoluteMoment P ≤ r₁) (hu : r₁ ≤ 37/20)
    (hb₀ : b₀ ≤ signedSecondMoment P) (hb₁ : signedSecondMoment P ≤ b₁) :
    k1Moment P ∈ Icc
      (-3*signedRhoBetaUpper r₀ r₁ b₁-supportK1Radius R r₁)
      (-3*signedRhoBetaLower r₀ r₁ b₀+supportK1Radius R r₁) := by
  have hk := hP.k1Moment_mem_Icc_support_cancellation hsupp hR (hrup.trans hu)
  have hp := mul_mem_Icc_signedRhoBeta hr₀ ⟨hrlo, hrup⟩ ⟨hb₀, hb₁⟩
  have hd := supportK1Radius_mono_rho hR hrup hu
  constructor <;> nlinarith only [hk.1, hk.2, hp.1, hp.2, hd]

/-- Replacing the radius-six price by a smaller valid support price narrows
any signed interval. No ordering of the two center endpoints is needed. -/
theorem supportK1Interval_subset_six {R r a b : ℝ}
    (hR : 41/20 ≤ R) (hR6 : R ≤ 6) (hr : r ∈ Icc (1 : ℝ) (37/20)) :
    Icc (a-supportK1Radius R r) (b+supportK1Radius R r) ⊆
      Icc (a-k1CancellationRadius r) (b+k1CancellationRadius r) := by
  have hd := supportK1Radius_le_six hR hR6 hr
  change supportK1Radius R r ≤ k1CancellationRadius r at hd
  intro x hx
  constructor <;> linarith only [hd, hx.1, hx.2]

/-- At support radius 3.84 the largest cancellation radius on rho<=1.85 is
62526/27125. The support and moment caps remain actual-law hypotheses. -/
theorem StandardizedLaw.abs_k1Moment_add_three_mul_le_support_384
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (96/25 : ℝ))
    (hrho : thirdAbsoluteMoment P ≤ 37/20) :
    |k1Moment P + 3*thirdAbsoluteMoment P*signedSecondMoment P| ≤ 62526/27125 := by
  have h := (hP.abs_k1Moment_add_three_mul_le_support hsupp (by norm_num) hrho).trans
    (supportK1Radius_mono_rho (by norm_num : (41/20 : ℝ) ≤ 96/25) hrho le_rfl)
  norm_num [supportK1Radius] at h
  exact h

end BerryEsseen
