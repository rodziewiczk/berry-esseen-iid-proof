module

public import Sharp.FixedIndexContact
public import Sharp.EsseenConstant
public import BerryEsseen.Analysis.PolynomialMomentFeasibility
public import BerryEsseen.Analysis.GaussianSupportEnvelope

/-! At the initial third-moment ceiling, the predecessor inequality
already rules out both support rays beyond 13/3. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.FixedIndex

/-- For n ≥ 15, squaring the rational upper bound on the positive square
root reduces the scale estimate to 64 n² − 799 n − 289 ≥ 0. -/
theorem scale_excess_le {x : ℝ} (hx : 15 ≤ x) : supportScaleExcess x ≤ 1/32 := by
  have pos : 0 < x-1 := by linarith
  have root := Real.sq_sqrt (div_nonneg (by linarith : 0 ≤ x) pos.le)
  have sq : (32*x*Real.sqrt (x/(x-1)))^2 ≤ (32*x+17)^2 := by
    rw [mul_pow,root,← mul_div_assoc]
    apply (div_le_iff₀ pos).mpr
    nlinarith only [sq_nonneg (x-15),hx]
  have estimate := (sq_le_sq₀ (mul_nonneg (by linarith : 0 ≤ 32*x) (Real.sqrt_nonneg _))
    (by linarith : 0 ≤ 32*x+17)).mp sq
  unfold supportScaleExcess supportScale
  linarith only [estimate]

private def supportPrice (z : ℝ) :=
  -z^3 + (3/2)*(7361/4000)*z^2 + 3*z + (7361/4000)/32

/-- In the translated variable z - 13/3 both cubics have strictly
negative constant terms and nonpositive remaining coefficients. -/
private theorem ray_price {z : ℝ} (hz : 13/3 ≤ z) :
    supportPrice z ≤ 0 ∧ z^3/15+z/5+1/4 + (819/2000)*supportPrice z ≤ 0 := by
  obtain ⟨v,hv,rfl⟩ := le_iff_exists_nonneg_add.mp hz
  unfold supportPrice
  constructor <;> nlinarith only [hv,sq_nonneg v,pow_nonneg hv 3]

private theorem scalar_contact {n : ℕ} (hn : 15 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (first : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    {t : ℝ} (ht : t ∈ (P : Measure ℝ).support) :
    0 < |t|^3/15 + |t|/5 + 1/4 + optimalConstant n*
      (-|t|^3 + 3/2*thirdAbsoluteMoment P*|t|^2 + 3*|t| + thirdAbsoluteMoment P/32) := by
  have beta := first.law.abs_signedSecondMoment_lt_one.le
  have linear : signedSecondMoment P*t ≤ |t| := calc
    _ ≤ |signedSecondMoment P*t| := le_abs_self _
    _ = |signedSecondMoment P| * |t| := abs_mul _ _
    _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right beta (abs_nonneg _)
    _ = |t| := one_mul _
  have scale := scale_excess_le (x := (n : ℝ)) (by exact_mod_cast hn)
  have constant := mul_le_mul_of_nonneg_left scale first.law.thirdAbsoluteMoment_pos.le
  have price : -|t|^3 + 3/2*thirdAbsoluteMoment P*t^2 + 3*signedSecondMoment P*t +
      thirdAbsoluteMoment P*supportScaleExcess n ≤
      -|t|^3 + 3/2*thirdAbsoluteMoment P*|t|^2 + 3*|t| + thirdAbsoluteMoment P/32 := by
    rw [sq_abs]; linarith only [constant,linear]
  have charged := mul_le_mul_of_nonneg_left price (esseenConstant_pos.trans bad).le
  have gaussian := (le_abs_self _).trans_lt (abs_predecessorGaussianTerm_lt n (by omega) H t)
  linarith only [first.contact t ht,gaussian,charged]

private theorem impossible_ray {z ρ c b : ℝ}
    (contact : 0 < z^3/15+z/5+1/4+c*(-z^3+3/2*ρ*z^2+3*z+ρ/32))
    (price : -z^3+3/2*ρ*z^2+3*z+ρ/32 ≤ b) (sign : b ≤ 0)
    (cLower : 819/2000 ≤ c) (excluded : z^3/15+z/5+1/4+(819/2000)*b ≤ 0) : False := by
  have charged := (mul_le_mul_of_nonneg_left price (by linarith : 0 ≤ c)).trans
    (mul_le_mul_of_nonpos_right cLower sign)
  linarith only [contact,charged,excluded]

theorem FirstViolation.support_radius {n : ℕ} (hn : 15 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (first : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    (moment : thirdAbsoluteMoment P ≤ 7361/4000) :
    ∀ t ∈ (P : Measure ℝ).support, |t| < 13/3 := by
  intro t ht
  by_contra! hz
  obtain ⟨sign,excluded⟩ := ray_price hz
  apply impossible_ray (scalar_contact hn first bad ht) _ sign _ excluded
  · unfold supportPrice
    nlinarith only [moment,mul_le_mul_of_nonneg_right moment (sq_nonneg |t|)]
  · linarith only [esseen_enclosure.1,bad]

/-- In the large-moment region, the support radius can follow ρ linearly.
This supplies the support hypothesis for a bounded Fourier quadrature. -/
theorem FirstViolation.linear_support_radius {n : ℕ} (hn : 15 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ}
    (first : FirstViolation n P H) (bad : esseenConstant < optimalConstant n) :
    ∀ t ∈ (P : Measure ℝ).support, |t| < 2*thirdAbsoluteMoment P+5/2 := by
  intro t ht
  by_contra! hz
  let z := |t|
  let b := -z^3 + 3/2*((z-5/2)/2)*z^2 + 3*z + ((z-5/2)/2)/32
  have r : thirdAbsoluteMoment P ≤ (z-5/2)/2 := by dsimp [z]; linarith
  have init : 9/2 ≤ z := by linarith only [first.law.thirdAbsoluteMoment_ge_one,r]
  have neg : b ≤ 0 ∧ z^3/15+z/5+1/4+(819/2000)*b ≤ 0 := by
    dsimp only [b]
    generalize z = x at init ⊢
    obtain ⟨v,hv,rfl⟩ := le_iff_exists_nonneg_add.mp init
    constructor <;> nlinarith only [hv,sq_nonneg v,pow_nonneg hv 3]
  apply impossible_ray (scalar_contact hn first bad ht) _ neg.1 _ neg.2
  · change -z^3+3/2*thirdAbsoluteMoment P*z^2+3*z+thirdAbsoluteMoment P/32 ≤ b
    dsimp only [b]
    nlinarith only [r,mul_le_mul_of_nonneg_right r (sq_nonneg z)]
  · linarith only [esseen_enclosure.1,bad]

end Sharp.FixedIndex
