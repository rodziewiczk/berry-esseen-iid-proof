module

public import BerryEsseen.Analysis.SignedMomentFeasibility

/-!
# Polynomial necessary conditions for signed moment cells

The square-root moment inequalities imply polynomial restrictions on the
moments of one actual standardized law. Positive denominators and the signs
needed for squaring are established first. Closed-box versions use outward
bounds, including a maximum with zero for signed endpoints.

These tests are necessary conditions, not a characterization of realizable
moment tuples. Only failure of a condition excludes a cell; equality remains
admissible. No bounded support, higher moment, central gap, or numerical cover
is assumed or obtained here.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Polynomial form of the actual rho-beta moment constraint. -/
theorem StandardizedLaw.beta_moment_polynomial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (1 + signedSecondMoment P ^ 2) ^ 2 ≤
      thirdAbsoluteMoment P ^ 2 * (1 - signedSecondMoment P ^ 2) := by
  have hb := hP.abs_signedSecondMoment_lt_one
  have hd : 0 < 1 - signedSecondMoment P ^ 2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  have hs : 0 < Real.sqrt (1 - signedSecondMoment P ^ 2) := Real.sqrt_pos.mpr hd
  have h := (div_le_iff₀ hs).mp hP.rho_ge_of_beta
  have hsq := pow_le_pow_left₀ (show 0 ≤ 1 + signedSecondMoment P ^ 2 by positivity) h 2
  rwa [mul_pow, Real.sq_sqrt hd.le] at hsq

/-- Polynomial form of the actual rho-gamma moment constraint. -/
theorem StandardizedLaw.gamma_moment_polynomial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (thirdSignedMoment P ^ 2 + 2) ^ 2 ≤
      thirdAbsoluteMoment P ^ 2 * (thirdSignedMoment P ^ 2 + 4) := by
  have hd : 0 < thirdSignedMoment P ^ 2 + 4 := by positivity
  have h := (div_le_iff₀ (Real.sqrt_pos.mpr hd)).mp hP.rho_ge_of_gamma
  have hsq := pow_le_pow_left₀ (show 0 ≤ thirdSignedMoment P ^ 2 + 2 by positivity) h 2
  rwa [mul_pow, Real.sq_sqrt hd.le] at hsq

/-- Both signed third-moment sums are strictly positive for an actual
standardized law. This also detects boxes with an impossible signed endpoint. -/
theorem StandardizedLaw.rho_add_sub_gamma_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 < thirdAbsoluteMoment P + thirdSignedMoment P ∧
      0 < thirdAbsoluteMoment P - thirdSignedMoment P := by
  obtain ⟨hp, hn⟩ := hP.pos_and_neg_thirdMoment_pos
  rw [posThirdMoment_eq hP] at hp
  rw [negThirdMoment_eq hP] at hn
  constructor <;> linarith

/-- Positive-sign polynomial constraint. The square-root bound is squared
only after its left side is proved nonnegative. -/
theorem StandardizedLaw.pos_gamma_moment_polynomial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (1 + signedSecondMoment P) ^ 3 ≤
      (thirdAbsoluteMoment P + thirdSignedMoment P) ^ 2 * (1 - signedSecondMoment P) := by
  obtain ⟨hb0, hb1⟩ := abs_lt.mp hP.abs_signedSecondMoment_lt_one
  have hp : 0 ≤ 1 + signedSecondMoment P := by linarith
  have hn : 0 < 1 - signedSecondMoment P := by linarith
  have hdiv : (1 + signedSecondMoment P) * Real.sqrt (1 + signedSecondMoment P) /
      Real.sqrt (1 - signedSecondMoment P) ≤ thirdAbsoluteMoment P + thirdSignedMoment P := by
    linarith only [hP.gamma_feasibility_bounds.1]
  have h := (div_le_iff₀ (Real.sqrt_pos.mpr hn)).mp hdiv
  have hsq := pow_le_pow_left₀ (mul_nonneg hp (Real.sqrt_nonneg _)) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hn.le] at hsq
  nlinarith only [hsq]

/-- Negative-sign polynomial constraint, proved directly in the actual
orientation; no reflection of a contact optimizer is used. -/
theorem StandardizedLaw.neg_gamma_moment_polynomial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (1 - signedSecondMoment P) ^ 3 ≤
      (thirdAbsoluteMoment P - thirdSignedMoment P) ^ 2 * (1 + signedSecondMoment P) := by
  obtain ⟨hb0, hb1⟩ := abs_lt.mp hP.abs_signedSecondMoment_lt_one
  have hp : 0 < 1 + signedSecondMoment P := by linarith
  have hn : 0 ≤ 1 - signedSecondMoment P := by linarith
  have hdiv : (1 - signedSecondMoment P) * Real.sqrt (1 - signedSecondMoment P) /
      Real.sqrt (1 + signedSecondMoment P) ≤ thirdAbsoluteMoment P - thirdSignedMoment P := by
    linarith only [hP.gamma_feasibility_bounds.2]
  have h := (div_le_iff₀ (Real.sqrt_pos.mpr hp)).mp hdiv
  have hsq := pow_le_pow_left₀ (mul_nonneg hn (Real.sqrt_nonneg _)) h 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hn, Real.sq_sqrt hp.le] at hsq
  nlinarith only [hsq]

/-- The gamma moment ratio is increasing in its nonnegative square argument.
This avoids an extra upper bound on rho in the cell test. -/
theorem gammaMomentRatio_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (x+2)^2/(x+4) ≤ (y+2)^2/(y+4) := by
  have hy : 0 ≤ y := hx.trans hxy
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h := mul_nonneg (sub_nonneg.mpr hxy)
    (show 0 ≤ x*y + 4*x + 4*y + 12 by positivity)
  nlinarith only [h]

/-- The minimum absolute beta on its interval yields a necessary polynomial
cell test. The upper rho endpoint is nonnegative because it bounds actual rho. -/
theorem StandardizedLaw.betaMomentCell_polynomial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r b₀ b₁ : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r) (hb : signedSecondMoment P ∈ Icc b₀ b₁) :
    (1 + intervalAbsLower b₀ b₁ ^ 2) ^ 2 ≤
      r ^ 2 * (1 - intervalAbsLower b₀ b₁ ^ 2) := by
  have hd0 := intervalAbsLower_nonneg b₀ b₁
  have hd := intervalAbsLower_le_abs hb.1 hb.2
  have hd2 : intervalAbsLower b₀ b₁ ^ 2 ≤ signedSecondMoment P ^ 2 := by
    nlinarith only [hd0, hd, sq_abs (signedSecondMoment P)]
  have hleft := pow_le_pow_left₀ (show 0 ≤ 1 + intervalAbsLower b₀ b₁ ^ 2 by positivity)
    (show 1 + intervalAbsLower b₀ b₁ ^ 2 ≤ 1 + signedSecondMoment P ^ 2 by linarith only [hd2]) 2
  have hbabs := hP.abs_signedSecondMoment_lt_one
  have hden : 0 ≤ 1 - signedSecondMoment P ^ 2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  have hr2 := pow_le_pow_left₀ (thirdAbsoluteMoment_nonneg P) hr 2
  have hright := mul_le_mul hr2
    (show 1 - signedSecondMoment P ^ 2 ≤ 1 - intervalAbsLower b₀ b₁ ^ 2 by linarith only [hd2])
    hden (sq_nonneg r)
  exact hleft.trans (hP.beta_moment_polynomial.trans hright)

/-- A whole gamma interval is constrained by its minimum absolute value.
No upper bound such as rho<=2 is needed for this monotone-ratio argument. -/
theorem StandardizedLaw.gammaMomentCell_polynomial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r g₀ g₁ : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r) (hg : thirdSignedMoment P ∈ Icc g₀ g₁) :
    (intervalAbsLower g₀ g₁ ^ 2 + 2) ^ 2 ≤
      r ^ 2 * (intervalAbsLower g₀ g₁ ^ 2 + 4) := by
  have hd0 := intervalAbsLower_nonneg g₀ g₁
  have hd := intervalAbsLower_le_abs hg.1 hg.2
  have hd2 : intervalAbsLower g₀ g₁ ^ 2 ≤ thirdSignedMoment P ^ 2 := by
    nlinarith only [hd0, hd, sq_abs (thirdSignedMoment P)]
  have hratio := gammaMomentRatio_mono (sq_nonneg (intervalAbsLower g₀ g₁)) hd2
  have hactual : (thirdSignedMoment P ^ 2+2)^2/(thirdSignedMoment P ^ 2+4) ≤
      thirdAbsoluteMoment P ^ 2 :=
    (div_le_iff₀ (by positivity)).mpr hP.gamma_moment_polynomial
  have hr2 := pow_le_pow_left₀ (thirdAbsoluteMoment_nonneg P) hr 2
  exact (div_le_iff₀ (by positivity)).mp (hratio.trans (hactual.trans hr2))

/-- A signed positive-side endpoint test. Maxima with zero prevent an
unjustified squaring of a possibly negative cell endpoint. -/
theorem StandardizedLaw.posGammaMomentCell_polynomial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r b₀ g₁ : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r) (hb : b₀ ≤ signedSecondMoment P)
    (hg : thirdSignedMoment P ≤ g₁) :
    max 0 (1+b₀)^3 ≤ max 0 (r+g₁)^2 * max 0 (1-b₀) := by
  obtain ⟨hb0, hb1⟩ := abs_lt.mp hP.abs_signedSecondMoment_lt_one
  have hβp : 0 ≤ 1 + signedSecondMoment P := by linarith
  have hβn : 0 ≤ 1 - signedSecondMoment P := by linarith
  have hl : max 0 (1+b₀) ≤ 1 + signedSecondMoment P := max_le hβp (by linarith only [hb])
  have hleft := pow_le_pow_left₀ (le_max_left 0 (1+b₀)) hl 3
  have hsum : thirdAbsoluteMoment P + thirdSignedMoment P ≤ max 0 (r+g₁) :=
    (by linarith only [hr, hg] : thirdAbsoluteMoment P + thirdSignedMoment P ≤ r+g₁).trans
      (le_max_right _ _)
  have hsum2 := pow_le_pow_left₀ hP.rho_add_sub_gamma_pos.1.le hsum 2
  have hright := mul_le_mul hsum2
    ((by linarith only [hb] : 1-signedSecondMoment P ≤ 1-b₀).trans (le_max_right 0 (1-b₀)))
    hβn (sq_nonneg (max 0 (r+g₁)))
  exact hleft.trans (hP.pos_gamma_moment_polynomial.trans hright)

/-- The negative-side test preserves the opposite beta and gamma endpoints. -/
theorem StandardizedLaw.negGammaMomentCell_polynomial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r b₁ g₀ : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r) (hb : signedSecondMoment P ≤ b₁)
    (hg : g₀ ≤ thirdSignedMoment P) :
    max 0 (1-b₁)^3 ≤ max 0 (r-g₀)^2 * max 0 (1+b₁) := by
  obtain ⟨hb0, hb1⟩ := abs_lt.mp hP.abs_signedSecondMoment_lt_one
  have hβp : 0 ≤ 1 + signedSecondMoment P := by linarith
  have hβn : 0 ≤ 1 - signedSecondMoment P := by linarith
  have hl : max 0 (1-b₁) ≤ 1 - signedSecondMoment P := max_le hβn (by linarith only [hb])
  have hleft := pow_le_pow_left₀ (le_max_left 0 (1-b₁)) hl 3
  have hsum : thirdAbsoluteMoment P - thirdSignedMoment P ≤ max 0 (r-g₀) :=
    (by linarith only [hr, hg] : thirdAbsoluteMoment P - thirdSignedMoment P ≤ r-g₀).trans
      (le_max_right _ _)
  have hsum2 := pow_le_pow_left₀ hP.rho_add_sub_gamma_pos.2.le hsum 2
  have hright := mul_le_mul hsum2
    ((by linarith only [hb] : 1+signedSecondMoment P ≤ 1+b₁).trans (le_max_right 0 (1+b₁)))
    hβp (sq_nonneg (max 0 (r-g₀)))
  exact hleft.trans (hP.neg_gamma_moment_polynomial.trans hright)

/-- Six necessary endpoint conditions for a closed signed moment box.
This predicate is deliberately not named feasibility: it does not construct
or characterize actual probability laws. -/
def polynomialMomentCellConditions (r b₀ b₁ g₀ g₁ : ℝ) : Prop :=
  (1+intervalAbsLower b₀ b₁^2)^2 ≤ r^2*(1-intervalAbsLower b₀ b₁^2) ∧
  (intervalAbsLower g₀ g₁^2+2)^2 ≤ r^2*(intervalAbsLower g₀ g₁^2+4) ∧
  max 0 (1+b₀)^3 ≤ max 0 (r+g₁)^2 * max 0 (1-b₀) ∧
  max 0 (1-b₁)^3 ≤ max 0 (r-g₀)^2 * max 0 (1+b₁) ∧
  0 < r+g₁ ∧ 0 < r-g₀

/-- Every actual standardized law in the closed box satisfies all six
polynomial/sign conditions, including laws with atoms at zero. -/
theorem StandardizedLaw.polynomialMomentCell_conditions {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r b₀ b₁ g₀ g₁ : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r)
    (hb : signedSecondMoment P ∈ Icc b₀ b₁) (hg : thirdSignedMoment P ∈ Icc g₀ g₁) :
    polynomialMomentCellConditions r b₀ b₁ g₀ g₁ := by
  refine ⟨hP.betaMomentCell_polynomial hr hb, hP.gammaMomentCell_polynomial hr hg,
    hP.posGammaMomentCell_polynomial hr hb.1 hg.2,
    hP.negGammaMomentCell_polynomial hr hb.2 hg.1, ?_, ?_⟩
  · linarith only [hP.rho_add_sub_gamma_pos.1, hr, hg.2]
  · linarith only [hP.rho_add_sub_gamma_pos.2, hr, hg.1]

/-- Failure of a necessary condition excludes the whole closed box. The
failure premise must itself be proved; sampled violations are insufficient. -/
theorem StandardizedLaw.not_mem_polynomialMomentCell {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r b₀ b₁ g₀ g₁ : ℝ}
    (hfail : ¬polynomialMomentCellConditions r b₀ b₁ g₀ g₁) :
    ¬(thirdAbsoluteMoment P ≤ r ∧ signedSecondMoment P ∈ Icc b₀ b₁ ∧
      thirdSignedMoment P ∈ Icc g₀ g₁) := by
  rintro ⟨hr, hb, hg⟩
  exact hfail (hP.polynomialMomentCell_conditions hr hb hg)

end BerryEsseen
