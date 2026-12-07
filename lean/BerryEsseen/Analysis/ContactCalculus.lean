module

public import BerryEsseen.Analysis.GaussianPhase
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic.FieldSimp

/-!
# Scalar calculus for the contact inequality

This module performs only the normalization/quotient calculation. Its event,
variance and centered-moment derivatives are explicit inputs; the probability
modules construct those inputs for the actual contaminated law.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BerryEsseen

/-- The contact expression at a specified contamination point. `H` is raw,
`F` is the original closed probability, and `h` is the one-point replacement
probability. No sign restriction is imposed on `H` or `y`. -/
def contactExpression (n : ℕ) (H c rho beta F h y : ℝ) : ℝ :=
  (n : ℝ) * Real.sqrt (n : ℝ) * (h - F) +
    (n : ℝ) * y * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
    (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * rho) / 2 *
      (y ^ 2 - 1) - c * (|y| ^ 3 - rho - 3 * y * beta)

/-- The standardized score expressed through raw event probability, raw
variance, and centered third absolute moment. -/
def normalizedVariationRatio (n : ℕ) (H y : ℝ) (v A R : ℝ → ℝ) (e : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) * Real.sqrt (v e) ^ 3 / R e *
    (A e - gaussianCDF ((H - (n : ℝ) * e * y) /
      (Real.sqrt (n : ℝ) * Real.sqrt (v e))))

theorem normalizedVariationRatio_zero (n : ℕ) (H y : ℝ) (v A R : ℝ → ℝ)
    {F rho : ℝ} (hv : v 0 = 1) (hA : A 0 = F) (hR : R 0 = rho) :
    normalizedVariationRatio n H y v A R 0 =
      Real.sqrt (n : ℝ) / rho * (F - gaussianCDF (H / Real.sqrt (n : ℝ))) := by
  simp [normalizedVariationRatio, hv, hA, hR]

/-- Exact derivative with the positive variance and moment denominators
checked at zero. The one-sided maximality argument is separate. -/
theorem hasDerivAt_normalizedVariationRatio
    (n : ℕ) (hn : 0 < n) (H y c rho beta F h : ℝ)
    (v A R : ℝ → ℝ) (hrho : 0 < rho)
    (hv0 : v 0 = 1) (hA0 : A 0 = F) (hR0 : R 0 = rho)
    (hv : HasDerivAt v (y ^ 2 - 1) 0)
    (hA : HasDerivAt A ((n : ℝ) * (h - F)) 0)
    (hR : HasDerivAt R (|y| ^ 3 - rho - 3 * y * beta) 0)
    (hc : Real.sqrt (n : ℝ) / rho *
      (F - gaussianCDF (H / Real.sqrt (n : ℝ))) = c) :
    HasDerivAt (normalizedVariationRatio n H y v A R)
      (contactExpression n H c rho beta F h y / rho) 0 := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hu : HasDerivAt (fun e => Real.sqrt (v e)) ((y ^ 2 - 1) / 2) 0 := by
    simpa [hv0] using hv.sqrt (by simp [hv0])
  have hnum : HasDerivAt (fun e : ℝ => H - (n : ℝ) * e * y) (-(n : ℝ) * y) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).const_mul (n : ℝ)).mul_const y).const_sub H
  have hz := hnum.div (hu.const_mul (Real.sqrt (n : ℝ))) (by simp [hv0, hs.ne'])
  have hg := (hasDerivAt_gaussianCDF
    ((H - (n : ℝ) * 0 * y) / (Real.sqrt (n : ℝ) * Real.sqrt (v 0)))).comp 0 hz
  have hpref := ((hu.pow 3).const_mul (Real.sqrt (n : ℝ))).div hR (by simp [hR0, hrho.ne'])
  have hd := hpref.mul (hA.sub hg)
  change HasDerivAt (normalizedVariationRatio n H y v A R) _ 0 at hd
  convert hd using 1
  rw [← hc]
  dsimp only [Pi.div_apply, Pi.pow_apply, Pi.sub_apply, Function.comp_apply]
  simp only [contactExpression, hv0, hA0, hR0, Real.sqrt_one, one_pow,
    mul_one, mul_zero]
  field_simp [hs.ne', hrho.ne']
  ring_nf

/-- A differentiable scalar extension with a right-hand local maximum has
nonpositive derivative. Only the right-hand parameter range is used. -/
theorem derivative_nonpos_of_eventually_right_le {f : ℝ → ℝ} {d : ℝ}
    (hd : HasDerivAt f d 0) (hm : ∀ᶠ e in 𝓝[>] (0 : ℝ), f e ≤ f 0) : d ≤ 0 := by
  have ht : Tendsto (slope f 0) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    exact (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Set.Ioi 0)).mp
      hd.hasDerivWithinAt
  apply le_of_tendsto ht
  filter_upwards [hm, self_mem_nhdsWithin] with e he hepos
  simp only [slope_def_field, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) (le_of_lt hepos)

end BerryEsseen
