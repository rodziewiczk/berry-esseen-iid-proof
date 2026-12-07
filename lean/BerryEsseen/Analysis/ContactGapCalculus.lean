module

public import BerryEsseen.Analysis.ContactMajorant
public import BerryEsseen.Probability.ContaminationMoments
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Contact-majorant calculus on an interval

Differentiation of the actual cubic majorant, including at zero, and the
weighted integration-by-parts identity used on each support gap. These are
oriented interval integrals; no ordering or probability hypothesis is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The actual manuscript majorant has this derivative even at zero;
the existing absolute-cube derivative handles that point without exclusion. -/
theorem hasDerivAt_contactMajorant (n : ℕ) (hn : 0 < n)
    (H c rho beta F t : ℝ) :
    HasDerivAt (contactMajorant n H c rho beta F)
      ((-((n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * beta)
        - (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * rho) * t
        + 3 * c * t * |t|) / ((n : ℝ) * Real.sqrt (n : ℝ))) t := by
  let phi := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hd := (((hasDerivAt_const t
      (F + (H * phi + c * rho) / (2 * (n : ℝ) * Real.sqrt (n : ℝ)))).sub
    ((hasDerivAt_id t).const_mul
      (((n : ℝ) * phi + 3 * c * beta) / ((n : ℝ) * Real.sqrt (n : ℝ))))).sub
    (((hasDerivAt_id t).pow 2).const_mul
      ((H * phi + 3 * c * rho) / (2 * (n : ℝ) * Real.sqrt (n : ℝ))))).add
    ((hasDerivAt_abs_cube t).const_mul (c / ((n : ℝ) * Real.sqrt (n : ℝ))))
  change HasDerivAt (contactMajorant n H c rho beta F) _ t at hd
  convert hd using 1
  dsimp [phi]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hn0, hs0]
  ring

/-- Explicit zero specialization prevents an unnoticed nonzero-point premise. -/
theorem hasDerivAt_contactMajorant_zero (n : ℕ) (hn : 0 < n)
    (H c rho beta F : ℝ) :
    HasDerivAt (contactMajorant n H c rho beta F)
      (-((n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3 * c * beta) /
        ((n : ℝ) * Real.sqrt (n : ℝ))) 0 := by
  simpa only [mul_zero, zero_mul, sub_zero, add_zero] using
    hasDerivAt_contactMajorant n hn H c rho beta F 0


/-- Continuity of the actual contact majorant as a function of displacement. -/
@[fun_prop] theorem continuous_contactMajorant (n : ℕ) (H c rho beta F : ℝ) :
    Continuous (contactMajorant n H c rho beta F) := by
  unfold contactMajorant
  fun_prop

/-- Integration by parts against distance from the left endpoint. The
right-endpoint subtraction cancels the boundary term. -/
theorem integral_sub_endpoint_eq_neg_integral_mul_deriv
    {q q' : ℝ → ℝ} (hq : ∀ t, HasDerivAt q (q' t) t)
    (hq' : Continuous q') (u v : ℝ) :
    (∫ t in u..v, q t - q v) = -(∫ t in u..v, (t-u) * q' t) := by
  have hc : Continuous q := continuous_iff_continuousAt.mpr fun t => (hq t).continuousAt
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := fun t : ℝ => t-u) (u' := fun _ => 1) (v := q) (v' := q')
    (a := u) (b := v) (by fun_prop) hc.continuousOn
    (fun t _ => (hasDerivAt_id t).sub_const u) (fun t _ => hq t)
    (continuous_const.intervalIntegrable u v) (hq'.intervalIntegrable u v)
  simp only [sub_self, zero_mul, sub_zero, one_mul] at h
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable u v)
    (continuous_const.intervalIntegrable u v), intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  linarith

/-- The exact three-kernel integral formula for the current cubic majorant.
In particular, the sign of the last term is negative, and the quadratic gap
charge acquires the factor one half. -/
theorem integral_contactMajorant_sub_endpoint (n : ℕ) (hn : 0 < n)
    (H c rho beta F u v : ℝ) :
    (∫ t in u..v, contactMajorant n H c rho beta F t -
      contactMajorant n H c rho beta F v) =
    ((n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3*c*beta) /
      ((n : ℝ) * Real.sqrt (n : ℝ)) * (v-u)^2 / 2 +
    (H * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) + 3*c*rho) /
      ((n : ℝ) * Real.sqrt (n : ℝ)) * (∫ t in u..v, (t-u)*t) -
    (3*c / ((n : ℝ) * Real.sqrt (n : ℝ))) * (∫ t in u..v, (t-u)*t*|t|) := by
  let phi := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  let a := ((n : ℝ)*phi + 3*c*beta) / ((n : ℝ)*Real.sqrt (n : ℝ))
  let b := (H*phi + 3*c*rho) / ((n : ℝ)*Real.sqrt (n : ℝ))
  let k := 3*c / ((n : ℝ)*Real.sqrt (n : ℝ))
  have hd (t : ℝ) : HasDerivAt (contactMajorant n H c rho beta F)
      (-a - b*t + k*t*|t|) t := by
    convert hasDerivAt_contactMajorant n hn H c rho beta F t using 1
    dsimp [a,b,k,phi]
    ring
  have hFTC := integral_sub_endpoint_eq_neg_integral_mul_deriv hd
    (by fun_prop : Continuous (fun t : ℝ => -a-b*t+k*t*|t|)) u v
  have hid : (∫ t in u..v, t-u) = (v-u)^2/2 := by
    rw [intervalIntegral.integral_sub (f := fun t : ℝ => t) (g := fun _ => u)
      (continuous_id.intervalIntegrable u v)
      (continuous_const.intervalIntegrable u v), integral_id,
      intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  calc
    (∫ t in u..v, contactMajorant n H c rho beta F t -
        contactMajorant n H c rho beta F v) =
        ∫ t in u..v, a*(t-u) + b*((t-u)*t) - k*((t-u)*t*|t|) := by
      rw [hFTC, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro t _
      ring
    _ = a * ((v-u)^2/2) + b * (∫ t in u..v, (t-u)*t) -
        k * (∫ t in u..v, (t-u)*t*|t|) := by
      rw [intervalIntegral.integral_sub ((by fun_prop : Continuous
          (fun t : ℝ => a*(t-u)+b*((t-u)*t))).intervalIntegrable u v)
          ((by fun_prop : Continuous (fun t : ℝ => k*((t-u)*t*|t|))).intervalIntegrable u v),
        intervalIntegral.integral_add ((by fun_prop : Continuous
          (fun t : ℝ => a*(t-u))).intervalIntegrable u v)
          ((by fun_prop : Continuous (fun t : ℝ => b*((t-u)*t))).intervalIntegrable u v),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, hid]
    _ = _ := by dsimp [a,b,k,phi]; ring

end BerryEsseen
