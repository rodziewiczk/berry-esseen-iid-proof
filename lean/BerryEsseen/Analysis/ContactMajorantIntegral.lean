module

public import BerryEsseen.Analysis.ContactGapCalculus
public import BerryEsseen.Analysis.GapPotentialAndCentralRect

/-!
# Integrating the contact majorant against the actual zero-bias density

The polynomial integrals are computed from the same law's signed third,
fourth and fifth absolute moments. Actual integrability hypotheses are
retained; no totalized moment value is treated as an integrability proof.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The zero-bias density times a linear combination of `1`, `t`, `t²` and
`|t|³` is integrable under the corresponding actual moment hypotheses. -/
theorem StandardizedLaw.integrable_zeroBias_mul_cubic {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    (h5 : Integrable (fun x : ℝ => |x|^5) (P : Measure ℝ))
    (a0 a1 a2 a3 : ℝ) :
    Integrable (fun t : ℝ => zeroBiasDensity P t *
      (a0 + a1*t + a2*t^2 + a3*|t|^3)) volume := by
  have h0 := hP.integral_zeroBiasDensity.1
  have h1 := hP.integral_abs_and_id_mul_zeroBiasDensity.2.1
  have h2 := (hP.integral_sq_mul_zeroBiasDensity h4).1
  have h3 := (hP.integral_abs_cube_mul_zeroBiasDensity h5).1
  have h := (((h0.const_mul a0).add (h1.const_mul a1)).add
    (h2.const_mul a2)).add (h3.const_mul a3)
  apply h.congr
  exact Filter.Eventually.of_forall fun t => by dsimp; ring

/-- Exact integral of the cubic basis against the actual zero-bias density. -/
theorem StandardizedLaw.integral_zeroBias_mul_cubic {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    (h5 : Integrable (fun x : ℝ => |x|^5) (P : Measure ℝ))
    (a0 a1 a2 a3 : ℝ) :
    (∫ t : ℝ, zeroBiasDensity P t * (a0+a1*t+a2*t^2+a3*|t|^3)) =
      a0 + a1*thirdSignedMoment P/2 + a2*fourthMoment P/3 +
        a3*fifthAbsoluteMoment P/4 := by
  have h0 := hP.integral_zeroBiasDensity.1
  have h1 := hP.integral_abs_and_id_mul_zeroBiasDensity.2.1
  have h2 := (hP.integral_sq_mul_zeroBiasDensity h4).1
  have h3 := (hP.integral_abs_cube_mul_zeroBiasDensity h5).1
  have heq (t : ℝ) : zeroBiasDensity P t * (a0+a1*t+a2*t^2+a3*|t|^3) =
      a0*zeroBiasDensity P t + a1*(t*zeroBiasDensity P t) +
        a2*(zeroBiasDensity P t*t^2) + a3*(zeroBiasDensity P t*|t|^3) := by ring
  simp_rw [heq]
  rw [integral_add
      (f := fun t => a0*zeroBiasDensity P t + a1*(t*zeroBiasDensity P t) +
        a2*(zeroBiasDensity P t*t^2))
      (g := fun t => a3*(zeroBiasDensity P t*|t|^3))
      (((h0.const_mul a0).add (h1.const_mul a1)).add (h2.const_mul a2))
      (h3.const_mul a3),
    integral_add
      (f := fun t => a0*zeroBiasDensity P t + a1*(t*zeroBiasDensity P t))
      (g := fun t => a2*(zeroBiasDensity P t*t^2))
      ((h0.const_mul a0).add (h1.const_mul a1)) (h2.const_mul a2),
    integral_add (f := fun t => a0*zeroBiasDensity P t)
      (g := fun t => a1*(t*zeroBiasDensity P t)) (h0.const_mul a0) (h1.const_mul a1),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hP.integral_zeroBiasDensity.2.2.2]
  have hm1 : (∫ t : ℝ, t*zeroBiasDensity P t) = thirdSignedMoment P/2 := by
    linarith [hP.integral_abs_and_id_mul_zeroBiasDensity.2.2.2]
  have hm2 : (∫ t : ℝ, zeroBiasDensity P t*t^2) = fourthMoment P/3 := by
    linarith [(hP.integral_sq_mul_zeroBiasDensity h4).2]
  have hm3 : (∫ t : ℝ, zeroBiasDensity P t*|t|^3) = fifthAbsoluteMoment P/4 := by
    linarith [(hP.integral_abs_cube_mul_zeroBiasDensity h5).2]
  rw [hm1,hm2,hm3]
  ring

/-- The contact polynomial is integrable against the zero-bias density for
arbitrary supplied scalar coefficients; no moment identification is needed. -/
theorem StandardizedLaw.integrable_zeroBias_mul_contactMajorant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    (h5 : Integrable (fun x : ℝ => |x|^5) (P : Measure ℝ))
    (n : ℕ) (H c rho beta F : ℝ) :
    Integrable (fun t : ℝ => zeroBiasDensity P t * contactMajorant n H c rho beta F t)
      volume := by
  let phi := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hi := hP.integrable_zeroBias_mul_cubic h4 h5
    (F+(H*phi+c*rho)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))
    (-((n : ℝ)*phi+3*c*beta)/((n : ℝ)*Real.sqrt (n : ℝ)))
    (-(H*phi+3*c*rho)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))
    (c/((n : ℝ)*Real.sqrt (n : ℝ)))
  apply hi.congr
  exact Filter.Eventually.of_forall fun t => by dsimp [contactMajorant,phi]; ring

/-- The direct polynomial part of the optimizer conservation identity.
Every moment on the right belongs to the same actual law. -/
theorem StandardizedLaw.integral_zeroBias_mul_contactMajorant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    (h5 : Integrable (fun x : ℝ => |x|^5) (P : Measure ℝ))
    (n : ℕ) (hn : 0 < n) (H c F : ℝ) :
    (∫ t : ℝ, zeroBiasDensity P t *
      contactMajorant n H c (thirdAbsoluteMoment P) (signedSecondMoment P) F t) =
      F-thirdSignedMoment P*gaussianPDFReal 0 1 (H/Real.sqrt (n : ℝ)) /
        (2*Real.sqrt (n : ℝ)) +
      (H*gaussianPDFReal 0 1 (H/Real.sqrt (n : ℝ))*(3-fourthMoment P)/6 +
        c*kqMoment P) / ((n : ℝ)*Real.sqrt (n : ℝ)) := by
  let phi := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hi := hP.integral_zeroBias_mul_cubic h4 h5
    (F+(H*phi+c*thirdAbsoluteMoment P)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))
    (-((n : ℝ)*phi+3*c*signedSecondMoment P)/((n : ℝ)*Real.sqrt (n : ℝ)))
    (-(H*phi+3*c*thirdAbsoluteMoment P)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))
    (c/((n : ℝ)*Real.sqrt (n : ℝ)))
  have heq : (fun t : ℝ => zeroBiasDensity P t *
      contactMajorant n H c (thirdAbsoluteMoment P) (signedSecondMoment P) F t) =
    fun t : ℝ => zeroBiasDensity P t *
      ((F+(H*phi+c*thirdAbsoluteMoment P)/(2*(n : ℝ)*Real.sqrt (n : ℝ))) +
        (-((n : ℝ)*phi+3*c*signedSecondMoment P)/((n : ℝ)*Real.sqrt (n : ℝ)))*t +
        (-(H*phi+3*c*thirdAbsoluteMoment P)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))*t^2 +
        (c/((n : ℝ)*Real.sqrt (n : ℝ)))*|t|^3) := by
    funext t
    dsimp [contactMajorant,phi]
    ring
  rw [heq,hi]
  dsimp [phi,kqMoment,kqFromMoments]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hn0,hs0]
  ring

end BerryEsseen
