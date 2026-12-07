module

public import BerryEsseen.Analysis.ContactMajorant
public import BerryEsseen.Analysis.RadialPricingAndKBounds

/-!
# The weighted contact-majorant integral

Integrating the actual contact polynomial against X dP supplies the K1
combination in the conservation argument. Fourth-moment integrability is
explicit; no attainment assumption is needed for this polynomial identity.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

private theorem integral_id_mul_cubic_basis {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (a0 a1 a2 a3 : ℝ) :
    Integrable (fun x : ℝ => x * (a0 + a1*x + a2*x^2 + a3*|x|^3))
      (P : Measure ℝ) ∧
    (∫ x : ℝ, x * (a0 + a1*x + a2*x^2 + a3*|x|^3) ∂(P : Measure ℝ)) =
      a1 + a2 * thirdSignedMoment P + a3 * signedFourthMoment P := by
  have h0 := hP.integrable_id.const_mul a0
  have h1 := hP.integrable_sq.const_mul a1
  have h2 := hP.integrable_cube.const_mul a2
  have h3 := (integrable_mul_abs_cube_of_fourth h4).const_mul a3
  have heq (x : ℝ) : x * (a0 + a1*x + a2*x^2 + a3*|x|^3) =
      a0*x + a1*x^2 + a2*x^3 + a3*(x*|x|^3) := by ring
  constructor
  · apply (((h0.add h1).add h2).add h3).congr
    exact Filter.Eventually.of_forall fun x => (heq x).symm
  · simp_rw [heq]
    rw [integral_add (f := fun x => a0*x + a1*x^2 + a2*x^3)
        (g := fun x => a3*(x*|x|^3)) ((h0.add h1).add h2) h3,
      integral_add (f := fun x => a0*x + a1*x^2) (g := fun x => a2*x^3)
        (h0.add h1) h2,
      integral_add (f := fun x => a0*x) (g := fun x => a1*x^2) h0 h1,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      hP.mean_zero, hP.second_moment_one]
    simp only [thirdSignedMoment, signedFourthMoment, mul_zero, mul_one, zero_add]

/-- A genuine fourth moment makes X Q(X) integrable for arbitrary coefficients. -/
theorem StandardizedLaw.integrable_id_mul_contactMajorant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (n : ℕ) (H c rho beta F : ℝ) :
    Integrable (fun x : ℝ => x * contactMajorant n H c rho beta F x)
      (P : Measure ℝ) := by
  let phi := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hi := (integral_id_mul_cubic_basis hP h4
    (F + (H*phi+c*rho)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))
    (-((n : ℝ)*phi+3*c*beta)/((n : ℝ)*Real.sqrt (n : ℝ)))
    (-(H*phi+3*c*rho)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))
    (c/((n : ℝ)*Real.sqrt (n : ℝ)))).1
  apply hi.congr
  exact Filter.Eventually.of_forall fun x => by dsimp [contactMajorant, phi]; ring

/-- The weighted-contact polynomial identity, with all moments from one law. -/
theorem StandardizedLaw.integral_id_mul_contactMajorant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (n : ℕ) (hn : 0 < n) (H c F : ℝ) :
    (∫ x : ℝ, x * contactMajorant n H c (thirdAbsoluteMoment P)
      (signedSecondMoment P) F x ∂(P : Measure ℝ)) =
      -gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) / Real.sqrt (n : ℝ) +
      (c*k1Moment P - thirdSignedMoment P*H*
        gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))/2) /
          ((n : ℝ)*Real.sqrt (n : ℝ)) := by
  let phi := gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))
  have hi := (integral_id_mul_cubic_basis hP h4
    (F + (H*phi+c*thirdAbsoluteMoment P)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))
    (-((n : ℝ)*phi+3*c*signedSecondMoment P)/((n : ℝ)*Real.sqrt (n : ℝ)))
    (-(H*phi+3*c*thirdAbsoluteMoment P)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))
    (c/((n : ℝ)*Real.sqrt (n : ℝ)))).2
  have heq : (fun x : ℝ => x * contactMajorant n H c (thirdAbsoluteMoment P)
      (signedSecondMoment P) F x) = fun x : ℝ => x *
      ((F+(H*phi+c*thirdAbsoluteMoment P)/(2*(n : ℝ)*Real.sqrt (n : ℝ))) +
       (-((n : ℝ)*phi+3*c*signedSecondMoment P)/((n : ℝ)*Real.sqrt (n : ℝ)))*x +
       (-(H*phi+3*c*thirdAbsoluteMoment P)/(2*(n : ℝ)*Real.sqrt (n : ℝ)))*x^2 +
       (c/((n : ℝ)*Real.sqrt (n : ℝ)))*|x|^3) := by
    funext x
    dsimp [contactMajorant, phi]
    ring
  rw [heq, hi]
  dsimp [phi, k1Moment, k1FromMoments]
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp [hn0, hs0]
  ring

end BerryEsseen
