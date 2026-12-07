module

public import BerryEsseen.Probability.Basic
public import BerryEsseen.Analysis.ConditionalMeanK1
public import BerryEsseen.Certificates.RadialAndKCancelCerts
public import Mathlib.Tactic.FieldSimp

/-!
# Radial pricing, simplex resource pricing, and certified `K_1`/`K_q` bounds

This file connects the algebraic and bivariate Bernstein certificates in
`BerryEsseen/Certificates/RadialAndKCancelCerts.lean` (`C40`–`C43`, `C59`–`C61`)
to actual Borel probability measures `P : ProbabilityMeasure ℝ` satisfying
`StandardizedLaw P` (`E X = 0`, `E X^2 = 1`, `rho = E |X|^3 < ∞`):

1. **Lemma `j:local:re:pricing` (`sections/acquisition.tex`, radial `μ_0` part and
   simplex resource pricing `j:local:re:simplex`):**
   with `radialPricingDensity x = (|x| - 1)^2 * (|x| + 1/2) ≥ 0`,
   - `∫ radialPricingDensity ∂P = rho - 1` (`C40`),
   - `M_4 - 1 = ∫ ((|x| + 1)^2 / (|x| + 1/2)) * radialPricingDensity x ∂P` (`C41`),
   - `M_5 - 1 = ∫ ((|x|^3 + 2|x|^2 + 3|x| + 3/2) / (|x| + 1/2)) * radialPricingDensity x ∂P` (`C42`),
   - `K_1 + 3 * rho * beta = ∫ (sgn(x) |x| (|x| + 2 - 3 rho / 2) / (|x| + 1/2)) * radialPricingDensity x ∂P` (`C43`, independent of `sgn(0)`),
   - discrete simplex pricing `∑ b_i z_i ≤ r * max {0, b_1/a_1, ..., b_k/a_k}` for `z_i ≥ 0`, `a_i > 0`, `∑ a_i z_i ≤ r`.

2. **Anchor `j:local:mom:K-cancellation` (`C59` and `C60`):**
   for any `StandardizedLaw P` supported a.e. in `[-6, 6]` with `rho ≤ 37/20`,
   `|K_1(P) + 3 * rho * beta| ≤ (96 - 18 * rho) * (rho - 1) / 13`.

3. **Anchor `j:local:mom:K-bounds` (`C61` and radial `M_4`/`M_5` comparison):**
   all five certified inequalities for `|K_1|`, `K_1`, `-K_1`, and `-K_q` on
   actual standardized laws.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen

/-! ## Signed and higher moments on `ProbabilityMeasure ℝ` (`sections/core.tex`) -/

/-- Signed second moment `beta = E[X |X|]` (`sections/core.tex`, line 4). -/
def signedSecondMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, x * |x| ∂(P : Measure ℝ)

/-- Signed third moment `gamma = E[X^3]` (`sections/core.tex`, line 4). -/
def thirdSignedMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, x ^ 3 ∂(P : Measure ℝ)

/-- Fourth moment `M_4 = mu_4 = E[X^4]` (`sections/core.tex`, line 299). -/
def fourthMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, x ^ 4 ∂(P : Measure ℝ)

/-- Signed fourth moment `E[X |X|^3]` (`sections/core.tex`, line 302). -/
def signedFourthMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, x * |x| ^ 3 ∂(P : Measure ℝ)

/-- Fifth absolute moment `M_5 = eta_5 = E[|X|^5]` (`sections/core.tex`, line 299). -/
def fifthAbsoluteMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, |x| ^ 5 ∂(P : Measure ℝ)

/-- Fourth-order signed moment combination
`K_1(P) = E[X |X|^3] - 3 * beta - (3/2) * rho * gamma` (`sections/core.tex`, line 302). -/
def k1Moment (P : ProbabilityMeasure ℝ) : ℝ :=
  k1FromMoments (signedFourthMoment P) (signedSecondMoment P)
    (thirdAbsoluteMoment P) (thirdSignedMoment P)

/-- Scalar formula `K_q = eta_5 / 4 - rho * mu_4 / 2 - 3 * beta * gamma / 2 + rho / 2`
(`sections/core.tex`, line 301; `sections/acquisition.tex`, line 486). -/
def kqFromMoments (eta5 rho mu4 beta gamma : ℝ) : ℝ :=
  eta5 / 4 - rho * mu4 / 2 - 3 * beta * gamma / 2 + rho / 2

/-- Measure-level `K_q(P)` functional (`sections/core.tex`, line 301). -/
def kqMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  kqFromMoments (fifthAbsoluteMoment P) (thirdAbsoluteMoment P)
    (fourthMoment P) (signedSecondMoment P) (thirdSignedMoment P)

/-- Density `(|x| - 1)^2 * (|x| + 1/2)` of the nonnegative radial measure `dμ_0`
with respect to `P` in Lemma `j:local:re:pricing`. -/
def radialPricingDensity (x : ℝ) : ℝ :=
  (|x| - 1) ^ 2 * (|x| + 1 / 2)

/-! ## Integrability and elementary moment bounds -/

/-- For every standardized law, `x ↦ x * |x|` is integrable (`|x * |x|| = x^2`). -/
theorem StandardizedLaw.integrable_mul_abs {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : Integrable (fun x : ℝ => x * |x|) (P : Measure ℝ) := by
  refine hP.integrable_sq.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq_abs]
  ring_nf
  exact le_rfl

/-- For every standardized law, `x ↦ x^3` is integrable (`|x^3| = |x|^3`). -/
theorem StandardizedLaw.integrable_cube {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : Integrable (fun x : ℝ => x ^ 3) (P : Measure ℝ) := by
  refine hP.integrable_abs_cube.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-- Finite fourth moment implies integrability of `x ↦ x * |x|^3`. -/
theorem integrable_mul_abs_cube_of_fourth {P : ProbabilityMeasure ℝ}
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => x * |x| ^ 3) (P : Measure ℝ) := by
  refine h4.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  have hid : |x| * |x| ^ 3 = (|x| ^ 2) ^ 2 := by ring
  rw [hid, sq_abs]
  ring_nf
  exact le_rfl

/-- Finite fifth absolute moment implies integrability of `x ↦ x^4`. -/
theorem integrable_fourth_of_abs_fifth {P : ProbabilityMeasure ℝ}
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := by
  have hc : Integrable (fun x : ℝ => ‖x‖ ^ 5) (P : Measure ℝ) := by
    simpa only [Real.norm_eq_abs] using h5
  have hs := integrable_norm_pow_of_le
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : ℝ => x) (P : Measure ℝ))
    (by norm_num : 4 ≤ 5) hc
  have heq : (fun x : ℝ => ‖id x‖ ^ 4) = (fun x : ℝ => x ^ 4) := by
    funext x
    rw [id_eq, Real.norm_eq_abs]
    have hid : |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    rw [hid, sq_abs]
    ring
  rwa [heq] at hs

/-- Almost-everywhere bounded support `|x| ≤ R` implies integrability of
every absolute moment `|x|^k` under a probability measure. -/
theorem integrable_abs_pow_of_ae_abs_le {P : ProbabilityMeasure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k) (P : Measure ℝ) := by
  refine (integrable_const (R ^ k)).mono' (by fun_prop) ?_
  filter_upwards [hsupp] with x hx
  rw [Real.norm_eq_abs, abs_pow, abs_abs]
  exact pow_le_pow_left₀ (abs_nonneg x) hx k

/-- Almost-everywhere bounded support `|x| ≤ R` implies integrability of `x^4`. -/
theorem integrable_fourth_of_ae_abs_le {P : ProbabilityMeasure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
  integrable_fourth_of_abs_fifth (integrable_abs_pow_of_ae_abs_le hsupp 5)

/-- For every standardized law, `|beta| = |E[X |X|]| ≤ E[X^2] = 1`. -/
theorem StandardizedLaw.abs_signedSecondMoment_le_one {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : |signedSecondMoment P| ≤ 1 := by
  unfold signedSecondMoment
  calc
    |∫ x : ℝ, x * |x| ∂(P : Measure ℝ)| = ‖∫ x : ℝ, x * |x| ∂(P : Measure ℝ)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : ℝ, ‖x * |x|‖ ∂(P : Measure ℝ) := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ) := by
      congr 1; funext x
      rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq_abs]
      ring
    _ = 1 := hP.second_moment_one

/-- For every probability measure, `|gamma| = |E[X^3]| ≤ E[|X|^3] = rho`. -/
theorem abs_thirdSignedMoment_le_thirdAbsoluteMoment (P : ProbabilityMeasure ℝ) :
    |thirdSignedMoment P| ≤ thirdAbsoluteMoment P := by
  unfold thirdSignedMoment thirdAbsoluteMoment
  calc
    |∫ x : ℝ, x ^ 3 ∂(P : Measure ℝ)| = ‖∫ x : ℝ, x ^ 3 ∂(P : Measure ℝ)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : ℝ, ‖x ^ 3‖ ∂(P : Measure ℝ) := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, |x| ^ 3 ∂(P : Measure ℝ) := by
      congr 1; funext x
      rw [Real.norm_eq_abs, abs_pow]

/-! ## Lemma `j:local:re:pricing`: Radial `μ_0` identities (`C40`–`C43`) and simplex pricing -/

/-- Nonnegativity of the radial pricing density `(|x| - 1)^2 * (|x| + 1/2)`. -/
theorem radialPricingDensity_nonneg (x : ℝ) : 0 ≤ radialPricingDensity x := by
  unfold radialPricingDensity
  positivity

/-- Strict positivity of the radial denominator `|x| + 1/2 > 0` for every real `x`. -/
theorem abs_add_half_pos (x : ℝ) : 0 < |x| + 1 / 2 := by
  positivity

/-- Pointwise radial density expansion from `CERT-ATLAS-RADIAL-MASS` (`C40`). -/
theorem radialPricingDensity_eq (x : ℝ) :
    radialPricingDensity x = |x| ^ 3 - (3 / 2 : ℝ) * x ^ 2 + 1 / 2 := by
  unfold radialPricingDensity
  rw [certAtlasRadialMass |x|, sq_abs]

/-- Integrability of `radialPricingDensity` under any `StandardizedLaw`. -/
theorem StandardizedLaw.integrable_radialPricingDensity {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : Integrable radialPricingDensity (P : Measure ℝ) := by
  have heq : radialPricingDensity = fun x : ℝ => |x| ^ 3 - (3 / 2 : ℝ) * x ^ 2 + 1 / 2 := by
    funext x; exact radialPricingDensity_eq x
  rw [heq]
  exact (hP.integrable_abs_cube.sub (hP.integrable_sq.const_mul (3 / 2 : ℝ))).add
    (integrable_const (1 / 2 : ℝ))

/-- Lemma `j:local:re:pricing`, first radial identity (`μ_0(ℝ) = rho - 1`, via `C40`):
for every standardized law `P`, `∫ radialPricingDensity ∂P = thirdAbsoluteMoment P - 1`. -/
theorem StandardizedLaw.integral_radialPricingDensity {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, radialPricingDensity x ∂(P : Measure ℝ)) = thirdAbsoluteMoment P - 1 := by
  have heq : radialPricingDensity = fun x : ℝ => |x| ^ 3 - (3 / 2 : ℝ) * x ^ 2 + 1 / 2 := by
    funext x; exact radialPricingDensity_eq x
  have hsub : Integrable (fun x : ℝ => |x| ^ 3 - (3 / 2 : ℝ) * x ^ 2) (P : Measure ℝ) :=
    hP.integrable_abs_cube.sub (hP.integrable_sq.const_mul (3 / 2 : ℝ))
  rw [heq, integral_add hsub (integrable_const (1 / 2 : ℝ)),
    integral_sub hP.integrable_abs_cube (hP.integrable_sq.const_mul (3 / 2 : ℝ)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    hP.second_moment_one]
  change thirdAbsoluteMoment P - (3 / 2 : ℝ) * 1 + 1 * (1 / 2 : ℝ) = thirdAbsoluteMoment P - 1
  ring

/-- Lemma `j:local:re:pricing`, second radial identity (`M_4 - 1`, via `C41`). -/
theorem StandardizedLaw.fourthMoment_sub_one_eq_radial_integral {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    fourthMoment P - 1 =
      ∫ x : ℝ, ((|x| + 1) ^ 2 / (|x| + 1 / 2)) * radialPricingDensity x ∂(P : Measure ℝ) := by
  have heq : (fun x : ℝ => ((|x| + 1) ^ 2 / (|x| + 1 / 2)) * radialPricingDensity x) =
      fun x : ℝ => x ^ 4 - 2 * x ^ 2 + 1 := by
    funext x
    unfold radialPricingDensity
    have hden : |x| + 1 / 2 ≠ 0 := (abs_add_half_pos x).ne'
    have hcancel : ((|x| + 1) ^ 2 / (|x| + 1 / 2)) * ((|x| - 1) ^ 2 * (|x| + 1 / 2)) =
        (|x| - 1) ^ 2 * (|x| + 1) ^ 2 := by
      field_simp [hden]
    rw [hcancel, certAtlasRadialM4 |x|]
    have hpow4 : |x| ^ 4 = x ^ 4 := by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    rw [hpow4, sq_abs]
  have hsub : Integrable (fun x : ℝ => x ^ 4 - 2 * x ^ 2) (P : Measure ℝ) :=
    h4.sub (hP.integrable_sq.const_mul 2)
  rw [heq, integral_add hsub (integrable_const 1),
    integral_sub h4 (hP.integrable_sq.const_mul 2),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    hP.second_moment_one]
  unfold fourthMoment
  ring

/-- Every standardized law with finite fourth moment satisfies `1 ≤ M_4`. -/
theorem StandardizedLaw.one_le_fourthMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    1 ≤ fourthMoment P := by
  have hnonneg : 0 ≤
      ∫ x : ℝ, ((|x| + 1) ^ 2 / (|x| + 1 / 2)) * radialPricingDensity x ∂(P : Measure ℝ) := by
    apply integral_nonneg
    intro x
    exact mul_nonneg (div_nonneg (sq_nonneg _) (abs_add_half_pos x).le)
      (radialPricingDensity_nonneg x)
  linarith [hP.fourthMoment_sub_one_eq_radial_integral h4]

/-- Lemma `j:local:re:pricing`, third radial identity (`M_5 - 1`, via `C42`). -/
theorem StandardizedLaw.fifthAbsoluteMoment_sub_one_eq_radial_integral
    {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    fifthAbsoluteMoment P - 1 =
      ∫ x : ℝ,
        ((|x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2) / (|x| + 1 / 2)) *
          radialPricingDensity x ∂(P : Measure ℝ) := by
  have heq : (fun x : ℝ =>
        ((|x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2) / (|x| + 1 / 2)) *
          radialPricingDensity x) =
      fun x : ℝ => |x| ^ 5 - (5 / 2 : ℝ) * x ^ 2 + 3 / 2 := by
    funext x
    unfold radialPricingDensity
    have hden : |x| + 1 / 2 ≠ 0 := (abs_add_half_pos x).ne'
    have hcancel :
        ((|x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2) / (|x| + 1 / 2)) *
            ((|x| - 1) ^ 2 * (|x| + 1 / 2)) =
          (|x| - 1) ^ 2 * (|x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2) := by
      field_simp [hden]
    rw [hcancel, certAtlasRadialM5 |x|, sq_abs]
  have hsub : Integrable (fun x : ℝ => |x| ^ 5 - (5 / 2 : ℝ) * x ^ 2) (P : Measure ℝ) :=
    h5.sub (hP.integrable_sq.const_mul (5 / 2 : ℝ))
  rw [heq, integral_add hsub (integrable_const (3 / 2 : ℝ)),
    integral_sub h5 (hP.integrable_sq.const_mul (5 / 2 : ℝ)),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    hP.second_moment_one]
  unfold fifthAbsoluteMoment
  ring

/-- Every standardized law with finite fifth absolute moment satisfies `1 ≤ M_5`. -/
theorem StandardizedLaw.one_le_fifthAbsoluteMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    1 ≤ fifthAbsoluteMoment P := by
  have hnonneg : 0 ≤ ∫ x : ℝ,
      ((|x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2) / (|x| + 1 / 2)) *
        radialPricingDensity x ∂(P : Measure ℝ) := by
    apply integral_nonneg
    intro x
    have hnum : 0 ≤ |x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2 := by positivity
    exact mul_nonneg (div_nonneg hnum (abs_add_half_pos x).le) (radialPricingDensity_nonneg x)
  linarith [hP.fifthAbsoluteMoment_sub_one_eq_radial_integral h5]

/-- Atom-independent sign-times-magnitude identity: any function `s : ℝ → ℝ` equal
to `1` on `(0, ∞)` and `-1` on `(-∞, 0)` satisfies `s x * |x| = x` for every
`x ∈ ℝ` (regardless of the value `s 0` chosen at `x = 0`). -/
theorem sign_mul_abs_eq_self {s : ℝ → ℝ}
    (hpos : ∀ x : ℝ, 0 < x → s x = 1)
    (hneg : ∀ x : ℝ, x < 0 → s x = -1) (x : ℝ) :
    s x * |x| = x := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [hpos x hx, abs_of_pos hx, one_mul]
  · simp
  · rw [hneg x hx, abs_of_neg hx]
    ring

/-- Pointwise signed version of `CERT-ATLAS-RADIAL-K1` (`C43`) valid for all `x, r ∈ ℝ`
(including `x = 0`): `(|x| - 1)^2 * x * (|x| + 2 - (3/2) * r)` decomposes into the
`K_1` integrand plus `3 * r * (x * |x|)` plus the centered linear term `(2 - (3/2) * r) * x`. -/
theorem signed_certAtlasRadialK1 (x r : ℝ) :
    (|x| - 1) ^ 2 * x * (|x| + 2 - (3 / 2 : ℝ) * r) =
      (x * |x| ^ 3 - 3 * (x * |x|) - (3 / 2 : ℝ) * r * x ^ 3) +
        3 * r * (x * |x|) + (2 - (3 / 2 : ℝ) * r) * x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    ring
  · rw [abs_of_neg hx]
    ring

/-- Lemma `j:local:re:pricing`, fourth radial identity (`K_1 + 3 * rho * beta`, via `C43`). -/
theorem StandardizedLaw.k1Moment_add_three_mul_eq_radial_integral {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    k1Moment P + 3 * thirdAbsoluteMoment P * signedSecondMoment P =
      ∫ x : ℝ,
        (x * (|x| + 2 - (3 / 2 : ℝ) * thirdAbsoluteMoment P) / (|x| + 1 / 2)) *
          radialPricingDensity x ∂(P : Measure ℝ) := by
  set r : ℝ := thirdAbsoluteMoment P
  have heq : (fun x : ℝ =>
        (x * (|x| + 2 - (3 / 2 : ℝ) * r) / (|x| + 1 / 2)) * radialPricingDensity x) =
      fun x : ℝ => x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3 +
        (3 * r - 3) * (x * |x|) + (2 - (3 / 2 : ℝ) * r) * x := by
    funext x
    unfold radialPricingDensity
    have hden : |x| + 1 / 2 ≠ 0 := (abs_add_half_pos x).ne'
    have hcancel :
        (x * (|x| + 2 - (3 / 2 : ℝ) * r) / (|x| + 1 / 2)) *
            ((|x| - 1) ^ 2 * (|x| + 1 / 2)) =
          (|x| - 1) ^ 2 * x * (|x| + 2 - (3 / 2 : ℝ) * r) := by
      field_simp [hden]
    rw [hcancel, signed_certAtlasRadialK1 x r]
    ring
  have hi4 : Integrable (fun x : ℝ => x * |x| ^ 3) (P : Measure ℝ) :=
    integrable_mul_abs_cube_of_fourth h4
  have hi3 : Integrable (fun x : ℝ => (3 / 2 : ℝ) * r * x ^ 3) (P : Measure ℝ) :=
    hP.integrable_cube.const_mul ((3 / 2 : ℝ) * r)
  have hi2 : Integrable (fun x : ℝ => (3 * r - 3) * (x * |x|)) (P : Measure ℝ) :=
    hP.integrable_mul_abs.const_mul (3 * r - 3)
  have hi1 : Integrable (fun x : ℝ => (2 - (3 / 2 : ℝ) * r) * x) (P : Measure ℝ) :=
    hP.integrable_id.const_mul (2 - (3 / 2 : ℝ) * r)
  have hi43 : Integrable (fun x : ℝ => x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3) (P : Measure ℝ) :=
    hi4.sub hi3
  have hi432 : Integrable
      (fun x : ℝ => x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3 + (3 * r - 3) * (x * |x|))
      (P : Measure ℝ) :=
    hi43.add hi2
  rw [heq, integral_add hi432 hi1,
    integral_add hi43 hi2,
    integral_sub hi4 hi3,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hP.mean_zero, mul_zero, add_zero]
  unfold k1Moment k1FromMoments signedFourthMoment signedSecondMoment thirdSignedMoment
  dsimp [r]
  ring

/-- Equivalent manuscript formulation of the fourth radial identity in
Lemma `j:local:re:pricing` with an explicit sign factor `s(x) * |x|`, valid for
every sign convention (`s(0)` arbitrary). -/
theorem StandardizedLaw.k1Moment_add_three_mul_eq_signed_radial_integral
    {P : ProbabilityMeasure ℝ} {s : ℝ → ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (hs_pos : ∀ x : ℝ, 0 < x → s x = 1)
    (hs_neg : ∀ x : ℝ, x < 0 → s x = -1) :
    k1Moment P + 3 * thirdAbsoluteMoment P * signedSecondMoment P =
      ∫ x : ℝ,
        (s x * |x| * (|x| + 2 - (3 / 2 : ℝ) * thirdAbsoluteMoment P) / (|x| + 1 / 2)) *
          radialPricingDensity x ∂(P : Measure ℝ) := by
  simp_rw [sign_mul_abs_eq_self hs_pos hs_neg]
  exact hP.k1Moment_add_three_mul_eq_radial_integral h4

/-- `max {0, b_0 / a_0, ..., b_{k-1} / a_{k-1}}` appearing in the discrete
resource-pricing inequality `j:local:re:simplex` (equal to `0` when `k = 0`). -/
def simplexMaxRatio {k : ℕ} (a b : Fin k → ℝ) : ℝ :=
  (insert (0 : ℝ) (Finset.univ.image fun i : Fin k => b i / a i)).max'
    (Finset.insert_nonempty _ _)

/-- `simplexMaxRatio a b` is always nonnegative. -/
theorem simplexMaxRatio_nonneg {k : ℕ} (a b : Fin k → ℝ) :
    0 ≤ simplexMaxRatio a b :=
  Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- Every coordinate ratio `b i / a i` is bounded above by `simplexMaxRatio a b`. -/
theorem div_le_simplexMaxRatio {k : ℕ} (a b : Fin k → ℝ) (i : Fin k) :
    b i / a i ≤ simplexMaxRatio a b := by
  unfold simplexMaxRatio
  exact Finset.le_max' _ (b i / a i)
    (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun j : Fin k => b j / a j) (Finset.mem_univ i)))

/-- Least-upper-bound characterization of `simplexMaxRatio a b`. -/
theorem simplexMaxRatio_le_iff {k : ℕ} {a b : Fin k → ℝ} {m : ℝ} :
    simplexMaxRatio a b ≤ m ↔ 0 ≤ m ∧ ∀ i : Fin k, b i / a i ≤ m := by
  unfold simplexMaxRatio
  rw [Finset.max'_le_iff]
  constructor
  · intro h
    refine ⟨h 0 (Finset.mem_insert_self _ _), fun i => ?_⟩
    exact h (b i / a i)
      (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun j : Fin k => b j / a j) (Finset.mem_univ i)))
  · rintro ⟨hm0, hmi⟩ y hy
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact hm0
    · rcases Finset.mem_image.mp hy' with ⟨i, _, rfl⟩
      exact hmi i

/-- General upper-bound form of discrete simplex resource pricing (`j:local:re:simplex`). -/
theorem simplex_resource_pricing_of_le {k : ℕ} {a b z : Fin k → ℝ} {r m : ℝ}
    (ha : ∀ i : Fin k, 0 < a i)
    (hz : ∀ i : Fin k, 0 ≤ z i)
    (hsum : (∑ i : Fin k, a i * z i) ≤ r)
    (hm0 : 0 ≤ m)
    (hm : ∀ i : Fin k, b i / a i ≤ m) :
    (∑ i : Fin k, b i * z i) ≤ r * m := by
  calc
    (∑ i : Fin k, b i * z i) ≤ ∑ i : Fin k, m * (a i * z i) := by
      apply Finset.sum_le_sum
      intro i _
      have hbi : b i ≤ m * a i := (div_le_iff₀ (ha i)).mp (hm i)
      have hmul : b i * z i ≤ (m * a i) * z i := mul_le_mul_of_nonneg_right hbi (hz i)
      linarith
    _ = m * ∑ i : Fin k, a i * z i := (Finset.mul_sum _ _ _).symm
    _ ≤ m * r := mul_le_mul_of_nonneg_left hsum hm0
    _ = r * m := mul_comm m r

/-- Exact manuscript inequality `j:local:re:simplex` (Lemma `j:local:re:pricing`):
if `z_i ≥ 0`, `a_i > 0`, and `∑_{i=1}^k a_i z_i ≤ r`, then
`∑_{i=1}^k b_i z_i ≤ r * max {0, b_1 / a_1, ..., b_k / a_k}`. -/
theorem simplex_resource_pricing {k : ℕ} {a b z : Fin k → ℝ} {r : ℝ}
    (ha : ∀ i : Fin k, 0 < a i)
    (hz : ∀ i : Fin k, 0 ≤ z i)
    (hsum : (∑ i : Fin k, a i * z i) ≤ r) :
    (∑ i : Fin k, b i * z i) ≤ r * simplexMaxRatio a b :=
  simplex_resource_pricing_of_le ha hz hsum
    (simplexMaxRatio_nonneg a b) (div_le_simplexMaxRatio a b)

/-! ## Anchor `j:local:mom:K-cancellation`: Certified `|K_1 + 3 * rho * beta|` bound -/

/-- Pointwise kernel bound from the bivariate subdivided Bernstein certificates
`CERT-ATLAS-A5-KCANCEL-UPPER` (`C59`) and `CERT-ATLAS-A5-KCANCEL-LOWER` (`C60`):
for `|x| ≤ 6` and `r ∈ [1, 37/20]`,
`|x * (|x| + 2 - (3/2) * r) / (|x| + 1/2)| ≤ (96 - 18 * r) / 13`. -/
theorem abs_kCancelKernel_le_of_mem_box {x r : ℝ}
    (hx : |x| ≤ 6) (hr : r ∈ Set.Icc (1 : ℝ) (37 / 20)) :
    |x * (|x| + 2 - (3 / 2 : ℝ) * r) / (|x| + 1 / 2)| ≤ (96 - 18 * r) / 13 := by
  set u : ℝ := |x|
  have hu : u ∈ Set.Icc (0 : ℝ) 6 := ⟨abs_nonneg x, hx⟩
  have hden : 0 < u + 1 / 2 := abs_add_half_pos x
  have habs_eq : |x * (u + 2 - (3 / 2 : ℝ) * r) / (u + 1 / 2)| =
      |u * (u + 2 - (3 / 2 : ℝ) * r) / (u + 1 / 2)| := by
    rw [abs_div, abs_div, abs_mul, abs_mul, abs_abs]
  rw [habs_eq, abs_le]
  constructor
  · have hlow := certAtlasA5KCancelLower_nonneg hu hr
    unfold certAtlasA5KCancelLowerPoly at hlow
    rw [show -((96 - 18 * r) / 13) = -(96 - 18 * r) / 13 by ring]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 13) hden]
    linarith
  · have hup := certAtlasA5KCancelUpper_nonneg hu hr
    unfold certAtlasA5KCancelUpperPoly at hup
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 13)]
    linarith

/-- Manuscript inequality `j:local:mom:K-cancellation` (`sections/acquisition.tex`, line 484):
for any `StandardizedLaw P` supported a.e. on `[-6, 6]` with `rho ≤ 37/20`,
`|K_1(P) + 3 * rho * beta| ≤ (96 - 18 * rho) * (rho - 1) / 13`.
No separate fourth-moment or `1 ≤ rho` hypothesis is needed: both are proved from
the bounded support and `StandardizedLaw P`. -/
theorem StandardizedLaw.abs_k1Moment_add_three_mul_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 6)
    (hrho : thirdAbsoluteMoment P ≤ 37 / 20) :
    |k1Moment P + 3 * thirdAbsoluteMoment P * signedSecondMoment P| ≤
      (96 - 18 * thirdAbsoluteMoment P) * (thirdAbsoluteMoment P - 1) / 13 := by
  set r : ℝ := thirdAbsoluteMoment P
  have hr_mem : r ∈ Set.Icc (1 : ℝ) (37 / 20) := ⟨hP.thirdAbsoluteMoment_ge_one, hrho⟩
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_ae_abs_le hsupp
  rw [hP.k1Moment_add_three_mul_eq_radial_integral h4]
  set f : ℝ → ℝ := fun x =>
    (x * (|x| + 2 - (3 / 2 : ℝ) * r) / (|x| + 1 / 2)) * radialPricingDensity x
  have hf_int : Integrable f (P : Measure ℝ) := by
    have heq : f = fun x : ℝ => x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3 +
        (3 * r - 3) * (x * |x|) + (2 - (3 / 2 : ℝ) * r) * x := by
      funext x
      dsimp [f]
      unfold radialPricingDensity
      have hden : |x| + 1 / 2 ≠ 0 := (abs_add_half_pos x).ne'
      have hcancel :
          (x * (|x| + 2 - (3 / 2 : ℝ) * r) / (|x| + 1 / 2)) *
              ((|x| - 1) ^ 2 * (|x| + 1 / 2)) =
            (|x| - 1) ^ 2 * x * (|x| + 2 - (3 / 2 : ℝ) * r) := by
        field_simp [hden]
      rw [hcancel, signed_certAtlasRadialK1 x r]
      ring
    rw [heq]
    have hi43 : Integrable (fun x : ℝ => x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3)
        (P : Measure ℝ) :=
      (integrable_mul_abs_cube_of_fourth h4).sub
        (hP.integrable_cube.const_mul ((3 / 2 : ℝ) * r))
    have hi432 : Integrable
        (fun x : ℝ => x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3 + (3 * r - 3) * (x * |x|))
        (P : Measure ℝ) :=
      hi43.add (hP.integrable_mul_abs.const_mul (3 * r - 3))
    exact hi432.add (hP.integrable_id.const_mul (2 - (3 / 2 : ℝ) * r))
  have hae : ∀ᵐ x ∂(P : Measure ℝ),
      ‖f x‖ ≤ ((96 - 18 * r) / 13) * radialPricingDensity x := by
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs]
    dsimp [f]
    rw [abs_mul, abs_of_nonneg (radialPricingDensity_nonneg x)]
    exact mul_le_mul_of_nonneg_right
      (abs_kCancelKernel_le_of_mem_box hx hr_mem) (radialPricingDensity_nonneg x)
  calc
    |∫ x : ℝ, f x ∂(P : Measure ℝ)| = ‖∫ x : ℝ, f x ∂(P : Measure ℝ)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : ℝ, ‖f x‖ ∂(P : Measure ℝ) := norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, ((96 - 18 * r) / 13) * radialPricingDensity x ∂(P : Measure ℝ) :=
      integral_mono_ae hf_int.norm
        (hP.integrable_radialPricingDensity.const_mul ((96 - 18 * r) / 13)) hae
    _ = ((96 - 18 * r) / 13) * ∫ x : ℝ, radialPricingDensity x ∂(P : Measure ℝ) :=
      integral_const_mul _ _
    _ = ((96 - 18 * r) / 13) * (r - 1) := by rw [hP.integral_radialPricingDensity]
    _ = (96 - 18 * r) * (r - 1) / 13 := by ring

/-! ## Anchor `j:local:mom:K-bounds`: All five certified `K_1` and `K_q` bounds -/

/-- Pointwise kernel inequality underlying `|K_1| ≤ 6 * rho - (3/2) * rho^2 + 3 * |beta|`:
for `|x| ≤ 6` and `r ≤ 2`,
`|x * |x|^3 - (3/2) * r * x^3| ≤ (6 - (3/2) * r) * |x|^3`. -/
theorem abs_signedFourth_sub_cube_le {x r : ℝ} (hx : |x| ≤ 6) (hr : r ≤ 2) :
    |x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3| ≤ (6 - (3 / 2 : ℝ) * r) * |x| ^ 3 := by
  have hupper : ∀ y : ℝ, |y| ≤ 6 →
      y * |y| ^ 3 - (3 / 2 : ℝ) * r * y ^ 3 ≤ (6 - (3 / 2 : ℝ) * r) * |y| ^ 3 := by
    intro y hy
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0]
      have hy6 : y ≤ 6 := (le_abs_self y).trans hy
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
      nlinarith
    · have hu0 : 0 ≤ -y := by linarith
      rw [abs_of_neg hy0]
      have hu3 : 0 ≤ (-y) ^ 3 := pow_nonneg hu0 3
      have hu4 : 0 ≤ (-y) ^ 4 := pow_nonneg hu0 4
      have hlin : 0 ≤ (6 - 3 * r) * (-y) ^ 3 := mul_nonneg (by linarith) hu3
      nlinarith
  rw [abs_le]
  refine ⟨?_, hupper x hx⟩
  have hneg := hupper (-x) (by simpa only [abs_neg] using hx)
  rw [abs_neg] at hneg
  linarith

/-- First `j:local:mom:K-bounds` inequality (`sections/acquisition.tex`, line 488):
for any `StandardizedLaw P` supported a.e. on `[-6, 6]` with `rho ≤ 37/20`,
`|K_1(P)| ≤ 6 * rho - (3/2) * rho^2 + 3 * |beta|`. -/
theorem StandardizedLaw.abs_k1Moment_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 6)
    (hrho : thirdAbsoluteMoment P ≤ 37 / 20) :
    |k1Moment P| ≤
      6 * thirdAbsoluteMoment P - (3 / 2 : ℝ) * thirdAbsoluteMoment P ^ 2 +
        3 * |signedSecondMoment P| := by
  set r : ℝ := thirdAbsoluteMoment P
  have hr2 : r ≤ 2 := by linarith
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_ae_abs_le hsupp
  have hi4 : Integrable (fun x : ℝ => x * |x| ^ 3) (P : Measure ℝ) :=
    integrable_mul_abs_cube_of_fourth h4
  have hi3 : Integrable (fun x : ℝ => (3 / 2 : ℝ) * r * x ^ 3) (P : Measure ℝ) :=
    hP.integrable_cube.const_mul ((3 / 2 : ℝ) * r)
  have hdiff_eq : signedFourthMoment P - (3 / 2 : ℝ) * r * thirdSignedMoment P =
      ∫ x : ℝ, (x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3) ∂(P : Measure ℝ) := by
    rw [integral_sub hi4 hi3, integral_const_mul]
    rfl
  have hae : ∀ᵐ x ∂(P : Measure ℝ),
      ‖x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3‖ ≤ (6 - (3 / 2 : ℝ) * r) * |x| ^ 3 := by
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs]
    exact abs_signedFourth_sub_cube_le hx hr2
  have hmain : |signedFourthMoment P - (3 / 2 : ℝ) * r * thirdSignedMoment P| ≤
      6 * r - (3 / 2 : ℝ) * r ^ 2 := by
    rw [hdiff_eq]
    calc
      |∫ x : ℝ, (x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3) ∂(P : Measure ℝ)| =
          ‖∫ x : ℝ, (x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3) ∂(P : Measure ℝ)‖ :=
        (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : ℝ, ‖x * |x| ^ 3 - (3 / 2 : ℝ) * r * x ^ 3‖ ∂(P : Measure ℝ) :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (6 - (3 / 2 : ℝ) * r) * |x| ^ 3 ∂(P : Measure ℝ) :=
        integral_mono_ae (hi4.sub hi3).norm
          (hP.integrable_abs_cube.const_mul (6 - (3 / 2 : ℝ) * r)) hae
      _ = (6 - (3 / 2 : ℝ) * r) * r := by
        rw [integral_const_mul]
        rfl
      _ = 6 * r - (3 / 2 : ℝ) * r ^ 2 := by ring
  unfold k1Moment k1FromMoments
  have hsplit : signedFourthMoment P - 3 * signedSecondMoment P -
      (3 / 2 : ℝ) * r * thirdSignedMoment P =
      (signedFourthMoment P - (3 / 2 : ℝ) * r * thirdSignedMoment P) -
        3 * signedSecondMoment P := by ring
  rw [hsplit]
  calc
    |(signedFourthMoment P - (3 / 2 : ℝ) * r * thirdSignedMoment P) -
        3 * signedSecondMoment P| ≤
        |signedFourthMoment P - (3 / 2 : ℝ) * r * thirdSignedMoment P| +
          |3 * signedSecondMoment P| := abs_sub _ _
    _ = |signedFourthMoment P - (3 / 2 : ℝ) * r * thirdSignedMoment P| +
          3 * |signedSecondMoment P| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 6 * r - (3 / 2 : ℝ) * r ^ 2 + 3 * |signedSecondMoment P| := by linarith

/-- Second `j:local:mom:K-bounds` inequality (`sections/acquisition.tex`, line 489):
for any `StandardizedLaw P` with integrable `X^4`, `fourthMoment P ≤ M`, and
`g_lo ≤ thirdSignedMoment P`,
`K_1(P) ≤ M + 3 * |beta| - (3/2) * rho * g_lo`. -/
theorem StandardizedLaw.k1Moment_le_of_fourthMoment_le {P : ProbabilityMeasure ℝ}
    {M g_lo : ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (hM : fourthMoment P ≤ M)
    (hg : g_lo ≤ thirdSignedMoment P) :
    k1Moment P ≤
      M + 3 * |signedSecondMoment P| - (3 / 2 : ℝ) * thirdAbsoluteMoment P * g_lo := by
  have hs4_le : signedFourthMoment P ≤ fourthMoment P := by
    apply integral_mono (integrable_mul_abs_cube_of_fourth h4) h4
    intro x
    have habs : x * |x| ^ 3 ≤ |x * |x| ^ 3| := le_abs_self _
    have hid : |x * |x| ^ 3| = x ^ 4 := by
      rw [abs_mul, abs_pow, abs_abs]
      calc |x| * |x| ^ 3 = (|x| ^ 2) ^ 2 := by ring
        _ = (x ^ 2) ^ 2 := by rw [sq_abs]
        _ = x ^ 4 := by ring
    rwa [hid] at habs
  have hrho0 : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  have hgamma_term : (3 / 2 : ℝ) * thirdAbsoluteMoment P * g_lo ≤
      (3 / 2 : ℝ) * thirdAbsoluteMoment P * thirdSignedMoment P :=
    mul_le_mul_of_nonneg_left hg (by positivity)
  have hbeta_term : -3 * signedSecondMoment P ≤ 3 * |signedSecondMoment P| := by
    linarith [neg_abs_le (signedSecondMoment P)]
  unfold k1Moment k1FromMoments
  linarith

/-- Pointwise kernel inequality underlying `-K_1 ≤ 3 * rho + 3 * |beta| + ((3/2) * rho - 3) * g_-`,
sharp at the lower support endpoint `x = -6`:
for every `x ∈ ℝ` with `|x| ≤ 6`, `-(x * |x|^3) + 3 * x^3 ≤ 3 * |x|^3`. -/
theorem neg_signedFourth_add_three_cube_le {x : ℝ} (hx : |x| ≤ 6) :
    -(x * |x| ^ 3) + 3 * x ^ 3 ≤ 3 * |x| ^ 3 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0]
    have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
    nlinarith
  · rw [abs_of_neg hx0]
    have hu0 : 0 ≤ -x := by linarith
    have hu6 : -x ≤ 6 := (neg_le_abs x).trans hx
    have hu3 : 0 ≤ (-x) ^ 3 := pow_nonneg hu0 3
    have hprod : (-x) ^ 3 * (-x - 6) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hu3 (by linarith)
    nlinarith

/-- Third `j:local:mom:K-bounds` inequality (`sections/acquisition.tex`, line 490):
for any `StandardizedLaw P` supported a.e. on `[-6, 6]` with `rho ≤ 37/20` and
`g_lo ≤ thirdSignedMoment P`,
`-K_1(P) ≤ 3 * rho + 3 * |beta| + ((3/2) * rho - 3) * g_lo`. -/
theorem StandardizedLaw.neg_k1Moment_le {P : ProbabilityMeasure ℝ}
    {g_lo : ℝ}
    (hP : StandardizedLaw P)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 6)
    (hrho : thirdAbsoluteMoment P ≤ 37 / 20)
    (hg : g_lo ≤ thirdSignedMoment P) :
    -k1Moment P ≤
      3 * thirdAbsoluteMoment P + 3 * |signedSecondMoment P| +
        ((3 / 2 : ℝ) * thirdAbsoluteMoment P - 3) * g_lo := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_ae_abs_le hsupp
  have hi4 : Integrable (fun x : ℝ => x * |x| ^ 3) (P : Measure ℝ) :=
    integrable_mul_abs_cube_of_fourth h4
  have hi4_neg : Integrable (fun x : ℝ => -(x * |x| ^ 3)) (P : Measure ℝ) :=
    hi4.neg
  have hi3 : Integrable (fun x : ℝ => 3 * x ^ 3) (P : Measure ℝ) :=
    hP.integrable_cube.const_mul 3
  have hae : ∀ᵐ x ∂(P : Measure ℝ), -(x * |x| ^ 3) + 3 * x ^ 3 ≤ 3 * |x| ^ 3 := by
    filter_upwards [hsupp] with x hx
    exact neg_signedFourth_add_three_cube_le hx
  have hint_le : -signedFourthMoment P + 3 * thirdSignedMoment P ≤
      3 * thirdAbsoluteMoment P := by
    have hlhs : -signedFourthMoment P + 3 * thirdSignedMoment P =
        ∫ x : ℝ, (-(x * |x| ^ 3) + 3 * x ^ 3) ∂(P : Measure ℝ) := by
      rw [integral_add hi4_neg hi3, integral_neg, integral_const_mul]
      rfl
    have hrhs : 3 * thirdAbsoluteMoment P = ∫ x : ℝ, 3 * |x| ^ 3 ∂(P : Measure ℝ) := by
      rw [integral_const_mul]
      rfl
    rw [hlhs, hrhs]
    exact integral_mono_ae (hi4_neg.add hi3) (hP.integrable_abs_cube.const_mul 3) hae
  have hslope_nonpos : (3 / 2 : ℝ) * thirdAbsoluteMoment P - 3 ≤ 0 := by linarith
  have hgamma_term : ((3 / 2 : ℝ) * thirdAbsoluteMoment P - 3) * thirdSignedMoment P ≤
      ((3 / 2 : ℝ) * thirdAbsoluteMoment P - 3) * g_lo :=
    mul_le_mul_of_nonpos_left hg hslope_nonpos
  have hbeta_term : 3 * signedSecondMoment P ≤ 3 * |signedSecondMoment P| := by
    linarith [le_abs_self (signedSecondMoment P)]
  unfold k1Moment k1FromMoments
  linarith

/-- Pointwise consequence of `CERT-ATLAS-A5-KQ-SOS` (`C61`): for `0 ≤ r` and every
real `x`, `(1/2) * r * x^4 - (1/4) * |x|^5 ≤ (8/27) * r^3 * x^2`. -/
theorem half_mul_fourth_sub_quarter_fifth_le {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (1 / 2 : ℝ) * r * x ^ 4 - (1 / 4 : ℝ) * |x| ^ 5 ≤ (8 / 27 : ℝ) * r ^ 3 * x ^ 2 := by
  have hdiff : (8 / 27 : ℝ) * r ^ 3 * x ^ 2 -
      ((1 / 2 : ℝ) * r * x ^ 4 - (1 / 4 : ℝ) * |x| ^ 5) =
      x ^ 2 * ((8 / 27 : ℝ) * r ^ 3 - ((1 / 2 : ℝ) * r * |x| ^ 2 - (1 / 4 : ℝ) * |x| ^ 3)) := by
    have h4 : x ^ 4 = x ^ 2 * |x| ^ 2 := by rw [sq_abs]; ring
    have h5 : |x| ^ 5 = x ^ 2 * |x| ^ 3 := by rw [← sq_abs]; ring
    rw [h4, h5]
    ring
  have hsos := certAtlasA5KqSos |x| r
  have hnonneg : 0 ≤ (1 / 108 : ℝ) * (3 * |x| - 4 * r) ^ 2 * (3 * |x| + 2 * r) := by
    positivity
  have hprod : 0 ≤ x ^ 2 *
      ((8 / 27 : ℝ) * r ^ 3 - ((1 / 2 : ℝ) * r * |x| ^ 2 - (1 / 4 : ℝ) * |x| ^ 3)) := by
    rw [hsos]
    exact mul_nonneg (sq_nonneg x) hnonneg
  linarith

/-- Fourth `j:local:mom:K-bounds` inequality (`sections/acquisition.tex`, line 491, via `C61`):
for every `StandardizedLaw P` with finite fifth absolute moment,
`-K_q(P) ≤ (8/27) * rho^3 + ((3/2) * |beta| - 1/2) * rho`. -/
theorem StandardizedLaw.neg_kqMoment_le_cubic {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    -kqMoment P ≤
      (8 / 27 : ℝ) * thirdAbsoluteMoment P ^ 3 +
        ((3 / 2 : ℝ) * |signedSecondMoment P| - 1 / 2) * thirdAbsoluteMoment P := by
  set r : ℝ := thirdAbsoluteMoment P
  have hr0 : 0 ≤ r := thirdAbsoluteMoment_nonneg P
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_abs_fifth h5
  have hi4 : Integrable (fun x : ℝ => (1 / 2 : ℝ) * r * x ^ 4) (P : Measure ℝ) :=
    h4.const_mul ((1 / 2 : ℝ) * r)
  have hi5 : Integrable (fun x : ℝ => (1 / 4 : ℝ) * |x| ^ 5) (P : Measure ℝ) :=
    h5.const_mul (1 / 4 : ℝ)
  have hint : (1 / 2 : ℝ) * r * fourthMoment P - (1 / 4 : ℝ) * fifthAbsoluteMoment P ≤
      (8 / 27 : ℝ) * r ^ 3 := by
    have hlhs : (1 / 2 : ℝ) * r * fourthMoment P - (1 / 4 : ℝ) * fifthAbsoluteMoment P =
        ∫ x : ℝ, ((1 / 2 : ℝ) * r * x ^ 4 - (1 / 4 : ℝ) * |x| ^ 5) ∂(P : Measure ℝ) := by
      rw [integral_sub hi4 hi5, integral_const_mul, integral_const_mul]
      rfl
    have hrhs : (8 / 27 : ℝ) * r ^ 3 =
        ∫ x : ℝ, (8 / 27 : ℝ) * r ^ 3 * x ^ 2 ∂(P : Measure ℝ) := by
      rw [integral_const_mul, hP.second_moment_one, mul_one]
    rw [hlhs, hrhs]
    exact integral_mono (hi4.sub hi5)
      (hP.integrable_sq.const_mul ((8 / 27 : ℝ) * r ^ 3))
      (half_mul_fourth_sub_quarter_fifth_le hr0)
  have hbg : signedSecondMoment P * thirdSignedMoment P ≤ |signedSecondMoment P| * r := by
    calc
      signedSecondMoment P * thirdSignedMoment P ≤
          |signedSecondMoment P * thirdSignedMoment P| := le_abs_self _
      _ = |signedSecondMoment P| * |thirdSignedMoment P| := abs_mul _ _
      _ ≤ |signedSecondMoment P| * r :=
        mul_le_mul_of_nonneg_left (abs_thirdSignedMoment_le_thirdAbsoluteMoment P)
          (abs_nonneg _)
  unfold kqMoment kqFromMoments
  dsimp [r] at hint hbg ⊢
  linarith

/-- Radial comparison between the fourth and fifth moments of any `StandardizedLaw P`
with finite fifth absolute moment (`x^2 * radialPricingDensity x ≥ 0`):
`(3/2) * M_4 - 1/2 ≤ M_5`. -/
theorem StandardizedLaw.three_halves_fourthMoment_sub_half_le_fifthAbsoluteMoment
    {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    (3 / 2 : ℝ) * fourthMoment P - 1 / 2 ≤ fifthAbsoluteMoment P := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_abs_fifth h5
  have hpt : ∀ x : ℝ, (3 / 2 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 2 ≤ |x| ^ 5 := by
    intro x
    have hid : |x| ^ 5 - ((3 / 2 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 2) =
        x ^ 2 * radialPricingDensity x := by
      rw [radialPricingDensity_eq x]
      have h4' : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      have h5' : |x| ^ 5 = x ^ 2 * |x| ^ 3 := by rw [← sq_abs]; ring
      rw [h4', h5']
      ring
    have hnonneg : 0 ≤ x ^ 2 * radialPricingDensity x :=
      mul_nonneg (sq_nonneg x) (radialPricingDensity_nonneg x)
    linarith
  have hi_lhs : Integrable (fun x : ℝ => (3 / 2 : ℝ) * x ^ 4 - (1 / 2 : ℝ) * x ^ 2)
      (P : Measure ℝ) :=
    (h4.const_mul (3 / 2 : ℝ)).sub (hP.integrable_sq.const_mul (1 / 2 : ℝ))
  have hm := integral_mono hi_lhs h5 hpt
  rw [integral_sub (h4.const_mul (3 / 2 : ℝ)) (hP.integrable_sq.const_mul (1 / 2 : ℝ)),
    integral_const_mul, integral_const_mul, hP.second_moment_one] at hm
  unfold fourthMoment fifthAbsoluteMoment
  linarith

/-- Fifth `j:local:mom:K-bounds` inequality (`sections/acquisition.tex`, lines 492–493):
for any `StandardizedLaw P` with finite fifth absolute moment satisfying
`fourthMoment P ≤ M`, `E_lo ≤ fifthAbsoluteMoment P`, and `|thirdSignedMoment P| ≤ g`,
`-K_q(P) ≤ (rho/2 - 3/8) * M - rho/2 + 1/8 + 3 * |beta| * g / 2 - (1/4) * max 0 (E_lo - 3 * M / 2 + 1/2)`. -/
theorem StandardizedLaw.neg_kqMoment_le_enclosure {P : ProbabilityMeasure ℝ}
    {M E_lo g : ℝ}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    (hM : fourthMoment P ≤ M)
    (hE : E_lo ≤ fifthAbsoluteMoment P)
    (hg : |thirdSignedMoment P| ≤ g) :
    -kqMoment P ≤
      (thirdAbsoluteMoment P / 2 - 3 / 8) * M - thirdAbsoluteMoment P / 2 + 1 / 8 +
        3 * |signedSecondMoment P| * g / 2 -
        (1 / 4 : ℝ) * max 0 (E_lo - 3 * M / 2 + 1 / 2) := by
  set r : ℝ := thirdAbsoluteMoment P
  have hr1 : 1 ≤ r := hP.thirdAbsoluteMoment_ge_one
  have h5_rad := hP.three_halves_fourthMoment_sub_half_le_fifthAbsoluteMoment h5
  have hbg : signedSecondMoment P * thirdSignedMoment P ≤ |signedSecondMoment P| * g := by
    calc
      signedSecondMoment P * thirdSignedMoment P ≤
          |signedSecondMoment P * thirdSignedMoment P| := le_abs_self _
      _ = |signedSecondMoment P| * |thirdSignedMoment P| := abs_mul _ _
      _ ≤ |signedSecondMoment P| * g :=
        mul_le_mul_of_nonneg_left hg (abs_nonneg _)
  unfold kqMoment kqFromMoments
  dsimp [r]
  by_cases hmax : E_lo - 3 * M / 2 + 1 / 2 ≤ 0
  · rw [max_eq_left hmax]
    have hslope : 0 ≤ r / 2 - 3 / 8 := by linarith
    have hm_bound : (r / 2 - 3 / 8) * fourthMoment P ≤ (r / 2 - 3 / 8) * M :=
      mul_le_mul_of_nonneg_left hM hslope
    linarith
  · have hmax0 : 0 ≤ E_lo - 3 * M / 2 + 1 / 2 := le_of_not_ge hmax
    rw [max_eq_right hmax0]
    have hm_bound : (r / 2) * fourthMoment P ≤ (r / 2) * M :=
      mul_le_mul_of_nonneg_left hM (by linarith)
    linarith

end BerryEsseen
