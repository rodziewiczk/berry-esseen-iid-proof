module

public import BerryEsseen.Certificates.FourierAndPearsonCerts
public import BerryEsseen.Analysis.RadialPricingAndKBounds
public import BerryEsseen.Probability.Reflection

/-!
# Common Pearson Defect Measure (`C17`, `C72`) and Paired-Fourier Coefficient Rectangle (`j:local:paired-rectangle`)

This file connects the Pearson polynomial identities `C17` (`CERT-PAIRED-PEARSON-X5`)
and `C72` (`CERT-PAIRED-PEARSON-X6`) from
`BerryEsseen/Certificates/FourierAndPearsonCerts.lean` to actual Borel probability
measures `P : ProbabilityMeasure ℝ` satisfying `StandardizedLaw P`:

1. **Pearson defect measure identities (`j:fourier:pearson-envelope`, `j:local:fourier:pearson`):**
   for `Q(x) = x^2 - γ x - 1` (`γ = E[X^3]`) and `v_Q = E[Q(X)^2] ≥ 0`,
   - `v_Q = μ_4 - 1 - γ^2 ≥ 0` (hence `μ_4 ≥ 1 + γ^2`),
   - `144 c = γ (2 - γ^2 - v_Q)` where `a = (3 - μ_4) / 24` and `c = a γ / 6`,
   - `E[X^5] = γ^3 + 2 γ + ∫ Q(x)^2 (x + 2 γ) dP(x)` (`C17`),
   - `μ_6 = 1 + 3 γ^2 + γ^4 + ∫ Q(x)^2 ((x + γ)^2 + 2 γ^2 + 2) dP(x)` (`C72`).

2. **Broad triangle fifth-moment envelope (`j:fourier:pearson-envelope`, `j:local:fourier:z0`):**
   exact bounds `-Q_r(|γ|) ≤ ±120 z ≤ P_r(|γ|)` and cell-wide caps `pearsonZr` (`Z_r`)
   and `pearsonZ0` (`Z_0` at `r = 6`) for `120 |z| = |10 γ - E[X^5]|`.

3. **Proposition `j:local:paired-rectangle` (`sections/acquisition.tex`, lines 906–940):**
   complete enclosure of `|a| ≤ a_*`, `μ_6 ≤ M_6`, and `(σ z, σ c) ∈ [z_l, z_u] × [c_l, c_u]`
   (`σ ∈ {1, -1}` matching the sign of `γ`, preserving simultaneous-reflection norms
   without altering the actual contact orientation), including the optional `3 g^2 ≤ 2`
   sharpening of `c_u`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen

/-! ## Higher moments, low-frequency coefficients, and the Pearson defect functional -/

/-- Signed fifth moment `E[X^5]` (`sections/fourier.tex`, line 283). -/
def fifthSignedMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, x ^ 5 ∂(P : Measure ℝ)

/-- Sixth moment `μ_6 = E[X^6]` (`sections/fourier.tex`, line 282). -/
def sixthMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, x ^ 6 ∂(P : Measure ℝ)

/-- Fourth-order low-frequency Taylor coefficient `a = (3 - μ_4) / 24`
(`sections/fourier.tex`, line 283; `sections/acquisition.tex`, line 876). -/
def fourierCoeffA (P : ProbabilityMeasure ℝ) : ℝ :=
  (3 - fourthMoment P) / 24

/-- Fifth-order low-frequency Taylor coefficient `z = (10 γ - E[X^5]) / 120`
(`sections/fourier.tex`, line 283; `sections/acquisition.tex`, line 876). -/
def fourierCoeffZ (P : ProbabilityMeasure ℝ) : ℝ :=
  (10 * thirdSignedMoment P - fifthSignedMoment P) / 120

/-- Paired fourth/third-order cancellation coefficient `c = a γ / 6`
(`sections/fourier.tex`, line 347; `sections/acquisition.tex`, line 876). -/
def pairedCancelCoeffC (P : ProbabilityMeasure ℝ) : ℝ :=
  fourierCoeffA P * thirdSignedMoment P / 6

/-- Total mass `v_Q = ∫ (x^2 - γ x - 1)^2 dP(x)` of the nonnegative Pearson defect
measure `dν_Q = Q^2 dP` (`sections/fourier.tex`, line 364). -/
def pearsonDefect (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, pearsonPoly (thirdSignedMoment P) x ^ 2 ∂(P : Measure ℝ)

/-- Nonnegativity `0 ≤ μ_6` for every probability measure. -/
theorem sixthMoment_nonneg (P : ProbabilityMeasure ℝ) : 0 ≤ sixthMoment P :=
  integral_nonneg fun x => by positivity

/-- Nonnegativity `0 ≤ v_Q` of the Pearson defect mass. -/
theorem pearsonDefect_nonneg (P : ProbabilityMeasure ℝ) : 0 ≤ pearsonDefect P :=
  integral_nonneg fun _ => sq_nonneg _

/-! ## Integrability and moment domination helpers -/

/-- Finite fifth absolute moment implies integrability of `x ↦ x^5`. -/
theorem integrable_fifth_of_abs_fifth {P : ProbabilityMeasure ℝ}
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => x ^ 5) (P : Measure ℝ) := by
  refine h5.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]

/-- Triangle bound `|E[X^5]| ≤ E[|X|^5]`. -/
theorem abs_fifthSignedMoment_le_fifthAbsoluteMoment (P : ProbabilityMeasure ℝ) :
    |fifthSignedMoment P| ≤ fifthAbsoluteMoment P := by
  unfold fifthSignedMoment fifthAbsoluteMoment
  calc
    |∫ x : ℝ, x ^ 5 ∂(P : Measure ℝ)| = ‖∫ x : ℝ, x ^ 5 ∂(P : Measure ℝ)‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : ℝ, ‖x ^ 5‖ ∂(P : Measure ℝ) := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, |x| ^ 5 ∂(P : Measure ℝ) := by
      congr 1; funext x
      rw [Real.norm_eq_abs, abs_pow]

/-- Finite sixth moment implies integrability of `|x|^5`. -/
theorem integrable_abs_fifth_of_sixth {P : ProbabilityMeasure ℝ}
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) :
    Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) := by
  have hc : Integrable (fun x : ℝ => ‖x‖ ^ 6) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => ‖x‖ ^ 6) = (fun x : ℝ => x ^ 6) := by
      funext x
      rw [Real.norm_eq_abs]
      have hid : |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
      rw [hid, sq_abs]
      ring
    rwa [heq]
  have hs := integrable_norm_pow_of_le
    (measurable_id.aestronglyMeasurable : AEStronglyMeasurable (fun x : ℝ => x) (P : Measure ℝ))
    (by norm_num : 5 ≤ 6) hc
  simpa only [id_eq, Real.norm_eq_abs] using hs

/-- Almost-everywhere bounded support `|x| ≤ R` implies integrability of `x^6`. -/
theorem integrable_sixth_of_ae_abs_le {P : ProbabilityMeasure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ) := by
  have habs := integrable_abs_pow_of_ae_abs_le hsupp 6
  have heq : (fun x : ℝ => |x| ^ 6) = (fun x : ℝ => x ^ 6) := by
    funext x
    have hid : |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
    rw [hid, sq_abs]
    ring
  rwa [heq] at habs

/-- Under `StandardizedLaw P` and finite fourth moment, `Q(g, x)^2` is integrable for every `g`. -/
theorem StandardizedLaw.integrable_pearsonPoly_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) (g : ℝ) :
    Integrable (fun x : ℝ => pearsonPoly g x ^ 2) (P : Measure ℝ) := by
  have hi1 : Integrable (fun x : ℝ => x ^ 4 - 1 - g ^ 2) (P : Measure ℝ) :=
    (h4.sub (integrable_const 1)).sub (integrable_const (g ^ 2))
  have hi2 : Integrable (fun x : ℝ => 2 * g * (x ^ 3 - g)) (P : Measure ℝ) :=
    (hP.integrable_cube.sub (integrable_const g)).const_mul (2 * g)
  have hi3 : Integrable (fun x : ℝ => (g ^ 2 - 2) * (x ^ 2 - 1)) (P : Measure ℝ) :=
    (hP.integrable_sq.sub (integrable_const 1)).const_mul (g ^ 2 - 2)
  have hi4 : Integrable (fun x : ℝ => 2 * g * x) (P : Measure ℝ) :=
    hP.integrable_id.const_mul (2 * g)
  have hsum : Integrable
      (fun x : ℝ =>
        (x ^ 4 - 1 - g ^ 2) - 2 * g * (x ^ 3 - g) +
          (g ^ 2 - 2) * (x ^ 2 - 1) + 2 * g * x) (P : Measure ℝ) :=
    ((hi1.sub hi2).add hi3).add hi4
  have heq : (fun x : ℝ => pearsonPoly g x ^ 2) =
      (fun x : ℝ =>
        (x ^ 4 - 1 - g ^ 2) - 2 * g * (x ^ 3 - g) +
          (g ^ 2 - 2) * (x ^ 2 - 1) + 2 * g * x) :=
    funext (pearsonPoly_sq_expand g)
  rwa [heq]

/-! ## Reflection symmetries under `reflectedLaw P` -/

/-- Reflection negates `γ = E[X^3]`. -/
theorem thirdSignedMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    thirdSignedMoment (reflectedLaw P) = -thirdSignedMoment P := by
  unfold thirdSignedMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ => (-x) ^ 3) = fun x : ℝ => -(x ^ 3) := by funext x; ring
  rw [heq, integral_neg]

/-- Reflection preserves `μ_4 = E[X^4]`. -/
theorem fourthMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    fourthMoment (reflectedLaw P) = fourthMoment P := by
  unfold fourthMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; ring

/-- Reflection preserves `η_5 = E[|X|^5]`. -/
theorem fifthAbsoluteMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    fifthAbsoluteMoment (reflectedLaw P) = fifthAbsoluteMoment P := by
  unfold fifthAbsoluteMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_neg]

/-- Reflection negates `E[X^5]`. -/
theorem fifthSignedMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    fifthSignedMoment (reflectedLaw P) = -fifthSignedMoment P := by
  unfold fifthSignedMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  have heq : (fun x : ℝ => (-x) ^ 5) = fun x : ℝ => -(x ^ 5) := by funext x; ring
  rw [heq, integral_neg]

/-- Reflection preserves `μ_6 = E[X^6]`. -/
theorem sixthMoment_reflectedLaw (P : ProbabilityMeasure ℝ) :
    sixthMoment (reflectedLaw P) = sixthMoment P := by
  unfold sixthMoment
  rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext x; ring

/-- Reflection preserves `a = (3 - μ_4) / 24`. -/
theorem fourierCoeffA_reflectedLaw (P : ProbabilityMeasure ℝ) :
    fourierCoeffA (reflectedLaw P) = fourierCoeffA P := by
  simp [fourierCoeffA, fourthMoment_reflectedLaw]

/-- Reflection negates `z = (10 γ - E[X^5]) / 120`. -/
theorem fourierCoeffZ_reflectedLaw (P : ProbabilityMeasure ℝ) :
    fourierCoeffZ (reflectedLaw P) = -fourierCoeffZ P := by
  unfold fourierCoeffZ
  rw [thirdSignedMoment_reflectedLaw, fifthSignedMoment_reflectedLaw]
  ring

/-- Reflection negates `c = a γ / 6`. -/
theorem pairedCancelCoeffC_reflectedLaw (P : ProbabilityMeasure ℝ) :
    pairedCancelCoeffC (reflectedLaw P) = -pairedCancelCoeffC P := by
  unfold pairedCancelCoeffC
  rw [fourierCoeffA_reflectedLaw, thirdSignedMoment_reflectedLaw]
  ring

/-- Reflection preserves `v_Q = E[(X^2 - γ X - 1)^2]`. -/
theorem pearsonDefect_reflectedLaw (P : ProbabilityMeasure ℝ) :
    pearsonDefect (reflectedLaw P) = pearsonDefect P := by
  unfold pearsonDefect pearsonPoly
  rw [thirdSignedMoment_reflectedLaw, reflectedLaw_coe,
    integral_map (by fun_prop) (by fun_prop)]
  congr 1; funext x
  ring

/-- Reflection preserves almost-everywhere symmetric support `|X| ≤ R`. -/
theorem ae_abs_le_reflectedLaw {P : ProbabilityMeasure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    ∀ᵐ x ∂(reflectedLaw P : Measure ℝ), |x| ≤ R := by
  rw [reflectedLaw_coe]
  have hm : MeasurableSet {x : ℝ | |x| ≤ R} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  rw [ae_map_iff (by fun_prop) hm]
  simpa only [Set.mem_ofPred_eq, abs_neg] using hsupp

/-! ## Measure-theoretic Pearson defect identities (`j:local:fourier:pearson`) -/

/-- Zero-mean expectation helper for linear combinations of `x^3 - γ`, `x^2 - 1`, and `x`. -/
theorem StandardizedLaw.integral_zero_mean_cubic_quad_linear {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (c₃ c₂ c₁ : ℝ) :
    ∫ x : ℝ, (c₃ * (x ^ 3 - thirdSignedMoment P) + c₂ * (x ^ 2 - 1) - c₁ * x)
        ∂(P : Measure ℝ) = 0 := by
  have hi3 : Integrable (fun x : ℝ => c₃ * (x ^ 3 - thirdSignedMoment P)) (P : Measure ℝ) :=
    (hP.integrable_cube.sub (integrable_const _)).const_mul c₃
  have hi2 : Integrable (fun x : ℝ => c₂ * (x ^ 2 - 1)) (P : Measure ℝ) :=
    (hP.integrable_sq.sub (integrable_const 1)).const_mul c₂
  have hi1 : Integrable (fun x : ℝ => c₁ * x) (P : Measure ℝ) :=
    hP.integrable_id.const_mul c₁
  have hi32 : Integrable
      (fun x : ℝ => c₃ * (x ^ 3 - thirdSignedMoment P) + c₂ * (x ^ 2 - 1))
      (P : Measure ℝ) := hi3.add hi2
  change (∫ x : ℝ,
      ((c₃ * (x ^ 3 - thirdSignedMoment P) + c₂ * (x ^ 2 - 1)) - c₁ * x)
      ∂(P : Measure ℝ)) = 0
  rw [integral_sub hi32 hi1]
  change (∫ x : ℝ, (c₃ * (x ^ 3 - thirdSignedMoment P) + c₂ * (x ^ 2 - 1))
      ∂(P : Measure ℝ)) - (∫ x : ℝ, c₁ * x ∂(P : Measure ℝ)) = 0
  rw [integral_add hi3 hi2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub hP.integrable_cube (integrable_const _),
    integral_sub hP.integrable_sq (integrable_const 1)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul,
    hP.mean_zero, hP.second_moment_one]
  unfold thirdSignedMoment
  ring

/-- Exact Pearson defect identity `v_Q = μ_4 - 1 - γ^2` (`sections/fourier.tex`, line 364). -/
theorem StandardizedLaw.pearsonDefect_eq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    pearsonDefect P = fourthMoment P - 1 - thirdSignedMoment P ^ 2 := by
  set g := thirdSignedMoment P
  have hi_main : Integrable (fun x : ℝ => x ^ 4 - 1 - g ^ 2) (P : Measure ℝ) :=
    (h4.sub (integrable_const 1)).sub (integrable_const (g ^ 2))
  have hi_rem : Integrable
      (fun x : ℝ => (-2 * g) * (x ^ 3 - g) + (g ^ 2 - 2) * (x ^ 2 - 1) - (-2 * g) * x)
      (P : Measure ℝ) := by
    have h3 : Integrable (fun x : ℝ => (-2 * g) * (x ^ 3 - g)) (P : Measure ℝ) :=
      (hP.integrable_cube.sub (integrable_const g)).const_mul (-2 * g)
    have h2 : Integrable (fun x : ℝ => (g ^ 2 - 2) * (x ^ 2 - 1)) (P : Measure ℝ) :=
      (hP.integrable_sq.sub (integrable_const 1)).const_mul (g ^ 2 - 2)
    have h1 : Integrable (fun x : ℝ => (-2 * g) * x) (P : Measure ℝ) :=
      hP.integrable_id.const_mul (-2 * g)
    exact (h3.add h2).sub h1
  unfold pearsonDefect
  have heq :
      (fun x : ℝ => pearsonPoly g x ^ 2) =
        fun x : ℝ =>
          (x ^ 4 - 1 - g ^ 2) +
            ((-2 * g) * (x ^ 3 - g) + (g ^ 2 - 2) * (x ^ 2 - 1) - (-2 * g) * x) := by
    funext x
    have h := pearsonPoly_sq_expand g x
    linarith
  rw [heq, integral_add hi_main hi_rem,
    hP.integral_zero_mean_cubic_quad_linear (-2 * g) (g ^ 2 - 2) (-2 * g), add_zero]
  have hi41 : Integrable (fun x : ℝ => x ^ 4 - 1) (P : Measure ℝ) :=
    h4.sub (integrable_const 1)
  rw [integral_sub hi41 (integrable_const (g ^ 2)),
    integral_sub h4 (integrable_const 1)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rfl

/-- Pearson/Cauchy fourth-moment inequality `1 + γ^2 ≤ μ_4` (`sections/fourier.tex`, line 364). -/
theorem StandardizedLaw.fourthMoment_ge_one_add_sq_thirdSignedMoment
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    1 + thirdSignedMoment P ^ 2 ≤ fourthMoment P := by
  linarith [hP.pearsonDefect_eq h4, pearsonDefect_nonneg P]

/-- Exact cancellation identity `144 c = γ (2 - γ^2 - v_Q)` (`sections/fourier.tex`, line 364). -/
theorem StandardizedLaw.one_hundred_forty_four_mul_pairedCancelCoeffC
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    144 * pairedCancelCoeffC P =
      thirdSignedMoment P * (2 - thirdSignedMoment P ^ 2 - pearsonDefect P) := by
  unfold pairedCancelCoeffC fourierCoeffA
  rw [hP.pearsonDefect_eq h4]
  ring

/-- First Pearson moment identity (`j:local:fourier:pearson`, via `C17`):
`E[X^5] = γ^3 + 2 γ + ∫ Q(x)^2 (x + 2 γ) dP(x)`. -/
theorem StandardizedLaw.fifthSignedMoment_eq_pearson {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    fifthSignedMoment P =
      thirdSignedMoment P ^ 3 + 2 * thirdSignedMoment P +
        ∫ x : ℝ, pearsonPoly (thirdSignedMoment P) x ^ 2 * (x + 2 * thirdSignedMoment P)
          ∂(P : Measure ℝ) := by
  set g := thirdSignedMoment P
  have hx5 : Integrable (fun x : ℝ => x ^ 5) (P : Measure ℝ) := integrable_fifth_of_abs_fifth h5
  have hi_rem : Integrable
      (fun x : ℝ =>
        (3 * g ^ 2 + 2) * (x ^ 3 - g) +
          (2 * g - 2 * g ^ 3) * (x ^ 2 - 1) -
          (4 * g ^ 2 + 1) * x) (P : Measure ℝ) := by
    have h3 : Integrable (fun x : ℝ => (3 * g ^ 2 + 2) * (x ^ 3 - g)) (P : Measure ℝ) :=
      (hP.integrable_cube.sub (integrable_const g)).const_mul _
    have h2 : Integrable (fun x : ℝ => (2 * g - 2 * g ^ 3) * (x ^ 2 - 1)) (P : Measure ℝ) :=
      (hP.integrable_sq.sub (integrable_const 1)).const_mul _
    have h1 : Integrable (fun x : ℝ => (4 * g ^ 2 + 1) * x) (P : Measure ℝ) :=
      hP.integrable_id.const_mul _
    exact (h3.add h2).sub h1
  have hi_q : Integrable (fun x : ℝ => pearsonPoly g x ^ 2 * (x + 2 * g)) (P : Measure ℝ) := by
    have heq :
        (fun x : ℝ => pearsonPoly g x ^ 2 * (x + 2 * g)) =
          fun x : ℝ =>
            x ^ 5 - (g ^ 3 + 2 * g) -
              ((3 * g ^ 2 + 2) * (x ^ 3 - g) +
                (2 * g - 2 * g ^ 3) * (x ^ 2 - 1) -
                (4 * g ^ 2 + 1) * x) := by
      funext x
      linarith [certPairedPearsonX5 x g]
    rw [heq]
    exact (hx5.sub (integrable_const _)).sub hi_rem
  have hi_qc : Integrable
      (fun x : ℝ => pearsonPoly g x ^ 2 * (x + 2 * g) + (g ^ 3 + 2 * g))
      (P : Measure ℝ) := hi_q.add (integrable_const _)
  have hx5_eq :
      (fun x : ℝ => x ^ 5) =
        fun x : ℝ =>
          (pearsonPoly g x ^ 2 * (x + 2 * g) + (g ^ 3 + 2 * g)) +
            ((3 * g ^ 2 + 2) * (x ^ 3 - g) +
              (2 * g - 2 * g ^ 3) * (x ^ 2 - 1) -
              (4 * g ^ 2 + 1) * x) := by
    funext x
    linarith [certPairedPearsonX5 x g]
  unfold fifthSignedMoment
  rw [hx5_eq, integral_add hi_qc hi_rem,
    hP.integral_zero_mean_cubic_quad_linear (3 * g ^ 2 + 2) (2 * g - 2 * g ^ 3) (4 * g ^ 2 + 1),
    add_zero, integral_add hi_q (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- Exact Pearson representation of `120 z = 10 γ - E[X^5]`. -/
theorem StandardizedLaw.one_hundred_twenty_mul_fourierCoeffZ_eq_pearson
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    120 * fourierCoeffZ P =
      8 * thirdSignedMoment P - thirdSignedMoment P ^ 3 -
        ∫ x : ℝ, pearsonPoly (thirdSignedMoment P) x ^ 2 * (x + 2 * thirdSignedMoment P)
          ∂(P : Measure ℝ) := by
  unfold fourierCoeffZ
  rw [hP.fifthSignedMoment_eq_pearson h5]
  ring

/-- Second Pearson moment identity (`j:local:fourier:pearson`, via `C72`):
`μ_6 = 1 + 3 γ^2 + γ^4 + ∫ Q(x)^2 ((x + γ)^2 + 2 γ^2 + 2) dP(x)`. -/
theorem StandardizedLaw.sixthMoment_eq_pearson {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) :
    sixthMoment P =
      1 + 3 * thirdSignedMoment P ^ 2 + thirdSignedMoment P ^ 4 +
        ∫ x : ℝ,
          pearsonPoly (thirdSignedMoment P) x ^ 2 *
            ((x + thirdSignedMoment P) ^ 2 + 2 * thirdSignedMoment P ^ 2 + 2)
          ∂(P : Measure ℝ) := by
  set g := thirdSignedMoment P
  have hi_rem : Integrable
      (fun x : ℝ =>
        (4 * g ^ 3 + 6 * g) * (x ^ 3 - g) +
          (3 - 3 * g ^ 4) * (x ^ 2 - 1) -
          (6 * g ^ 3 + 6 * g) * x) (P : Measure ℝ) := by
    have h3 : Integrable (fun x : ℝ => (4 * g ^ 3 + 6 * g) * (x ^ 3 - g)) (P : Measure ℝ) :=
      (hP.integrable_cube.sub (integrable_const g)).const_mul _
    have h2 : Integrable (fun x : ℝ => (3 - 3 * g ^ 4) * (x ^ 2 - 1)) (P : Measure ℝ) :=
      (hP.integrable_sq.sub (integrable_const 1)).const_mul _
    have h1 : Integrable (fun x : ℝ => (6 * g ^ 3 + 6 * g) * x) (P : Measure ℝ) :=
      hP.integrable_id.const_mul _
    exact (h3.add h2).sub h1
  have hi_q : Integrable
      (fun x : ℝ => pearsonPoly g x ^ 2 * ((x + g) ^ 2 + 2 * g ^ 2 + 2))
      (P : Measure ℝ) := by
    have heq :
        (fun x : ℝ => pearsonPoly g x ^ 2 * ((x + g) ^ 2 + 2 * g ^ 2 + 2)) =
          fun x : ℝ =>
            x ^ 6 - (1 + 3 * g ^ 2 + g ^ 4) -
              ((4 * g ^ 3 + 6 * g) * (x ^ 3 - g) +
                (3 - 3 * g ^ 4) * (x ^ 2 - 1) -
                (6 * g ^ 3 + 6 * g) * x) := by
      funext x
      linarith [certPairedPearsonX6 x g]
    rw [heq]
    exact (h6.sub (integrable_const _)).sub hi_rem
  have hi_qc : Integrable
      (fun x : ℝ =>
        pearsonPoly g x ^ 2 * ((x + g) ^ 2 + 2 * g ^ 2 + 2) +
          (1 + 3 * g ^ 2 + g ^ 4))
      (P : Measure ℝ) := hi_q.add (integrable_const _)
  have hx6_eq :
      (fun x : ℝ => x ^ 6) =
        fun x : ℝ =>
          (pearsonPoly g x ^ 2 * ((x + g) ^ 2 + 2 * g ^ 2 + 2) +
              (1 + 3 * g ^ 2 + g ^ 4)) +
            ((4 * g ^ 3 + 6 * g) * (x ^ 3 - g) +
              (3 - 3 * g ^ 4) * (x ^ 2 - 1) -
              (6 * g ^ 3 + 6 * g) * x) := by
    funext x
    linarith [certPairedPearsonX6 x g]
  unfold sixthMoment
  rw [hx6_eq, integral_add hi_qc hi_rem,
    hP.integral_zero_mean_cubic_quad_linear
      (4 * g ^ 3 + 6 * g) (3 - 3 * g ^ 4) (6 * g ^ 3 + 6 * g),
    add_zero, integral_add hi_q (integrable_const _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-! ## Broad triangle fifth-moment envelope (`j:fourier:pearson-envelope`, `j:local:fourier:z0`) -/

/-- Upper cubic envelope `P_r(t) = r(M - 1) + (10 - 2M)t - r t^2 + t^3`
(`sections/fourier.tex`, line 374). -/
def pearsonUpperCubic (r M t : ℝ) : ℝ :=
  r * (M - 1) + (10 - 2 * M) * t - r * t ^ 2 + t ^ 3

/-- Lower cubic envelope `Q_r(t) = r(M - 1) + (2M - 10)t - r t^2 - t^3`
(`sections/fourier.tex`, line 375). -/
def pearsonLowerCubic (r M t : ℝ) : ℝ :=
  r * (M - 1) + (2 * M - 10) * t - r * t ^ 2 - t ^ 3

/-- Actual-radius quadratic cap `Z_r` (`sections/fourier.tex`, lines 377–380). -/
def pearsonZr (R M g : ℝ) : ℝ :=
  let r₀ := max R (2 * g)
  let a := if M ≤ 5 then 10 - 2 * M else 2 * M - 10
  let b := if M ≤ 5 then r₀ - g else r₀
  let tStar := min g (a / (2 * b))
  r₀ * (M - 1) + a * tStar - b * tStar ^ 2

/-- Radius-six cubic/quadratic cap `Z_0` (`sections/fourier.tex`, lines 381–387). -/
def pearsonZ0 (M g : ℝ) : ℝ :=
  if M ≤ 5 then
    if 0 ≤ (10 - 2 * M) - 12 * g + 3 * g ^ 2 then
      pearsonUpperCubic 6 M g
    else
      6 * (M - 1) + (10 - 2 * M) ^ 2 / (4 * (6 - g))
  else
    6 * (M - 1) + (2 * M - 10) ^ 2 / 24

/-- Concave quadratic maximization helper on `(-∞, g]`: for `b > 0` and `t ≤ g`,
`a * t - b * t^2 ≤ a * t_* - b * t_*^2` at `t_* = min g (a / (2 * b))`. -/
theorem concave_quad_le_at_clipped_vertex (a : ℝ) {b g t : ℝ}
    (hb : 0 < b) (htg : t ≤ g) :
    a * t - b * t ^ 2 ≤
      a * min g (a / (2 * b)) - b * min g (a / (2 * b)) ^ 2 := by
  set v := a / (2 * b)
  have hv_id : ∀ x : ℝ, a * x - b * x ^ 2 = a ^ 2 / (4 * b) - b * (x - v) ^ 2 := by
    intro x
    dsimp [v]
    field_simp [hb.ne']
    ring
  rw [hv_id t, hv_id (min g v)]
  rcases le_total g v with hgv | hvg
  · rw [min_eq_left hgv]
    have h1 : 0 ≤ v - g := sub_nonneg.mpr hgv
    have h2 : v - g ≤ v - t := by linarith
    have hsq : (g - v) ^ 2 ≤ (t - v) ^ 2 := by nlinarith
    nlinarith
  · rw [min_eq_right hvg]
    have hsq : 0 ≤ b * (t - v) ^ 2 := by positivity
    simp only [sub_self, sq, mul_zero]
    linarith

/-- For any `StandardizedLaw P`, almost-everywhere bounded support `|X| ≤ R` implies `1 ≤ R`. -/
theorem StandardizedLaw.one_le_of_ae_abs_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    1 ≤ R := by
  have hR0 : 0 ≤ R := by
    have hex : ∃ x : ℝ, |x| ≤ R := hsupp.exists
    rcases hex with ⟨x, hx⟩
    exact (abs_nonneg x).trans hx
  have hsq_ae : ∀ᵐ x ∂(P : Measure ℝ), x ^ 2 ≤ R ^ 2 := by
    filter_upwards [hsupp] with x hx
    have habs : |x| ^ 2 ≤ R ^ 2 := by gcongr
    simpa [sq_abs] using habs
  have h1 : (1 : ℝ) ≤ R ^ 2 := by
    calc
      (1 : ℝ) = ∫ x : ℝ, x ^ 2 ∂(P : Measure ℝ) := hP.second_moment_one.symm
      _ ≤ ∫ _ : ℝ, R ^ 2 ∂(P : Measure ℝ) :=
          integral_mono_ae hP.integrable_sq (integrable_const (R ^ 2)) hsq_ae
      _ = R ^ 2 := by simp [probReal_univ]
  nlinarith

/-- Integrability of `Q(γ, x)^2 * (x + 2 γ)` under `StandardizedLaw P` and finite `E[|X|^5]`. -/
theorem StandardizedLaw.integrable_pearsonPoly_sq_mul_linear {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    Integrable
      (fun x : ℝ => pearsonPoly (thirdSignedMoment P) x ^ 2 * (x + 2 * thirdSignedMoment P))
      (P : Measure ℝ) := by
  set g := thirdSignedMoment P
  have hx5 : Integrable (fun x : ℝ => x ^ 5) (P : Measure ℝ) := integrable_fifth_of_abs_fifth h5
  have hi_rem : Integrable
      (fun x : ℝ =>
        (3 * g ^ 2 + 2) * (x ^ 3 - g) +
          (2 * g - 2 * g ^ 3) * (x ^ 2 - 1) -
          (4 * g ^ 2 + 1) * x) (P : Measure ℝ) := by
    have h3 : Integrable (fun x : ℝ => (3 * g ^ 2 + 2) * (x ^ 3 - g)) (P : Measure ℝ) :=
      (hP.integrable_cube.sub (integrable_const g)).const_mul _
    have h2 : Integrable (fun x : ℝ => (2 * g - 2 * g ^ 3) * (x ^ 2 - 1)) (P : Measure ℝ) :=
      (hP.integrable_sq.sub (integrable_const 1)).const_mul _
    have h1 : Integrable (fun x : ℝ => (4 * g ^ 2 + 1) * x) (P : Measure ℝ) :=
      hP.integrable_id.const_mul _
    exact (h3.add h2).sub h1
  have heq :
      (fun x : ℝ => pearsonPoly g x ^ 2 * (x + 2 * g)) =
        fun x : ℝ =>
          x ^ 5 - (g ^ 3 + 2 * g) -
            ((3 * g ^ 2 + 2) * (x ^ 3 - g) +
              (2 * g - 2 * g ^ 3) * (x ^ 2 - 1) -
              (4 * g ^ 2 + 1) * x) := by
    funext x
    linarith [certPairedPearsonX5 x g]
  rw [heq]
  exact (hx5.sub (integrable_const _)).sub hi_rem

/-- Integrability of `Q(γ, x)^2 * ((x + γ)^2 + 2 γ^2 + 2)` under `StandardizedLaw P`
and finite sixth moment. -/
theorem StandardizedLaw.integrable_pearsonPoly_sq_mul_quad {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) :
    Integrable
      (fun x : ℝ =>
        pearsonPoly (thirdSignedMoment P) x ^ 2 *
          ((x + thirdSignedMoment P) ^ 2 + 2 * thirdSignedMoment P ^ 2 + 2))
      (P : Measure ℝ) := by
  set g := thirdSignedMoment P
  have hi_rem : Integrable
      (fun x : ℝ =>
        (4 * g ^ 3 + 6 * g) * (x ^ 3 - g) +
          (3 - 3 * g ^ 4) * (x ^ 2 - 1) -
          (6 * g ^ 3 + 6 * g) * x) (P : Measure ℝ) := by
    have h3 : Integrable (fun x : ℝ => (4 * g ^ 3 + 6 * g) * (x ^ 3 - g)) (P : Measure ℝ) :=
      (hP.integrable_cube.sub (integrable_const g)).const_mul _
    have h2 : Integrable (fun x : ℝ => (3 - 3 * g ^ 4) * (x ^ 2 - 1)) (P : Measure ℝ) :=
      (hP.integrable_sq.sub (integrable_const 1)).const_mul _
    have h1 : Integrable (fun x : ℝ => (6 * g ^ 3 + 6 * g) * x) (P : Measure ℝ) :=
      hP.integrable_id.const_mul _
    exact (h3.add h2).sub h1
  have heq :
      (fun x : ℝ => pearsonPoly g x ^ 2 * ((x + g) ^ 2 + 2 * g ^ 2 + 2)) =
        fun x : ℝ =>
          x ^ 6 - (1 + 3 * g ^ 2 + g ^ 4) -
            ((4 * g ^ 3 + 6 * g) * (x ^ 3 - g) +
              (3 - 3 * g ^ 4) * (x ^ 2 - 1) -
              (6 * g ^ 3 + 6 * g) * x) := by
    funext x
    linarith [certPairedPearsonX6 x g]
  rw [heq]
  exact (h6.sub (integrable_const _)).sub hi_rem

/-- Two-sided cubic Pearson inequality `-Q_r(γ) ≤ 120 z ≤ P_r(γ)` for `γ ≥ 0`
(`sections/fourier.tex`, line 372). -/
theorem StandardizedLaw.fourierCoeffZ_mem_pearsonCubics_of_nonneg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r M : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hRr : R ≤ r) (hM : fourthMoment P ≤ M)
    (hγ0 : 0 ≤ thirdSignedMoment P) (hrγ : 2 * thirdSignedMoment P ≤ r) :
    -pearsonLowerCubic r M (thirdSignedMoment P) ≤ 120 * fourierCoeffZ P ∧
      120 * fourierCoeffZ P ≤ pearsonUpperCubic r M (thirdSignedMoment P) := by
  set t := thirdSignedMoment P
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_ae_abs_le hsupp
  have h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) :=
    integrable_abs_pow_of_ae_abs_le hsupp 5
  have hvQ_eq := hP.pearsonDefect_eq h4
  have hvQ_le : pearsonDefect P ≤ M - 1 - t ^ 2 := by linarith
  have hi_q : Integrable (fun x : ℝ => pearsonPoly t x ^ 2) (P : Measure ℝ) :=
    hP.integrable_pearsonPoly_sq h4 t
  have hi_qx : Integrable (fun x : ℝ => pearsonPoly t x ^ 2 * (x + 2 * t)) (P : Measure ℝ) :=
    hP.integrable_pearsonPoly_sq_mul_linear h5
  have hz_eq := hP.one_hundred_twenty_mul_fourierCoeffZ_eq_pearson h5
  set I := ∫ x : ℝ, pearsonPoly t x ^ 2 * (x + 2 * t) ∂(P : Measure ℝ)
  have hI_lower : -(r - 2 * t) * (M - 1 - t ^ 2) ≤ I := by
    have hae : ∀ᵐ x ∂(P : Measure ℝ),
        -(r - 2 * t) * pearsonPoly t x ^ 2 ≤ pearsonPoly t x ^ 2 * (x + 2 * t) := by
      filter_upwards [hsupp] with x hx
      have hxr : -r ≤ x := by linarith [(abs_le.mp hx).1, hRr]
      have hq : 0 ≤ pearsonPoly t x ^ 2 := sq_nonneg _
      nlinarith
    have hint : -(r - 2 * t) * pearsonDefect P ≤ I := by
      calc
        -(r - 2 * t) * pearsonDefect P =
            ∫ x : ℝ, -(r - 2 * t) * pearsonPoly t x ^ 2 ∂(P : Measure ℝ) := by
            unfold pearsonDefect; rw [← integral_const_mul]
        _ ≤ I := integral_mono_ae (hi_q.const_mul _) hi_qx hae
    have hr2t : 0 ≤ r - 2 * t := by linarith
    nlinarith
  have hI_upper : I ≤ (r + 2 * t) * (M - 1 - t ^ 2) := by
    have hae : ∀ᵐ x ∂(P : Measure ℝ),
        pearsonPoly t x ^ 2 * (x + 2 * t) ≤ (r + 2 * t) * pearsonPoly t x ^ 2 := by
      filter_upwards [hsupp] with x hx
      have hxr : x ≤ r := (abs_le.mp hx).2.trans hRr
      have hq : 0 ≤ pearsonPoly t x ^ 2 := sq_nonneg _
      nlinarith
    have hint : I ≤ (r + 2 * t) * pearsonDefect P := by
      calc
        I ≤ ∫ x : ℝ, (r + 2 * t) * pearsonPoly t x ^ 2 ∂(P : Measure ℝ) :=
            integral_mono_ae hi_qx (hi_q.const_mul _) hae
        _ = (r + 2 * t) * pearsonDefect P := by
            rw [integral_const_mul]; rfl
    have hr2t : 0 ≤ r + 2 * t := by linarith
    nlinarith
  refine ⟨?_, ?_⟩
  · unfold pearsonLowerCubic
    linarith
  · unfold pearsonUpperCubic
    linarith

/-- Sign-free cubic Pearson bound `120 |z| ≤ max(P_r(|γ|), Q_r(|γ|))`
obtained via `reflectedLaw P` when `γ < 0` (`sections/fourier.tex`, lines 370–376). -/
theorem StandardizedLaw.one_hundred_twenty_abs_fourierCoeffZ_le_max_cubics
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r M : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hRr : R ≤ r) (hM : fourthMoment P ≤ M)
    (hrγ : 2 * |thirdSignedMoment P| ≤ r) :
    120 * |fourierCoeffZ P| ≤
      max (pearsonUpperCubic r M |thirdSignedMoment P|)
        (pearsonLowerCubic r M |thirdSignedMoment P|) := by
  have habs : |120 * fourierCoeffZ P| = 120 * |fourierCoeffZ P| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
  rw [← habs, abs_le]
  rcases le_or_gt 0 (thirdSignedMoment P) with hγ | hγ
  · have hγ_abs : |thirdSignedMoment P| = thirdSignedMoment P := abs_of_nonneg hγ
    rw [hγ_abs] at hrγ ⊢
    obtain ⟨hl, hu⟩ := hP.fourierCoeffZ_mem_pearsonCubics_of_nonneg hsupp hRr hM hγ hrγ
    exact ⟨(neg_le_neg (le_max_right _ _)).trans hl, hu.trans (le_max_left _ _)⟩
  · have hγ_abs : |thirdSignedMoment P| = -thirdSignedMoment P := abs_of_neg hγ
    have hP' : StandardizedLaw (reflectedLaw P) := hP.reflected
    have hsupp' := ae_abs_le_reflectedLaw hsupp
    have hM' : fourthMoment (reflectedLaw P) ≤ M := by rwa [fourthMoment_reflectedLaw]
    have hγ0' : 0 ≤ thirdSignedMoment (reflectedLaw P) := by
      rw [thirdSignedMoment_reflectedLaw]; linarith
    have hrγ' : 2 * thirdSignedMoment (reflectedLaw P) ≤ r := by
      rw [thirdSignedMoment_reflectedLaw, ← hγ_abs]; exact hrγ
    obtain ⟨hl, hu⟩ := hP'.fourierCoeffZ_mem_pearsonCubics_of_nonneg hsupp' hRr hM' hγ0' hrγ'
    rw [thirdSignedMoment_reflectedLaw, fourierCoeffZ_reflectedLaw, ← hγ_abs] at hl hu
    refine ⟨?_, ?_⟩
    · linarith [le_max_left (pearsonUpperCubic r M |thirdSignedMoment P|)
        (pearsonLowerCubic r M |thirdSignedMoment P|)]
    · linarith [le_max_right (pearsonUpperCubic r M |thirdSignedMoment P|)
        (pearsonLowerCubic r M |thirdSignedMoment P|)]

/-- Actual-radius quadratic maximization bound `max(P_{r_0}(t), Q_{r_0}(t)) ≤ Z_r`
for `r_0 = max R (2 g)` across `[0, g]` (`sections/fourier.tex`, lines 377–380). -/
theorem max_pearsonCubics_le_pearsonZr (M : ℝ) {R g t : ℝ}
    (hR : 0 < R) (ht0 : 0 ≤ t) (htg : t ≤ g) :
    max (pearsonUpperCubic (max R (2 * g)) M t) (pearsonLowerCubic (max R (2 * g)) M t) ≤
      pearsonZr R M g := by
  set r₀ := max R (2 * g)
  have hg0 : 0 ≤ g := ht0.trans htg
  have hr₀_gt_g : g < r₀ := by
    rcases eq_or_lt_of_le hg0 with rfl | hg_pos
    · exact hR.trans_le (le_max_left _ _)
    · exact ( by linarith : g < 2 * g ).trans_le (le_max_right _ _)
  have hr₀_pos : 0 < r₀ := hg0.trans_lt hr₀_gt_g
  unfold pearsonZr
  change max (pearsonUpperCubic r₀ M t) (pearsonLowerCubic r₀ M t) ≤
    r₀ * (M - 1) +
      (if M ≤ 5 then 10 - 2 * M else 2 * M - 10) *
        min g ((if M ≤ 5 then 10 - 2 * M else 2 * M - 10) /
          (2 * (if M ≤ 5 then r₀ - g else r₀))) -
      (if M ≤ 5 then r₀ - g else r₀) *
        min g ((if M ≤ 5 then 10 - 2 * M else 2 * M - 10) /
          (2 * (if M ≤ 5 then r₀ - g else r₀))) ^ 2
  by_cases hM5 : M ≤ 5
  · simp only [hM5, ↓reduceIte]
    have ha : 0 ≤ 10 - 2 * M := by linarith
    have hb : 0 < r₀ - g := sub_pos.mpr hr₀_gt_g
    have hquad := concave_quad_le_at_clipped_vertex (10 - 2 * M) hb htg
    have hP_le : pearsonUpperCubic r₀ M t ≤
        r₀ * (M - 1) + (10 - 2 * M) * t - (r₀ - g) * t ^ 2 := by
      unfold pearsonUpperCubic
      have ht3 : t ^ 3 ≤ g * t ^ 2 := by nlinarith [sq_nonneg t]
      linarith
    have hQ_le_P : pearsonLowerCubic r₀ M t ≤ pearsonUpperCubic r₀ M t := by
      unfold pearsonLowerCubic pearsonUpperCubic
      have ht3 : 0 ≤ t ^ 3 := by positivity
      nlinarith
    exact max_le (by linarith) (by linarith)
  · simp only [hM5, ↓reduceIte]
    have hb := hr₀_pos
    have hquad := concave_quad_le_at_clipped_vertex (2 * M - 10) hb htg
    have hquad0 := concave_quad_le_at_clipped_vertex (2 * M - 10) hb hg0
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), sub_self] at hquad0
    have hQ_le : pearsonLowerCubic r₀ M t ≤
        r₀ * (M - 1) + (2 * M - 10) * t - r₀ * t ^ 2 := by
      unfold pearsonLowerCubic
      have ht3 : 0 ≤ t ^ 3 := by positivity
      linarith
    have hP_le : pearsonUpperCubic r₀ M t ≤ r₀ * (M - 1) := by
      unfold pearsonUpperCubic
      have h1 : (10 - 2 * M) * t ≤ 0 := by nlinarith
      have h2 : 0 ≤ t ^ 2 * (r₀ - t) := mul_nonneg (sq_nonneg t) (by linarith)
      nlinarith
    exact max_le (by linarith) (by linarith)

/-- Radius-six cubic/quadratic maximization bound `max(P_6(t), Q_6(t)) ≤ Z_0`
for `0 ≤ t ≤ g ≤ 2` (`sections/fourier.tex`, lines 381–387). -/
theorem max_pearsonCubics_six_le_pearsonZ0 {M g t : ℝ}
    (ht0 : 0 ≤ t) (htg : t ≤ g) (hg2 : g ≤ 2) :
    max (pearsonUpperCubic 6 M t) (pearsonLowerCubic 6 M t) ≤ pearsonZ0 M g := by
  unfold pearsonZ0
  by_cases hM5 : M ≤ 5
  · simp only [hM5, ↓reduceIte]
    have hQ_le_P : pearsonLowerCubic 6 M t ≤ pearsonUpperCubic 6 M t := by
      unfold pearsonLowerCubic pearsonUpperCubic
      have ht3 : 0 ≤ t ^ 3 := by positivity
      nlinarith
    by_cases hd : 0 ≤ (10 - 2 * M) - 12 * g + 3 * g ^ 2
    · simp only [hd, ↓reduceIte]
      have hP_le : pearsonUpperCubic 6 M t ≤ pearsonUpperCubic 6 M g := by
        have hid : pearsonUpperCubic 6 M g - pearsonUpperCubic 6 M t =
            (g - t) * (((10 - 2 * M) - 12 * g + 3 * g ^ 2) + (g - t) * (6 - 2 * g - t)) := by
          unfold pearsonUpperCubic
          ring
        have hgt : 0 ≤ g - t := sub_nonneg.mpr htg
        have h6 : 0 ≤ 6 - 2 * g - t := by linarith
        have hprod : 0 ≤ (g - t) *
            (((10 - 2 * M) - 12 * g + 3 * g ^ 2) + (g - t) * (6 - 2 * g - t)) :=
          mul_nonneg hgt (add_nonneg hd (mul_nonneg hgt h6))
        linarith
      exact max_le hP_le (hQ_le_P.trans hP_le)
    · simp only [hd, ↓reduceIte]
      have h6g : 0 < 6 - g := by linarith
      have hP_quad : pearsonUpperCubic 6 M t ≤
          6 * (M - 1) + (10 - 2 * M) * t - (6 - g) * t ^ 2 := by
        unfold pearsonUpperCubic
        have ht3 : t ^ 3 ≤ g * t ^ 2 := by nlinarith [sq_nonneg t]
        linarith
      have hcsq :
          (10 - 2 * M) * t - (6 - g) * t ^ 2 ≤ (10 - 2 * M) ^ 2 / (4 * (6 - g)) := by
        have hid :
            (10 - 2 * M) ^ 2 / (4 * (6 - g)) - ((10 - 2 * M) * t - (6 - g) * t ^ 2) =
              (6 - g) * (t - (10 - 2 * M) / (2 * (6 - g))) ^ 2 := by
          field_simp [h6g.ne']
          ring
        have hnn : 0 ≤ (6 - g) * (t - (10 - 2 * M) / (2 * (6 - g))) ^ 2 := by positivity
        linarith
      have hP_le : pearsonUpperCubic 6 M t ≤
          6 * (M - 1) + (10 - 2 * M) ^ 2 / (4 * (6 - g)) := by linarith
      exact max_le hP_le (hQ_le_P.trans hP_le)
  · simp only [hM5, ↓reduceIte]
    have hP_le : pearsonUpperCubic 6 M t ≤ 6 * (M - 1) + (2 * M - 10) ^ 2 / 24 := by
      unfold pearsonUpperCubic
      have h1 : (10 - 2 * M) * t ≤ 0 := by nlinarith
      have h2 : 0 ≤ t ^ 2 * (6 - t) := mul_nonneg (sq_nonneg t) (by linarith)
      have h3 : 0 ≤ (2 * M - 10) ^ 2 / 24 := by positivity
      nlinarith
    have hQ_le : pearsonLowerCubic 6 M t ≤ 6 * (M - 1) + (2 * M - 10) ^ 2 / 24 := by
      unfold pearsonLowerCubic
      have ht3 : 0 ≤ t ^ 3 := by positivity
      have hcsq : (2 * M - 10) * t - 6 * t ^ 2 ≤ (2 * M - 10) ^ 2 / 24 := by
        have hid : (2 * M - 10) ^ 2 / 24 - ((2 * M - 10) * t - 6 * t ^ 2) =
            6 * (t - (2 * M - 10) / 12) ^ 2 := by ring
        have hnn : 0 ≤ 6 * (t - (2 * M - 10) / 12) ^ 2 := by positivity
        linarith
      linarith
    exact max_le hP_le hQ_le

/-- Broad triangle moment envelope (`j:local:fourier:z0`, `sections/fourier.tex` line 389
and `sections/acquisition.tex` lines 896–900):
for `|X| ≤ R ≤ 6`, `μ_4 ≤ M`, `E|X|^5 ≤ E₅`, and `|γ| ≤ g ≤ 2`,
`120 |z| ≤ min(E₅ + 10 g, min(Z_0, Z_r))`, `|a| ≤ max(2, M - 3) / 24`, and `μ_6 ≤ R E₅`. -/
theorem StandardizedLaw.one_hundred_twenty_abs_fourierCoeffZ_le_triangle
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R M E₅ g : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hR6 : R ≤ 6) (hM : fourthMoment P ≤ M)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hg : |thirdSignedMoment P| ≤ g) (hg2 : g ≤ 2) :
    120 * |fourierCoeffZ P| ≤
        min (E₅ + 10 * g) (min (pearsonZ0 M g) (pearsonZr R M g)) ∧
      |fourierCoeffA P| ≤ max 2 (M - 3) / 24 ∧
      sixthMoment P ≤ R * E₅ := by
  have h1R : 1 ≤ R := hP.one_le_of_ae_abs_le hsupp
  have hR_pos : 0 < R := by linarith
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_ae_abs_le hsupp
  have h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) :=
    integrable_abs_pow_of_ae_abs_le hsupp 5
  have h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ) :=
    integrable_sixth_of_ae_abs_le hsupp
  have hz_e5 : 120 * |fourierCoeffZ P| ≤ E₅ + 10 * g := by
    have h120 : 120 * |fourierCoeffZ P| = |10 * thirdSignedMoment P - fifthSignedMoment P| := by
      unfold fourierCoeffZ
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
      ring
    rw [h120]
    have htri : |10 * thirdSignedMoment P - fifthSignedMoment P| ≤
        10 * |thirdSignedMoment P| + |fifthSignedMoment P| := by
      calc
        |10 * thirdSignedMoment P - fifthSignedMoment P| =
            |10 * thirdSignedMoment P + -fifthSignedMoment P| := by ring_nf
        _ ≤ |10 * thirdSignedMoment P| + |-fifthSignedMoment P| := abs_add_le _ _
        _ = 10 * |thirdSignedMoment P| + |fifthSignedMoment P| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_neg]
    linarith [abs_fifthSignedMoment_le_fifthAbsoluteMoment P]
  have hz_z0 : 120 * |fourierCoeffZ P| ≤ pearsonZ0 M g := by
    have hr6γ : 2 * |thirdSignedMoment P| ≤ 6 := by linarith
    exact (hP.one_hundred_twenty_abs_fourierCoeffZ_le_max_cubics hsupp hR6 hM hr6γ).trans
      (max_pearsonCubics_six_le_pearsonZ0 (abs_nonneg _) hg hg2)
  have hz_zr : 120 * |fourierCoeffZ P| ≤ pearsonZr R M g := by
    have hRr₀ : R ≤ max R (2 * g) := le_max_left _ _
    have hr₀γ : 2 * |thirdSignedMoment P| ≤ max R (2 * g) :=
      (by linarith : 2 * |thirdSignedMoment P| ≤ 2 * g).trans (le_max_right _ _)
    exact (hP.one_hundred_twenty_abs_fourierCoeffZ_le_max_cubics hsupp hRr₀ hM hr₀γ).trans
      (max_pearsonCubics_le_pearsonZr M hR_pos (abs_nonneg _) hg)
  have ha_le : |fourierCoeffA P| ≤ max 2 (M - 3) / 24 := by
    unfold fourierCoeffA
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
    · have hm3 : M - 3 ≤ max 2 (M - 3) := le_max_right _ _
      linarith
    · have h1m4 : 1 ≤ fourthMoment P := by
        linarith [hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4,
          sq_nonneg (thirdSignedMoment P)]
      have h2 : (2 : ℝ) ≤ max 2 (M - 3) := le_max_left _ _
      linarith
  have hm6_le : sixthMoment P ≤ R * E₅ := by
    have hae : ∀ᵐ x ∂(P : Measure ℝ), x ^ 6 ≤ R * |x| ^ 5 := by
      filter_upwards [hsupp] with x hx
      have hx6 : x ^ 6 = |x| * |x| ^ 5 := by
        have hid : |x| * |x| ^ 5 = (|x| ^ 2) ^ 3 := by ring
        rw [hid, sq_abs]
        ring
      rw [hx6]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    calc
      sixthMoment P ≤ ∫ x : ℝ, R * |x| ^ 5 ∂(P : Measure ℝ) :=
        integral_mono_ae h6 (h5.const_mul R) hae
      _ = R * fifthAbsoluteMoment P := by rw [integral_const_mul]; rfl
      _ ≤ R * E₅ := mul_le_mul_of_nonneg_left hE5 hR_pos.le
  exact ⟨le_min hz_e5 (le_min hz_z0 hz_zr), ha_le, hm6_le⟩

/-! ## Proposition `j:local:paired-rectangle`: A positive cancellation rectangle -/

/-- Fourth-order coefficient ceiling `a_* = (2 - γ_l^2) / 24` in Proposition `j:local:paired-rectangle`
(`sections/acquisition.tex`, line 913). -/
def pairedRectAStar (γ_l : ℝ) : ℝ :=
  (2 - γ_l ^ 2) / 24

/-- Symmetric fifth-order ceiling `Z` in Proposition `j:local:paired-rectangle`
(`sections/acquisition.tex`, lines 913–914). -/
def pairedRectZ (R M E₅ g : ℝ) : ℝ :=
  let tStar := min g ((10 - 2 * M) / (2 * (R - g)))
  min (E₅ + 10 * g) (R * (M - 1) + (10 - 2 * M) * tStar - (R - g) * tStar ^ 2) / 120

/-- Lower fifth-order coordinate `z_l` in Proposition `j:local:paired-rectangle`
(`sections/acquisition.tex`, lines 915–916). -/
def pairedRectZL (R M E₅ γ_l g : ℝ) : ℝ :=
  max (-pairedRectZ R M E₅ g)
    ((8 * γ_l - γ_l ^ 3 - (R + 2 * γ_l) * (M - 1 - γ_l ^ 2)) / 120)

/-- Upper fifth-order coordinate `z_u = Z` in Proposition `j:local:paired-rectangle`
(`sections/acquisition.tex`, line 916). -/
def pairedRectZU (R M E₅ g : ℝ) : ℝ :=
  pairedRectZ R M E₅ g

/-- Lower cancellation coordinate `c_l = (3 - M) γ_l / 144` in Proposition `j:local:paired-rectangle`
(`sections/acquisition.tex`, line 917). -/
def pairedRectCL (M γ_l : ℝ) : ℝ :=
  (3 - M) * γ_l / 144

/-- Upper cancellation coordinate `c_u = (2 - γ_l^2) g / 144` in Proposition `j:local:paired-rectangle`
(`sections/acquisition.tex`, line 917). -/
def pairedRectCU (γ_l g : ℝ) : ℝ :=
  (2 - γ_l ^ 2) * g / 144

/-- Sharpened upper cancellation coordinate `min(c_u, (2 g - g^3) / 144)` valid when `3 g^2 ≤ 2`
(`sections/acquisition.tex`, lines 922–923). -/
def pairedRectCUSharp (γ_l g : ℝ) : ℝ :=
  min (pairedRectCU γ_l g) ((2 * g - g ^ 3) / 144)

/-- Sixth-moment ceiling `M_6` in Proposition `j:local:paired-rectangle`
(`sections/acquisition.tex`, lines 918–919). -/
def pairedRectM6 (R M E₅ γ_l g : ℝ) : ℝ :=
  min (R * E₅)
    (1 + 3 * g ^ 2 + g ^ 4 + (R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2) * (M - 1 - γ_l ^ 2))

/-- **Proposition `j:local:paired-rectangle` (`γ ≥ 0` orientation)**
(`sections/acquisition.tex`, lines 906–940):
under `|X| ≤ R`, `μ_4 ≤ M < 3`, `E|X|^5 ≤ E₅`, `0 ≤ γ_l ≤ γ ≤ g`, `g^2 < 2`, and `2 g < R`,
the Pearson defect measure encloses `|a| ≤ a_*`, `|z| ≤ Z`, `z ∈ [z_l, z_u]`, `c ∈ [c_l, c_u]`,
`μ_6 ≤ M_6`, and when `3 g^2 ≤ 2` also `c ≤ min(c_u, (2 g - g^3) / 144)`. -/
theorem StandardizedLaw.paired_rectangle_of_nonneg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R M E₅ γ_l g : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ thirdSignedMoment P) (hg : thirdSignedMoment P ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R) :
    0 ≤ M - 1 - γ_l ^ 2 ∧
      |fourierCoeffA P| ≤ pairedRectAStar γ_l ∧
      |fourierCoeffZ P| ≤ pairedRectZ R M E₅ g ∧
      sixthMoment P ≤ pairedRectM6 R M E₅ γ_l g ∧
      pairedRectZL R M E₅ γ_l g ≤ fourierCoeffZ P ∧
      fourierCoeffZ P ≤ pairedRectZU R M E₅ g ∧
      pairedRectCL M γ_l ≤ pairedCancelCoeffC P ∧
      pairedCancelCoeffC P ≤ pairedRectCU γ_l g ∧
      (3 * g ^ 2 ≤ 2 → pairedCancelCoeffC P ≤ pairedRectCUSharp γ_l g) := by
  set γ := thirdSignedMoment P
  have hγ0 : 0 ≤ γ := hγl0.trans hγl
  have hg0 : 0 ≤ g := hγ0.trans hg
  have hR_pos : 0 < R := by linarith
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_ae_abs_le hsupp
  have h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) :=
    integrable_abs_pow_of_ae_abs_le hsupp 5
  have h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ) :=
    integrable_sixth_of_ae_abs_le hsupp
  have hγl_sq : γ_l ^ 2 ≤ γ ^ 2 := by nlinarith
  have hγ_sq_g : γ ^ 2 ≤ g ^ 2 := by nlinarith
  have hm4_low : 1 + γ ^ 2 ≤ fourthMoment P := hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
  have hM_def : 0 ≤ M - 1 - γ_l ^ 2 := by linarith
  have hvQ_eq : pearsonDefect P = fourthMoment P - 1 - γ ^ 2 := hP.pearsonDefect_eq h4
  have hvQ_nn : 0 ≤ pearsonDefect P := pearsonDefect_nonneg P
  have hvQ_le : pearsonDefect P ≤ M - 1 - γ_l ^ 2 := by linarith
  have ha_le : |fourierCoeffA P| ≤ pairedRectAStar γ_l := by
    unfold fourierCoeffA pairedRectAStar
    have hpos : 0 < 3 - fourthMoment P := by linarith
    rw [abs_div, abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  have hc_low : pairedRectCL M γ_l ≤ pairedCancelCoeffC P := by
    unfold pairedRectCL pairedCancelCoeffC fourierCoeffA
    have h1 : 0 ≤ 3 - M := by linarith
    have h2 : 3 - M ≤ 3 - fourthMoment P := by linarith
    have hmul : (3 - M) * γ_l ≤ (3 - fourthMoment P) * γ :=
      mul_le_mul h2 hγl hγl0 (by linarith)
    linarith
  have hc_up : pairedCancelCoeffC P ≤ pairedRectCU γ_l g := by
    unfold pairedRectCU pairedCancelCoeffC fourierCoeffA
    have h1 : 3 - fourthMoment P ≤ 2 - γ_l ^ 2 := by linarith
    have h2 : 0 ≤ 3 - fourthMoment P := by linarith
    have h3 : 0 ≤ 2 - γ_l ^ 2 := by linarith
    have hmul : (3 - fourthMoment P) * γ ≤ (2 - γ_l ^ 2) * g :=
      mul_le_mul h1 hg hγ0 h3
    linarith
  have hc_sharp : 3 * g ^ 2 ≤ 2 → pairedCancelCoeffC P ≤ pairedRectCUSharp γ_l g := by
    intro h3g
    refine le_min hc_up ?_
    have hc144 := hP.one_hundred_forty_four_mul_pairedCancelCoeffC h4
    have h1 : 144 * pairedCancelCoeffC P ≤ 2 * γ - γ ^ 3 := by
      nlinarith [hc144, hvQ_nn, hγ0]
    have h2 : 2 * γ - γ ^ 3 ≤ 2 * g - g ^ 3 := by
      have hid : (2 * g - g ^ 3) - (2 * γ - γ ^ 3) =
          (g - γ) * (2 - (g ^ 2 + g * γ + γ ^ 2)) := by ring
      have hsum : g ^ 2 + g * γ + γ ^ 2 ≤ 3 * g ^ 2 := by nlinarith
      have hfac : 0 ≤ (g - γ) * (2 - (g ^ 2 + g * γ + γ ^ 2)) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    linarith
  have hz_abs : |fourierCoeffZ P| ≤ pairedRectZ R M E₅ g := by
    have hz_e5 : 120 * |fourierCoeffZ P| ≤ E₅ + 10 * g := by
      have h120 : 120 * |fourierCoeffZ P| = |10 * γ - fifthSignedMoment P| := by
        unfold fourierCoeffZ
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
        ring
      rw [h120]
      have htri : |10 * γ - fifthSignedMoment P| ≤ 10 * |γ| + |fifthSignedMoment P| := by
        calc
          |10 * γ - fifthSignedMoment P| = |10 * γ + -fifthSignedMoment P| := by ring_nf
          _ ≤ |10 * γ| + |-fifthSignedMoment P| := abs_add_le _ _
          _ = 10 * |γ| + |fifthSignedMoment P| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_neg]
      rw [abs_of_nonneg hγ0] at htri
      linarith [abs_fifthSignedMoment_le_fifthAbsoluteMoment P]
    have hr₀_eq : max R (2 * g) = R := max_eq_left hR2g.le
    have hM5 : M ≤ 5 := by linarith
    have hzr_eq : pearsonZr R M g =
        let tStar := min g ((10 - 2 * M) / (2 * (R - g)))
        R * (M - 1) + (10 - 2 * M) * tStar - (R - g) * tStar ^ 2 := by
      unfold pearsonZr
      simp only [hr₀_eq, hM5, ↓reduceIte]
    have hrγ : 2 * |γ| ≤ R := by rw [abs_of_nonneg hγ0]; linarith
    have hz_zr : 120 * |fourierCoeffZ P| ≤ pearsonZr R M g := by
      have hmax := hP.one_hundred_twenty_abs_fourierCoeffZ_le_max_cubics hsupp (le_refl R) hM hrγ
      have hγg : |γ| ≤ g := by rw [abs_of_nonneg hγ0]; exact hg
      have hcub := max_pearsonCubics_le_pearsonZr M hR_pos (abs_nonneg γ) hγg
      rw [hr₀_eq] at hcub
      exact hmax.trans hcub
    rw [hzr_eq] at hz_zr
    unfold pairedRectZ
    have hmin := le_min hz_e5 hz_zr
    linarith
  have hz_low : pairedRectZL R M E₅ γ_l g ≤ fourierCoeffZ P := by
    refine max_le (by linarith [(abs_le.mp hz_abs).1]) ?_
    have hrγ : 2 * γ ≤ R := by linarith
    obtain ⟨hl_cub, _⟩ :=
      hP.fourierCoeffZ_mem_pearsonCubics_of_nonneg hsupp (le_refl R) hM hγ0 hrγ
    have hmono :
        8 * γ_l - γ_l ^ 3 - (R + 2 * γ_l) * (M - 1 - γ_l ^ 2) ≤ -pearsonLowerCubic R M γ := by
      have hid : (-pearsonLowerCubic R M γ) -
          (8 * γ_l - γ_l ^ 3 - (R + 2 * γ_l) * (M - 1 - γ_l ^ 2)) =
          (γ - γ_l) * ((10 - 2 * M) + R * (γ + γ_l) + (γ ^ 2 + γ * γ_l + γ_l ^ 2)) := by
        unfold pearsonLowerCubic
        ring
      have hfac1 : 0 ≤ γ - γ_l := sub_nonneg.mpr hγl
      have hfac2 : 0 ≤ (10 - 2 * M) + R * (γ + γ_l) + (γ ^ 2 + γ * γ_l + γ_l ^ 2) := by
        have h10 : 0 ≤ 10 - 2 * M := by linarith
        have hRterm : 0 ≤ R * (γ + γ_l) := by positivity
        have hsqterm : 0 ≤ γ ^ 2 + γ * γ_l + γ_l ^ 2 := by positivity
        linarith
      nlinarith
    linarith
  have hz_up : fourierCoeffZ P ≤ pairedRectZU R M E₅ g := (abs_le.mp hz_abs).2
  have hm6 : sixthMoment P ≤ pairedRectM6 R M E₅ γ_l g := by
    have hm6_re5 : sixthMoment P ≤ R * E₅ := by
      have hae : ∀ᵐ x ∂(P : Measure ℝ), x ^ 6 ≤ R * |x| ^ 5 := by
        filter_upwards [hsupp] with x hx
        have hx6 : x ^ 6 = |x| * |x| ^ 5 := by
          have hid : |x| * |x| ^ 5 = (|x| ^ 2) ^ 3 := by ring
          rw [hid, sq_abs]
          ring
        rw [hx6]
        exact mul_le_mul_of_nonneg_right hx (by positivity)
      calc
        sixthMoment P ≤ ∫ x : ℝ, R * |x| ^ 5 ∂(P : Measure ℝ) :=
          integral_mono_ae h6 (h5.const_mul R) hae
        _ = R * fifthAbsoluteMoment P := by rw [integral_const_mul]; rfl
        _ ≤ R * E₅ := mul_le_mul_of_nonneg_left hE5 hR_pos.le
    have hm6_pearson :
        sixthMoment P ≤
          1 + 3 * g ^ 2 + g ^ 4 +
            (R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2) * (M - 1 - γ_l ^ 2) := by
      rw [hP.sixthMoment_eq_pearson h6]
      have hi_q : Integrable (fun x : ℝ => pearsonPoly γ x ^ 2) (P : Measure ℝ) :=
        hP.integrable_pearsonPoly_sq h4 γ
      have hi_q6 : Integrable
          (fun x : ℝ => pearsonPoly γ x ^ 2 * ((x + γ) ^ 2 + 2 * γ ^ 2 + 2))
          (P : Measure ℝ) :=
        hP.integrable_pearsonPoly_sq_mul_quad h6
      have hae : ∀ᵐ x ∂(P : Measure ℝ),
          pearsonPoly γ x ^ 2 * ((x + γ) ^ 2 + 2 * γ ^ 2 + 2) ≤
            (R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2) * pearsonPoly γ x ^ 2 := by
        filter_upwards [hsupp] with x hx
        have hx_abs := abs_le.mp hx
        have h1 : -(R + g) ≤ x + γ := by linarith
        have h2 : x + γ ≤ R + g := by linarith
        have hsq : (x + γ) ^ 2 ≤ (R + g) ^ 2 := by nlinarith
        have hquad : (x + γ) ^ 2 + 2 * γ ^ 2 + 2 ≤ R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2 := by
          nlinarith
        exact (mul_comm _ _).trans_le
          (mul_le_mul_of_nonneg_right hquad (sq_nonneg _))
      have hint :
          ∫ x : ℝ, pearsonPoly γ x ^ 2 * ((x + γ) ^ 2 + 2 * γ ^ 2 + 2) ∂(P : Measure ℝ) ≤
            (R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2) * pearsonDefect P := by
        calc
          ∫ x : ℝ, pearsonPoly γ x ^ 2 * ((x + γ) ^ 2 + 2 * γ ^ 2 + 2) ∂(P : Measure ℝ) ≤
              ∫ x : ℝ, (R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2) * pearsonPoly γ x ^ 2
                ∂(P : Measure ℝ) :=
            integral_mono_ae hi_q6 (hi_q.const_mul _) hae
          _ = (R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2) * pearsonDefect P := by
            rw [integral_const_mul]; rfl
      have hconst_pos : 0 ≤ R ^ 2 + 2 * R * g + 3 * g ^ 2 + 2 := by positivity
      have hγ4 : γ ^ 4 ≤ g ^ 4 := by nlinarith [hγ_sq_g, sq_nonneg γ, sq_nonneg g]
      nlinarith
    exact le_min hm6_re5 hm6_pearson
  exact ⟨hM_def, ha_le, hz_abs, hm6, hz_low, hz_up, hc_low, hc_up, hc_sharp⟩

/-- **Proposition `j:local:paired-rectangle` (general sign-symmetric formulation)**
(`sections/acquisition.tex`, lines 906–940):
without assuming a sign on `γ = E[X^3]`, there exists a simultaneous odd-coefficient sign
`σ ∈ {1, -1}` (`σ γ = |γ|`) placing `(σ z, σ c)` in `[z_l, z_u] × [c_l, c_u]` while bounding
`|a| ≤ a_*`, `|z| ≤ Z`, and `μ_6 ≤ M_6`. -/
theorem StandardizedLaw.paired_rectangle_exists_sign
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R M E₅ γ_l g : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R) :
    0 ≤ M - 1 - γ_l ^ 2 ∧
      |fourierCoeffA P| ≤ pairedRectAStar γ_l ∧
      |fourierCoeffZ P| ≤ pairedRectZ R M E₅ g ∧
      sixthMoment P ≤ pairedRectM6 R M E₅ γ_l g ∧
      ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        pairedRectZL R M E₅ γ_l g ≤ σ * fourierCoeffZ P ∧
        σ * fourierCoeffZ P ≤ pairedRectZU R M E₅ g ∧
        pairedRectCL M γ_l ≤ σ * pairedCancelCoeffC P ∧
        σ * pairedCancelCoeffC P ≤ pairedRectCU γ_l g ∧
        (3 * g ^ 2 ≤ 2 → σ * pairedCancelCoeffC P ≤ pairedRectCUSharp γ_l g) := by
  rcases le_or_gt 0 (thirdSignedMoment P) with hγ | hγ
  · have hγ_abs : |thirdSignedMoment P| = thirdSignedMoment P := abs_of_nonneg hγ
    rw [hγ_abs] at hγl hg
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hP.paired_rectangle_of_nonneg hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g
    refine ⟨h1, h2, h3, h4, 1, Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simpa
  · have hγ_abs : |thirdSignedMoment P| = -thirdSignedMoment P := abs_of_neg hγ
    have hP' : StandardizedLaw (reflectedLaw P) := hP.reflected
    have hsupp' := ae_abs_le_reflectedLaw hsupp
    have hM' : fourthMoment (reflectedLaw P) ≤ M := by rwa [fourthMoment_reflectedLaw]
    have hE5' : fifthAbsoluteMoment (reflectedLaw P) ≤ E₅ := by
      rwa [fifthAbsoluteMoment_reflectedLaw]
    have hγl' : γ_l ≤ thirdSignedMoment (reflectedLaw P) := by
      rw [thirdSignedMoment_reflectedLaw, ← hγ_abs]; exact hγl
    have hg' : thirdSignedMoment (reflectedLaw P) ≤ g := by
      rw [thirdSignedMoment_reflectedLaw, ← hγ_abs]; exact hg
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      hP'.paired_rectangle_of_nonneg hsupp' hM' hM3 hE5' hγl0 hγl' hg' hg2 hR2g
    rw [fourierCoeffA_reflectedLaw] at h2
    rw [fourierCoeffZ_reflectedLaw, abs_neg] at h3
    rw [sixthMoment_reflectedLaw] at h4
    rw [fourierCoeffZ_reflectedLaw] at h5 h6
    rw [pairedCancelCoeffC_reflectedLaw] at h7 h8 h9
    refine ⟨h1, h2, h3, h4, -1, Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩
    · simpa using h5
    · simpa using h6
    · simpa using h7
    · simpa using h8
    · intro h3g; simpa using h9 h3g

end BerryEsseen
