module

public import BerryEsseen.Analysis.CompensatedInversion
public import BerryEsseen.Analysis.GaussianDensityDerivatives
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Signed Edgeworth Payoff Correction and Actual Fourier Remainder Ledger (`j:fourier:ledger`)

This module constructs the signed cubic-compensated Gaussian comparison density
`w(x) = φ(x) (1 + γ / (6 √n) * (x^3 - 3 x))` (`sections/fourier.tex`, lines 1754–1765),
computes its moments, scale-`√n` Fourier transform `edgeworthCharFun P n t`, and exact
smooth-payoff correction `2 γ φ(z) / (3 √n)` via elementary integration by parts on
`(-∞, z]` and `(z, ∞)` (using explicit Gaussian-Hermite antiderivatives rather than any
distributional `δ_z` postulate), and combines them with `CompensatedInversion` to establish
the unconditional actual-law Fourier remainder representations and `j:fourier:ledger`:

1. **Signed Edgeworth density moments and Fourier transform:**
   - `integral_edgeworthDensity`: `∫ x, edgeworthDensity P n x = 1`.
   - `integral_id_mul_edgeworthDensity`: `∫ x, x * edgeworthDensity P n x = 0`.
   - `integrable_abs_pow_mul_abs_edgeworthDensity`: `Integrable (fun x => |x|^k * |edgeworthDensity P n x|)` for all `k : ℕ`.
   - `integral_cexp_scale_edgeworthDensity` and `charFun_edgeworthScalePos_sub_neg`:
     the scale-`√n` pushforward of `edgeworthDensity P n x dx` has Fourier transform
     `edgeworthCharFun P n t`.

2. **Exact smooth-payoff correction (atom-free elementary FTC on `(-∞, z]` and `(z, ∞)`):**
   - `integral_signedQuadPayoff_gaussian_cubic`:
     `∫ x : ℝ, signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) = 4 * gaussianPDFReal 0 1 z`.
   - `integral_signedQuadPayoff_edgeworthDensity`:
     `∫ x : ℝ, signedQuadPayoff z x * edgeworthDensity P n x = (∫ x, signedQuadPayoff z x ∂standardGaussian) + 2 * thirdSignedMoment P * gaussianPDFReal 0 1 z / (3 * √n)`.

3. **Unconditional actual-law Fourier remainder and `j:fourier:ledger` (`0 < n`, hence `2 ≤ n`):**
   - `smoothPayoffError_eq_fourier_integral` (`sections/fourier.tex`, eq. 1759–1760).
   - `fourierRemainderE_eq_fourier_integral` (`sections/fourier.tex`, line 1762).
   - `abs_fourierRemainderE_le_ledger` (`sections/fourier.tex`, eq. 1764, `j:fourier:ledger`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace BerryEsseen

/-! ## 1. Standard Gaussian polynomial-moment integrability helpers -/

@[fun_prop]
private theorem continuous_gaussianPDFReal_std :
    Continuous (gaussianPDFReal 0 1) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_gaussianPDFReal_std x).continuousAt

/-- Every absolute polynomial moment `|x|^k * gaussianPDFReal 0 1 x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_abs_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * gaussianPDFReal 0 1 x) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simpa using integrable_gaussianPDFReal 0 1
  · have hmem : MemLp (fun x : ℝ => x) (k : ℝ≥0∞) (gaussianReal 0 1) :=
      memLp_id_gaussianReal' (k : ℝ≥0∞) (by simp)
    have hint_gauss : Integrable (fun x : ℝ => |x| ^ k) (gaussianReal 0 1) := by
      simpa only [Real.norm_eq_abs] using hmem.integrable_norm_pow hk
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero] at hint_gauss
    have hwd := (integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp hint_gauss
    refine hwd.congr (Eventually.of_forall fun x => ?_)
    simp [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg 0 1 x)]

/-- Every signed polynomial moment `x^k * gaussianPDFReal 0 1 x` is Lebesgue integrable on `ℝ`. -/
theorem integrable_pow_mul_gaussianPDFReal (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * gaussianPDFReal 0 1 x) := by
  refine (integrable_abs_pow_mul_gaussianPDFReal k).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]

/-! ## 2. Signed Edgeworth comparison density, moments, and Fourier transform -/

/-- Signed cubic-compensated Gaussian comparison density
`w(x) = φ(x) * (1 + γ / (6 √n) * (x^3 - 3 x))` (`sections/fourier.tex`, line 1755). -/
def edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  gaussianPDFReal 0 1 x *
    (1 + thirdSignedMoment P / (6 * Real.sqrt (n : ℝ)) * (x ^ 3 - 3 * x))

@[fun_prop]
theorem continuous_edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Continuous (edgeworthDensity P n) := by
  unfold edgeworthDensity
  fun_prop

/-- Finite absolute moments `∫ |x|^k |w(x)| dx < ∞` for all `k : ℕ`. -/
theorem integrable_abs_pow_mul_abs_edgeworthDensity (P : ProbabilityMeasure ℝ) (n k : ℕ) :
    Integrable (fun x : ℝ => |x| ^ k * |edgeworthDensity P n x|) := by
  let c : ℝ := |thirdSignedMoment P / (6 * Real.sqrt (n : ℝ))|
  have hdom : Integrable (fun x : ℝ =>
      |x| ^ k * gaussianPDFReal 0 1 x +
        c * (|x| ^ (k + 3) * gaussianPDFReal 0 1 x) +
        (3 * c) * (|x| ^ (k + 1) * gaussianPDFReal 0 1 x)) :=
    ((integrable_abs_pow_mul_gaussianPDFReal k).add
      ((integrable_abs_pow_mul_gaussianPDFReal (k + 3)).const_mul c)).add
      ((integrable_abs_pow_mul_gaussianPDFReal (k + 1)).const_mul (3 * c))
  refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  have hphi : 0 ≤ gaussianPDFReal 0 1 x := gaussianPDFReal_nonneg 0 1 x
  have hnn : 0 ≤ |x| ^ k * |edgeworthDensity P n x| := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  unfold edgeworthDensity
  rw [abs_mul, abs_of_nonneg hphi]
  have hpoly : |1 + thirdSignedMoment P / (6 * Real.sqrt (n : ℝ)) * (x ^ 3 - 3 * x)| ≤
      1 + c * (|x| ^ 3 + 3 * |x|) := by
    calc
      |1 + thirdSignedMoment P / (6 * Real.sqrt (n : ℝ)) * (x ^ 3 - 3 * x)|
          ≤ |1| + |thirdSignedMoment P / (6 * Real.sqrt (n : ℝ)) * (x ^ 3 - 3 * x)| :=
            abs_add_le _ _
      _ = 1 + c * |x ^ 3 - 3 * x| := by rw [abs_one, abs_mul]
      _ ≤ 1 + c * (|x ^ 3| + |3 * x|) := by
          gcongr
          exact abs_sub _ _
      _ = 1 + c * (|x| ^ 3 + 3 * |x|) := by
          rw [abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  calc
    |x| ^ k * (gaussianPDFReal 0 1 x *
        |1 + thirdSignedMoment P / (6 * Real.sqrt (n : ℝ)) * (x ^ 3 - 3 * x)|)
        ≤ |x| ^ k * (gaussianPDFReal 0 1 x * (1 + c * (|x| ^ 3 + 3 * |x|))) := by
          gcongr
    _ = |x| ^ k * gaussianPDFReal 0 1 x +
          c * (|x| ^ (k + 3) * gaussianPDFReal 0 1 x) +
          (3 * c) * (|x| ^ (k + 1) * gaussianPDFReal 0 1 x) := by
          simp only [pow_add, pow_one]
          ring

/-- Lebesgue integrability of `edgeworthDensity P n`. -/
theorem integrable_edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (edgeworthDensity P n) := by
  have h := integrable_abs_pow_mul_abs_edgeworthDensity P n 0
  refine h.mono' (continuous_edgeworthDensity P n).aestronglyMeasurable ?_
  filter_upwards with x
  simp [Real.norm_eq_abs]

/-- Lebesgue integrability of `x ↦ x * edgeworthDensity P n x`. -/
theorem integrable_id_mul_edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x * edgeworthDensity P n x) := by
  have h := integrable_abs_pow_mul_abs_edgeworthDensity P n 1
  refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  simp [Real.norm_eq_abs]

/-- Zero integral `∫ φ(x) * (x^3 - 3 x) dx = 0` via `(x^3 - 3 x) φ(x) = (-φ'')'(x)`. -/
theorem integral_gaussian_cubic_eq_zero :
    (∫ x : ℝ, gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) = 0 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => -gaussianDensityD2 y)
        (gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) x := by
    intro x
    convert (hasDerivAt_gaussianDensityD2 x).neg using 1
    unfold gaussianDensityD3
    ring
  have hf : Integrable (fun y : ℝ => -gaussianDensityD2 y) := by
    have hrew : (fun y : ℝ => -gaussianDensityD2 y) =
        fun y : ℝ => gaussianPDFReal 0 1 y - y ^ 2 * gaussianPDFReal 0 1 y := by
      funext y; unfold gaussianDensityD2; ring
    rw [hrew]
    exact (integrable_gaussianPDFReal 0 1).sub (integrable_pow_mul_gaussianPDFReal 2)
  have hf' : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    have hrew : (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
        fun x : ℝ => x ^ 3 * gaussianPDFReal 0 1 x - 3 * (x ^ 1 * gaussianPDFReal 0 1 x) := by
      funext x; ring
    rw [hrew]
    exact (integrable_pow_mul_gaussianPDFReal 3).sub
      ((integrable_pow_mul_gaussianPDFReal 1).const_mul 3)
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf

/-- Zero first moment `∫ x * φ(x) * (x^3 - 3 x) dx = 0` via `x (x^3 - 3 x) φ(x) = (-x φ'' + φ')'(x)`. -/
theorem integral_id_mul_gaussian_cubic_eq_zero :
    (∫ x : ℝ, x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) = 0 := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ => -y * gaussianDensityD2 y + gaussianDensityD1 y)
        (x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -y * gaussianDensityD2 y)
        (-1 * gaussianDensityD2 x + -x * gaussianDensityD3 x) x :=
      ((hasDerivAt_id' x).neg).mul (hasDerivAt_gaussianDensityD2 x)
    convert h1.add (hasDerivAt_gaussianDensityD1 x) using 1
    unfold gaussianDensityD2 gaussianDensityD3
    ring
  have hf : Integrable (fun y : ℝ => -y * gaussianDensityD2 y + gaussianDensityD1 y) := by
    have hrew : (fun y : ℝ => -y * gaussianDensityD2 y + gaussianDensityD1 y) =
        fun y : ℝ => -(y ^ 3 * gaussianPDFReal 0 1 y) := by
      funext y; unfold gaussianDensityD2 gaussianDensityD1; ring
    rw [hrew]
    exact (integrable_pow_mul_gaussianPDFReal 3).neg
  have hf' : Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    have hrew : (fun x : ℝ => x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
        fun x : ℝ => x ^ 4 * gaussianPDFReal 0 1 x - 3 * (x ^ 2 * gaussianPDFReal 0 1 x) := by
      funext x; ring
    rw [hrew]
    exact (integrable_pow_mul_gaussianPDFReal 4).sub
      ((integrable_pow_mul_gaussianPDFReal 2).const_mul 3)
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hf' hf

/-- Unit total mass `∫ x, edgeworthDensity P n x = 1`. -/
theorem integral_edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) :
    (∫ x : ℝ, edgeworthDensity P n x) = 1 := by
  let c : ℝ := thirdSignedMoment P / (6 * Real.sqrt (n : ℝ))
  have hcub : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    have hrew : (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
        fun x : ℝ => x ^ 3 * gaussianPDFReal 0 1 x - 3 * (x ^ 1 * gaussianPDFReal 0 1 x) := by
      funext x; ring
    rw [hrew]
    exact (integrable_pow_mul_gaussianPDFReal 3).sub
      ((integrable_pow_mul_gaussianPDFReal 1).const_mul 3)
  have hrew : edgeworthDensity P n =
      fun x : ℝ => gaussianPDFReal 0 1 x + c * (gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    funext x; unfold edgeworthDensity; ring
  rw [hrew, integral_add (integrable_gaussianPDFReal 0 1) (hcub.const_mul c),
    integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero,
    integral_gaussian_cubic_eq_zero]
  ring

/-- Zero first moment `∫ x, x * edgeworthDensity P n x = 0`. -/
theorem integral_id_mul_edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) :
    (∫ x : ℝ, x * edgeworthDensity P n x) = 0 := by
  let c : ℝ := thirdSignedMoment P / (6 * Real.sqrt (n : ℝ))
  have hid_phi : (∫ x : ℝ, x * gaussianPDFReal 0 1 x) = 0 := by
    have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
      (f := fun x : ℝ => x) one_ne_zero
    have hmean : (∫ x : ℝ, x ∂gaussianReal 0 1) = 0 := integral_id_gaussianReal
    rw [hmean] at h
    simpa [mul_comm] using h.symm
  have hcub : Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    have hrew : (fun x : ℝ => x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
        fun x : ℝ => x ^ 4 * gaussianPDFReal 0 1 x - 3 * (x ^ 2 * gaussianPDFReal 0 1 x) := by
      funext x; ring
    rw [hrew]
    exact (integrable_pow_mul_gaussianPDFReal 4).sub
      ((integrable_pow_mul_gaussianPDFReal 2).const_mul 3)
  have hphi1 : Integrable (fun x : ℝ => x * gaussianPDFReal 0 1 x) := by
    simpa using integrable_pow_mul_gaussianPDFReal 1
  have hrew : (fun x : ℝ => x * edgeworthDensity P n x) =
      fun x : ℝ => x * gaussianPDFReal 0 1 x +
        c * (x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    funext x; unfold edgeworthDensity; ring
  rw [hrew, integral_add hphi1 (hcub.const_mul c), integral_const_mul, hid_phi,
    integral_id_mul_gaussian_cubic_eq_zero]
  ring

/-- Standard Gaussian Fourier integral `∫ exp(ξ * x * I) * φ(x) dx = exp(-ξ^2 / 2)`. -/
theorem integral_cexp_mul_gaussianPDFReal (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianPDFReal 0 1 x : ℂ)) =
      Complex.exp (-((ξ : ℂ) ^ 2 / 2)) := by
  have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
    (f := fun x : ℝ => Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)) one_ne_zero
  have hcf : (∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) ∂gaussianReal 0 1) =
      Complex.exp (-((ξ : ℂ) ^ 2 / 2)) := by
    rw [← MeasureTheory.charFun_apply_real, charFun_gaussianReal]
    simp
  rw [hcf] at h
  simpa only [Complex.real_smul, mul_comm] using h.symm

private def fourierCubicAntideriv (ξ x : ℝ) : ℂ :=
  Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) *
    (-(gaussianDensityD2 x : ℂ) + Complex.I * (ξ : ℂ) * (gaussianDensityD1 x : ℂ) +
      (ξ : ℂ) ^ 2 * (gaussianPDFReal 0 1 x : ℂ))

private theorem integrable_cexp_mul_real {g : ℝ → ℝ} (hg : Integrable g) (ξ : ℝ) :
    Integrable (fun x : ℝ => Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (g x : ℂ)) := by
  refine hg.norm.mono' (AEStronglyMeasurable.mul
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hg.aestronglyMeasurable)) ?_
  filter_upwards with x
  have hexp : Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) =
      Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
  rw [norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]

/-- Exact Fourier transform of the third-Hermite Gaussian perturbation:
`∫ exp(ξ * x * I) * φ(x) * (x^3 - 3 x) dx = -I * ξ^3 * exp(-ξ^2 / 2)` via three integrations
by parts encoded in `fourierCubicAntideriv`. -/
theorem integral_cexp_mul_gaussian_cubic (ξ : ℝ) :
    (∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) *
        ((gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) : ℝ) : ℂ)) =
      -Complex.I * (ξ : ℂ) ^ 3 * Complex.exp (-((ξ : ℂ) ^ 2 / 2)) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fourierCubicAntideriv ξ)
        (Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) *
            ((gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) : ℝ) : ℂ) +
          Complex.I * (ξ : ℂ) ^ 3 *
            (Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianPDFReal 0 1 x : ℂ))) x := by
    intro x
    unfold fourierCubicAntideriv
    have hexp : HasDerivAt (fun y : ℝ => Complex.exp ((ξ : ℂ) * (y : ℂ) * Complex.I))
        (Complex.I * (ξ : ℂ) * Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I)) x := by
      have hlin : HasDerivAt (fun y : ℝ => (ξ : ℂ) * (y : ℂ) * Complex.I)
          ((ξ : ℂ) * Complex.I) x := by
        convert (((hasDerivAt_id' x).ofReal_comp).const_mul (ξ : ℂ)).mul_const Complex.I
          using 1
        simp
      convert hlin.cexp using 1
      ring
    have hd2 : HasDerivAt (fun y : ℝ => -(gaussianDensityD2 y : ℂ))
        (-(gaussianDensityD3 x : ℂ)) x :=
      ((hasDerivAt_gaussianDensityD2 x).ofReal_comp).neg
    have hd1 : HasDerivAt (fun y : ℝ => Complex.I * (ξ : ℂ) * (gaussianDensityD1 y : ℂ))
        (Complex.I * (ξ : ℂ) * (gaussianDensityD2 x : ℂ)) x :=
      ((hasDerivAt_gaussianDensityD1 x).ofReal_comp).const_mul (Complex.I * (ξ : ℂ))
    have hd0 : HasDerivAt (fun y : ℝ => (ξ : ℂ) ^ 2 * (gaussianPDFReal 0 1 y : ℂ))
        ((ξ : ℂ) ^ 2 * (gaussianDensityD1 x : ℂ)) x :=
      ((hasDerivAt_gaussianPDFReal_std x).ofReal_comp).const_mul ((ξ : ℂ) ^ 2)
    convert hexp.mul ((hd2.add hd1).add hd0) using 1
    dsimp only [Pi.add_apply]
    unfold gaussianDensityD3
    push_cast
    linear_combination
      -((ξ : ℂ) ^ 2 * Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianDensityD1 x : ℂ)) *
        Complex.I_sq
  have hcub_real : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    have hrew : (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
        fun x : ℝ => x ^ 3 * gaussianPDFReal 0 1 x - 3 * (x ^ 1 * gaussianPDFReal 0 1 x) := by
      funext x; ring
    rw [hrew]
    exact (integrable_pow_mul_gaussianPDFReal 3).sub
      ((integrable_pow_mul_gaussianPDFReal 1).const_mul 3)
  have hint1 : Integrable (fun x : ℝ =>
      Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) *
        ((gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) : ℝ) : ℂ)) :=
    integrable_cexp_mul_real hcub_real ξ
  have hint2 : Integrable (fun x : ℝ =>
      Complex.I * (ξ : ℂ) ^ 3 *
        (Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianPDFReal 0 1 x : ℂ))) :=
    (integrable_cexp_mul_real (integrable_gaussianPDFReal 0 1) ξ).const_mul
      (Complex.I * (ξ : ℂ) ^ 3)
  have hf : Integrable (fourierCubicAntideriv ξ) := by
    have hd2_int : Integrable gaussianDensityD2 := by
      have hrew : gaussianDensityD2 =
          fun y : ℝ => y ^ 2 * gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 y := by
        funext y; unfold gaussianDensityD2; ring
      rw [hrew]
      exact (integrable_pow_mul_gaussianPDFReal 2).sub (integrable_gaussianPDFReal 0 1)
    have hd1_int : Integrable gaussianDensityD1 := by
      have hrew : gaussianDensityD1 = fun y : ℝ => -(y ^ 1 * gaussianPDFReal 0 1 y) := by
        funext y; unfold gaussianDensityD1; ring
      rw [hrew]
      exact (integrable_pow_mul_gaussianPDFReal 1).neg
    have hrew : fourierCubicAntideriv ξ = fun x : ℝ =>
        -(Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianDensityD2 x : ℂ)) +
          (Complex.I * (ξ : ℂ)) *
            (Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianDensityD1 x : ℂ)) +
          (ξ : ℂ) ^ 2 *
            (Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianPDFReal 0 1 x : ℂ)) := by
      funext x; unfold fourierCubicAntideriv; ring
    rw [hrew]
    exact ((integrable_cexp_mul_real hd2_int ξ).neg.add
      ((integrable_cexp_mul_real hd1_int ξ).const_mul (Complex.I * (ξ : ℂ)))).add
      ((integrable_cexp_mul_real (integrable_gaussianPDFReal 0 1) ξ).const_mul ((ξ : ℂ) ^ 2))
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hint1.add hint2) hf
  rw [integral_add hint1 hint2, integral_const_mul, integral_cexp_mul_gaussianPDFReal] at hzero
  exact eq_neg_of_add_eq_zero_left hzero |>.trans (by ring)

/-- Exact scale-`√n` Fourier transform of `edgeworthDensity P n` (`0 < n`):
`∫ exp(t * (√n * x) * I) * edgeworthDensity P n x dx = edgeworthCharFun P n t`. -/
theorem integral_cexp_scale_edgeworthDensity (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n)
    (t : ℝ) :
    (∫ x : ℝ, Complex.exp ((t : ℂ) * ((Real.sqrt (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
        (edgeworthDensity P n x : ℂ)) =
      edgeworthCharFun P n t := by
  let ξ : ℝ := t * Real.sqrt (n : ℝ)
  let c : ℝ := thirdSignedMoment P / (6 * Real.sqrt (n : ℝ))
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hcub_real : Integrable (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    have hrew : (fun x : ℝ => gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
        fun x : ℝ => x ^ 3 * gaussianPDFReal 0 1 x - 3 * (x ^ 1 * gaussianPDFReal 0 1 x) := by
      funext x; ring
    rw [hrew]
    exact (integrable_pow_mul_gaussianPDFReal 3).sub
      ((integrable_pow_mul_gaussianPDFReal 1).const_mul 3)
  have hrew :
      (fun x : ℝ => Complex.exp ((t : ℂ) * ((Real.sqrt (n : ℝ) * x : ℝ) : ℂ) * Complex.I) *
          (edgeworthDensity P n x : ℂ)) =
        fun x : ℝ =>
          Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) * (gaussianPDFReal 0 1 x : ℂ) +
            (c : ℂ) * (Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) *
              ((gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) : ℝ) : ℂ)) := by
    funext x
    have hexp : Complex.exp ((t : ℂ) * ((Real.sqrt (n : ℝ) * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) := by
      congr 1
      simp only [ξ]
      push_cast
      ring
    rw [hexp]
    unfold edgeworthDensity
    simp only [c]
    push_cast
    ring
  rw [hrew, integral_add (integrable_cexp_mul_real (integrable_gaussianPDFReal 0 1) ξ)
      ((integrable_cexp_mul_real hcub_real ξ).const_mul (c : ℂ)),
    integral_const_mul, integral_cexp_mul_gaussianPDFReal ξ,
    integral_cexp_mul_gaussian_cubic ξ, edgeworthCharFun_eq_cexp]
  have hξ2 : (ξ : ℂ) ^ 2 = (n : ℂ) * (t : ℂ) ^ 2 := by
    have hr : ξ ^ 2 = (n : ℝ) * t ^ 2 := by
      calc
        (t * Real.sqrt (n : ℝ)) ^ 2 = t ^ 2 * Real.sqrt (n : ℝ) ^ 2 := by ring
        _ = (n : ℝ) * t ^ 2 := by rw [hsq]; ring
    exact_mod_cast hr
  have hcξ3 : (c : ℂ) * (-Complex.I * (ξ : ℂ) ^ 3) =
      -Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6 := by
    have hr3 : c * ξ ^ 3 = (n : ℝ) * thirdSignedMoment P * t ^ 3 / 6 := by
      simp only [c, ξ]
      calc
        thirdSignedMoment P / (6 * Real.sqrt (n : ℝ)) * (t * Real.sqrt (n : ℝ)) ^ 3
            = thirdSignedMoment P * t ^ 3 * Real.sqrt (n : ℝ) ^ 2 / 6 := by
              field_simp [hsqrt_pos.ne']
        _ = (n : ℝ) * thirdSignedMoment P * t ^ 3 / 6 := by
              rw [hsq]; ring
    have hr3_c : (c : ℂ) * (ξ : ℂ) ^ 3 =
        (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6 := by
      exact_mod_cast hr3
    calc
      (c : ℂ) * (-Complex.I * (ξ : ℂ) ^ 3) = -Complex.I * ((c : ℂ) * (ξ : ℂ) ^ 3) := by ring
      _ = -Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6 := by
        rw [hr3_c]; ring
  rw [hξ2, ← mul_assoc, hcξ3]
  ring

/-! ## 3. Exact smooth-payoff correction by elementary integration by parts on `(-∞, z]` and `(z, ∞)` -/

private def quadCubicAntiderivPos (z x : ℝ) : ℝ :=
  -(x - z) ^ 2 * gaussianDensityD2 x + 2 * (x - z) * gaussianDensityD1 x -
    2 * gaussianPDFReal 0 1 x

private theorem hasDerivAt_quadCubicAntiderivPos (z x : ℝ) :
    HasDerivAt (quadCubicAntiderivPos z)
      ((x - z) ^ 2 * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) x := by
  unfold quadCubicAntiderivPos
  have h1 : HasDerivAt (fun y : ℝ => -(y - z) ^ 2) (-2 * (x - z)) x := by
    convert (((hasDerivAt_id' x).sub_const z).pow 2).neg using 1
    ring
  have h2 : HasDerivAt (fun y : ℝ => 2 * (y - z)) 2 x := by
    convert ((hasDerivAt_id' x).sub_const z).const_mul (2 : ℝ) using 1
    ring
  have ht1 := h1.mul (hasDerivAt_gaussianDensityD2 x)
  have ht2 := h2.mul (hasDerivAt_gaussianDensityD1 x)
  have ht3 := (hasDerivAt_gaussianPDFReal_std x).const_mul (2 : ℝ)
  convert (ht1.add ht2).sub ht3 using 1
  unfold gaussianDensityD3
  ring

private theorem integrable_quadCubicAntiderivPos (z : ℝ) :
    Integrable (quadCubicAntiderivPos z) := by
  have hrew : quadCubicAntiderivPos z = fun x : ℝ =>
      -(x ^ 4 * gaussianPDFReal 0 1 x) +
        (2 * z) * (x ^ 3 * gaussianPDFReal 0 1 x) +
        (-z ^ 2 - 1) * (x ^ 2 * gaussianPDFReal 0 1 x) +
        (z ^ 2 - 2) * gaussianPDFReal 0 1 x := by
    funext x
    unfold quadCubicAntiderivPos gaussianDensityD2 gaussianDensityD1
    ring
  rw [hrew]
  exact ((((integrable_pow_mul_gaussianPDFReal 4).neg.add
    ((integrable_pow_mul_gaussianPDFReal 3).const_mul (2 * z))).add
    ((integrable_pow_mul_gaussianPDFReal 2).const_mul (-z ^ 2 - 1))).add
    ((integrable_gaussianPDFReal 0 1).const_mul (z ^ 2 - 2)))

private theorem integrable_sq_sub_mul_gaussian_cubic (z : ℝ) :
    Integrable (fun x : ℝ => (x - z) ^ 2 * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
  have hrew : (fun x : ℝ => (x - z) ^ 2 * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
      fun x : ℝ =>
        x ^ 5 * gaussianPDFReal 0 1 x +
          (-2 * z) * (x ^ 4 * gaussianPDFReal 0 1 x) +
          (z ^ 2 - 3) * (x ^ 3 * gaussianPDFReal 0 1 x) +
          (6 * z) * (x ^ 2 * gaussianPDFReal 0 1 x) +
          (-3 * z ^ 2) * (x ^ 1 * gaussianPDFReal 0 1 x) := by
    funext x; ring
  rw [hrew]
  exact (((((integrable_pow_mul_gaussianPDFReal 5).add
    ((integrable_pow_mul_gaussianPDFReal 4).const_mul (-2 * z))).add
    ((integrable_pow_mul_gaussianPDFReal 3).const_mul (z ^ 2 - 3))).add
    ((integrable_pow_mul_gaussianPDFReal 2).const_mul (6 * z))).add
    ((integrable_pow_mul_gaussianPDFReal 1).const_mul (-3 * z ^ 2)))

/-- Integrability of `signedQuadPayoff z x * φ(x) * (x^3 - 3 x)` on `ℝ`. -/
theorem integrable_signedQuadPayoff_gaussian_cubic (z : ℝ) :
    Integrable (fun x : ℝ => signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
  refine (integrable_sq_sub_mul_gaussian_cubic z).norm.mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  unfold signedQuadPayoff
  simp only [Real.norm_eq_abs, abs_mul, abs_abs, ← sq, sq_abs, abs_of_nonneg (sq_nonneg (x - z))]
  exact le_rfl

/-- **Exact smooth-payoff cubic Gaussian identity (`sections/fourier.tex`, lines 1756–1759):**
`∫ x : ℝ, signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) = 4 * gaussianPDFReal 0 1 z`,
proved by elementary FTC on `(-∞, z]` and `(z, ∞)` without distributional derivatives. -/
theorem integral_signedQuadPayoff_gaussian_cubic (z : ℝ) :
    (∫ x : ℝ, signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
      4 * gaussianPDFReal 0 1 z := by
  have hf := integrable_quadCubicAntiderivPos z
  have hf' := integrable_sq_sub_mul_gaussian_cubic z
  have hpay_int := integrable_signedQuadPayoff_gaussian_cubic z
  have htop : Tendsto (quadCubicAntiderivPos z) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := z)
      (fun x _ => hasDerivAt_quadCubicAntiderivPos z x) hf'.integrableOn hf.integrableOn
  have hbot : Tendsto (fun x : ℝ => -quadCubicAntiderivPos z x) atBot (𝓝 0) := by
    have hb : Tendsto (quadCubicAntiderivPos z) atBot (𝓝 0) :=
      tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := z)
        (fun x _ => hasDerivAt_quadCubicAntiderivPos z x) hf'.integrableOn hf.integrableOn
    simpa using hb.neg
  have hright :
      (∫ x in Ioi z, signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
        2 * gaussianPDFReal 0 1 z := by
    have hcongr : ∀ x ∈ Ioi z,
        signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) =
          (x - z) ^ 2 * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) := by
      intro x hx
      have hxz : 0 < x - z := sub_pos.mpr hx
      unfold signedQuadPayoff
      rw [abs_of_pos hxz, sq]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      integral_Ioi_of_hasDerivAt_of_tendsto'
        (fun x _ => hasDerivAt_quadCubicAntiderivPos z x) hf'.integrableOn htop]
    unfold quadCubicAntiderivPos
    ring
  have hleft :
      (∫ x in Iic z, signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) =
        2 * gaussianPDFReal 0 1 z := by
    have hcongr : ∀ x ∈ Iic z,
        signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x) =
          -((x - z) ^ 2 * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
      intro x hx
      have hxz : x - z ≤ 0 := sub_nonpos.mpr hx
      unfold signedQuadPayoff
      rw [abs_of_nonpos hxz]
      ring
    rw [setIntegral_congr_fun measurableSet_Iic hcongr,
      integral_Iic_of_hasDerivAt_of_tendsto'
        (fun x _ => (hasDerivAt_quadCubicAntiderivPos z x).neg) hf'.neg.integrableOn hbot]
    dsimp only [Pi.neg_apply]
    unfold quadCubicAntiderivPos
    ring
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := z),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hpay_int.integrableOn hpay_int.integrableOn,
    hleft, hright]
  ring

/-- Exact smooth-payoff expectation under `edgeworthDensity P n`:
`∫ q_z(x) w(x) dx = E_{Z ~ N(0, 1)}[q_z(Z)] + 2 γ φ(z) / (3 √n)`. -/
theorem integral_signedQuadPayoff_edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) (z : ℝ) :
    (∫ x : ℝ, signedQuadPayoff z x * edgeworthDensity P n x) =
      (∫ x : ℝ, signedQuadPayoff z x ∂(standardGaussian : Measure ℝ)) +
        2 * thirdSignedMoment P * gaussianPDFReal 0 1 z / (3 * Real.sqrt (n : ℝ)) := by
  let c : ℝ := thirdSignedMoment P / (6 * Real.sqrt (n : ℝ))
  have hgauss_int : Integrable (fun x : ℝ => signedQuadPayoff z x * gaussianPDFReal 0 1 x) := by
    have hdom : Integrable (fun x : ℝ =>
        x ^ 2 * gaussianPDFReal 0 1 x - (2 * z) * (x ^ 1 * gaussianPDFReal 0 1 x) +
          z ^ 2 * gaussianPDFReal 0 1 x) :=
      ((integrable_pow_mul_gaussianPDFReal 2).sub
        ((integrable_pow_mul_gaussianPDFReal 1).const_mul (2 * z))).add
        ((integrable_gaussianPDFReal 0 1).const_mul (z ^ 2))
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    unfold signedQuadPayoff
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
      abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
    have hsq : |x - z| * |x - z| = (x - z) ^ 2 := by rw [← sq, sq_abs]
    have hexp : |x - z| * |x - z| * gaussianPDFReal 0 1 x =
        x ^ 2 * gaussianPDFReal 0 1 x - (2 * z) * (x ^ 1 * gaussianPDFReal 0 1 x) +
          z ^ 2 * gaussianPDFReal 0 1 x := by
      rw [hsq]; ring
    linarith
  have hgauss_eq :
      (∫ x : ℝ, signedQuadPayoff z x * gaussianPDFReal 0 1 x) =
        ∫ x : ℝ, signedQuadPayoff z x ∂(standardGaussian : Measure ℝ) := by
    have h := integral_gaussianReal_eq_integral_smul (μ := 0) (v := 1)
      (f := signedQuadPayoff z) one_ne_zero
    change (∫ x : ℝ, signedQuadPayoff z x * gaussianPDFReal 0 1 x) =
      ∫ x : ℝ, signedQuadPayoff z x ∂gaussianReal 0 1
    simpa [mul_comm] using h.symm
  have hrew : (fun x : ℝ => signedQuadPayoff z x * edgeworthDensity P n x) =
      fun x : ℝ =>
        signedQuadPayoff z x * gaussianPDFReal 0 1 x +
          c * (signedQuadPayoff z x * gaussianPDFReal 0 1 x * (x ^ 3 - 3 * x)) := by
    funext x; unfold edgeworthDensity; ring
  rw [hrew, integral_add hgauss_int ((integrable_signedQuadPayoff_gaussian_cubic z).const_mul c),
    integral_const_mul, hgauss_eq, integral_signedQuadPayoff_gaussian_cubic z]
  simp only [c]
  ring

/-! ## 4. Positive/negative measure decomposition, `rawSumLaw` moments, and `j:fourier:ledger` -/

/-- Threshold scaling `signedQuadPayoff H (√n * x) = n * signedQuadPayoff (H / √n) x` for `0 < n`. -/
theorem signedQuadPayoff_mul_sqrt {n : ℕ} (hn : 0 < n) (H x : ℝ) :
    signedQuadPayoff H (Real.sqrt (n : ℝ) * x) =
      (n : ℝ) * signedQuadPayoff (H / Real.sqrt (n : ℝ)) x := by
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hsub : Real.sqrt (n : ℝ) * x - H =
      Real.sqrt (n : ℝ) * (x - H / Real.sqrt (n : ℝ)) := by
    field_simp [hsqrt_pos.ne']
  unfold signedQuadPayoff
  rw [hsub, abs_mul, abs_of_pos hsqrt_pos]
  calc
    Real.sqrt (n : ℝ) * (x - H / Real.sqrt (n : ℝ)) *
        (Real.sqrt (n : ℝ) * |x - H / Real.sqrt (n : ℝ)|)
        = Real.sqrt (n : ℝ) ^ 2 *
            ((x - H / Real.sqrt (n : ℝ)) * |x - H / Real.sqrt (n : ℝ)|) := by ring
    _ = (n : ℝ) * ((x - H / Real.sqrt (n : ℝ)) * |x - H / Real.sqrt (n : ℝ)|) := by rw [hsq]

/-- Positive-part finite measure `volume.withDensity (max (edgeworthDensity P n) 0)` pushed forward
by `x ↦ √n * x`. -/
def edgeworthScalePosMeasure (P : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  (volume.withDensity (fun x : ℝ => (Real.toNNReal (edgeworthDensity P n x) : ℝ≥0∞))).map
    (fun x : ℝ => Real.sqrt (n : ℝ) * x)

/-- Negative-part finite measure `volume.withDensity (max (-edgeworthDensity P n) 0)` pushed forward
by `x ↦ √n * x`. -/
def edgeworthScaleNegMeasure (P : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  (volume.withDensity (fun x : ℝ => (Real.toNNReal (-edgeworthDensity P n x) : ℝ≥0∞))).map
    (fun x : ℝ => Real.sqrt (n : ℝ) * x)

private theorem coe_toNNReal_le_abs (r : ℝ) :
    (Real.toNNReal r : ℝ) ≤ |r| := by
  rcases le_total 0 r with hr | hr
  · rw [Real.coe_toNNReal r hr]
    exact le_abs_self r
  · rw [Real.toNNReal_of_nonpos hr, NNReal.coe_zero]
    exact abs_nonneg r

private theorem integrable_posPart_edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => (Real.toNNReal (edgeworthDensity P n x) : ℝ)) := by
  refine (integrable_edgeworthDensity P n).norm.mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  exact coe_toNNReal_le_abs _

private theorem integrable_negPart_edgeworthDensity (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => (Real.toNNReal (-edgeworthDensity P n x) : ℝ)) := by
  refine (integrable_edgeworthDensity P n).norm.mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
  simpa only [abs_neg] using coe_toNNReal_le_abs (-edgeworthDensity P n x)

instance isFiniteMeasure_edgeworthPosBase (P : ProbabilityMeasure ℝ) (n : ℕ) :
    IsFiniteMeasure
      (volume.withDensity (fun x : ℝ => (Real.toNNReal (edgeworthDensity P n x) : ℝ≥0∞))) := by
  refine isFiniteMeasure_withDensity ?_
  have heq : (fun x : ℝ => (Real.toNNReal (edgeworthDensity P n x) : ℝ≥0∞)) =
      fun x : ℝ => ENNReal.ofReal ((Real.toNNReal (edgeworthDensity P n x) : ℝ)) := by
    funext x
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [heq]
  exact ne_of_lt (by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_posPart_edgeworthDensity P n)
      (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_lt_top)

instance isFiniteMeasure_edgeworthNegBase (P : ProbabilityMeasure ℝ) (n : ℕ) :
    IsFiniteMeasure
      (volume.withDensity (fun x : ℝ => (Real.toNNReal (-edgeworthDensity P n x) : ℝ≥0∞))) := by
  refine isFiniteMeasure_withDensity ?_
  have heq : (fun x : ℝ => (Real.toNNReal (-edgeworthDensity P n x) : ℝ≥0∞)) =
      fun x : ℝ => ENNReal.ofReal ((Real.toNNReal (-edgeworthDensity P n x) : ℝ)) := by
    funext x
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [heq]
  exact ne_of_lt (by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_negPart_edgeworthDensity P n)
      (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    exact ENNReal.ofReal_lt_top)

instance isFiniteMeasure_edgeworthScalePosMeasure (P : ProbabilityMeasure ℝ) (n : ℕ) :
    IsFiniteMeasure (edgeworthScalePosMeasure P n) := by
  unfold edgeworthScalePosMeasure
  infer_instance

instance isFiniteMeasure_edgeworthScaleNegMeasure (P : ProbabilityMeasure ℝ) (n : ℕ) :
    IsFiniteMeasure (edgeworthScaleNegMeasure P n) := by
  unfold edgeworthScaleNegMeasure
  infer_instance

private theorem toNNReal_sub_neg_toNNReal (r : ℝ) :
    (Real.toNNReal r : ℝ) - (Real.toNNReal (-r) : ℝ) = r := by
  rcases le_total 0 r with hr | hr
  · rw [Real.coe_toNNReal r hr, Real.toNNReal_of_nonpos (neg_nonpos.mpr hr),
      NNReal.coe_zero, sub_zero]
  · rw [Real.toNNReal_of_nonpos hr, Real.coe_toNNReal (-r) (neg_nonneg.mpr hr),
      NNReal.coe_zero, zero_sub, neg_neg]

private theorem integrable_pos_smul_edgeworthDensity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ProbabilityMeasure ℝ) (n : ℕ) {g : ℝ → E}
    (hg_cont : Continuous g)
    (hint : Integrable (fun x : ℝ => ‖g (Real.sqrt (n : ℝ) * x)‖ * |edgeworthDensity P n x|)) :
    Integrable (fun x : ℝ =>
      Real.toNNReal (edgeworthDensity P n x) • g (Real.sqrt (n : ℝ) * x)) := by
  have hcont : Continuous (fun x : ℝ =>
      Real.toNNReal (edgeworthDensity P n x) • g (Real.sqrt (n : ℝ) * x)) := by
    simp_rw [NNReal.smul_def]
    exact Continuous.smul (by fun_prop) (hg_cont.comp (by fun_prop))
  refine hint.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [NNReal.smul_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_left (coe_toNNReal_le_abs _) (norm_nonneg _)

private theorem integrable_neg_smul_edgeworthDensity {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ProbabilityMeasure ℝ) (n : ℕ) {g : ℝ → E}
    (hg_cont : Continuous g)
    (hint : Integrable (fun x : ℝ => ‖g (Real.sqrt (n : ℝ) * x)‖ * |edgeworthDensity P n x|)) :
    Integrable (fun x : ℝ =>
      Real.toNNReal (-edgeworthDensity P n x) • g (Real.sqrt (n : ℝ) * x)) := by
  have hcont : Continuous (fun x : ℝ =>
      Real.toNNReal (-edgeworthDensity P n x) • g (Real.sqrt (n : ℝ) * x)) := by
    simp_rw [NNReal.smul_def]
    exact Continuous.smul (by fun_prop) (hg_cont.comp (by fun_prop))
  refine hint.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with x
  rw [NNReal.smul_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _), mul_comm]
  have hle : (Real.toNNReal (-edgeworthDensity P n x) : ℝ) ≤ |edgeworthDensity P n x| := by
    simpa only [abs_neg] using coe_toNNReal_le_abs (-edgeworthDensity P n x)
  exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)

private theorem integrable_edgeworthScalePosMeasure_of_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ProbabilityMeasure ℝ) (n : ℕ) {g : ℝ → E}
    (hg_cont : Continuous g)
    (hint : Integrable (fun x : ℝ => ‖g (Real.sqrt (n : ℝ) * x)‖ * |edgeworthDensity P n x|)) :
    Integrable g (edgeworthScalePosMeasure P n) := by
  have hm_scale : Measurable (fun x : ℝ => Real.sqrt (n : ℝ) * x) := by fun_prop
  have hm_pos : Measurable (fun x : ℝ => Real.toNNReal (edgeworthDensity P n x)) :=
    (continuous_edgeworthDensity P n).measurable.real_toNNReal
  unfold edgeworthScalePosMeasure
  rw [integrable_map_measure hg_cont.aestronglyMeasurable hm_scale.aemeasurable,
    integrable_withDensity_iff_integrable_smul hm_pos]
  exact integrable_pos_smul_edgeworthDensity P n hg_cont hint

private theorem integrable_edgeworthScaleNegMeasure_of_continuous {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : ProbabilityMeasure ℝ) (n : ℕ) {g : ℝ → E}
    (hg_cont : Continuous g)
    (hint : Integrable (fun x : ℝ => ‖g (Real.sqrt (n : ℝ) * x)‖ * |edgeworthDensity P n x|)) :
    Integrable g (edgeworthScaleNegMeasure P n) := by
  have hm_scale : Measurable (fun x : ℝ => Real.sqrt (n : ℝ) * x) := by fun_prop
  have hm_neg : Measurable (fun x : ℝ => Real.toNNReal (-edgeworthDensity P n x)) :=
    (continuous_edgeworthDensity P n).neg.measurable.real_toNNReal
  unfold edgeworthScaleNegMeasure
  rw [integrable_map_measure hg_cont.aestronglyMeasurable hm_scale.aemeasurable,
    integrable_withDensity_iff_integrable_smul hm_neg]
  exact integrable_neg_smul_edgeworthDensity P n hg_cont hint

private theorem integral_edgeworthScalePos_sub_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : ProbabilityMeasure ℝ) (n : ℕ) {g : ℝ → E}
    (hg_cont : Continuous g)
    (hint : Integrable (fun x : ℝ => ‖g (Real.sqrt (n : ℝ) * x)‖ * |edgeworthDensity P n x|)) :
    (∫ y : ℝ, g y ∂edgeworthScalePosMeasure P n) -
      (∫ y : ℝ, g y ∂edgeworthScaleNegMeasure P n) =
      ∫ x : ℝ, edgeworthDensity P n x • g (Real.sqrt (n : ℝ) * x) := by
  have hm_scale : Measurable (fun x : ℝ => Real.sqrt (n : ℝ) * x) := by fun_prop
  have hm_pos : Measurable (fun x : ℝ => Real.toNNReal (edgeworthDensity P n x)) :=
    (continuous_edgeworthDensity P n).measurable.real_toNNReal
  have hm_neg : Measurable (fun x : ℝ => Real.toNNReal (-edgeworthDensity P n x)) :=
    (continuous_edgeworthDensity P n).neg.measurable.real_toNNReal
  have hpos_int := integrable_pos_smul_edgeworthDensity P n hg_cont hint
  have hneg_int := integrable_neg_smul_edgeworthDensity P n hg_cont hint
  unfold edgeworthScalePosMeasure edgeworthScaleNegMeasure
  rw [integral_map hm_scale.aemeasurable hg_cont.aestronglyMeasurable,
    integral_map hm_scale.aemeasurable hg_cont.aestronglyMeasurable,
    integral_withDensity_eq_integral_smul hm_pos,
    integral_withDensity_eq_integral_smul hm_neg,
    ← integral_sub hpos_int hneg_int]
  congr 1
  funext x
  rw [NNReal.smul_def, NNReal.smul_def, ← sub_smul, toNNReal_sub_neg_toNNReal]

/-- Second-moment integrability of `edgeworthScalePosMeasure P n`. -/
theorem integrable_sq_edgeworthScalePosMeasure (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (fun y : ℝ => y ^ 2) (edgeworthScalePosMeasure P n) := by
  refine integrable_edgeworthScalePosMeasure_of_continuous P n (by fun_prop) ?_
  have hdom := (integrable_abs_pow_mul_abs_edgeworthDensity P n 2).const_mul
    (Real.sqrt (n : ℝ) ^ 2)
  refine hdom.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.sqrt (n : ℝ) * x)), mul_pow, ← sq_abs x]
  ring

/-- Second-moment integrability of `edgeworthScaleNegMeasure P n`. -/
theorem integrable_sq_edgeworthScaleNegMeasure (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (fun y : ℝ => y ^ 2) (edgeworthScaleNegMeasure P n) := by
  refine integrable_edgeworthScaleNegMeasure_of_continuous P n (by fun_prop) ?_
  have hdom := (integrable_abs_pow_mul_abs_edgeworthDensity P n 2).const_mul
    (Real.sqrt (n : ℝ) ^ 2)
  refine hdom.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.sqrt (n : ℝ) * x)), mul_pow, ← sq_abs x]
  ring

/-- Total mass difference `(edgeworthScalePosMeasure P n).real univ - (edgeworthScaleNegMeasure P n).real univ = 1`. -/
theorem measureReal_univ_edgeworthScalePos_sub_neg (P : ProbabilityMeasure ℝ) (n : ℕ) :
    (edgeworthScalePosMeasure P n).real univ -
      (edgeworthScaleNegMeasure P n).real univ = 1 := by
  have hint : Integrable (fun x : ℝ => ‖(1 : ℝ)‖ * |edgeworthDensity P n x|) := by
    simpa using integrable_abs_pow_mul_abs_edgeworthDensity P n 0
  have h := integral_edgeworthScalePos_sub_neg P n (g := fun _ : ℝ => (1 : ℝ))
    continuous_const hint
  simpa [integral_const, smul_eq_mul, integral_edgeworthDensity P n] using h

/-- First-moment difference `(∫ y, y ∂edgeworthScalePosMeasure P n) - (∫ y, y ∂edgeworthScaleNegMeasure P n) = 0`. -/
theorem integral_id_edgeworthScalePos_sub_neg (P : ProbabilityMeasure ℝ) (n : ℕ) :
    (∫ y : ℝ, y ∂edgeworthScalePosMeasure P n) -
      (∫ y : ℝ, y ∂edgeworthScaleNegMeasure P n) = 0 := by
  have hint : Integrable (fun x : ℝ => ‖Real.sqrt (n : ℝ) * x‖ * |edgeworthDensity P n x|) := by
    have hdom := (integrable_abs_pow_mul_abs_edgeworthDensity P n 1).const_mul (Real.sqrt (n : ℝ))
    refine hdom.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), pow_one]
    ring
  have h := integral_edgeworthScalePos_sub_neg P n (g := fun y : ℝ => y) continuous_id' hint
  rw [h]
  have hrew : (fun x : ℝ => edgeworthDensity P n x • (Real.sqrt (n : ℝ) * x)) =
      fun x : ℝ => Real.sqrt (n : ℝ) * (x * edgeworthDensity P n x) := by
    funext x
    simp only [smul_eq_mul]
    ring
  rw [hrew, integral_const_mul, integral_id_mul_edgeworthDensity P n, mul_zero]

/-- Scale-`√n` Fourier transform of the signed Edgeworth measure (`0 < n`):
`charFun (edgeworthScalePosMeasure P n) t - charFun (edgeworthScaleNegMeasure P n) t = edgeworthCharFun P n t`. -/
theorem charFun_edgeworthScalePos_sub_neg (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n)
    (t : ℝ) :
    MeasureTheory.charFun (edgeworthScalePosMeasure P n) t -
      MeasureTheory.charFun (edgeworthScaleNegMeasure P n) t =
      edgeworthCharFun P n t := by
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real]
  have hint : Integrable (fun x : ℝ =>
      ‖Complex.exp ((t : ℂ) * ((Real.sqrt (n : ℝ) * x : ℝ) : ℂ) * Complex.I)‖ *
        |edgeworthDensity P n x|) := by
    have hdom := integrable_abs_pow_mul_abs_edgeworthDensity P n 0
    refine hdom.congr (Eventually.of_forall fun x => ?_)
    dsimp only
    have hexp : Complex.exp ((t : ℂ) * ((Real.sqrt (n : ℝ) * x : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((t * (Real.sqrt (n : ℝ) * x) : ℝ) : ℂ) * Complex.I) := by
      push_cast; rfl
    rw [hexp, Complex.norm_exp_ofReal_mul_I, pow_zero]
  have h := integral_edgeworthScalePos_sub_neg P n
    (g := fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I))
    (by fun_prop) hint
  rw [h, ← integral_cexp_scale_edgeworthDensity P hn t]
  congr 1
  funext x
  rw [Complex.real_smul, mul_comm]

/-- Smooth quadratic payoff difference under the scaled Edgeworth measures (`0 < n`). -/
theorem integral_signedQuadPayoff_edgeworthScalePos_sub_neg (P : ProbabilityMeasure ℝ)
    {n : ℕ} (hn : 0 < n) (H : ℝ) :
    (∫ y : ℝ, signedQuadPayoff H y ∂edgeworthScalePosMeasure P n) -
      (∫ y : ℝ, signedQuadPayoff H y ∂edgeworthScaleNegMeasure P n) =
      (n : ℝ) * ((∫ x : ℝ, signedQuadPayoff (H / Real.sqrt (n : ℝ)) x ∂(standardGaussian : Measure ℝ)) +
        2 * thirdSignedMoment P * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) /
          (3 * Real.sqrt (n : ℝ))) := by
  have hint : Integrable (fun x : ℝ =>
      ‖signedQuadPayoff H (Real.sqrt (n : ℝ) * x)‖ * |edgeworthDensity P n x|) := by
    have hdom : Integrable (fun x : ℝ =>
        (2 * (n : ℝ)) * (|x| ^ 2 * |edgeworthDensity P n x|) +
          (2 * H ^ 2) * (|x| ^ 0 * |edgeworthDensity P n x|)) :=
      ((integrable_abs_pow_mul_abs_edgeworthDensity P n 2).const_mul (2 * (n : ℝ))).add
        ((integrable_abs_pow_mul_abs_edgeworthDensity P n 0).const_mul (2 * H ^ 2))
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with x
    have hnn : 0 ≤ ‖signedQuadPayoff H (Real.sqrt (n : ℝ) * x)‖ * |edgeworthDensity P n x| := by
      positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hpay_norm : ‖signedQuadPayoff H (Real.sqrt (n : ℝ) * x)‖ ≤
        2 * (n : ℝ) * |x| ^ 2 + 2 * H ^ 2 * |x| ^ 0 := by
      unfold signedQuadPayoff
      rw [Real.norm_eq_abs, abs_mul, abs_abs, ← sq, sq_abs, pow_zero, mul_one, sq_abs]
      have hquad : (Real.sqrt (n : ℝ) * x - H) ^ 2 ≤
          2 * (Real.sqrt (n : ℝ) * x) ^ 2 + 2 * H ^ 2 := by
        nlinarith [sq_nonneg (Real.sqrt (n : ℝ) * x + H)]
      calc
        (Real.sqrt (n : ℝ) * x - H) ^ 2 ≤ 2 * (Real.sqrt (n : ℝ) * x) ^ 2 + 2 * H ^ 2 := hquad
        _ = 2 * Real.sqrt (n : ℝ) ^ 2 * x ^ 2 + 2 * H ^ 2 := by ring
        _ = 2 * (n : ℝ) * x ^ 2 + 2 * H ^ 2 := by rw [hsqn]
    calc
      ‖signedQuadPayoff H (Real.sqrt (n : ℝ) * x)‖ * |edgeworthDensity P n x|
          ≤ (2 * (n : ℝ) * |x| ^ 2 + 2 * H ^ 2 * |x| ^ 0) * |edgeworthDensity P n x| :=
            mul_le_mul_of_nonneg_right hpay_norm (abs_nonneg _)
      _ = (2 * (n : ℝ)) * (|x| ^ 2 * |edgeworthDensity P n x|) +
            (2 * H ^ 2) * (|x| ^ 0 * |edgeworthDensity P n x|) := by ring
  have h := integral_edgeworthScalePos_sub_neg P n (g := signedQuadPayoff H)
    (continuous_signedQuadPayoff H) hint
  rw [h]
  have hrew : (fun x : ℝ => edgeworthDensity P n x • signedQuadPayoff H (Real.sqrt (n : ℝ) * x)) =
      fun x : ℝ => (n : ℝ) *
        (signedQuadPayoff (H / Real.sqrt (n : ℝ)) x * edgeworthDensity P n x) := by
    funext x
    rw [smul_eq_mul, signedQuadPayoff_mul_sqrt hn H x]
    ring
  rw [hrew, integral_const_mul, integral_signedQuadPayoff_edgeworthDensity]

/-- Characteristic function of `rawSumLaw P n` equals `marginalCharFun P t ^ n`. -/
theorem charFun_rawSumLaw_eq (P : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    MeasureTheory.charFun (rawSumLaw P n) t = marginalCharFun P t ^ n := by
  unfold rawSumLaw rawSum marginalCharFun
  rw [ProbabilityTheory.charFun_map_sum_pi_eq_prod]
  simp

/-- Second-moment integrability of `rawSumLaw P n` for any `StandardizedLaw P`. -/
theorem integrable_sq_rawSumLaw {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) :
    Integrable (fun y : ℝ => y ^ 2) (rawSumLaw P n) := by
  unfold rawSumLaw
  rw [integrable_map_measure (Continuous.aestronglyMeasurable (by fun_prop))
    (measurable_rawSum n).aemeasurable]
  let μπ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => (P : Measure ℝ)
  have hcoord_sq : ∀ i : Fin n, Integrable (fun s : Fin n → ℝ => (s i) ^ 2) μπ := by
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i).integrable_comp_of_integrable
      hP.integrable_sq
  have hdom : Integrable (fun s : Fin n → ℝ =>
      ∑ i : Fin n, ∑ j : Fin n, ((s i) ^ 2 + (s j) ^ 2) / 2) μπ := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine integrable_finsetSum _ fun j _ => ?_
    exact ((hcoord_sq i).add (hcoord_sq j)).div_const 2
  refine hdom.mono' (Continuous.aestronglyMeasurable (by unfold rawSum; fun_prop)) ?_
  filter_upwards with s
  dsimp only [Function.comp_apply, rawSum]
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hexp : (∑ i : Fin n, s i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, s i * s j := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [hexp]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  nlinarith [sq_nonneg (s i - s j)]

/-- Zero first moment of `rawSumLaw P n` for any `StandardizedLaw P`. -/
theorem integral_id_rawSumLaw {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) :
    (∫ y : ℝ, y ∂rawSumLaw P n) = 0 := by
  unfold rawSumLaw
  rw [integral_map (measurable_rawSum n).aemeasurable continuous_id'.aestronglyMeasurable]
  let μπ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => (P : Measure ℝ)
  have hcoord : ∀ i : Fin n, Integrable (fun s : Fin n → ℝ => s i) μπ := by
    intro i
    exact (measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i).integrable_comp_of_integrable
      hP.integrable_id
  unfold rawSum
  rw [integral_finsetSum _ fun i _ => hcoord i]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hpres := measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i
  have hmap : (∫ s : Fin n → ℝ, s i ∂μπ) = ∫ u : ℝ, u ∂(P : Measure ℝ) := by
    rw [← hpres.map_eq]
    exact (integral_map hpres.measurable.aemeasurable
      continuous_id'.aestronglyMeasurable).symm
  rw [hmap, hP.mean_zero]

/-- Smooth quadratic payoff under `rawSumLaw P n` scales by `n` relative to `normalizedSumLaw P n` (`0 < n`). -/
theorem integral_signedQuadPayoff_rawSumLaw (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n)
    (H : ℝ) :
    (∫ y : ℝ, signedQuadPayoff H y ∂rawSumLaw P n) =
      (n : ℝ) * ∫ x : ℝ, signedQuadPayoff (H / Real.sqrt (n : ℝ)) x ∂normalizedSumLaw P n := by
  rw [rawSumLaw_eq_map_normalizedSumLaw P hn,
    integral_map (by fun_prop) (continuous_signedQuadPayoff H).aestronglyMeasurable]
  simp only [signedQuadPayoff_mul_sqrt hn H, integral_const_mul]

private theorem charFun_add_finiteMeasure (μ₁ μ₂ : Measure ℝ)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (t : ℝ) :
    MeasureTheory.charFun (μ₁ + μ₂) t =
      MeasureTheory.charFun μ₁ t + MeasureTheory.charFun μ₂ t := by
  have hint : ∀ ν : Measure ℝ, [IsFiniteMeasure ν] →
      Integrable (fun y : ℝ => Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) ν := by
    intro ν _
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1 ?_
    filter_upwards with y
    have hexp : Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
        Complex.exp (((t * y : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real,
    MeasureTheory.charFun_apply_real, integral_add_measure (hint μ₁) (hint μ₂)]

/-- Absolute convergence (`IntegrableOn` on `(0, ∞)`) of the compensated Fourier integrand
for any `StandardizedLaw P`, `0 < n`, and `H : ℝ`. -/
theorem integrableOn_compensatedCharDiff_im_div_cube {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n) (H : ℝ) :
    IntegrableOn
      (fun t : ℝ =>
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3)
      (Ioi 0) := by
  let μ : Measure ℝ := rawSumLaw P n + edgeworthScaleNegMeasure P n
  let ν : Measure ℝ := edgeworthScalePosMeasure P n
  have h2_raw := integrable_sq_rawSumLaw hP n
  have h2_neg := integrable_sq_edgeworthScaleNegMeasure P n
  have h2_pos := integrable_sq_edgeworthScalePosMeasure P n
  have h2μ : Integrable (fun y : ℝ => y ^ 2) μ := integrable_add_measure.mpr ⟨h2_raw, h2_neg⟩
  have hmass : μ.real univ = ν.real univ := by
    have hadd : μ.real univ =
        (rawSumLaw P n).real univ + (edgeworthScaleNegMeasure P n).real univ := by
      simp only [μ, Measure.real, Measure.coe_add, Pi.add_apply]
      exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    have hprob : (rawSumLaw P n).real univ = 1 := probReal_univ
    have hsub := measureReal_univ_edgeworthScalePos_sub_neg P n
    linarith
  have hmean : (∫ y : ℝ, y ∂μ) = ∫ y : ℝ, y ∂ν := by
    have hadd : (∫ y : ℝ, y ∂μ) =
        (∫ y : ℝ, y ∂rawSumLaw P n) + (∫ y : ℝ, y ∂edgeworthScaleNegMeasure P n) :=
      integral_add_measure (integrable_id_of_integrable_sq h2_raw)
        (integrable_id_of_integrable_sq h2_neg)
    rw [hadd, integral_id_rawSumLaw hP n, zero_add]
    linarith [integral_id_edgeworthScalePos_sub_neg P n]
  have hint := integrableOn_compensated_inversion_real hmass h2μ h2_pos hmean H
  refine hint.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  have hcf : MeasureTheory.charFun μ t - MeasureTheory.charFun ν t =
      compensatedCharDiff P n t := by
    dsimp only [μ, ν]
    rw [charFun_add_finiteMeasure, charFun_rawSumLaw_eq]
    calc
      marginalCharFun P t ^ n + MeasureTheory.charFun (edgeworthScaleNegMeasure P n) t -
          MeasureTheory.charFun (edgeworthScalePosMeasure P n) t
          = marginalCharFun P t ^ n -
              (MeasureTheory.charFun (edgeworthScalePosMeasure P n) t -
                MeasureTheory.charFun (edgeworthScaleNegMeasure P n) t) := by ring
      _ = compensatedCharDiff P n t := by
          rw [charFun_edgeworthScalePos_sub_neg P hn t, compensatedCharDiff]
  rw [hcf]

/-- **Exact smooth-payoff error Fourier integral (`sections/fourier.tex`, eq. 1759–1760):**
unconditional for every `StandardizedLaw P`, `0 < n`, and `H : ℝ` (including atoms). -/
theorem smoothPayoffError_eq_fourier_integral {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n) (H : ℝ) :
    smoothPayoffError P n H =
      -(4 / (Real.pi * (n : ℝ))) * ∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3 := by
  let μ : Measure ℝ := rawSumLaw P n + edgeworthScaleNegMeasure P n
  let ν : Measure ℝ := edgeworthScalePosMeasure P n
  have h2_raw := integrable_sq_rawSumLaw hP n
  have h2_neg := integrable_sq_edgeworthScaleNegMeasure P n
  have h2_pos := integrable_sq_edgeworthScalePosMeasure P n
  have h2μ : Integrable (fun y : ℝ => y ^ 2) μ := integrable_add_measure.mpr ⟨h2_raw, h2_neg⟩
  have hmass : μ.real univ = ν.real univ := by
    have hadd : μ.real univ =
        (rawSumLaw P n).real univ + (edgeworthScaleNegMeasure P n).real univ := by
      simp only [μ, Measure.real, Measure.coe_add, Pi.add_apply]
      exact ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)
    have hprob : (rawSumLaw P n).real univ = 1 := probReal_univ
    have hsub := measureReal_univ_edgeworthScalePos_sub_neg P n
    linarith
  have hmean : (∫ y : ℝ, y ∂μ) = ∫ y : ℝ, y ∂ν := by
    have hadd : (∫ y : ℝ, y ∂μ) =
        (∫ y : ℝ, y ∂rawSumLaw P n) + (∫ y : ℝ, y ∂edgeworthScaleNegMeasure P n) :=
      integral_add_measure (integrable_id_of_integrable_sq h2_raw)
        (integrable_id_of_integrable_sq h2_neg)
    rw [hadd, integral_id_rawSumLaw hP n, zero_add]
    linarith [integral_id_edgeworthScalePos_sub_neg P n]
  have hinv := compensated_inversion_sub_real hmass h2μ h2_pos hmean H
  have hlhs : (∫ y : ℝ, signedQuadPayoff H y ∂μ) - (∫ y : ℝ, signedQuadPayoff H y ∂ν) =
      (n : ℝ) * smoothPayoffError P n H := by
    have hadd : (∫ y : ℝ, signedQuadPayoff H y ∂μ) =
        (∫ y : ℝ, signedQuadPayoff H y ∂rawSumLaw P n) +
          (∫ y : ℝ, signedQuadPayoff H y ∂edgeworthScaleNegMeasure P n) :=
      integral_add_measure (integrable_signedQuadPayoff_of_integrable_sq h2_raw H)
        (integrable_signedQuadPayoff_of_integrable_sq h2_neg H)
    have hrew : (∫ y : ℝ, signedQuadPayoff H y ∂μ) - (∫ y : ℝ, signedQuadPayoff H y ∂ν) =
        (∫ y : ℝ, signedQuadPayoff H y ∂rawSumLaw P n) -
          ((∫ y : ℝ, signedQuadPayoff H y ∂edgeworthScalePosMeasure P n) -
            (∫ y : ℝ, signedQuadPayoff H y ∂edgeworthScaleNegMeasure P n)) := by
      rw [hadd]; ring
    rw [hrew, integral_signedQuadPayoff_rawSumLaw P hn H,
      integral_signedQuadPayoff_edgeworthScalePos_sub_neg P hn H]
    unfold smoothPayoffError
    ring
  have hrhs :
      (∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            (MeasureTheory.charFun μ t - MeasureTheory.charFun ν t)).im) / t ^ 3) =
      ∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3 := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have hcf : MeasureTheory.charFun μ t - MeasureTheory.charFun ν t =
        compensatedCharDiff P n t := by
      dsimp only [μ, ν]
      rw [charFun_add_finiteMeasure, charFun_rawSumLaw_eq]
      calc
        marginalCharFun P t ^ n + MeasureTheory.charFun (edgeworthScaleNegMeasure P n) t -
            MeasureTheory.charFun (edgeworthScalePosMeasure P n) t
            = marginalCharFun P t ^ n -
                (MeasureTheory.charFun (edgeworthScalePosMeasure P n) t -
                  MeasureTheory.charFun (edgeworthScaleNegMeasure P n) t) := by ring
        _ = compensatedCharDiff P n t := by
            rw [charFun_edgeworthScalePos_sub_neg P hn t, compensatedCharDiff]
    rw [hcf]
  rw [hlhs, hrhs] at hinv
  set J : ℝ := ∫ t in Ioi (0 : ℝ),
    ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  calc
    smoothPayoffError P n H = ((n : ℝ) * smoothPayoffError P n H) / (n : ℝ) := by
      field_simp [hn_ne]
    _ = (-(4 / Real.pi) * J) / (n : ℝ) := by
      rw [hinv]
    _ = -(4 / (Real.pi * (n : ℝ))) * J := by
      field_simp [hn_ne, hpi_ne]

/-- **Exact Fourier remainder representation (`sections/fourier.tex`, line 1762):**
`fourierRemainderE P n H = (2 √n / π) ∫_{t > 0} Im(e^{-i t H} V_n(t)) / t^3 dt` for `0 < n`. -/
theorem fourierRemainderE_eq_fourier_integral {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n) (H : ℝ) :
    fourierRemainderE P n H =
      (2 * Real.sqrt (n : ℝ) / Real.pi) * ∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3 := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rw [fourierRemainderE, smoothPayoffError_eq_fourier_integral hP hn H]
  set J : ℝ := ∫ t in Ioi (0 : ℝ),
    ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3
  field_simp [hn_ne, hpi_ne]
  ring

private theorem continuous_marginalCharFun (P : ProbabilityMeasure ℝ) :
    Continuous (marginalCharFun P) := by
  have h : Continuous (fun t : ℝ =>
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(P : Measure ℝ)) := by
    refine continuous_of_dominated
      (fun t => Continuous.aestronglyMeasurable (by fun_prop))
      (fun t => ae_of_all _ fun x => ?_)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun x => by fun_prop)
    have hexp : Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
        Complex.exp (((t * x : ℝ) : ℂ) * Complex.I) := by push_cast; rfl
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  exact h.congr fun t => (marginalCharFun_apply P t).symm

/-- Continuity of `compensatedCharDiff P n`. -/
@[fun_prop]
theorem continuous_compensatedCharDiff (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Continuous (compensatedCharDiff P n) := by
  unfold compensatedCharDiff edgeworthCharFun
  have hm := continuous_marginalCharFun P
  fun_prop

/-- Genuine `IntegrableOn` of the low-frequency integrand in `fourierLowIntegral P n H`
on `Set.Ioc 0 (1 / 2)` for every `StandardizedLaw P`, `0 < n`, and `H : ℝ`. -/
theorem integrableOn_fourierLowIntegral {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n) (H : ℝ) :
    IntegrableOn
      (fun t : ℝ =>
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3)
      (Ioc (0 : ℝ) (1 / 2)) := by
  have habs : IntegrableOn
      (fun t : ℝ =>
        ‖((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3‖)
      (Ioc (0 : ℝ) (1 / 2)) :=
    ((integrableOn_compensatedCharDiff_im_div_cube hP hn H).mono_set
      (Ioc_subset_Ioi_self : Ioc (0 : ℝ) (1 / 2) ⊆ Ioi 0)).norm
  refine habs.congr_fun (fun t ht => ?_) measurableSet_Ioc
  dsimp only
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos ht.1 3)]

/-- Genuine `IntegrableOn` of the high-frequency integrand in `fourierHighIntegral P n`
on `Set.Ioi (1 / 2)` for every probability measure `P` and `n : ℕ`. -/
theorem integrableOn_fourierHighIntegral (P : ProbabilityMeasure ℝ) (n : ℕ) :
    IntegrableOn (fun t : ℝ => ‖compensatedCharDiff P n t‖ / t ^ 3) (Ioi (1 / 2 : ℝ)) := by
  let c : ℝ := |thirdSignedMoment P| / 3
  have hr3 : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Ioi (1 / 2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hr2 : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (1 / 2 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0 : ℝ) < 1 / 2)
  have hdom : IntegrableOn (fun t : ℝ => 2 * t ^ (-3 : ℝ) + c * t ^ (-2 : ℝ))
      (Ioi (1 / 2 : ℝ)) :=
    (hr3.const_mul 2).add (hr2.const_mul c)
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ => ‖compensatedCharDiff P n t‖ / t ^ 3)
      (volume.restrict (Ioi (1 / 2 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((continuous_compensatedCharDiff P n).norm.continuousOn).div
      (Continuous.continuousOn (by fun_prop)) ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := by linarith [mem_Ioi.mp ht]
    exact (pow_pos ht0 3).ne'
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0 : ℝ) < t := by linarith [mem_Ioi.mp ht]
  have ht3 : 0 < t ^ 3 := pow_pos ht0 3
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht3.le)]
  have hfn : ‖marginalCharFun P t ^ n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_marginalCharFun_le_one P t)
  let u : ℝ := (n : ℝ) * t ^ 2 / 2
  have hu : 0 ≤ u := by positivity
  have hexp_le_one : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
  have hu_exp_le_one : u * Real.exp (-u) ≤ 1 := by
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos u)).mpr (by linarith [Real.add_one_le_exp u])
  have hedge : ‖edgeworthCharFun P n t‖ ≤ 1 + c * t := by
    unfold edgeworthCharFun
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hpoly : ‖(1 : ℂ) - Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6‖ ≤
        1 + c * t * u := by
      calc
        ‖(1 : ℂ) - Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6‖
            ≤ ‖(1 : ℂ)‖ +
                ‖Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6‖ :=
              norm_sub_le _ _
        _ = 1 + (n : ℝ) * |thirdSignedMoment P| * t ^ 3 / 6 := by
              simp [Complex.norm_real, abs_of_pos ht0]
        _ = 1 + c * t * u := by
              simp only [c, u]
              ring
    calc
      Real.exp (-u) *
          ‖(1 : ℂ) - Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6‖
          ≤ Real.exp (-u) * (1 + c * t * u) :=
            mul_le_mul_of_nonneg_left hpoly (Real.exp_pos _).le
      _ = Real.exp (-u) + (c * t) * (u * Real.exp (-u)) := by ring
      _ ≤ 1 + (c * t) * 1 := by
            have hct : 0 ≤ c * t := by positivity
            exact add_le_add hexp_le_one (mul_le_mul_of_nonneg_left hu_exp_le_one hct)
      _ = 1 + c * t := by ring
  have hv : ‖compensatedCharDiff P n t‖ ≤ 2 + c * t := by
    calc
      ‖compensatedCharDiff P n t‖
          ≤ ‖marginalCharFun P t ^ n‖ + ‖edgeworthCharFun P n t‖ := norm_sub_le _ _
      _ ≤ 1 + (1 + c * t) := add_le_add hfn hedge
      _ = 2 + c * t := by ring
  have hrpow3 : t ^ (-3 : ℝ) = (t ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
  have hrpow2 : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg ht0.le, Real.rpow_natCast]
  calc
    ‖compensatedCharDiff P n t‖ / t ^ 3 ≤ (2 + c * t) / t ^ 3 :=
      div_le_div_of_nonneg_right hv ht3.le
    _ = 2 * (t ^ 3)⁻¹ + c * (t ^ 2)⁻¹ := by
      field_simp [ht0.ne']
    _ = 2 * t ^ (-3 : ℝ) + c * t ^ (-2 : ℝ) := by
      rw [hrpow3, hrpow2]

/-- **Lemma `j:fourier:ledger` (`sections/fourier.tex`, eq. 1764):**
unconditional decomposition bound
`|fourierRemainderE P n H| ≤ (2 √n / π) (fourierLowIntegral P n H + fourierHighIntegral P n)`
for every `StandardizedLaw P`, `0 < n`, and `H : ℝ` (including atoms). -/
theorem abs_fourierRemainderE_le_ledger {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n) (H : ℝ) :
    |fourierRemainderE P n H| ≤
      (2 * Real.sqrt (n : ℝ) / Real.pi) *
        (fourierLowIntegral P n H + fourierHighIntegral P n) := by
  let F : ℝ → ℝ := fun t =>
    ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3
  have hint_F : IntegrableOn F (Ioi 0) :=
    integrableOn_compensatedCharDiff_im_div_cube hP hn H
  have hint_abs : IntegrableOn (fun t : ℝ => |F t|) (Ioi 0) := hint_F.norm
  have hcoef : 0 ≤ 2 * Real.sqrt (n : ℝ) / Real.pi := by positivity
  rw [fourierRemainderE_eq_fourier_integral hP hn H, abs_mul, abs_of_nonneg hcoef]
  refine mul_le_mul_of_nonneg_left ?_ hcoef
  have habs_int : |∫ t in Ioi (0 : ℝ), F t| ≤ ∫ t in Ioi (0 : ℝ), |F t| := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm F
  have hsplit :
      (∫ t in Ioi (0 : ℝ), |F t|) =
        (∫ t in Ioc (0 : ℝ) (1 / 2), |F t|) + (∫ t in Ioi (1 / 2 : ℝ), |F t|) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2),
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_abs.mono_set Ioc_subset_Ioi_self)
        (hint_abs.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)))]
  have hlow : (∫ t in Ioc (0 : ℝ) (1 / 2), |F t|) = fourierLowIntegral P n H := by
    rw [fourierLowIntegral]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    dsimp only [F]
    rw [abs_div, abs_of_pos (pow_pos ht.1 3)]
  have hhigh : (∫ t in Ioi (1 / 2 : ℝ), |F t|) ≤ fourierHighIntegral P n := by
    rw [fourierHighIntegral]
    refine setIntegral_mono_on
      (hint_abs.mono_set (Ioi_subset_Ioi (by norm_num : (0 : ℝ) ≤ 1 / 2)))
      (integrableOn_fourierHighIntegral P n)
      measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := by linarith [mem_Ioi.mp ht]
    dsimp only [F]
    rw [abs_div, abs_of_pos (pow_pos ht0 3)]
    refine div_le_div_of_nonneg_right ?_ (pow_pos ht0 3).le
    calc
      |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im|
          ≤ ‖Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t‖ :=
            Complex.abs_im_le_norm _
      _ = ‖Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ))‖ * ‖compensatedCharDiff P n t‖ :=
            norm_mul _ _
      _ = ‖compensatedCharDiff P n t‖ := by
            have hexp : Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) =
                Complex.exp (((-(t * H) : ℝ) : ℂ) * Complex.I) := by
              congr 1; push_cast; ring
            rw [hexp, Complex.norm_exp_ofReal_mul_I, one_mul]
  linarith

/-- Corollary of `smoothPayoffError_eq_fourier_integral` under the manuscript hypothesis `2 ≤ n`. -/
theorem smoothPayoffError_eq_fourier_integral_of_two_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 2 ≤ n) (H : ℝ) :
    smoothPayoffError P n H =
      -(4 / (Real.pi * (n : ℝ))) * ∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3 :=
  smoothPayoffError_eq_fourier_integral hP (by omega) H

/-- Corollary of `fourierRemainderE_eq_fourier_integral` under the manuscript hypothesis `2 ≤ n`. -/
theorem fourierRemainderE_eq_fourier_integral_of_two_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 2 ≤ n) (H : ℝ) :
    fourierRemainderE P n H =
      (2 * Real.sqrt (n : ℝ) / Real.pi) * ∫ t in Ioi (0 : ℝ),
        ((Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im) / t ^ 3 :=
  fourierRemainderE_eq_fourier_integral hP (by omega) H

/-- Corollary of `abs_fourierRemainderE_le_ledger` under the manuscript hypothesis `2 ≤ n`. -/
theorem abs_fourierRemainderE_le_ledger_of_two_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n : ℕ} (hn : 2 ≤ n) (H : ℝ) :
    |fourierRemainderE P n H| ≤
      (2 * Real.sqrt (n : ℝ) / Real.pi) *
        (fourierLowIntegral P n H + fourierHighIntegral P n) :=
  abs_fourierRemainderE_le_ledger hP (by omega) H

end BerryEsseen
