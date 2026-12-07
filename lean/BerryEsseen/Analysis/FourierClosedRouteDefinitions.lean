module

public import BerryEsseen.Analysis.FourierRemainderDefinitions
public import BerryEsseen.Analysis.HankelAndCubicLoss

/-!
# Shared Definitions for the Closed-CDF Fourier Route (`j:fourier:section`, Wave 2)

This module freezes the shared definitions and basic structural identities for the
closed-CDF / Prawitz half of Section `j:fourier:section` (`sections/fourier.tex`,
lines 1767–1990) in manuscript commit `47a6803ba37adeb7f24c15b80c631a7bd6774f4a`:

1. **Common-moment characteristic-function surrogates (`j:fourier:anchor`,
   `j:fourier:surrogate`, lines 1768–1839):**
   `absFirstMoment`, `surrogateZeta`, `surrogateB`, and `surrogateEta`.
2. **Compensated high-frequency envelopes (`j:fourier:compensated`, lines 1841–1874):**
   `compensatedRadialM4`, `compensatedRadialM5`, `compensatedSkewCapG`,
   `compensatedRealGapA`, and `compensatedImagGapB`.
3. **Compatible modulus profile (`j:fourier:profile`, `j:fourier:scalar-cosine`,
   lines 1875–1905):**
   `fourierProfileKappa`, `fourierProfileA`, `fourierProfileA0`,
   `fourierCosinePolyQ13`, and `fourierProfileQ`.
4. **Beurling–Vaaler closed half-line majorant & Prawitz CDF quadrature
   (`j:fourier:closed-majorant`, `j:fourier:prawitz`, `j:fourier:quadrature`,
   lines 1907–1990):**
   `fejerW`, `prawitzCotReal`, `prawitzKernelK`, `prawitzKernelK2`,
   `expIntegralE1`, `cotSurplusRationalL`, and `prawitzFourTermBound`.

Defining an error or majorant expression here does not assert any bound on it;
every inequality is proved in the downstream Wave-2 modules.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Common-moment characteristic-function surrogates (`j:fourier:surrogate`) -/

/-- Absolute first moment `h = 𝔼_P[|X|] = 2 m` (`sections/fourier.tex`, line 1770). -/
def absFirstMoment (P : ProbabilityMeasure ℝ) : ℝ :=
  2 * halfAbsMean P

/-- Signwise moment ratio `ζ = 2 A B / m` where `A = 𝔼[X_+^2]`, `B = 𝔼[X_-^2]`, and
`m = 𝔼[X_+] = h / 2` (`sections/fourier.tex`, line 1771). -/
def surrogateZeta (P : ProbabilityMeasure ℝ) : ℝ :=
  2 * posSecondMoment P * negSecondMoment P / halfAbsMean P

/-- Algebraic moment-surrogate lower profile `b(r) = (√(r^2 + 8) - r) / 2`
satisfying `b(r) * (r + b(r)) = 2` (`sections/fourier.tex`, line 1771). -/
def surrogateB (r : ℝ) : ℝ :=
  (Real.sqrt (r ^ 2 + 8) - r) / 2

/-- Symmetrized cubic moment excess `η = 𝔼[|X - X'|^3] / 2 - ρ` for independent
copies `(X, X') ~ pairLaw P` (`sections/fourier.tex`, line 1804). -/
def surrogateEta (P : ProbabilityMeasure ℝ) : ℝ :=
  (∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂pairLaw P) / 2 - thirdAbsoluteMoment P

theorem StandardizedLaw.absFirstMoment_eq_integral_abs {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    absFirstMoment P = ∫ x : ℝ, |x| ∂(P : Measure ℝ) :=
  hP.integral_abs_eq_two_mul_halfAbsMean.symm

theorem surrogateB_pos (r : ℝ) : 0 < surrogateB r := by
  unfold surrogateB
  have hlt : r < Real.sqrt (r ^ 2 + 8) := by
    rcases le_or_gt 0 r with hr | hr
    · exact Real.lt_sqrt_of_sq_lt (by linarith)
    · linarith [Real.sqrt_nonneg (r ^ 2 + 8)]
  linarith

theorem surrogateB_mul_add (r : ℝ) :
    surrogateB r * (r + surrogateB r) = 2 := by
  unfold surrogateB
  have hsq : Real.sqrt (r ^ 2 + 8) ^ 2 = r ^ 2 + 8 :=
    Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

/-! ## 2. Compensated high-frequency envelopes (`j:fourier:compensated`) -/

/-- Radial fourth-moment ceiling `M_4(R, r)` under `|X| ≤ R` and `ρ ≤ r`
(`sections/fourier.tex`, line 1846). -/
def compensatedRadialM4 (R r : ℝ) : ℝ :=
  min (R * r) (1 + (R + 1) ^ 2 / (R + 1 / 2) * (r - 1))

/-- Radial fifth-moment ceiling `M_5(R, r)` under `|X| ≤ R` and `ρ ≤ r`
(`sections/fourier.tex`, line 1847). -/
def compensatedRadialM5 (R r : ℝ) : ℝ :=
  min (R * compensatedRadialM4 R r)
    (1 + (R ^ 3 + 2 * R ^ 2 + 3 * R + 3 / 2) / (R + 1 / 2) * (r - 1))

/-- Cell-wide squared-skewness ceiling `G(r, Z) = min((r - 1)(r + 5/3), r^2 - Z^2)`
(`sections/fourier.tex`, line 1849). -/
def compensatedSkewCapG (r Z : ℝ) : ℝ :=
  min ((r - 1) * (r + 5 / 3)) (r ^ 2 - Z ^ 2)

/-- Real-part comparison envelope `A_u(r, u)` for `Re f(u) - e^{-u^2/2}` on `[0, π]`
(`sections/fourier.tex`, line 1854). -/
def compensatedRealGapA (r u : ℝ) : ℝ :=
  max |Real.cos u - Real.exp (-u ^ 2 / 2)|
    |Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2)|

/-- Imaginary-part comparison envelope `B_u(M_4, M_5, G, u)` for
`Im f(u) - e^{-u^2/2}(-γ u^3 / 6)` (`sections/fourier.tex`, line 1855). -/
def compensatedImagGapB (M₄ M₅ G u : ℝ) : ℝ :=
  min (M₄ * u ^ 4 / 24) (M₅ * u ^ 5 / 120) +
    (Real.sqrt G * u ^ 3 / 6) * (1 - Real.exp (-u ^ 2 / 2))

theorem edgeworthCharFun_eq_pow_mul (P : ProbabilityMeasure ℝ) (n : ℕ) (u : ℝ) :
    edgeworthCharFun P n u =
      ((Real.exp (-u ^ 2 / 2) : ℂ) ^ n) *
        (1 - Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (u : ℂ) ^ 3 / 6) := by
  unfold edgeworthCharFun
  have hexp : Real.exp (-((n : ℝ) * u ^ 2 / 2)) = Real.exp (-u ^ 2 / 2) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp, Complex.ofReal_pow]

/-! ## 3. Compatible modulus profile (`j:fourier:profile`) -/

/-- Cubic scalar-cosine constant `κ = 62 / 625` (`sections/fourier.tex`, line 1876). -/
def fourierProfileKappa : ℝ := 62 / 625

/-- Profile value at `z = 4`: `a = 1 / 2 - 4 κ = 129 / 1250` (`sections/fourier.tex`, line 1886). -/
def fourierProfileA : ℝ := 129 / 1250

/-- Transition amplitude `A_0 = 16 a / (1 - cos 4)` on `[4, 2π]`
(`sections/fourier.tex`, line 1887). -/
def fourierProfileA0 : ℝ :=
  16 * fourierProfileA / (1 - Real.cos 4)

/-- Degree-13 residual polynomial `Q(x) = 62/625 + ∑_{j=2}^8 (-1)^{j+1} x^{2j-3} / (2j)!`
in `1 - x^2/2 + κ x^3 - P_{16}(x) = x^3 Q(x)` (`C12`–`C13`, line 1883). -/
def fourierCosinePolyQ13 (x : ℝ) : ℝ :=
  (62 / 625 : ℝ) - x / 24 + x ^ 3 / 720 - x ^ 5 / 40320 + x ^ 7 / 3628800 -
    x ^ 9 / 479001600 + x ^ 11 / 87178291200 - x ^ 13 / 20922789888000

/-- Degree-16 polynomial surrogate for `258 sin x + 119 (1 - cos x)` in `C14`
(`CERT-FOURIER-PROFILE-JUMP4`, `sections/fourier.tex`, line 1898). -/
def fourierProfileJump4Poly (x : ℝ) : ℝ :=
  258 * (x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 -
      x ^ 11 / 39916800 + x ^ 13 / 6227020800 - x ^ 15 / 1307674368000) +
    119 * (1 - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 -
      x ^ 10 / 3628800 + x ^ 12 / 479001600 - x ^ 14 / 87178291200 +
      x ^ 16 / 20922789888000))

/-- Compatible modulus profile `q(z)` on `[0, ∞)` (`sections/fourier.tex`, lines 1889–1893). -/
def fourierProfileQ (z : ℝ) : ℝ :=
  if z ≤ 4 then
    1 / 2 - fourierProfileKappa * z
  else if z ≤ 2 * Real.pi then
    fourierProfileA0 * (1 - Real.cos z) / z ^ 2
  else
    0

theorem fourierProfileA_eq :
    fourierProfileA = 1 / 2 - 4 * fourierProfileKappa := by
  unfold fourierProfileA fourierProfileKappa
  norm_num

/-! ## 4. Beurling–Vaaler closed half-line majorant & Prawitz quadrature (`j:fourier:prawitz`) -/

/-- Normalized Fejér squared-sinc kernel `W(x) = (sin(π x) / (π x))^2` with `W(0) = 1`
(`sections/fourier.tex`, line 1919). -/
def fejerW (x : ℝ) : ℝ :=
  if x = 0 then 1 else (Real.sin (Real.pi * x) / (Real.pi * x)) ^ 2

/-- Imaginary-part coefficient `(1 - t) cot(π t) + 1 / π` of `2 K(t)` (`sections/fourier.tex`,
line 1912). -/
def prawitzCotReal (t : ℝ) : ℝ :=
  (1 - t) * (Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) + 1 / Real.pi

/-- Beurling–Prawitz kernel `K(t) = (1 - t)/2 + (i/2)((1 - t) cot(π t) + 1/π)`
(`sections/fourier.tex`, line 1912). -/
def prawitzKernelK (t : ℝ) : ℂ :=
  (((1 - t) / 2 : ℝ) : ℂ) + (Complex.I / 2) * (prawitzCotReal t : ℂ)

/-- Doubled Prawitz kernel `K_2(t) = 2 K(t) = (1 - t) + i ((1 - t) cot(π t) + 1/π)`
(`sections/fourier.tex`, line 1941). -/
def prawitzKernelK2 (t : ℝ) : ℂ :=
  2 * prawitzKernelK t

/-- Exponential integral `E_1(a) = ∫_{(a, ∞)} e^{-v} v^{-1} dv` (`sections/fourier.tex`,
line 1951). -/
def expIntegralE1 (a : ℝ) : ℝ :=
  ∫ v in Set.Ioi a, Real.exp (-v) / v

/-- Rational cotangent-surplus majorant
`L(x) = x (1/3 - x^2/30 + x^4/840) / (1 - x^2/6 + x^4/120 - x^6/5040)`
for `1/x - cot x` on `(0, 6/5]` (`C15`–`C16`, `sections/fourier.tex`, line 1976). -/
def cotSurplusRationalL (x : ℝ) : ℝ :=
  x * (1 / 3 - x ^ 2 / 30 + x ^ 4 / 840) /
    (1 - x ^ 2 / 6 + x ^ 4 / 120 - x ^ 6 / 5040)

/-- The four-term Prawitz CDF smoothing bound (`sections/fourier.tex`, lines 1944–1948)
for `kolmogorovDistance P n` with scale parameter `c > 0` and split `τ ∈ (0, 1]`. -/
def prawitzFourTermBound (P : ProbabilityMeasure ℝ) (n : ℕ) (c τ : ℝ) : ℝ :=
  (∫ t in Set.Ioc 0 τ,
      ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n -
          (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) +
    (∫ t in Set.Ioc τ 1, ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) +
    (∫ t in Set.Ioc 0 τ,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) +
    expIntegralE1 ((n : ℝ) * c ^ 2 * τ ^ 2 / 2) / (2 * Real.pi)

theorem fejerW_zero : fejerW 0 = 1 := by
  simp [fejerW]

theorem fejerW_nonneg (x : ℝ) : 0 ≤ fejerW x := by
  unfold fejerW
  split_ifs
  · positivity
  · exact sq_nonneg _

theorem prawitzKernelK2_re (t : ℝ) :
    (prawitzKernelK2 t).re = 1 - t := by
  unfold prawitzKernelK2 prawitzKernelK
  simp
  ring

theorem prawitzKernelK2_im (t : ℝ) :
    (prawitzKernelK2 t).im = prawitzCotReal t := by
  unfold prawitzKernelK2 prawitzKernelK
  simp

theorem norm_neg_conj_prawitzKernelK2 (t : ℝ) :
    ‖-starRingEnd ℂ (prawitzKernelK2 t)‖ = ‖prawitzKernelK2 t‖ := by
  rw [norm_neg, Complex.norm_conj]

end BerryEsseen
