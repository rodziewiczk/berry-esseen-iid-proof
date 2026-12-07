module

public import BerryEsseen.Analysis.PairedCancellationNorm
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Shared Actual-Law Fourier Remainder Definitions (`j:fourier:section`)

This module freezes the shared definitions and basic structural identities for the
actual-law smooth-payoff Fourier remainder campaign (`sections/fourier.tex`, lines 1722–2218):

1. **Actual sum laws and characteristic functions (`j:fourier:section`, lines 1722–1730):**
   - `rawSum n`, `rawSumLaw P n`, and their pushforward relation to `normalizedSumLaw P n`.
   - `marginalCharFun P t = charFun (P : Measure ℝ) t = ∫ x, exp (t * x * I) ∂P`
     (`exp(+i t x)` convention, without `2π`).
   - `edgeworthCharFun P n t = e^{-n t^2 / 2} (1 - i n γ t^3 / 6)` (`e_n(t)`).
   - `compensatedCharDiff P n t = f(t)^n - e_n(t)` (`V_n(t)`).
   - `cubicGaussianCharFun P t = exp(-t^2 / 2 - i γ t^3 / 6)` (`h(t)` in direct LOW Taylor).

2. **Frequency integrals and actual smooth-payoff remainder (`j:fourier:ledger`, lines 1728–1765):**
   - `fourierLowIntegral P n H` (`I_0(P, n, H)` on `(0, 1/2]`, equal to `0..1/2` and `(0, 1/2)`).
   - `fourierHighIntegral P n` (`I_∞(P, n)` on `(1/2, ∞)`).
   - `signedQuadPayoff thresh x = (x - thresh) * |x - thresh|` (`q_z(x)` at `z = H / √n`).
   - `smoothPayoffError P n H` (`ε_n(P, H)` using `normalizedSumLaw P n`, `standardGaussian`,
     and `gaussianPDFReal 0 1`).
   - `fourierRemainderE P n H = -(n √n / 2) ε_n(P, H)` (`E_n(P, H)`).

3. **Shared LOW and HIGH quantities (`j:fourier:low`, `j:fourier:high`, `j:fourier:conclusion`):**
   - `lowGaussianMoment j r` (`I_j(r)`), `lowLeadingOscillatoryQ P n H` (`Q_n(H)`),
     `lowLambda N` (`λ_N`), `triangleLowL0`, `triangleLowLH` (reusing `pairedLowE`, `pairedLowB`,
     `pairedLowL2`, `pairedLowL0`, `pairedLowLH`, and `pairedCancelNorm` from
     `PairedCancellationNorm.lean` and `fourierCoeffA`, `fourierCoeffZ`, `pairedCancelCoeffC`
     from `PearsonAndPairedRectangle.lean`).
   - Product-law conditioning `pairLaw P`, `pairCondExpect P 𝓔 g`, `pairCondSqDist P 𝓔`
     (normalized by the exact event probability `p_𝓔 = (pairLaw P).real 𝓔`, not a lower bound `α`),
     together with `highTailRationalL`, `highCoreSineSlope`, `highHalfPeriodKappa`,
     `highSeriesS3`, `highSeriesS5`, `highQuadC`, `highCStar`, `highChordCq`, `highChordSlope`,
     `highCutoffB`, `highTerm1`–`highTerm6`, `highTerm1Opt`, `highTerm4Opt`,
     `highBasicSum`, and `highRefinedSum`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Real

namespace BerryEsseen

/-! ## 1. Actual raw sum law and pushforward connection to `normalizedSumLaw` -/

/-- Unnormalized finite sample sum `S_n = X_1 + ⋯ + X_n`. -/
def rawSum (n : ℕ) (sample : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, sample i

@[fun_prop]
theorem measurable_rawSum (n : ℕ) : Measurable (rawSum n) := by
  unfold rawSum
  fun_prop

/-- Distribution of the unnormalized iid sum `S_n` of `n` independent copies of `P`. -/
def rawSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).map (rawSum n)

instance rawSumLaw_isProbability (P : ProbabilityMeasure ℝ) (n : ℕ) :
    IsProbabilityMeasure (rawSumLaw P n) := by
  unfold rawSumLaw
  infer_instance

/-- `normalizedSum n` factors through `rawSum n` via division by `√n`. -/
theorem normalizedSum_eq_div_rawSum (n : ℕ) (sample : Fin n → ℝ) :
    normalizedSum n sample = rawSum n sample / Real.sqrt (n : ℝ) := rfl

/-- `normalizedSumLaw P n` is the pushforward of `rawSumLaw P n` under `s ↦ s / √n`. -/
theorem normalizedSumLaw_eq_map_rawSumLaw (P : ProbabilityMeasure ℝ) (n : ℕ) :
    normalizedSumLaw P n = (rawSumLaw P n).map (fun s : ℝ => s / Real.sqrt (n : ℝ)) := by
  unfold normalizedSumLaw rawSumLaw
  rw [Measure.map_map (by fun_prop) (measurable_rawSum n)]
  rfl

/-- For `0 < n`, `rawSumLaw P n` is the pushforward of `normalizedSumLaw P n` under `x ↦ √n * x`. -/
theorem rawSumLaw_eq_map_normalizedSumLaw (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n) :
    rawSumLaw P n = (normalizedSumLaw P n).map (fun x : ℝ => Real.sqrt (n : ℝ) * x) := by
  have hsqrt : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hn)).ne'
  rw [normalizedSumLaw_eq_map_rawSumLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun x : ℝ => Real.sqrt (n : ℝ) * x) ∘ fun s : ℝ => s / Real.sqrt (n : ℝ)) = id := by
    funext s
    simp only [Function.comp_apply, id_eq]
    field_simp [hsqrt]
  rw [hcomp, Measure.map_id]

/-! ## 2. Characteristic functions and Edgeworth comparison (`j:fourier:section`, lines 1722–1730) -/

/-- Characteristic function `f(t) = E_P[exp(i t X)]` of the common marginal `P`, using the
manuscript's `exp(+i t x)` convention without `2π` (`MeasureTheory.charFun`). -/
def marginalCharFun (P : ProbabilityMeasure ℝ) (t : ℝ) : ℂ :=
  MeasureTheory.charFun (P : Measure ℝ) t

/-- Integral formula `f(t) = ∫ x, exp (t * x * I) ∂P`. -/
theorem marginalCharFun_apply (P : ProbabilityMeasure ℝ) (t : ℝ) :
    marginalCharFun P t = ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(P : Measure ℝ) :=
  MeasureTheory.charFun_apply_real t

/-- Normalization `f(0) = 1` for every probability measure `P`. -/
@[simp]
theorem marginalCharFun_zero (P : ProbabilityMeasure ℝ) :
    marginalCharFun P 0 = 1 := by
  simp [marginalCharFun]

/-- Modulus bound `‖f(t)‖ ≤ 1` for every probability measure `P` and frequency `t`. -/
theorem norm_marginalCharFun_le_one (P : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖marginalCharFun P t‖ ≤ 1 := by
  unfold marginalCharFun
  simpa using MeasureTheory.norm_charFun_le (μ := (P : Measure ℝ)) t

/-- Cubic-compensated Gaussian Fourier transform
`e_n(t) = exp(-n t^2 / 2) * (1 - i n γ t^3 / 6)` (`sections/fourier.tex`, line 1724). -/
def edgeworthCharFun (P : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  (Real.exp (-((n : ℝ) * t ^ 2 / 2)) : ℂ) *
    (1 - Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6)

/-- Equivalent `Complex.exp` form of `edgeworthCharFun`. -/
theorem edgeworthCharFun_eq_cexp (P : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) :
    edgeworthCharFun P n t =
      Complex.exp (-((n : ℂ) * (t : ℂ) ^ 2 / 2)) *
        (1 - Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6) := by
  unfold edgeworthCharFun
  rw [Complex.ofReal_exp]
  push_cast
  rfl

/-- Compensated characteristic-function difference `V_n(t) = f(t)^n - e_n(t)`
(`sections/fourier.tex`, line 1725). -/
def compensatedCharDiff (P : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  marginalCharFun P t ^ n - edgeworthCharFun P n t

/-- Direct low-frequency comparison exponential `h(t) = exp(-t^2 / 2 - i γ t^3 / 6)`
(`sections/fourier.tex`, line 2037). -/
def cubicGaussianCharFun (P : ProbabilityMeasure ℝ) (t : ℝ) : ℂ :=
  Complex.exp (-((t : ℂ) ^ 2 / 2) - Complex.I * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6)

/-- Exact modulus `‖h(t)‖ = exp(-t^2 / 2)`. -/
theorem norm_cubicGaussianCharFun (P : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖cubicGaussianCharFun P t‖ = Real.exp (-(t ^ 2 / 2)) := by
  unfold cubicGaussianCharFun
  rw [Complex.norm_exp]
  congr 1
  simp [sq, pow_three]

/-! ## 3. LOW/HIGH frequency integrals and smooth-payoff remainder (`j:fourier:ledger`) -/

/-- Low-frequency compensated integral
`I_0(P, n, H) = ∫_{t ∈ (0, 1/2]} |Im(e^{-i t H} V_n(t))| / t^3 dt`
(`sections/fourier.tex`, line 1728). -/
def fourierLowIntegral (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  ∫ t in Set.Ioc (0 : ℝ) (1 / 2),
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3

/-- `fourierLowIntegral` equals the interval integral on `0..1/2`. -/
theorem fourierLowIntegral_eq_intervalIntegral (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    fourierLowIntegral P n H =
      ∫ t in (0 : ℝ)..(1 / 2),
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3 := by
  rw [fourierLowIntegral, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- `fourierLowIntegral` equals the open-interval integral on `Set.Ioo 0 (1 / 2)`. -/
theorem fourierLowIntegral_eq_Ioo (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    fourierLowIntegral P n H =
      ∫ t in Set.Ioo (0 : ℝ) (1 / 2),
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3 := by
  rw [fourierLowIntegral, integral_Ioc_eq_integral_Ioo]

/-- Nonnegativity `0 ≤ I_0(P, n, H)`. -/
theorem fourierLowIntegral_nonneg (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    0 ≤ fourierLowIntegral P n H := by
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  exact div_nonneg (abs_nonneg _) (pow_nonneg ht.1.le 3)

/-- High-frequency compensated integral
`I_∞(P, n) = ∫_{t ∈ (1/2, ∞)} ‖V_n(t)‖ / t^3 dt`
(`sections/fourier.tex`, line 1729). -/
def fourierHighIntegral (P : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  ∫ t in Set.Ioi (1 / 2 : ℝ), ‖compensatedCharDiff P n t‖ / t ^ 3

/-- Nonnegativity `0 ≤ I_∞(P, n)`. -/
theorem fourierHighIntegral_nonneg (P : ProbabilityMeasure ℝ) (n : ℕ) :
    0 ≤ fourierHighIntegral P n := by
  refine setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
  have ht0 : 0 ≤ t := by linarith [Set.mem_Ioi.mp ht]
  exact div_nonneg (norm_nonneg _) (pow_nonneg ht0 3)

/-- Signed quadratic payoff `q_z(x) = (x - z) |x - z|` (`sections/fourier.tex`, line 1756). -/
def signedQuadPayoff (thresh x : ℝ) : ℝ :=
  (x - thresh) * |x - thresh|

@[fun_prop]
theorem continuous_signedQuadPayoff (thresh : ℝ) : Continuous (signedQuadPayoff thresh) := by
  unfold signedQuadPayoff
  fun_prop

/-- Actual normalized smooth-payoff error
`ε_n(P, H) = E[q_z(S_n / √n)] - E[q_z(Z)] - 2 γ φ(z) / (3 √n)` at `z = H / √n`
(`sections/fourier.tex`, line 1759), using `normalizedSumLaw P n`, `standardGaussian`,
and `gaussianPDFReal 0 1`. -/
def smoothPayoffError (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  let thresh := H / Real.sqrt (n : ℝ)
  (∫ x : ℝ, signedQuadPayoff thresh x ∂normalizedSumLaw P n) -
    (∫ x : ℝ, signedQuadPayoff thresh x ∂(standardGaussian : Measure ℝ)) -
    2 * thirdSignedMoment P * ProbabilityTheory.gaussianPDFReal 0 1 thresh /
      (3 * Real.sqrt (n : ℝ))

/-- Manuscript Fourier remainder `E_n(P, H) = -(n √n / 2) ε_n(P, H)`
(`sections/fourier.tex`, line 1762). -/
def fourierRemainderE (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  -((n : ℝ) * Real.sqrt (n : ℝ) / 2) * smoothPayoffError P n H

/-- Absolute value relation `|E_n(P, H)| = (n √n / 2) |ε_n(P, H)|`. -/
theorem abs_fourierRemainderE (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    |fourierRemainderE P n H| = (n : ℝ) * Real.sqrt (n : ℝ) / 2 * |smoothPayoffError P n H| := by
  unfold fourierRemainderE
  rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]

/-! ## 4. Shared LOW integrals and leading oscillatory term (`j:fourier:low`) -/

/-- Truncated Gaussian moment `I_j(r) = ∫_{t ∈ (0, 1/2]} t^j exp(-r t^2) dt`
(`sections/fourier.tex`, line 2002). -/
def lowGaussianMoment (j : ℕ) (r : ℝ) : ℝ :=
  ∫ t in Set.Ioc (0 : ℝ) (1 / 2), t ^ j * Real.exp (-r * t ^ 2)

/-- Interval-integral form of `lowGaussianMoment`. -/
theorem lowGaussianMoment_eq_intervalIntegral (j : ℕ) (r : ℝ) :
    lowGaussianMoment j r = ∫ t in (0 : ℝ)..(1 / 2), t ^ j * Real.exp (-r * t ^ 2) := by
  rw [lowGaussianMoment, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Nonnegativity `0 ≤ I_j(r)`. -/
theorem lowGaussianMoment_nonneg (j : ℕ) (r : ℝ) : 0 ≤ lowGaussianMoment j r := by
  refine setIntegral_nonneg measurableSet_Ioc fun t ht => ?_
  exact mul_nonneg (pow_nonneg ht.1.le j) (Real.exp_pos _).le

/-- Leading low-frequency oscillatory integral `Q_n(P, n, H)` (`sections/fourier.tex`, eq. 2005–2007),
using `fourierCoeffA P` and `fourierCoeffZ P` from `PearsonAndPairedRectangle.lean`. -/
def lowLeadingOscillatoryQ (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  (n : ℝ) * ∫ t in Set.Ioc (0 : ℝ) (1 / 2),
    Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) *
      |fourierCoeffA P * t *
          Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
        fourierCoeffZ P * t ^ 2 *
          Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|

/-- Nonnegativity `0 ≤ Q_n(P, n, H)`. -/
theorem lowLeadingOscillatoryQ_nonneg (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    0 ≤ lowLeadingOscillatoryQ P n H := by
  refine mul_nonneg (Nat.cast_nonneg n) (setIntegral_nonneg measurableSet_Ioc fun t _ => ?_)
  exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

/-- Scale factor `λ_N = √(π / 2) * (N / (N - 1))^(3/2)` (`sections/fourier.tex`, line 2002). -/
def lowLambda (N : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * (N / (N - 1)) ^ ((3 : ℝ) / 2)

/-- Uniform triangle LOW constant term `L_0 = c_0 Z + c_1 A g + 251 g^3 / 17280`
(`sections/fourier.tex`, line 2030). For `E`, `B`, `L_2`, and the paired LOW terms, reuse
`pairedLowE`, `pairedLowB`, `pairedLowL2`, `pairedLowL0`, and `pairedLowLH` from
`PairedCancellationNorm.lean`. -/
def triangleLowL0 (c₀ c₁ Z A g : ℝ) : ℝ :=
  c₀ * Z + c₁ * A * g + 251 * g ^ 3 / 17280

/-- Uniform triangle LOW threshold slope `L_H = c_0 A + 251 g^2 / 4800`
(`sections/fourier.tex`, line 2031). -/
def triangleLowLH (c₀ A g : ℝ) : ℝ :=
  c₀ * A + 251 * g ^ 2 / 4800

/-! ## 5. Product-law conditioning and shared HIGH quantities (`j:fourier:high`) -/

/-- Independent two-copy product measure `P ⊗ P` on `ℝ × ℝ`. -/
def pairLaw (P : ProbabilityMeasure ℝ) : Measure (ℝ × ℝ) :=
  (P : Measure ℝ).prod (P : Measure ℝ)

instance pairLaw_isProbability (P : ProbabilityMeasure ℝ) :
    IsProbabilityMeasure (pairLaw P) := by
  unfold pairLaw
  infer_instance

/-- Conditional expectation `E_{P ⊗ P}[g(X, X') | 𝓔] = (∫_{𝓔} g d(P ⊗ P)) / (P ⊗ P).real 𝓔`,
normalized by the exact event probability `(pairLaw P).real 𝓔` rather than any lower bound `α`. -/
def pairCondExpect (P : ProbabilityMeasure ℝ) (𝓔 : Set (ℝ × ℝ)) (g : ℝ × ℝ → ℝ) : ℝ :=
  (∫ p in 𝓔, g p ∂pairLaw P) / (pairLaw P).real 𝓔

/-- Conditional squared distance `E_{P ⊗ P}[(X - X')^2 | 𝓔]`. -/
def pairCondSqDist (P : ProbabilityMeasure ℝ) (𝓔 : Set (ℝ × ℝ)) : ℝ :=
  pairCondExpect P 𝓔 (fun p => (p.1 - p.2) ^ 2)

/-- High-frequency transition cutoff `b = 9 / 10` (`sections/fourier.tex`, line 2107). -/
def highCutoffB : ℝ := 9 / 10

/-- Rational exponential-tail majorant `L(x) = (x + 2) / (x^2 + 4 x + 2)`
(`sections/fourier.tex`, line 2108). -/
def highTailRationalL (x : ℝ) : ℝ :=
  (x + 2) / (x ^ 2 + 4 * x + 2)

/-- Core sine slope `h(r) = 333 / 106 - (22 / 7)^3 r^2 / 6` (`sections/fourier.tex`, line 2107). -/
def highCoreSineSlope (r : ℝ) : ℝ :=
  333 / 106 - (22 / 7 : ℝ) ^ 3 * r ^ 2 / 6

/-- Initial half-period curvature `κ = α (23 / 48)^2 d^2` (`sections/fourier.tex`, line 2107). -/
def highHalfPeriodKappa (α d : ℝ) : ℝ :=
  α * (23 / 48 : ℝ) ^ 2 * d ^ 2

/-- Truncated inverse-cube series bound `S_3 = ∑_{j=1}^{20} j^{-3} + 1 / 800`
(`sections/fourier.tex`, line 2108). -/
def highSeriesS3 : ℝ :=
  (∑ j ∈ Finset.Icc (1 : ℕ) 20, ((j : ℝ) ^ 3)⁻¹) + 1 / 800

/-- Shifted inverse-fifth-power series bound
`S_5(r) = ∑_{j=1}^{20} (j - r)^{-5} + (20 - r)^{-4} / 4` (`sections/fourier.tex`, line 2109). -/
def highSeriesS5 (r : ℝ) : ℝ :=
  (∑ j ∈ Finset.Icc (1 : ℕ) 20, (((j : ℝ) - r) ^ 5)⁻¹) + ((20 - r) ^ 4)⁻¹ / 4

/-- Concave quadratic exponent `c(M, u) = u / 2 - (M + 3) u^2 / 24`
(`sections/fourier.tex`, line 2109). -/
def highQuadC (M u : ℝ) : ℝ :=
  u / 2 - (M + 3) * u ^ 2 / 24

/-- Minimum `c_*(M) = min(c(M, 1/4), c(M, 81/100))` on `[1/4, 81/100]`
(`sections/fourier.tex`, line 2110). -/
def highCStar (M : ℝ) : ℝ :=
  min (highQuadC M (1 / 4)) (highQuadC M (81 / 100))

/-- Chord intercept `c_q(M) = 1 / 8 - (M + 3) / 384` (`sections/fourier.tex`, line 2110). -/
def highChordCq (M : ℝ) : ℝ :=
  1 / 8 - (M + 3) / 384

/-- Chord slope `s(M) = (1 - 53 (M + 3) / 600) / 2` (`sections/fourier.tex`, line 2110). -/
def highChordSlope (M : ℝ) : ℝ :=
  (1 - 53 * (M + 3) / 600) / 2

/-- Identity `π^(3/2) = π * √π`. -/
theorem pi_rpow_three_halves :
    Real.pi ^ ((3 : ℝ) / 2) = Real.pi * Real.sqrt Real.pi := by
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add Real.pi_pos,
    Real.rpow_one, Real.sqrt_eq_rpow]

/-- Basic HIGH term `T_1(v) = 2 √v e^{-v c_*}` (`sections/fourier.tex`, line 2115). -/
def highTerm1 (M v : ℝ) : ℝ :=
  2 * Real.sqrt v * Real.exp (-v * highCStar M)

/-- Optional chord HIGH replacement `2 √v e^{-v c_q} L(v s / 4)` (`sections/fourier.tex`, line 2122). -/
def highTerm1Opt (M v : ℝ) : ℝ :=
  2 * Real.sqrt v * Real.exp (-v * highChordCq M) *
    highTailRationalL (v * highChordSlope M / 4)

/-- HIGH core-period term
`T_2(v) = (M_E / (4 π^{3/2} h √α)) * (S_3 + 3 S_5 / (v α h^2))`
(`sections/fourier.tex`, line 2116). -/
def highTerm2 (α r M_E v : ℝ) : ℝ :=
  let h := highCoreSineSlope r
  M_E / (4 * Real.pi ^ ((3 : ℝ) / 2) * h * Real.sqrt α) *
    (highSeriesS3 + 3 * highSeriesS5 r / (v * α * h ^ 2))

/-- HIGH period-wings term `T_3(v) = (M_E √v / (2 π^2)) e^{-v α h^2 r^2}`
(`sections/fourier.tex`, line 2117). -/
def highTerm3 (α r M_E v : ℝ) : ℝ :=
  let h := highCoreSineSlope r
  M_E * Real.sqrt v / (2 * Real.pi ^ 2) * Real.exp (-v * α * h ^ 2 * r ^ 2)

/-- Basic HIGH initial half-period lower piece `T_4(v) = e^{-v κ b^2} / (2 b^4 κ √v)`
(`sections/fourier.tex`, line 2118). -/
def highTerm4 (α d v : ℝ) : ℝ :=
  let κ := highHalfPeriodKappa α d
  Real.exp (-v * κ * highCutoffB ^ 2) / (2 * highCutoffB ^ 4 * κ * Real.sqrt v)

/-- Optional rational-tail HIGH replacement `√v e^{-v κ b^2} L(v κ b^2) / (2 b^2)` for `T_4`
(`sections/fourier.tex`, line 2123). -/
def highTerm4Opt (α d v : ℝ) : ℝ :=
  let κ := highHalfPeriodKappa α d
  Real.sqrt v * Real.exp (-v * κ * highCutoffB ^ 2) *
    highTailRationalL (v * κ * highCutoffB ^ 2) / (2 * highCutoffB ^ 2)

/-- HIGH initial half-period upper piece `T_5(v) = (√v / (2 b^2)) e^{-v α (23/48)^2}`
(`sections/fourier.tex`, line 2119). -/
def highTerm5 (α v : ℝ) : ℝ :=
  Real.sqrt v / (2 * highCutoffB ^ 2) * Real.exp (-v * α * (23 / 48 : ℝ) ^ 2)

/-- HIGH Gaussian comparison tail term `T_6(v) = √v e^{-v / 8} (2 L(v / 8) + √(M - 1) / 3)`
(`sections/fourier.tex`, line 2120). -/
def highTerm6 (M v : ℝ) : ℝ :=
  Real.sqrt v * Real.exp (-v / 8) * (2 * highTailRationalL (v / 8) + Real.sqrt (M - 1) / 3)

/-- Basic six-term HIGH sum `∑_{i=1}^6 T_i(v)` (`sections/fourier.tex`, line 2113). -/
def highBasicSum (M α d r M_E v : ℝ) : ℝ :=
  highTerm1 M v + highTerm2 α r M_E v + highTerm3 α r M_E v +
    highTerm4 α d v + highTerm5 α v + highTerm6 M v

/-- Refined HIGH sum replacing `T_1` by `min(T_1, T_{1,opt})` when `s > 0` and `T_4` by
`min(T_4, T_{4,opt})` (`sections/fourier.tex`, lines 2122–2123). -/
def highRefinedSum (M α d r M_E v : ℝ) : ℝ :=
  (if 0 < highChordSlope M then min (highTerm1 M v) (highTerm1Opt M v) else highTerm1 M v) +
    highTerm2 α r M_E v + highTerm3 α r M_E v +
    min (highTerm4 α d v) (highTerm4Opt α d v) +
    highTerm5 α v + highTerm6 M v

end BerryEsseen
