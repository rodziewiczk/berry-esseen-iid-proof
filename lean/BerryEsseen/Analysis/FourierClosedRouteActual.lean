module

public import BerryEsseen.Analysis.ClosedHalfLineMajorant
public import BerryEsseen.Analysis.PrawitzSmoothing
public import BerryEsseen.Analysis.FourierAnchoredCharFun
public import BerryEsseen.Analysis.FourierMomentSurrogate
public import BerryEsseen.Analysis.FourierModulusProfile
public import BerryEsseen.Analysis.FourierActualRemainder

/-!
# End-to-End Closed-CDF Prawitz & Compensated Fourier Assembly (`j:fourier:section`, Wave 2)

This module completes the Wave-2 assembly (`w2-e`) for the closed-CDF / Prawitz and
compensated high-frequency half of Section `j:fourier:section` (`sections/fourier.tex`,
lines 1767–1990) in manuscript commit `47a6803ba37adeb7f24c15b80c631a7bd6774f4a`:

1. **Unconditional actual-law Prawitz smoothing & strip score caps
   (`j:fourier:closed-majorant` + `j:fourier:prawitz`, lines 1911–1956, 1989):**
   - Discharges the Beurling closed half-line limit premise `hbeurling` in
     `PrawitzSmoothing` via `closedCDF_le_beurling_limit` from `ClosedHalfLineMajorant`,
     yielding unconditional bounds on `closedCDF (normalizedSumLaw P n) x - gaussianCDF x`,
     `gaussianCDF x - closedCDF (normalizedSumLaw P n) x`, `cdfError P n x`,
     `kolmogorovDistance P n`, and `normalizedScore P n` for **every** `StandardizedLaw P`
     (with zero atomlessness, zero support-cap, and zero higher-moment hypotheses).
   - Substitutes the coarse (`exp(-a) / a`) and sharpened
     (`exp(-a) * (1 / a - 1 / (a + 1)^2)`) `expIntegralE1` bounds (`a = n c^2 τ^2 / 2 > 0`),
     four-summand specializations (`n = 4, c = 6` and `n = 4, c = 3` matching `A = 6` on
     `Y = (X_1 + ⋯ + X_4) / 2`), and endpoint-split / closed-form pure endpoint+profile
     enclosures (`prawitzEndpointL`, `prawitzEndpointN`, `prawitzEndpointH`,
     `fourierProfileQ`).

2. **End-to-end actual-law anchored + surrogate + profile + compensated assembly
   (`j:fourier:anchor` + `j:fourier:surrogate` + `j:fourier:profile` +
   `j:fourier:compensated` → `fourierHighIntegral` & `fourierRemainderE`,
   lines 1775–1905):**
   - Proves bounded-support fourth and fifth absolute moment integrability on
     `StandardizedLaw P`.
   - Wires the anchored real-part gap `compensatedRealGapA`, the signwise surrogate
     moment bounds (`surrogateEta`, `surrogateZeta`, `surrogateB`, `compensatedSkewCapG`),
     the compatible Jensen modulus profile `fourierProfileQ` intersected with `1` and the
     coordinate-disk estimate (`actualModulusCap`), and the radial moment ceilings
     `compensatedRadialM4` / `compensatedRadialM5` into self-contained bounds on
     `‖compensatedCharDiff P n u‖` across `u ∈ [0, π]` (master `(D, Z)`, cell-free `[1, r]`,
     strip `[ℓ, r]`, and cell `[ℓ, r] × [a, b]` forms).
   - Connects directly to `fourierHighIntegral P n` (via `Set.Ioc (1 / 2) T ∪ Set.Ioi T`
     splitting, uniform caps, and finite cell meshes) and to the actual smooth-payoff
     remainder `fourierRemainderE P n H` alongside Wave 1's low-frequency bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Real

namespace BerryEsseen

/-! ## 1. Unconditional actual-law Prawitz smoothing & strip score caps (`j:fourier:prawitz`) -/

/-- **Unconditional one-sided positive Prawitz smoothing inequality**
(`j:fourier:closed-majorant` + `j:fourier:prawitz`, `sections/fourier.tex`, lines 1911–1948):
for every `StandardizedLaw P` (allowing arbitrary atoms, unbounded support, and no moments
beyond the third), `0 < n`, `0 < c`, `τ ∈ (0, 1]`, and `x : ℝ`,
`closedCDF (normalizedSumLaw P n) x - gaussianCDF x ≤ prawitzFourTermBound P n c τ`. -/
theorem StandardizedLaw.closedCDF_sub_gaussianCDF_le_prawitzFourTermBound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) (x : ℝ) :
    closedCDF (normalizedSumLaw P n) x - gaussianCDF x ≤ prawitzFourTermBound P n c τ :=
  closedCDF_sub_gaussianCDF_le_prawitzFourTermBound_of_beurling
    (fun μ _ hint h {_A} hA => closedCDF_le_beurling_limit μ hint h hA) hP hn hc hτ x

/-- **Unconditional one-sided negative Prawitz smoothing inequality**
(`sections/fourier.tex`, lines 1940–1948):
for every `StandardizedLaw P` (handling threshold atoms via `reflectedLaw P`),
`0 < n`, `0 < c`, `τ ∈ (0, 1]`, and `x : ℝ`,
`gaussianCDF x - closedCDF (normalizedSumLaw P n) x ≤ prawitzFourTermBound P n c τ`. -/
theorem StandardizedLaw.gaussianCDF_sub_closedCDF_le_prawitzFourTermBound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) (x : ℝ) :
    gaussianCDF x - closedCDF (normalizedSumLaw P n) x ≤ prawitzFourTermBound P n c τ :=
  gaussianCDF_sub_closedCDF_le_prawitzFourTermBound_of_beurling
    (fun μ _ hint h {_A} hA => closedCDF_le_beurling_limit μ hint h hA) hP hn hc hτ x

/-- **Unconditional pointwise Prawitz CDF error bound** (`sections/fourier.tex`, lines 1940–1948):
`cdfError P n x ≤ prawitzFourTermBound P n c τ` for every `StandardizedLaw P`,
`0 < n`, `0 < c`, `τ ∈ (0, 1]`, and `x : ℝ`. -/
theorem StandardizedLaw.cdfError_le_prawitzFourTermBound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) (x : ℝ) :
    cdfError P n x ≤ prawitzFourTermBound P n c τ :=
  cdfError_le_prawitzFourTermBound_of_beurling
    (fun μ _ hint h {_A} hA => closedCDF_le_beurling_limit μ hint h hA) hP hn hc hτ x

/-- **Unconditional uniform Kolmogorov-distance Prawitz smoothing inequality**
(`sections/fourier.tex`, lines 1943–1948):
`kolmogorovDistance P n ≤ prawitzFourTermBound P n c τ` for every `StandardizedLaw P`,
`0 < n`, `0 < c`, and `τ ∈ (0, 1]`. -/
theorem StandardizedLaw.kolmogorovDistance_le_prawitzFourTermBound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    kolmogorovDistance P n ≤ prawitzFourTermBound P n c τ :=
  kolmogorovDistance_le_prawitzFourTermBound_of_beurling
    (fun μ _ hint h {_A} hA => closedCDF_le_beurling_limit μ hint h hA) hP hn hc hτ

/-- **Unconditional Prawitz strip score cap** (`sections/fourier.tex`, line 1989):
for every `StandardizedLaw P` with `0 < ℓ` and `ℓ ≤ thirdAbsoluteMoment P`,
`normalizedScore P n ≤ (√n / ℓ) * prawitzFourTermBound P n c τ`. -/
theorem StandardizedLaw.normalizedScore_le_prawitzStripCap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1)
    {ℓ : ℝ} (hℓ_pos : 0 < ℓ) (hℓ : ℓ ≤ thirdAbsoluteMoment P) :
    normalizedScore P n ≤ (Real.sqrt (n : ℝ) / ℓ) * prawitzFourTermBound P n c τ :=
  normalizedScore_le_prawitzStripCap_of_beurling
    (fun μ _ hint h {_A} hA => closedCDF_le_beurling_limit μ hint h hA) hP hn hc hτ hℓ_pos hℓ

/-! ### 1A. `expIntegralE1`-eliminated Prawitz bounds (`sections/fourier.tex`, lines 1951–1956) -/

/-- Coarse `expIntegralE1`-eliminated Prawitz bound (`sections/fourier.tex`, lines 1944–1951),
substituting `E_1(a) ≤ exp(-a) / a` at `a = n c^2 τ^2 / 2`. -/
def prawitzExplicitBound (P : ProbabilityMeasure ℝ) (n : ℕ) (c τ : ℝ) : ℝ :=
  let a := (n : ℝ) * c ^ 2 * τ ^ 2 / 2
  (∫ t in Set.Ioc 0 τ,
      ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n -
          (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) +
    (∫ t in Set.Ioc τ 1, ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) +
    (∫ t in Set.Ioc 0 τ,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) +
    (Real.exp (-a) / a) / (2 * Real.pi)

/-- Sharpened `expIntegralE1`-eliminated Prawitz bound (`sections/fourier.tex`, lines 1944–1955),
substituting `E_1(a) ≤ exp(-a) * (1 / a - 1 / (a + 1)^2)` at `a = n c^2 τ^2 / 2`. -/
def prawitzSharpenedBound (P : ProbabilityMeasure ℝ) (n : ℕ) (c τ : ℝ) : ℝ :=
  let a := (n : ℝ) * c ^ 2 * τ ^ 2 / 2
  (∫ t in Set.Ioc 0 τ,
      ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n -
          (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) +
    (∫ t in Set.Ioc τ 1, ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) +
    (∫ t in Set.Ioc 0 τ,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) +
    (Real.exp (-a) * (1 / a - 1 / (a + 1) ^ 2)) / (2 * Real.pi)

/-- The sharpened `E_1` majorant is always at most the coarse `exp(-a) / a` majorant. -/
theorem prawitzSharpenedBound_le_explicit
    (P : ProbabilityMeasure ℝ) (n : ℕ) (c τ : ℝ) :
    prawitzSharpenedBound P n c τ ≤ prawitzExplicitBound P n c τ := by
  unfold prawitzSharpenedBound prawitzExplicitBound
  dsimp only
  set a := (n : ℝ) * c ^ 2 * τ ^ 2 / 2
  have hsub : Real.exp (-a) * (1 / a - 1 / (a + 1) ^ 2) ≤ Real.exp (-a) / a := by
    have hnn : 0 ≤ Real.exp (-a) * (1 / (a + 1) ^ 2) := by positivity
    linarith [show Real.exp (-a) / a = Real.exp (-a) * (1 / a) by ring]
  have hdiv :
      (Real.exp (-a) * (1 / a - 1 / (a + 1) ^ 2)) / (2 * Real.pi) ≤
        (Real.exp (-a) / a) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right hsub (by positivity)
  linarith

/-- Eliminates `expIntegralE1` from `prawitzFourTermBound` via the sharpened bound
`E_1(a) ≤ exp(-a) * (1 / a - 1 / (a + 1)^2)` (`a = n c^2 τ^2 / 2 > 0`). -/
theorem StandardizedLaw.prawitzFourTermBound_le_sharpened
    {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 < τ) :
    prawitzFourTermBound P n c τ ≤ prawitzSharpenedBound P n c τ := by
  unfold prawitzFourTermBound prawitzSharpenedBound
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 < (n : ℝ) * c ^ 2 * τ ^ 2 / 2 := by positivity
  have hdiv :
      expIntegralE1 ((n : ℝ) * c ^ 2 * τ ^ 2 / 2) / (2 * Real.pi) ≤
        (Real.exp (-((n : ℝ) * c ^ 2 * τ ^ 2 / 2)) *
          (1 / ((n : ℝ) * c ^ 2 * τ ^ 2 / 2) -
            1 / ((n : ℝ) * c ^ 2 * τ ^ 2 / 2 + 1) ^ 2)) / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (expIntegralE1_le_sharpened ha) (by positivity)
  linarith

/-- Eliminates `expIntegralE1` from `prawitzFourTermBound` via the coarse bound
`E_1(a) ≤ exp(-a) / a` (`a = n c^2 τ^2 / 2 > 0`). -/
theorem StandardizedLaw.prawitzFourTermBound_le_explicit
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : 0 < τ) :
    prawitzFourTermBound P n c τ ≤ prawitzExplicitBound P n c τ :=
  (hP.prawitzFourTermBound_le_sharpened hn hc hτ).trans
    (prawitzSharpenedBound_le_explicit P n c τ)

/-- Unconditional Kolmogorov-distance Prawitz smoothing bound with `expIntegralE1` replaced by
`exp(-a) / a` (`sections/fourier.tex`, lines 1944–1951). -/
theorem StandardizedLaw.kolmogorovDistance_le_prawitzExplicit
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    kolmogorovDistance P n ≤ prawitzExplicitBound P n c τ :=
  (hP.kolmogorovDistance_le_prawitzFourTermBound hn hc hτ).trans
    (hP.prawitzFourTermBound_le_explicit hn hc hτ.1)

/-- Unconditional Kolmogorov-distance Prawitz smoothing bound with `expIntegralE1` replaced by
the sharpened bound `exp(-a) * (1 / a - 1 / (a + 1)^2)` (`sections/fourier.tex`, lines 1944–1955). -/
theorem StandardizedLaw.kolmogorovDistance_le_prawitzSharpened
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    kolmogorovDistance P n ≤ prawitzSharpenedBound P n c τ :=
  (hP.kolmogorovDistance_le_prawitzFourTermBound hn hc hτ).trans
    (hP.prawitzFourTermBound_le_sharpened hn hc hτ.1)

/-- Unconditional strip score cap using `prawitzExplicitBound` (`sections/fourier.tex`, line 1989). -/
theorem StandardizedLaw.normalizedScore_le_prawitzExplicitStripCap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1)
    {ℓ : ℝ} (hℓ_pos : 0 < ℓ) (hℓ : ℓ ≤ thirdAbsoluteMoment P) :
    normalizedScore P n ≤ (Real.sqrt (n : ℝ) / ℓ) * prawitzExplicitBound P n c τ :=
  (hP.normalizedScore_le_prawitzStripCap hn hc hτ hℓ_pos hℓ).trans
    (mul_le_mul_of_nonneg_left (hP.prawitzFourTermBound_le_explicit hn hc hτ.1) (by positivity))

/-- Unconditional strip score cap using `prawitzSharpenedBound` (`sections/fourier.tex`, line 1989). -/
theorem StandardizedLaw.normalizedScore_le_prawitzSharpenedStripCap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1)
    {ℓ : ℝ} (hℓ_pos : 0 < ℓ) (hℓ : ℓ ≤ thirdAbsoluteMoment P) :
    normalizedScore P n ≤ (Real.sqrt (n : ℝ) / ℓ) * prawitzSharpenedBound P n c τ :=
  (hP.normalizedScore_le_prawitzStripCap hn hc hτ hℓ_pos hℓ).trans
    (mul_le_mul_of_nonneg_left (hP.prawitzFourTermBound_le_sharpened hn hc hτ.1) (by positivity))

/-! ### 1B. Four-summand specializations (`sections/fourier.tex`, line 1937) -/

/-- Four-summand Prawitz smoothing bound at `n = 4, c = 6` (`τ ∈ Set.Ioc 0 1`). -/
theorem StandardizedLaw.kolmogorovDistance_four_le_prawitz_six
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    kolmogorovDistance P 4 ≤ prawitzFourTermBound P 4 6 τ :=
  hP.kolmogorovDistance_le_prawitzFourTermBound (by norm_num) (by norm_num) hτ

/-- Four-summand Prawitz smoothing bound at `n = 4, c = 3` (`sections/fourier.tex`, line 1937),
corresponding to `A = 6` on `Y = (X_1 + X_2 + X_3 + X_4) / 2 ~ normalizedSumLaw P 4` where
`𝔼[e^{6 i t Y}] = f(3 t)^4` (`charFun_normalizedSumLaw_four_six_mul`). -/
theorem StandardizedLaw.kolmogorovDistance_four_le_prawitz_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {τ : ℝ} (hτ : τ ∈ Set.Ioc 0 1) :
    kolmogorovDistance P 4 ≤ prawitzFourTermBound P 4 3 τ :=
  hP.kolmogorovDistance_le_prawitzFourTermBound (by norm_num) (by norm_num) hτ

/-! ### 1C. Global `(0, 1)` `K_2` bounds and endpoint-split / pure endpoint+profile enclosures -/

/-- Across the entire open interval `t ∈ (0, 1)`, the imaginary part of `prawitzKernelK2 t`
satisfies `0 ≤ (prawitzKernelK2 t).im ≤ 1 / (π t)`. -/
theorem prawitzKernelK2_im_bounds_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ (prawitzKernelK2 t).im ∧ (prawitzKernelK2 t).im ≤ 1 / (Real.pi * t) := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have hs0 : 0 < 1 - t := sub_pos.mpr ht1
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx1 : Real.pi * t ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos hpi ht0, by nlinarith⟩
  have hx2 : Real.pi * (1 - t) ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos hpi hs0, by nlinarith⟩
  have hsurp1 := cotSurplus_nonneg_of_mem_Ioo hx1
  have hsurp2 := cotSurplus_nonneg_of_mem_Ioo hx2
  have him1 :
      (prawitzKernelK2 t).im =
        1 / (Real.pi * t) -
          (1 - t) * (1 / (Real.pi * t) - Real.cos (Real.pi * t) / Real.sin (Real.pi * t)) := by
    rw [prawitzKernelK2_im]
    unfold prawitzCotReal
    field_simp [hpi.ne', ht0.ne']
    ring
  have him2 :
      (prawitzKernelK2 t).im =
        (1 - t) * (1 / (Real.pi * (1 - t)) -
          Real.cos (Real.pi * (1 - t)) / Real.sin (Real.pi * (1 - t))) := by
    rw [prawitzKernelK2_im]
    unfold prawitzCotReal
    have harg : Real.pi * t = Real.pi - Real.pi * (1 - t) := by ring
    rw [harg, Real.cos_pi_sub, Real.sin_pi_sub]
    field_simp [hpi.ne', hs0.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [him2]
    exact mul_nonneg hs0.le hsurp2
  · rw [him1]
    linarith [mul_nonneg hs0.le hsurp1]

/-- Global elementary modulus cap `‖prawitzKernelK2 t‖ ≤ (1 - t) + 1 / (π t)` valid across ALL
`t ∈ Set.Ioo (0 : ℝ) 1` (requiring neither `π t ≤ 1` nor `3 / 4 ≤ t`). -/
theorem norm_prawitzKernelK2_le_add_inv_pi_mul_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    ‖prawitzKernelK2 t‖ ≤ (1 - t) + 1 / (Real.pi * t) := by
  obtain ⟨him_nn, him_ub⟩ := prawitzKernelK2_im_bounds_of_mem_Ioo ht
  have hre_nn : 0 ≤ (prawitzKernelK2 t).re := by
    rw [prawitzKernelK2_re]
    linarith [ht.2]
  calc
    ‖prawitzKernelK2 t‖ ≤ |(prawitzKernelK2 t).re| + |(prawitzKernelK2 t).im| :=
      Complex.norm_le_abs_re_add_abs_im _
    _ = (1 - t) + (prawitzKernelK2 t).im := by
      rw [abs_of_nonneg hre_nn, abs_of_nonneg him_nn, prawitzKernelK2_re]
    _ ≤ (1 - t) + 1 / (Real.pi * t) := add_le_add le_rfl him_ub

/-- Uniform `fourierProfileQ` modulus cap on any subinterval `t ∈ Set.Ioc a b` (`0 < a ≤ b`,
`0 < c`) whenever `thirdAbsoluteMoment P + surrogateEta P ≤ D` (bounding `(c t)^2 ≥ (c a)^2`
and `q(D c t) ≥ q(D c b) ≥ 0` separately without assuming monotonicity of `u ↦ u^2 q(D u)`). -/
theorem StandardizedLaw.norm_marginalCharFun_le_sqrt_fourierProfileQ_on_Ioc
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {D c a b t : ℝ} (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hc : 0 < c) (ha : 0 < a) (_hab : a ≤ b) (ht : t ∈ Set.Ioc a b) :
    ‖marginalCharFun P (c * t)‖ ≤
      Real.sqrt (1 - 2 * (c * a) ^ 2 * fourierProfileQ (D * c * b)) := by
  have ht_pos : 0 < t := ha.trans ht.1
  have hct_pos : 0 < c * t := mul_pos hc ht_pos
  have hD_nn : 0 ≤ D := (thirdAbsoluteMoment_add_surrogateEta_nonneg P).trans hD
  have hbase := hP.norm_marginalCharFun_sq_le_fourierProfileQ_of_le hD (c * t)
  rw [abs_of_pos hct_pos] at hbase
  have hq_nn : 0 ≤ fourierProfileQ (D * c * b) := fourierProfileQ_nonneg _
  have hq_mono : fourierProfileQ (D * c * b) ≤ fourierProfileQ (D * (c * t)) := by
    have hb_pos : 0 < b := ha.trans_le _hab
    refine antitoneOn_fourierProfileQ (Set.mem_Ici.mpr (by positivity))
      (Set.mem_Ici.mpr (by positivity)) ?_
    calc
      D * (c * t) = (D * c) * t := by ring
      _ ≤ (D * c) * b := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hD_nn hc.le)
      _ = D * c * b := by ring
  have hsq_mono : (c * a) ^ 2 ≤ (c * t) ^ 2 :=
    pow_le_pow_left₀ (mul_pos hc ha).le (mul_le_mul_of_nonneg_left ht.1.le hc.le) 2
  have hprod :
      2 * (c * a) ^ 2 * fourierProfileQ (D * c * b) ≤
        2 * (c * t) ^ 2 * fourierProfileQ (D * (c * t)) := by
    have h1 :
        2 * (c * a) ^ 2 * fourierProfileQ (D * c * b) ≤
          2 * (c * t) ^ 2 * fourierProfileQ (D * c * b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_mono zero_le_two) hq_nn
    have h2 :
        2 * (c * t) ^ 2 * fourierProfileQ (D * c * b) ≤
          2 * (c * t) ^ 2 * fourierProfileQ (D * (c * t)) :=
      mul_le_mul_of_nonneg_left hq_mono (by positivity)
    exact h1.trans h2
  rw [← Real.sqrt_sq (norm_nonneg (marginalCharFun P (c * t)))]
  exact Real.sqrt_le_sqrt (by linarith)

/-- Endpoint-split Prawitz smoothing bound (`sections/fourier.tex`, lines 1955–1971),
bounding `(0, ε_L]` by `prawitzEndpointL + prawitzEndpointN`, `(1 - ε_H, 1]` by
`prawitzEndpointH`, and `E_1` by the sharpened tail, leaving the compact interior domains
`(ε_L, τ]` and `(τ, 1 - ε_H]`. -/
def prawitzEndpointSplitBound
    (P : ProbabilityMeasure ℝ) (n : ℕ) (r c τ ε_L ε_H : ℝ) : ℝ :=
  let a := (n : ℝ) * c ^ 2 * τ ^ 2 / 2
  prawitzEndpointL n r c ε_L +
    (∫ t in Set.Ioc ε_L τ,
      ‖prawitzKernelK2 t‖ *
        ‖marginalCharFun P (c * t) ^ n -
          (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) +
    (∫ t in Set.Ioc τ (1 - ε_H), ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) +
    prawitzEndpointH ε_H +
    prawitzEndpointN ε_L +
    (∫ t in Set.Ioc ε_L τ,
      ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
        Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) +
    (Real.exp (-a) * (1 / a - 1 / (a + 1) ^ 2)) / (2 * Real.pi)

/-- **Endpoint-split Prawitz smoothing enclosure** (`sections/fourier.tex`, lines 1955–1971):
under `0 < n`, `0 < c`, `τ ∈ Set.Ioc 0 1`, `thirdAbsoluteMoment P ≤ r`,
`0 ≤ ε_L ≤ τ` (`π ε_L ≤ 1`), and `0 ≤ ε_H`, `τ ≤ 1 - ε_H` (`π ε_H ≤ 1`),
`prawitzFourTermBound P n c τ ≤ prawitzEndpointSplitBound P n r c τ ε_L ε_H`. -/
theorem StandardizedLaw.prawitzFourTermBound_le_endpointSplit
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {r c τ ε_L ε_H : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r) (hc : 0 < c) (hτ : τ ∈ Set.Ioc 0 1)
    (hεL0 : 0 ≤ ε_L) (hεL_τ : ε_L ≤ τ) (hεL_pi : Real.pi * ε_L ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1) :
    prawitzFourTermBound P n c τ ≤ prawitzEndpointSplitBound P n r c τ ε_L ε_H := by
  have hsharp := hP.prawitzFourTermBound_le_sharpened hn hc hτ.1
  refine hsharp.trans ?_
  unfold prawitzSharpenedBound prawitzEndpointSplitBound
  dsimp only
  have hdisj : ∀ {u v w : ℝ}, Disjoint (Set.Ioc u v) (Set.Ioc v w) := fun {_ _ _} =>
    Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
  have huL : Set.Ioc 0 τ = Set.Ioc 0 ε_L ∪ Set.Ioc ε_L τ :=
    (Set.Ioc_union_Ioc_eq_Ioc hεL0 hεL_τ).symm
  have h1mεH_le1 : 1 - ε_H ≤ 1 := by linarith
  have huH : Set.Ioc τ 1 = Set.Ioc τ (1 - ε_H) ∪ Set.Ioc (1 - ε_H) 1 :=
    (Set.Ioc_union_Ioc_eq_Ioc hτ_εH h1mεH_le1).symm
  have hint1 := hP.integrableOn_prawitzTerm1 n hc hτ
  have hint2 := integrableOn_prawitzTerm2 P n c hτ
  have hint3 := integrableOn_prawitzTerm3 n c hτ
  have hs1 :
      (∫ t in Set.Ioc 0 τ,
          ‖prawitzKernelK2 t‖ *
            ‖marginalCharFun P (c * t) ^ n -
              (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) =
        (∫ t in Set.Ioc 0 ε_L,
            ‖prawitzKernelK2 t‖ *
              ‖marginalCharFun P (c * t) ^ n -
                (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖) +
          ∫ t in Set.Ioc ε_L τ,
            ‖prawitzKernelK2 t‖ *
              ‖marginalCharFun P (c * t) ^ n -
                (Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) : ℂ)‖ := by
    rw [huL]
    exact setIntegral_union hdisj measurableSet_Ioc
      (hint1.mono_set (Set.Ioc_subset_Ioc_right hεL_τ))
      (hint1.mono_set (Set.Ioc_subset_Ioc_left hεL0))
  have hs2 :
      (∫ t in Set.Ioc τ 1, ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) =
        (∫ t in Set.Ioc τ (1 - ε_H), ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) +
          ∫ t in Set.Ioc (1 - ε_H) 1, ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n := by
    rw [huH]
    exact setIntegral_union hdisj measurableSet_Ioc
      (hint2.mono_set (Set.Ioc_subset_Ioc_right h1mεH_le1))
      (hint2.mono_set (Set.Ioc_subset_Ioc_left hτ_εH))
  have hs3 :
      (∫ t in Set.Ioc 0 τ,
          ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
            Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) =
        (∫ t in Set.Ioc 0 ε_L,
            ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
              Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2)) +
          ∫ t in Set.Ioc ε_L τ,
            ‖prawitzKernelK2 t - Complex.I / ((Real.pi * t : ℝ) : ℂ)‖ *
              Real.exp (-(n : ℝ) * c ^ 2 * t ^ 2 / 2) := by
    rw [huL]
    exact setIntegral_union hdisj measurableSet_Ioc
      (hint3.mono_set (Set.Ioc_subset_Ioc_right hεL_τ))
      (hint3.mono_set (Set.Ioc_subset_Ioc_left hεL0))
  have hbL := hP.integral_prawitzLowDiff_le_endpointL n hr hc hεL0 hεL_pi
  have hbH := integral_prawitzHighRight_le_endpointH P n c hεH0 hεH_pi
  have hbN := integral_prawitzKernelDiff_le_endpointN n c hεL0 hεL_pi
  linarith

/-- Unconditional Kolmogorov-distance bound via `prawitzEndpointSplitBound`. -/
theorem StandardizedLaw.kolmogorovDistance_le_prawitzEndpointSplit
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {r c τ ε_L ε_H : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r) (hc : 0 < c) (hτ : τ ∈ Set.Ioc 0 1)
    (hεL0 : 0 ≤ ε_L) (hεL_τ : ε_L ≤ τ) (hεL_pi : Real.pi * ε_L ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1) :
    kolmogorovDistance P n ≤ prawitzEndpointSplitBound P n r c τ ε_L ε_H :=
  (hP.kolmogorovDistance_le_prawitzFourTermBound hn hc hτ).trans
    (hP.prawitzFourTermBound_le_endpointSplit hn hr hc hτ hεL0 hεL_τ hεL_pi hεH0 hτ_εH hεH_pi)

/-- Unconditional strip score cap via `prawitzEndpointSplitBound`. -/
theorem StandardizedLaw.normalizedScore_le_prawitzEndpointSplitStripCap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {ℓ r c τ ε_L ε_H : ℝ}
    (hℓ_pos : 0 < ℓ) (hℓ : ℓ ≤ thirdAbsoluteMoment P)
    (hr : thirdAbsoluteMoment P ≤ r) (hc : 0 < c) (hτ : τ ∈ Set.Ioc 0 1)
    (hεL0 : 0 ≤ ε_L) (hεL_τ : ε_L ≤ τ) (hεL_pi : Real.pi * ε_L ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1) :
    normalizedScore P n ≤
      (Real.sqrt (n : ℝ) / ℓ) * prawitzEndpointSplitBound P n r c τ ε_L ε_H :=
  (hP.normalizedScore_le_prawitzStripCap hn hc hτ hℓ_pos hℓ).trans
    (mul_le_mul_of_nonneg_left
      (hP.prawitzFourTermBound_le_endpointSplit hn hr hc hτ hεL0 hεL_τ hεL_pi hεH0 hτ_εH hεH_pi)
      (by positivity))

/-- Closed-form integral-free Prawitz bound obtained at `ε_L = τ` (`π τ ≤ 1`) by bounding
`‖K_2(t)‖ ≤ (1 - τ) + 1 / (π τ)` and `‖f(c t)‖ ≤ √(1 - 2 (c τ)^2 q(D c (1 - ε_H)))` across
`(τ, 1 - ε_H]`. -/
def prawitzPureEndpointProfileBound (n : ℕ) (r D c τ ε_H : ℝ) : ℝ :=
  let a := (n : ℝ) * c ^ 2 * τ ^ 2 / 2
  prawitzEndpointL n r c τ +
    (1 - ε_H - τ) * ((1 - τ) + 1 / (Real.pi * τ)) *
      Real.sqrt (1 - 2 * (c * τ) ^ 2 * fourierProfileQ (D * c * (1 - ε_H))) ^ n +
    prawitzEndpointH ε_H +
    prawitzEndpointN τ +
    (Real.exp (-a) * (1 / a - 1 / (a + 1) ^ 2)) / (2 * Real.pi)

/-- **Closed-form pure endpoint+profile Prawitz bound** (`ε_L = τ`, `π τ ≤ 1`):
bounds `prawitzFourTermBound P n c τ` by an explicit elementary expression with zero remaining
integrals whenever `thirdAbsoluteMoment P ≤ r` and `thirdAbsoluteMoment P + surrogateEta P ≤ D`. -/
theorem StandardizedLaw.prawitzFourTermBound_le_pureEndpointProfile
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {r D c τ ε_H : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hc : 0 < c) (hτ0 : 0 < τ) (hτ_pi : Real.pi * τ ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1) :
    prawitzFourTermBound P n c τ ≤ prawitzPureEndpointProfileBound n r D c τ ε_H := by
  have hτ_le1 : τ ≤ 1 := by linarith
  have hτ_mem : τ ∈ Set.Ioc 0 1 := ⟨hτ0, hτ_le1⟩
  have hsplit := hP.prawitzFourTermBound_le_endpointSplit hn hr hc hτ_mem
    hτ0.le le_rfl hτ_pi hεH0 hτ_εH hεH_pi
  refine hsplit.trans ?_
  unfold prawitzEndpointSplitBound prawitzPureEndpointProfileBound
  simp only [Set.Ioc_self, Measure.restrict_empty, integral_zero_measure, add_zero]
  set M_k : ℝ := (1 - τ) + 1 / (Real.pi * τ)
  set M_f : ℝ := Real.sqrt (1 - 2 * (c * τ) ^ 2 * fourierProfileQ (D * c * (1 - ε_H)))
  have hmid :
      (∫ t in Set.Ioc τ (1 - ε_H), ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) ≤
        (1 - ε_H - τ) * M_k * M_f ^ n := by
    have hint2 := (integrableOn_prawitzTerm2 P n c hτ_mem).mono_set
      (Set.Ioc_subset_Ioc_right (by linarith : 1 - ε_H ≤ 1))
    rw [integrableOn_Ioc_iff_integrableOn_Ioo] at hint2
    rw [integral_Ioc_eq_integral_Ioo]
    calc
      (∫ t in Set.Ioo τ (1 - ε_H), ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (c * t)‖ ^ n) ≤
          ∫ _ in Set.Ioo τ (1 - ε_H), (M_k * M_f ^ n) := by
        refine setIntegral_mono_on hint2 (integrableOn_const (by simp)) measurableSet_Ioo
          fun t ht => ?_
        have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨hτ0.trans ht.1, ht.2.trans_le (by linarith)⟩
        have hK2 : ‖prawitzKernelK2 t‖ ≤ M_k := by
          have hb := norm_prawitzKernelK2_le_add_inv_pi_mul_of_mem_Ioo ht_oo
          have h1t : 1 - t ≤ 1 - τ := by linarith [ht.1]
          have hinv : 1 / (Real.pi * t) ≤ 1 / (Real.pi * τ) :=
            one_div_le_one_div_of_le (mul_pos Real.pi_pos hτ0)
              (mul_le_mul_of_nonneg_left ht.1.le Real.pi_pos.le)
          dsimp [M_k]
          linarith
        have hf : ‖marginalCharFun P (c * t)‖ ≤ M_f :=
          hP.norm_marginalCharFun_le_sqrt_fourierProfileQ_on_Ioc hD hc hτ0 hτ_εH
            ⟨ht.1, ht.2.le⟩
        have hf_pow : ‖marginalCharFun P (c * t)‖ ^ n ≤ M_f ^ n :=
          pow_le_pow_left₀ (norm_nonneg _) hf n
        exact mul_le_mul hK2 hf_pow (pow_nonneg (norm_nonneg _) n)
          ((norm_nonneg _).trans hK2)
      _ = (1 - ε_H - τ) * M_k * M_f ^ n := by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hτ_εH), smul_eq_mul]
        ring
  linarith

/-- Unconditional Kolmogorov-distance bound via the closed-form `prawitzPureEndpointProfileBound`. -/
theorem StandardizedLaw.kolmogorovDistance_le_prawitzPureEndpointProfile
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {r D c τ ε_H : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hc : 0 < c) (hτ0 : 0 < τ) (hτ_pi : Real.pi * τ ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1) :
    kolmogorovDistance P n ≤ prawitzPureEndpointProfileBound n r D c τ ε_H :=
  (hP.kolmogorovDistance_le_prawitzFourTermBound hn hc ⟨hτ0, by linarith⟩).trans
    (hP.prawitzFourTermBound_le_pureEndpointProfile hn hr hD hc hτ0 hτ_pi hεH0 hτ_εH hεH_pi)

/-- Completely support-free, cell-free closed-form Kolmogorov-distance bound requiring ONLY
`thirdAbsoluteMoment P ≤ r` (discharging `thirdAbsoluteMoment P + surrogateEta P ≤ r + 1` via
`surrogateEta P ≤ absFirstMoment P ≤ 1`). -/
theorem StandardizedLaw.kolmogorovDistance_le_prawitzPureEndpointProfile_cellFree
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {r c τ ε_H : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r)
    (hc : 0 < c) (hτ0 : 0 < τ) (hτ_pi : Real.pi * τ ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1) :
    kolmogorovDistance P n ≤ prawitzPureEndpointProfileBound n r (r + 1) c τ ε_H := by
  have hη : surrogateEta P ≤ 1 :=
    hP.surrogateEta_le_absFirstMoment.trans hP.absFirstMoment_le_one
  exact hP.kolmogorovDistance_le_prawitzPureEndpointProfile hn hr (by linarith)
    hc hτ0 hτ_pi hεH0 hτ_εH hεH_pi

/-- Closed-form strip score cap via `prawitzPureEndpointProfileBound`. -/
theorem StandardizedLaw.normalizedScore_le_prawitzPureEndpointProfileStripCap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {ℓ r D c τ ε_H : ℝ}
    (hℓ_pos : 0 < ℓ) (hℓ : ℓ ≤ thirdAbsoluteMoment P)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hc : 0 < c) (hτ0 : 0 < τ) (hτ_pi : Real.pi * τ ≤ 1)
    (hεH0 : 0 ≤ ε_H) (hτ_εH : τ ≤ 1 - ε_H) (hεH_pi : Real.pi * ε_H ≤ 1) :
    normalizedScore P n ≤
      (Real.sqrt (n : ℝ) / ℓ) * prawitzPureEndpointProfileBound n r D c τ ε_H :=
  (hP.normalizedScore_le_prawitzStripCap hn hc ⟨hτ0, by linarith⟩ hℓ_pos hℓ).trans
    (mul_le_mul_of_nonneg_left
      (hP.prawitzFourTermBound_le_pureEndpointProfile hn hr hD hc hτ0 hτ_pi hεH0 hτ_εH hεH_pi)
      (by positivity))

/-! ## 2. Actual-law anchored + surrogate + profile + compensated assembly (`j:fourier:compensated`) -/

/-! ### 2A. Bounded-support 4th and 5th moment integrability & surrogate `D`-ceilings -/

/-- Dot-notation wrapper: any `StandardizedLaw P` with `|X| ≤ R` a.e. has integrable fourth
moment. -/
theorem StandardizedLaw.integrable_fourth_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
  BerryEsseen.integrable_fourth_of_ae_abs_le hsupp

/-- Any `StandardizedLaw P` with `|X| ≤ R` a.e. has integrable fifth absolute moment
`x ↦ |x| ^ 5`. -/
theorem StandardizedLaw.integrable_abs_pow_five_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) :=
  integrable_abs_pow_of_ae_abs_le hsupp 5

/-- Support-free ceiling `D = r + 1` for `thirdAbsoluteMoment P + surrogateEta P` under
`thirdAbsoluteMoment P ≤ r`. -/
def surrogateUnboundedD (r : ℝ) : ℝ :=
  r + 1

/-- Bounded-support cell-free ceiling for `thirdAbsoluteMoment P + surrogateEta P` under
`|X| ≤ R` a.e. and `thirdAbsoluteMoment P ≤ r`, intersecting `1` with
`surrogateB r + max 0 (R - √(1 + 8))^2 / (4 R)` via monotonicity of `ρ ↦ ρ + surrogateB ρ`. -/
def surrogateCellFreeD (R r : ℝ) : ℝ :=
  r + min 1 (surrogateB r + max 0 (R - Real.sqrt (1 + 8)) ^ 2 / (4 * R))

/-- Bounded-support strip ceiling for `thirdAbsoluteMoment P + surrogateEta P` on
`thirdAbsoluteMoment P ∈ [ℓ, r]` (`sections/fourier.tex`, line 1839). -/
def surrogateStripD (R ℓ r : ℝ) : ℝ :=
  r + min 1 (surrogateB ℓ + max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 / (4 * R))

/-- Bounded-support cell ceiling for `thirdAbsoluteMoment P + surrogateEta P` on
`thirdAbsoluteMoment P ∈ [ℓ, r]` and `max h (b(ρ)) ∈ [a, b]` (`sections/fourier.tex`,
lines 1836–1839). -/
def surrogateCellD (R b ℓ r : ℝ) : ℝ :=
  r + min b (surrogateB ℓ + max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 / (4 * R))

/-- Unconditional support-free bound `thirdAbsoluteMoment P + surrogateEta P ≤ r + 1`. -/
theorem StandardizedLaw.add_surrogateEta_le_unboundedD
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r : ℝ} (hr : thirdAbsoluteMoment P ≤ r) :
    thirdAbsoluteMoment P + surrogateEta P ≤ surrogateUnboundedD r := by
  unfold surrogateUnboundedD
  have hη : surrogateEta P ≤ 1 :=
    hP.surrogateEta_le_absFirstMoment.trans hP.absFirstMoment_le_one
  linarith

/-- Raw bounded-support cell-free ceiling
`thirdAbsoluteMoment P + surrogateEta P ≤ r + surrogateB r + max 0 (R - √(1 + 8))^2 / (4 R)`,
using that `ρ ↦ ρ + surrogateB ρ = (ρ + √(ρ^2 + 8)) / 2` is nondecreasing on `[0, ∞)` and
`1 ≤ thirdAbsoluteMoment P`. -/
theorem StandardizedLaw.add_surrogateEta_le_cellFree_raw
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hr : thirdAbsoluteMoment P ≤ r) :
    thirdAbsoluteMoment P + surrogateEta P ≤
      r + surrogateB r + max 0 (R - Real.sqrt (1 + 8)) ^ 2 / (4 * R) := by
  have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp
  have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have hη := hP.surrogateEta_le_surrogateB_add_of_ae_abs_le hsupp
  have hsum_mono : thirdAbsoluteMoment P + surrogateB (thirdAbsoluteMoment P) ≤ r + surrogateB r := by
    unfold surrogateB
    have hsq : thirdAbsoluteMoment P ^ 2 + 8 ≤ r ^ 2 + 8 := by
      nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ thirdAbsoluteMoment P) hr 2]
    have hsqrt : Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8) ≤ Real.sqrt (r ^ 2 + 8) :=
      Real.sqrt_le_sqrt hsq
    linarith
  have hrad_mono :
      max 0 (R - Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) ^ 2 / (4 * R) ≤
        max 0 (R - Real.sqrt (1 + 8)) ^ 2 / (4 * R) := by
    have hsq1 : (1 : ℝ) + 8 ≤ thirdAbsoluteMoment P ^ 2 + 8 := by nlinarith
    have hsqrt1 : Real.sqrt (1 + 8) ≤ Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8) :=
      Real.sqrt_le_sqrt hsq1
    have hmax :
        max 0 (R - Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) ≤
          max 0 (R - Real.sqrt (1 + 8)) :=
      max_le_max le_rfl (by linarith)
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (le_max_left 0 _) hmax 2) (by positivity)
  linarith

/-- Sharpened bounded-support cell-free ceiling `surrogateCellFreeD R r` intersecting `1` with
`surrogateB r + max 0 (R - √(1 + 8))^2 / (4 R)`. -/
theorem StandardizedLaw.add_surrogateEta_le_cellFreeD
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hr : thirdAbsoluteMoment P ≤ r) :
    thirdAbsoluteMoment P + surrogateEta P ≤ surrogateCellFreeD R r := by
  unfold surrogateCellFreeD
  have hraw := hP.add_surrogateEta_le_cellFree_raw hsupp hr
  have h1 : thirdAbsoluteMoment P + surrogateEta P ≤ r + 1 :=
    hP.add_surrogateEta_le_unboundedD hr
  have hmin :
      thirdAbsoluteMoment P + surrogateEta P - r ≤
        min 1 (surrogateB r + max 0 (R - Real.sqrt (1 + 8)) ^ 2 / (4 * R)) :=
    le_min (by linarith) (by linarith)
  linarith

/-- Bounded-support strip ceiling `thirdAbsoluteMoment P + surrogateEta P ≤ surrogateStripD R ℓ r`
on `thirdAbsoluteMoment P ∈ [ℓ, r]` (`0 ≤ ℓ`). -/
theorem StandardizedLaw.add_surrogateEta_le_stripD
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R ℓ r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hℓ : 0 ≤ ℓ) (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r) :
    thirdAbsoluteMoment P + surrogateEta P ≤ surrogateStripD R ℓ r := by
  unfold surrogateStripD
  have hη1 : surrogateEta P ≤ 1 :=
    hP.surrogateEta_le_absFirstMoment.trans hP.absFirstMoment_le_one
  have hη2 := (hP.surrogate_cell_bounds_of_ae_abs_le hsupp hℓ hρ).1
  have hmin : surrogateEta P ≤
      min 1 (surrogateB ℓ + max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 / (4 * R)) :=
    le_min hη1 hη2
  linarith [hρ.2]

/-- Bounded-support cell ceiling `thirdAbsoluteMoment P + surrogateEta P ≤ surrogateCellD R b ℓ r`
on `max h (b(ρ)) ∈ [a, b]` and `thirdAbsoluteMoment P ∈ [ℓ, r]` (`0 ≤ ℓ`). -/
theorem StandardizedLaw.add_surrogateEta_le_cellD
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R a b ℓ r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hℓ : 0 ≤ ℓ)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc a b)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r) :
    thirdAbsoluteMoment P + surrogateEta P ≤ surrogateCellD R b ℓ r := by
  unfold surrogateCellD
  have hη_b := (hP.surrogate_cell_bounds hH hρ).1
  have hη_R := (hP.surrogate_cell_bounds_of_ae_abs_le hsupp hℓ hρ).1
  have hmin : surrogateEta P ≤
      min b (surrogateB ℓ + max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 / (4 * R)) :=
    le_min hη_b hη_R
  linarith [hρ.2]

/-- Automatic nonnegativity `0 ≤ compensatedSkewCapG r Z` whenever an actual `StandardizedLaw P`
satisfies `thirdAbsoluteMoment P ≤ r` and `0 ≤ Z ≤ surrogateZeta P`. -/
theorem StandardizedLaw.compensatedSkewCapG_nonneg_of_bounds
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r Z : ℝ} (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P) :
    0 ≤ compensatedSkewCapG r Z :=
  (sq_nonneg (thirdSignedMoment P)).trans
    (hP.thirdSignedMoment_sq_le_compensatedSkewCapG hr hZ0 hZ)

/-! ### 2B. Combined actual-law modulus cap (`j:fourier:profile` + `j:fourier:anchor` + `j:fourier:surrogate`) -/

/-- Combined upper cap on `‖marginalCharFun P u‖` (`sections/fourier.tex`, lines 1902–1905),
intersecting `1`, the weighted pair-law Jensen profile `√(1 - 2 u^2 q(D |u|))`, and the
coordinate-disk estimate from `j:fourier:anchor` and `j:fourier:surrogate`. -/
def actualModulusCap (r D Z u : ℝ) : ℝ :=
  min 1
    (min (Real.sqrt (1 - 2 * u ^ 2 * fourierProfileQ (D * |u|)))
      (Real.sqrt
        (max (Real.cos u ^ 2) ((Real.cos u + (r - 1) * u ^ 3 / 6) ^ 2) +
          (u ^ 6 / 36) * compensatedSkewCapG r Z)))

theorem actualModulusCap_nonneg (r D Z u : ℝ) : 0 ≤ actualModulusCap r D Z u := by
  unfold actualModulusCap
  exact le_min zero_le_one (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem actualModulusCap_le_one (r D Z u : ℝ) : actualModulusCap r D Z u ≤ 1 :=
  min_le_left _ _

/-- **Combined actual-law characteristic modulus bound on `[0, π]`**
(`sections/fourier.tex`, lines 1902–1905):
intersects `1`, `norm_marginalCharFun_le_sqrt_fourierProfileQ_of_le`, and the anchored +
surrogate coordinate-disk bound (requiring NO bounded-support or higher-moment assumptions). -/
theorem StandardizedLaw.norm_marginalCharFun_le_actualModulusCap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r D Z u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P) :
    ‖marginalCharFun P u‖ ≤ actualModulusCap r D Z u := by
  unfold actualModulusCap
  refine le_min (norm_marginalCharFun_le_one P u)
    (le_min (hP.norm_marginalCharFun_le_sqrt_fourierProfileQ_of_le hD u) ?_)
  have hre_lo := hP.re_marginalCharFun_ge_cos hu
  have hre_hi : (marginalCharFun P u).re ≤ Real.cos u + (r - 1) * u ^ 3 / 6 := by
    have h1 := hP.re_marginalCharFun_le_cos_add hu
    have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu.1 3
    have hm := mul_le_mul_of_nonneg_right (sub_le_sub_right hr 1) hu3
    linarith
  have hre_abs :
      |(marginalCharFun P u).re| ≤
        max |Real.cos u| |Real.cos u + (r - 1) * u ^ 3 / 6| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hle : -Real.cos u ≤ max |Real.cos u| |Real.cos u + (r - 1) * u ^ 3 / 6| :=
        (neg_le_abs _).trans (le_max_left _ _)
      linarith
    · have hle :
          Real.cos u + (r - 1) * u ^ 3 / 6 ≤
            max |Real.cos u| |Real.cos u + (r - 1) * u ^ 3 / 6| :=
        (le_abs_self _).trans (le_max_right _ _)
      linarith
  have hre_sq :
      (marginalCharFun P u).re ^ 2 ≤
        max (Real.cos u ^ 2) ((Real.cos u + (r - 1) * u ^ 3 / 6) ^ 2) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
    rw [sq_abs] at hsq
    refine hsq.trans ?_
    rcases le_total |Real.cos u| |Real.cos u + (r - 1) * u ^ 3 / 6| with hle | hge
    · rw [max_eq_right hle, sq_abs]
      exact le_max_right _ _
    · rw [max_eq_left hge, sq_abs]
      exact le_max_left _ _
  have him_sq := hP.im_marginalCharFun_sq_le_compensatedSkewCapG hr hZ0 hZ u
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_sqrt (add_le_add hre_sq him_sq)

/-! ### 2C. Self-contained compensated characteristic-difference bounds on `[0, π]` -/

/-- Self-contained division-free compensated characteristic-difference upper envelope on
`[0, π]` (`sections/fourier.tex`, lines 1846–1865), assembling `actualModulusCap`,
`compensatedRadialM4`, `compensatedRadialM5`, `compensatedSkewCapG`, `compensatedRealGapA`,
`compensatedImagGapB`, and `compensatedTelescopeBound`. -/
def actualCompensatedEnvelope (n : ℕ) (R r D Z u : ℝ) : ℝ :=
  let G := compensatedSkewCapG r Z
  compensatedTelescopeBound n
    (actualModulusCap r D Z u)
    (compensatedRealGapA r u)
    (compensatedImagGapB (compensatedRadialM4 R r) (compensatedRadialM5 R r) G u)
    G u

/-- **Master `(D, Z)` actual-law compensated characteristic-difference bound on `[0, π]`**
(`j:fourier:anchor` + `j:fourier:surrogate` + `j:fourier:profile` + `j:fourier:compensated`):
for any `StandardizedLaw P` with `|X| ≤ R` a.e., `2 ≤ n`, `u ∈ [0, π]`,
`thirdAbsoluteMoment P ≤ r`, `thirdAbsoluteMoment P + surrogateEta P ≤ D`, and
`0 ≤ Z ≤ surrogateZeta P`,
`‖compensatedCharDiff P n u‖ ≤ actualCompensatedEnvelope n R r D Z u`. -/
theorem StandardizedLaw.norm_compensatedCharDiff_le_actualCompensatedEnvelope
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n)
    {r D Z u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P) :
    ‖compensatedCharDiff P n u‖ ≤ actualCompensatedEnvelope n R r D Z u :=
  hP.norm_compensatedCharDiff_le_compensatedTelescopeBound
    (hP.integrable_abs_pow_five_of_ae_abs_le hsupp)
    hn hu.1
    (hP.compensatedSkewCapG_nonneg_of_bounds hr hZ0 hZ)
    (hP.thirdSignedMoment_sq_le_compensatedSkewCapG hr hZ0 hZ)
    (hP.norm_marginalCharFun_le_actualModulusCap hu hr hD hZ0 hZ)
    (hP.abs_re_marginalCharFun_sub_exp_le_compensatedRealGapA hu hr)
    (hP.fourthMoment_le_compensatedRadialM4 hsupp hr)
    (hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp hr)

/-- **Unconditional cell-free actual-law compensated bound on `[0, π]`**
requiring ONLY `StandardizedLaw P`, `|X| ≤ R` a.e., `2 ≤ n`, and `thirdAbsoluteMoment P ≤ r`,
using `Z = surrogateB r` (`sections/fourier.tex`, line 1850) and `D = surrogateCellFreeD R r`. -/
theorem StandardizedLaw.norm_compensatedCharDiff_le_actual_cellFree
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n)
    (hr : thirdAbsoluteMoment P ≤ r)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    ‖compensatedCharDiff P n u‖ ≤
      actualCompensatedEnvelope n R r (surrogateCellFreeD R r) (surrogateB r) u :=
  hP.norm_compensatedCharDiff_le_actualCompensatedEnvelope hsupp hn hu hr
    (hP.add_surrogateEta_le_cellFreeD hsupp hr)
    (surrogateB_pos r).le
    ((antitone_surrogateB hr).trans hP.surrogateB_le_surrogateZeta)

/-- Raw cell-free actual-law compensated bound on `[0, π]` with
`D = r + surrogateB r + max 0 (R - √(1 + 8))^2 / (4 R)` and `Z = surrogateB r`. -/
theorem StandardizedLaw.norm_compensatedCharDiff_le_actual_cellFree_raw
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n)
    (hr : thirdAbsoluteMoment P ≤ r)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    ‖compensatedCharDiff P n u‖ ≤
      actualCompensatedEnvelope n R r
        (r + surrogateB r + max 0 (R - Real.sqrt (1 + 8)) ^ 2 / (4 * R))
        (surrogateB r) u :=
  hP.norm_compensatedCharDiff_le_actualCompensatedEnvelope hsupp hn hu hr
    (hP.add_surrogateEta_le_cellFree_raw hsupp hr)
    (surrogateB_pos r).le
    ((antitone_surrogateB hr).trans hP.surrogateB_le_surrogateZeta)

/-- **Strip `[ℓ, r]` actual-law compensated bound on `[0, π]`** (`0 ≤ ℓ`,
`thirdAbsoluteMoment P ∈ [ℓ, r]`) with `D = surrogateStripD R ℓ r` and `Z = surrogateB r`. -/
theorem StandardizedLaw.norm_compensatedCharDiff_le_actual_strip
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R ℓ r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n)
    (hℓ : 0 ≤ ℓ) (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    ‖compensatedCharDiff P n u‖ ≤
      actualCompensatedEnvelope n R r (surrogateStripD R ℓ r) (surrogateB r) u :=
  hP.norm_compensatedCharDiff_le_actualCompensatedEnvelope hsupp hn hu hρ.2
    (hP.add_surrogateEta_le_stripD hsupp hℓ hρ)
    (surrogateB_pos r).le
    ((antitone_surrogateB hρ.2).trans hP.surrogateB_le_surrogateZeta)

/-- **Cell `[ℓ, r] × [a, b]` actual-law compensated bound on `[0, π]`**
(`sections/fourier.tex`, lines 1836–1850) with `D = surrogateCellD R b ℓ r` and
`Z = max a (surrogateB r)`. -/
theorem StandardizedLaw.norm_compensatedCharDiff_le_actual_cell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R a b ℓ r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n)
    (hℓ : 0 ≤ ℓ)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc a b)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    ‖compensatedCharDiff P n u‖ ≤
      actualCompensatedEnvelope n R r (surrogateCellD R b ℓ r) (max a (surrogateB r)) u := by
  have hcell := (hP.surrogate_cell_bounds hH hρ).2
  have hZ : max a (surrogateB r) ≤ surrogateZeta P :=
    (max_le_max le_rfl (le_max_right (2 / b - r) (surrogateB r))).trans hcell
  have hZ0 : 0 ≤ max a (surrogateB r) := (surrogateB_pos r).le.trans (le_max_right a _)
  exact hP.norm_compensatedCharDiff_le_actualCompensatedEnvelope hsupp hn hu hρ.2
    (hP.add_surrogateEta_le_cellD hsupp hℓ hH hρ) hZ0 hZ

/-- **Sharpened cell `[ℓ, r] × [a, b]` actual-law compensated bound on `[0, π]`**
(`sections/fourier.tex`, line 1837) retaining the full three-way lower bound
`Z = max a (max (2 / b - r) (surrogateB r))` on `surrogateZeta P`. -/
theorem StandardizedLaw.norm_compensatedCharDiff_le_actual_cell_sharp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R a b ℓ r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n)
    (hℓ : 0 ≤ ℓ)
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc a b)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    ‖compensatedCharDiff P n u‖ ≤
      actualCompensatedEnvelope n R r (surrogateCellD R b ℓ r)
        (max a (max (2 / b - r) (surrogateB r))) u := by
  have hZ := (hP.surrogate_cell_bounds hH hρ).2
  have hZ0 : 0 ≤ max a (max (2 / b - r) (surrogateB r)) :=
    (surrogateB_pos r).le.trans ((le_max_right _ _).trans (le_max_right a _))
  exact hP.norm_compensatedCharDiff_le_actualCompensatedEnvelope hsupp hn hu hρ.2
    (hP.add_surrogateEta_le_cellD hsupp hℓ hH hρ) hZ0 hZ

/-! ### 2D. Connection to `fourierHighIntegral` and `fourierRemainderE` (`j:fourier:ledger`) -/

/-- Closed-form compensated `(T, ∞)` tail majorant (`sections/fourier.tex`, lines 1871–1872). -/
def compensatedTailBound (n : ℕ) (T G : ℝ) : ℝ :=
  1 / (2 * T ^ 2) +
    (Real.exp (-(n : ℝ) * T ^ 2 / 2) / ((n : ℝ) * T)) *
      (T ^ (-3 : ℤ) + (n : ℝ) * Real.sqrt G / 6)

/-- **Compensated high-frequency split on `(1 / 2, ∞)`** (`1 / 2 ≤ T`, `sections/fourier.tex`,
lines 1866–1873): splits `fourierHighIntegral P n` into the bounded window `(1 / 2, T]` plus
the closed-form `(T, ∞)` tail with `G = compensatedSkewCapG r Z`. -/
theorem StandardizedLaw.fourierHighIntegral_le_compensated_split
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {T r Z : ℝ} (hT : (1 / 2 : ℝ) ≤ T)
    (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P) :
    fourierHighIntegral P n ≤
      (∫ u in Set.Ioc (1 / 2 : ℝ) T, ‖compensatedCharDiff P n u‖ / u ^ 3) +
        compensatedTailBound n T (compensatedSkewCapG r Z) := by
  have hT_pos : 0 < T := by linarith
  have hint_all :=
    integrableOn_norm_compensatedCharDiff_div_cube P hn (by norm_num : (0 : ℝ) < 1 / 2)
  have hunion : Set.Ioi (1 / 2 : ℝ) = Set.Ioc (1 / 2 : ℝ) T ∪ Set.Ioi T :=
    (Set.Ioc_union_Ioi_eq_Ioi hT).symm
  unfold fourierHighIntegral compensatedTailBound
  rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_all.mono_set Set.Ioc_subset_Ioi_self)
    (hint_all.mono_set (Set.Ioi_subset_Ioi hT))]
  have htail := integral_Ioi_compensatedCharDiff_div_cube_le P hn hT_pos
    (hP.compensatedSkewCapG_nonneg_of_bounds hr hZ0 hZ)
    (hP.thirdSignedMoment_sq_le_compensatedSkewCapG hr hZ0 hZ)
  exact add_le_add le_rfl (by simpa [compensatedCharDiff] using htail)

/-- Single-cap compensated `fourierHighIntegral` bound multiplying a uniform numerator cap `C`
on `(1 / 2, T]` by `((1 / 2)^(-2) - T^(-2)) / 2`. -/
theorem StandardizedLaw.fourierHighIntegral_le_compensated_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {T r Z C : ℝ} (hT : (1 / 2 : ℝ) ≤ T)
    (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hcap : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) T, ‖compensatedCharDiff P n u‖ ≤ C) :
    fourierHighIntegral P n ≤
      C * (((1 / 2 : ℝ) ^ (-2 : ℤ) - T ^ (-2 : ℤ)) / 2) +
        compensatedTailBound n T (compensatedSkewCapG r Z) := by
  have hsplit := hP.fourierHighIntegral_le_compensated_split hn hT hr hZ0 hZ
  have hwin := integral_Ioc_compensatedCharDiff_div_cube_le P hn
    (by norm_num : (0 : ℝ) < 1 / 2) hT (fun u hu => by simpa [compensatedCharDiff] using hcap u hu)
  exact hsplit.trans (add_le_add (by simpa [compensatedCharDiff] using hwin) le_rfl)

/-- Finite mesh / cell-partition compensated `fourierHighIntegral` bound on
`1 / 2 = pts 0 ≤ pts 1 ≤ ⋯ ≤ pts K = T` (`sections/fourier.tex`, lines 1866–1873). -/
theorem StandardizedLaw.fourierHighIntegral_le_compensated_mesh
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n K : ℕ} (hn : 0 < n) {T r Z : ℝ}
    {pts caps : ℕ → ℝ}
    (h0 : pts 0 = 1 / 2) (hK : pts K = T)
    (hmono : ∀ k < K, pts k ≤ pts (k + 1))
    (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hcap : ∀ k < K, ∀ u ∈ Set.Ioc (pts k) (pts (k + 1)),
      ‖compensatedCharDiff P n u‖ ≤ caps k) :
    fourierHighIntegral P n ≤
      (∑ k ∈ Finset.range K,
          caps k * ((pts k ^ (-2 : ℤ) - pts (k + 1) ^ (-2 : ℤ)) / 2)) +
        compensatedTailBound n T (compensatedSkewCapG r Z) := by
  have hpts_ge : ∀ m ≤ K, (1 / 2 : ℝ) ≤ pts m := by
    intro m hm
    induction m with
    | zero => rw [h0]
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hm)).trans (hmono k (Nat.lt_of_succ_le hm))
  have hT : (1 / 2 : ℝ) ≤ T := hK ▸ hpts_ge K le_rfl
  have hint_half :=
    integrableOn_norm_compensatedCharDiff_div_cube P hn (by norm_num : (0 : ℝ) < 1 / 2)
  have hdisj : ∀ {u v w : ℝ}, Disjoint (Set.Ioc u v) (Set.Ioc v w) := fun {_ _ _} =>
    Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
  have hmesh : ∀ m ≤ K,
      (∫ u in Set.Ioc (pts 0) (pts m), ‖compensatedCharDiff P n u‖ / u ^ 3) ≤
        ∑ k ∈ Finset.range m,
          caps k * ((pts k ^ (-2 : ℤ) - pts (k + 1) ^ (-2 : ℤ)) / 2) := by
    intro m hm
    induction m with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < K := Nat.lt_of_succ_le hm
      have hk_le : k ≤ K := Nat.le_of_succ_le hm
      have h0_le_k : pts 0 ≤ pts k := h0 ▸ hpts_ge k hk_le
      have hk_pos : 0 < pts k := lt_of_lt_of_le (by norm_num) (hpts_ge k hk_le)
      have hunion :
          Set.Ioc (pts 0) (pts (k + 1)) = Set.Ioc (pts 0) (pts k) ∪ Set.Ioc (pts k) (pts (k + 1)) :=
        (Set.Ioc_union_Ioc_eq_Ioc h0_le_k (hmono k hk_lt)).symm
      have hint_left :
          IntegrableOn (fun u : ℝ => ‖compensatedCharDiff P n u‖ / u ^ 3)
            (Set.Ioc (pts 0) (pts k)) :=
        hint_half.mono_set (by rw [h0]; exact Set.Ioc_subset_Ioi_self)
      have hint_right :
          IntegrableOn (fun u : ℝ => ‖compensatedCharDiff P n u‖ / u ^ 3)
            (Set.Ioc (pts k) (pts (k + 1))) :=
        hint_half.mono_set (fun u hu => (hpts_ge k hk_le).trans_lt hu.1)
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc hint_left hint_right,
        Finset.sum_range_succ]
      have hcell := integral_Ioc_compensatedCharDiff_div_cube_le P hn hk_pos (hmono k hk_lt)
        (fun u hu => by simpa [compensatedCharDiff] using hcap k hk_lt u hu)
      exact add_le_add (ih hk_le) (by simpa [compensatedCharDiff] using hcell)
  have hwin :
      (∫ u in Set.Ioc (1 / 2 : ℝ) T, ‖compensatedCharDiff P n u‖ / u ^ 3) ≤
        ∑ k ∈ Finset.range K,
          caps k * ((pts k ^ (-2 : ℤ) - pts (k + 1) ^ (-2 : ℤ)) / 2) := by
    rw [← h0, ← hK]
    exact hmesh K le_rfl
  exact (hP.fourierHighIntegral_le_compensated_split hn hT hr hZ0 hZ).trans
    (add_le_add hwin le_rfl)

/-- Self-contained bounded-support `fourierHighIntegral` cap for `1 / 2 ≤ T ≤ π`, bounding
`‖compensatedCharDiff P n u‖` via `actualCompensatedEnvelope n R r D Z u ≤ C` on `(1 / 2, T]`. -/
theorem StandardizedLaw.fourierHighIntegral_le_actual_compensated_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) {T r D Z C : ℝ}
    (hT_lo : (1 / 2 : ℝ) ≤ T) (hT_hi : T ≤ Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hcap : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) T, actualCompensatedEnvelope n R r D Z u ≤ C) :
    fourierHighIntegral P n ≤
      C * (((1 / 2 : ℝ) ^ (-2 : ℤ) - T ^ (-2 : ℤ)) / 2) +
        compensatedTailBound n T (compensatedSkewCapG r Z) :=
  hP.fourierHighIntegral_le_compensated_cap (by omega) hT_lo hr hZ0 hZ fun u hu =>
    (hP.norm_compensatedCharDiff_le_actualCompensatedEnvelope hsupp hn
      ⟨by linarith [hu.1], hu.2.trans hT_hi⟩ hr hD hZ0 hZ).trans (hcap u hu)

/-- Unconditional cell-free bounded-support `fourierHighIntegral` cap (`1 / 2 ≤ T ≤ π`)
requiring ONLY `|X| ≤ R` a.e., `2 ≤ n`, `thirdAbsoluteMoment P ≤ r`, and a bound `C` on
`actualCompensatedEnvelope n R r (surrogateCellFreeD R r) (surrogateB r) u`. -/
theorem StandardizedLaw.fourierHighIntegral_le_actual_compensated_cap_cellFree
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) {T C : ℝ}
    (hT_lo : (1 / 2 : ℝ) ≤ T) (hT_hi : T ≤ Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hcap : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) T,
      actualCompensatedEnvelope n R r (surrogateCellFreeD R r) (surrogateB r) u ≤ C) :
    fourierHighIntegral P n ≤
      C * (((1 / 2 : ℝ) ^ (-2 : ℤ) - T ^ (-2 : ℤ)) / 2) +
        compensatedTailBound n T (compensatedSkewCapG r (surrogateB r)) :=
  hP.fourierHighIntegral_le_actual_compensated_cap hsupp hn hT_lo hT_hi hr
    (hP.add_surrogateEta_le_cellFreeD hsupp hr)
    (surrogateB_pos r).le
    ((antitone_surrogateB hr).trans hP.surrogateB_le_surrogateZeta)
    hcap

/-- Self-contained bounded-support finite-mesh `fourierHighIntegral` bound (`1 / 2 ≤ T ≤ π`)
bounding `actualCompensatedEnvelope n R r D Z u ≤ caps k` on each cell `(pts k, pts (k + 1)]`. -/
theorem StandardizedLaw.fourierHighIntegral_le_actual_compensated_mesh
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n K : ℕ} (hn : 2 ≤ n) {T r D Z : ℝ}
    {pts caps : ℕ → ℝ}
    (h0 : pts 0 = 1 / 2) (hK : pts K = T)
    (hmono : ∀ k < K, pts k ≤ pts (k + 1))
    (hT_hi : T ≤ Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hcap : ∀ k < K, ∀ u ∈ Set.Ioc (pts k) (pts (k + 1)),
      actualCompensatedEnvelope n R r D Z u ≤ caps k) :
    fourierHighIntegral P n ≤
      (∑ k ∈ Finset.range K,
          caps k * ((pts k ^ (-2 : ℤ) - pts (k + 1) ^ (-2 : ℤ)) / 2)) +
        compensatedTailBound n T (compensatedSkewCapG r Z) := by
  have hpts_ge : ∀ m ≤ K, (1 / 2 : ℝ) ≤ pts m := by
    intro m hm
    induction m with
    | zero => rw [h0]
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hm)).trans (hmono k (Nat.lt_of_succ_le hm))
  have hpts_le : ∀ m ≤ K, pts m ≤ T := by
    intro m hm
    have hstep : ∀ d, m + d ≤ K → pts m ≤ pts (m + d) := by
      intro d hd
      induction d with
      | zero => simp
      | succ j ih =>
        exact (ih (by omega)).trans (by simpa [Nat.add_assoc] using hmono (m + j) (by omega))
    have h := hstep (K - m) (by omega)
    rwa [Nat.add_sub_of_le hm, hK] at h
  refine hP.fourierHighIntegral_le_compensated_mesh (by omega) h0 hK hmono hr hZ0 hZ
    fun k hk u hu => ?_
  have hu_mem : u ∈ Set.Icc (0 : ℝ) Real.pi := by
    have hlo : (1 / 2 : ℝ) ≤ pts k := hpts_ge k (Nat.le_of_lt hk)
    have hhi : pts (k + 1) ≤ T := hpts_le (k + 1) hk
    exact ⟨by linarith [hu.1], (hu.2.trans hhi).trans hT_hi⟩
  exact (hP.norm_compensatedCharDiff_le_actualCompensatedEnvelope hsupp hn hu_mem hr hD hZ0 hZ).trans
    (hcap k hk u hu)

/-- **Combined Wave-1 LOW + Wave-2 compensated HIGH smooth-payoff remainder bound**
(`j:fourier:ledger` + `j:fourier:compensated`):
bounds `|fourierRemainderE P n H|` directly from any bound `I_low` on `fourierLowIntegral P n H`
and any compensated high-frequency split (`1 / 2 ≤ T`). -/
theorem StandardizedLaw.abs_fourierRemainderE_le_low_add_compensated
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (H : ℝ)
    {I_low I_mid T r Z : ℝ} (hT : (1 / 2 : ℝ) ≤ T)
    (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hlow : fourierLowIntegral P n H ≤ I_low)
    (hmid : (∫ u in Set.Ioc (1 / 2 : ℝ) T, ‖compensatedCharDiff P n u‖ / u ^ 3) ≤ I_mid) :
    |fourierRemainderE P n H| ≤
      (2 * Real.sqrt (n : ℝ) / Real.pi) *
        (I_low + I_mid + compensatedTailBound n T (compensatedSkewCapG r Z)) := by
  have hled := abs_fourierRemainderE_le_ledger hP hn H
  have hhigh := (hP.fourierHighIntegral_le_compensated_split hn hT hr hZ0 hZ).trans
    (add_le_add hmid le_rfl)
  exact hled.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- LOW-triple + Wave-2 compensated HIGH smooth-payoff remainder bound (`j:fourier:conclusion`
form), scaling `fourierLowIntegral P n H ≤ (L₀ + L_H |H|) / √n + L₂ / n` and
`fourierHighIntegral P n ≤ I_mid + compensatedTailBound n T G` by `√n`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_low_triple_add_compensated
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (H : ℝ)
    {L₀ L_H L₂ I_mid T r Z : ℝ} (hT : (1 / 2 : ℝ) ≤ T)
    (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hmid : (∫ u in Set.Ioc (1 / 2 : ℝ) T, ‖compensatedCharDiff P n u‖ / u ^ 3) ≤ I_mid) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (L₀ + Real.sqrt (n : ℝ) * (I_mid + compensatedTailBound n T (compensatedSkewCapG r Z)) +
          L₂ / Real.sqrt (n : ℝ) + L_H * |H|) := by
  refine hP.abs_fourierRemainderE_le_of_low_high hn H hlow ?_
  have hhigh := (hP.fourierHighIntegral_le_compensated_split hn hT hr hZ0 hZ).trans
    (add_le_add hmid le_rfl)
  exact mul_le_mul_of_nonneg_left hhigh (Real.sqrt_nonneg _)

/-- **End-to-end fixed-`n` (`2 ≤ n`) Wave-1 finite LOW + Wave-2 compensated HIGH bound**
for a bounded-support `StandardizedLaw P` (`|X| ≤ R` a.e., `1 / 2 ≤ T ≤ π`). -/
theorem StandardizedLaw.abs_fourierRemainderE_le_finite_low_add_compensated_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z_low M M₆ g r D Z C T : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z_low)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hT_lo : (1 / 2 : ℝ) ≤ T) (hT_hi : T ≤ Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hcap : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) T, actualCompensatedEnvelope n R r D Z u ≤ C) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (finiteLowL0 n Z_low A g +
          Real.sqrt (n : ℝ) *
            (C * (((1 / 2 : ℝ) ^ (-2 : ℤ) - T ^ (-2 : ℤ)) / 2) +
              compensatedTailBound n T (compensatedSkewCapG r Z)) +
          finiteLowL2 n A Z_low M M₆ g / Real.sqrt (n : ℝ) +
          finiteLowLH n A g * |H|) := by
  refine hP.abs_fourierRemainderE_le_of_low_high (by omega) H
    (hP.fourierLowIntegral_le_finite_triple_of_ae_abs_le hsupp hn H ha hz hM hM6 hg hg_hi) ?_
  exact mul_le_mul_of_nonneg_left
    (hP.fourierHighIntegral_le_actual_compensated_cap hsupp hn hT_lo hT_hi hr hD hZ0 hZ hcap)
    (Real.sqrt_nonneg _)

/-- **End-to-end uniform-triangle LOW (`2 < N ≤ n`) + Wave-2 compensated HIGH bound**
for a bounded-support `StandardizedLaw P` (`|X| ≤ R` a.e., `1 / 2 ≤ T ≤ π`). -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_add_compensated_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z_low M M₆ g c₀ c₁ a₀ b₀ r D Z C T : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z_low)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    (hT_lo : (1 / 2 : ℝ) ≤ T) (hT_hi : T ≤ Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hcap : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) T, actualCompensatedEnvelope n R r D Z u ≤ C) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (triangleLowL0 c₀ c₁ Z_low A g +
          Real.sqrt (n : ℝ) *
            (C * (((1 / 2 : ℝ) ^ (-2 : ℤ) - T ^ (-2 : ℤ)) / 2) +
              compensatedTailBound n T (compensatedSkewCapG r Z)) +
          pairedLowL2 A Z_low M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) := by
  have hn2 : 2 ≤ n := by
    have hlt : (2 : ℕ) < n := by exact_mod_cast (hN2.trans_le hNn)
    omega
  refine hP.abs_fourierRemainderE_le_floor_two_div_pi (by linarith) hNn H
    (pairedLowL2_nonneg_of_M6 A Z_low ((sixthMoment_nonneg P).trans hM6) g ha₀_pos hb₀_pos)
    (hP.fourierLowIntegral_le_uniform_triangle_of_ae_abs_le hsupp hN2 hNn H ha hz hM hM6 hg hg_hi
      hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀) ?_
  exact mul_le_mul_of_nonneg_left
    (hP.fourierHighIntegral_le_actual_compensated_cap hsupp hn2 hT_lo hT_hi hr hD hZ0 hZ hcap)
    (Real.sqrt_nonneg _)

/-- **End-to-end uniform-paired LOW (`2 < N ≤ n`, `I_u = 251 / 200`) + Wave-2 compensated HIGH
bound** for a bounded-support `StandardizedLaw P` (`|X| ≤ R` a.e., `1 / 2 ≤ T ≤ π`). -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_cert_add_compensated_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z_low M M₆ g F_N J_u a₀ b₀ r D Z C T : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z_low)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    (hT_lo : (1 / 2 : ℝ) ≤ T) (hT_hi : T ≤ Real.pi)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D)
    (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hcap : ∀ u ∈ Set.Ioc (1 / 2 : ℝ) T, actualCompensatedEnvelope n R r D Z u ≤ C) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u (251 / 200) A Z_low g N +
          Real.sqrt (n : ℝ) *
            (C * (((1 / 2 : ℝ) ^ (-2 : ℤ) - T ^ (-2 : ℤ)) / 2) +
              compensatedTailBound n T (compensatedSkewCapG r Z)) +
          pairedLowL2 A Z_low M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z_low g N * |H|) := by
  have hn2 : 2 ≤ n := by
    have hlt : (2 : ℕ) < n := by exact_mod_cast (hN2.trans_le hNn)
    omega
  refine hP.abs_fourierRemainderE_le_floor_two_div_pi (by linarith) hNn H
    (pairedLowL2_nonneg_of_M6 A Z_low ((sixthMoment_nonneg P).trans hM6) g ha₀_pos hb₀_pos)
    (hP.fourierLowIntegral_le_uniform_paired_cert_of_ae_abs_le hsupp hN2 hNn H ha hz hM hM6
      hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀) ?_
  exact mul_le_mul_of_nonneg_left
    (hP.fourierHighIntegral_le_actual_compensated_cap hsupp hn2 hT_lo hT_hi hr hD hZ0 hZ hcap)
    (Real.sqrt_nonneg _)

end BerryEsseen
