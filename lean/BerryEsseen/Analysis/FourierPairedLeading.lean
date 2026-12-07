module

public import BerryEsseen.Analysis.FourierLowFrequency

/-!
# Paired Low-Frequency Leading Cancellation (`j:fourier:low-paired-leading`, `j:local:fourier:paired`)

This module proves the paired low-frequency oscillatory cancellation bound from
`sections/fourier.tex` (eq. 2066–2069) and assembles the uniform paired LOW transfer
triple (`sections/acquisition.tex`, eq. 883–890; `main.tex`, eq. 4075–4083):

1. **Scaled paired cancellation integral (`x = √b t`):**
   for `b > 0` and `(z, c) ∈ ℝ²`,
   `∫_{t ∈ (0, ∞)} e^{-(b/2) t^2} |z t^2 - c b t^4| dt = pairedCancelNorm z c / b^(3/2)`,
   bounding the `(0, 1/2]` integral from above.

2. **Paired leading oscillatory bound (`j:fourier:low-paired-leading`, eq. 2066–2069):**
   retaining `a t (b γ t^3 / 6) - z t^2` together inside `|·|` at `H = 0` with
   `c = pairedCancelCoeffC P = a γ / 6`, bounding the remaining sine and cosine Taylor
   remainders via `|sin v - v| ≤ |v|^3 / 6`, `|cos v - 1| ≤ v^2 / 2`, and evaluating
   the half-line Gaussian moments `x^{10} -> 945 I`, `x^8 -> 105 I`, `x^6 -> 15 I`,
   `x^2 -> I` (`I = √(π / 2)`) yields `lowLeadingOscillatoryQ_le_paired`.

3. **Uniform paired LOW bound (`j:local:fourier:paired`):**
   combining `fourierLowIntegral_le_common_of_taylor`, `lowLeadingOscillatoryQ_le_paired`,
   `div_sub_one_rpow_three_halves_anti`, `pairedLow_floor_mono`, `certFourierConstSqrtPi2_upper`,
   and `StandardizedLaw.pairedCancelNorm_le_rect_corners` gives the uniform bound
   `fourierLowIntegral P n H ≤ (pairedLowL0 + pairedLowLH |H|) / √n + pairedLowL2 / n`
   keeping each admissible LOW triple intact across `n ≥ N > 2`.

4. **Unconditional actual-law paired LOW bounds (`StandardizedLaw`):**
   discharges `htaylor` and `htele` directly via `CharacteristicTaylor` (`exists_charTaylorRem6_on_Icc`
   and `norm_marginalCharFun_pow_sub_on_Icc`) for `StandardizedLaw P`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Real

namespace BerryEsseen

/-! ## 1. Scaled paired cancellation norm on `(0, ∞)` and `(0, 1/2]` -/

/-- Integrability of `t ↦ e^{-(b/2) t^2} |z t^2 - c b t^4|` on `(0, 1/2]`. -/
theorem integrableOn_scaledPairedCancelIntegrand_Ioc (z c b : ℝ) :
    IntegrableOn
      (fun t : ℝ => Real.exp (-(b / 2) * t ^ 2) * |z * t ^ 2 - c * b * t ^ 4|)
      (Set.Ioc (0 : ℝ) (1 / 2)) :=
  integrableOn_Ioc_of_continuous (by fun_prop) (by norm_num)

/-- Integrability of `t ↦ e^{-(b/2) t^2} |z t^2 - c b t^4|` on `(0, ∞)` for `b > 0`. -/
theorem integrableOn_scaledPairedCancelIntegrand_Ioi (z c : ℝ) {b : ℝ} (hb : 0 < b) :
    IntegrableOn
      (fun t : ℝ => Real.exp (-(b / 2) * t ^ 2) * |z * t ^ 2 - c * b * t ^ 4|)
      (Set.Ioi (0 : ℝ)) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have h2 := (integrableOn_pow_mul_exp_neg_mul_sq 2 hb2).const_mul |z|
  have h4 := (integrableOn_pow_mul_exp_neg_mul_sq 4 hb2).const_mul (|c| * b)
  refine (h2.add h4).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : 0 ≤ t := ht.le
  have hexp : 0 ≤ Real.exp (-(b / 2) * t ^ 2) := (Real.exp_pos _).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hexp, abs_abs]
  have htri : |z * t ^ 2 - c * b * t ^ 4| ≤ |z| * t ^ 2 + |c| * b * t ^ 4 := by
    calc
      |z * t ^ 2 - c * b * t ^ 4| = |z * t ^ 2 + -(c * b * t ^ 4)| := by ring_nf
      _ ≤ |z * t ^ 2| + |-(c * b * t ^ 4)| := abs_add_le _ _
      _ = |z| * t ^ 2 + |c| * b * t ^ 4 := by
          rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t),
            abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg (pow_nonneg ht0 4)]
  have hmul := mul_le_mul_of_nonneg_left htri hexp
  simp only [Pi.add_apply]
  linarith

/-- Exact change of variables `x = √b t` (`b > 0`):
`∫_0^∞ e^{-(b/2) t^2} |z t^2 - c b t^4| dt = pairedCancelNorm z c / b^(3/2)`. -/
theorem integral_Ioi_zero_scaledPairedCancelIntegrand (z c : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (-(b / 2) * t ^ 2) * |z * t ^ 2 - c * b * t ^ 4|) =
      pairedCancelNorm z c / b ^ ((3 : ℝ) / 2) := by
  set s := Real.sqrt b
  have hs : 0 < s := Real.sqrt_pos.mpr hb
  have hs_sq : s ^ 2 = b := Real.sq_sqrt hb.le
  let G : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * |z * x ^ 2 - c * x ^ 4|
  have hcomp := integral_comp_mul_left_Ioi G 0 hs
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hlhs :
      (∫ t in Set.Ioi (0 : ℝ), G (s * t)) =
        b * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(b / 2) * t ^ 2) * |z * t ^ 2 - c * b * t ^ 4| := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp [G]
    have hexp : -((s * t) ^ 2 / 2) = -(b / 2) * t ^ 2 := by
      rw [mul_pow, hs_sq]
      ring
    have hpoly : z * (s * t) ^ 2 - c * (s * t) ^ 4 = b * (z * t ^ 2 - c * b * t ^ 4) := by
      have hs4 : s ^ 4 = b ^ 2 := by
        calc
          s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = b ^ 2 := by rw [hs_sq]
      calc
        z * (s * t) ^ 2 - c * (s * t) ^ 4 = z * (s ^ 2 * t ^ 2) - c * (s ^ 4 * t ^ 4) := by ring
        _ = z * (b * t ^ 2) - c * (b ^ 2 * t ^ 4) := by rw [hs_sq, hs4]
        _ = b * (z * t ^ 2 - c * b * t ^ 4) := by ring
    rw [hexp, hpoly, abs_mul, abs_of_pos hb]
    ring
  rw [hlhs] at hcomp
  have hb32 : b ^ ((3 : ℝ) / 2) = b * s := rpow_three_halves_eq_mul_sqrt_low hb.le
  rw [hb32]
  have hbs_ne : b * s ≠ 0 := mul_ne_zero hb.ne' hs.ne'
  rw [eq_div_iff hbs_ne]
  calc
    (∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-(b / 2) * t ^ 2) * |z * t ^ 2 - c * b * t ^ 4|) * (b * s) =
        s * (b * ∫ t in Set.Ioi (0 : ℝ),
          Real.exp (-(b / 2) * t ^ 2) * |z * t ^ 2 - c * b * t ^ 4|) := by ring
    _ = s * (s⁻¹ * ∫ x in Set.Ioi (0 : ℝ), G x) := by rw [hcomp]
    _ = pairedCancelNorm z c := mul_inv_cancel_left₀ hs.ne' (pairedCancelNorm z c)

/-- Extending the `(0, 1/2]` scaled paired cancellation integral to `(0, ∞)` (`b > 0`). -/
theorem integral_Ioc_scaledPairedCancelIntegrand_le (z c : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
        Real.exp (-(b / 2) * t ^ 2) * |z * t ^ 2 - c * b * t ^ 4|) ≤
      pairedCancelNorm z c / b ^ ((3 : ℝ) / 2) := by
  rw [← integral_Ioi_zero_scaledPairedCancelIntegrand z c hb]
  refine setIntegral_mono_set (integrableOn_scaledPairedCancelIntegrand_Ioi z c hb) ?_
    Set.Ioc_subset_Ioi_self.eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  exact mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

/-! ## 2. Paired leading oscillatory estimate (`j:fourier:low-paired-leading`, eq. 2066–2069) -/

/-- Pointwise paired decomposition on `[0, ∞)` (`1 ≤ n`): keeping `z t^2 - c b t^4` intact
(`b = n - 1`, `c = pairedCancelCoeffC P = a γ / 6`) and bounding the remaining sine and cosine
Taylor remainders. -/
theorem abs_lowLeadingOscillatory_le_paired
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 ≤ n) (H : ℝ)
    {A Z g t : ℝ} (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hg : |thirdSignedMoment P| ≤ g) (ht : 0 ≤ t) :
    let b := (n : ℝ) - 1
    |fourierCoeffA P * t * Real.sin (H * t + b * thirdSignedMoment P * t ^ 3 / 6) -
        fourierCoeffZ P * t ^ 2 * Real.cos (H * t + b * thirdSignedMoment P * t ^ 3 / 6)| ≤
      |fourierCoeffZ P * t ^ 2 - pairedCancelCoeffC P * b * t ^ 4| +
        (A * b ^ 3 * g ^ 3 / 1296) * t ^ 10 +
        (Z * b ^ 2 * g ^ 2 / 72) * t ^ 8 +
        (|H| * A) * t ^ 2 +
        (|H| * Z * b * g / 6) * t ^ 6 := by
  dsimp only
  set a := fourierCoeffA P
  set z := fourierCoeffZ P
  set γ := thirdSignedMoment P
  set c := pairedCancelCoeffC P
  set b := (n : ℝ) - 1
  set v := b * γ * t ^ 3 / 6
  have hb0 : 0 ≤ b := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [b]; linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hv_le : |v| ≤ b * g * t ^ 3 / 6 := by
    dsimp [v]
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hb0,
      abs_of_nonneg (pow_nonneg ht 3), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    gcongr
  have hv3 : |v| ^ 3 ≤ (b * g * t ^ 3 / 6) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg v) hv_le 3
  have hv2 : v ^ 2 ≤ (b * g * t ^ 3 / 6) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg v) hv_le 2
  have hrot_id :
      a * t * Real.sin (H * t + v) - z * t ^ 2 * Real.cos (H * t + v) =
        Real.cos (H * t) * (a * t * Real.sin v - z * t ^ 2 * Real.cos v) +
          Real.sin (H * t) * (a * t * Real.cos v + z * t ^ 2 * Real.sin v) := by
    rw [Real.sin_add, Real.cos_add]
    ring
  have hrot_le :
      |a * t * Real.sin (H * t + v) - z * t ^ 2 * Real.cos (H * t + v)| ≤
        |a * t * Real.sin v - z * t ^ 2 * Real.cos v| +
          (|H| * t) * |a * t * Real.cos v + z * t ^ 2 * Real.sin v| := by
    rw [hrot_id]
    have h1 := abs_add_le
      (Real.cos (H * t) * (a * t * Real.sin v - z * t ^ 2 * Real.cos v))
      (Real.sin (H * t) * (a * t * Real.cos v + z * t ^ 2 * Real.sin v))
    rw [abs_mul, abs_mul] at h1
    have hc1 :
        |Real.cos (H * t)| * |a * t * Real.sin v - z * t ^ 2 * Real.cos v| ≤
          1 * |a * t * Real.sin v - z * t ^ 2 * Real.cos v| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    have hs1 :
        |Real.sin (H * t)| * |a * t * Real.cos v + z * t ^ 2 * Real.sin v| ≤
          (|H| * t) * |a * t * Real.cos v + z * t ^ 2 * Real.sin v| := by
      have hs : |Real.sin (H * t)| ≤ |H| * t := by
        calc
          |Real.sin (H * t)| ≤ |H * t| := Real.abs_sin_le_abs
          _ = |H| * t := by rw [abs_mul, abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    linarith
  have him_id :
      a * t * Real.sin v - z * t ^ 2 * Real.cos v =
        -(z * t ^ 2 - c * b * t ^ 4) + a * t * (Real.sin v - v) +
          -(z * t ^ 2 * (Real.cos v - 1)) := by
    dsimp [c, pairedCancelCoeffC, a, γ, v]
    ring
  have him_le :
      |a * t * Real.sin v - z * t ^ 2 * Real.cos v| ≤
        |z * t ^ 2 - c * b * t ^ 4| +
          (A * b ^ 3 * g ^ 3 / 1296) * t ^ 10 +
          (Z * b ^ 2 * g ^ 2 / 72) * t ^ 8 := by
    rw [him_id]
    have htri1 := abs_add_le
      (-(z * t ^ 2 - c * b * t ^ 4) + a * t * (Real.sin v - v))
      (-(z * t ^ 2 * (Real.cos v - 1)))
    have htri2 := abs_add_le (-(z * t ^ 2 - c * b * t ^ 4)) (a * t * (Real.sin v - v))
    rw [abs_neg] at htri1 htri2
    have hsin_rem :
        |a * t * (Real.sin v - v)| ≤ (A * b ^ 3 * g ^ 3 / 1296) * t ^ 10 := by
      rw [abs_mul, abs_mul, abs_of_nonneg ht]
      calc
        |a| * t * |Real.sin v - v| ≤ A * t * (|v| ^ 3 / 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha ht)
            (abs_sin_sub_id_le_cube_div_six v) (abs_nonneg _) (by positivity)
        _ ≤ A * t * ((b * g * t ^ 3 / 6) ^ 3 / 6) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
        _ = (A * b ^ 3 * g ^ 3 / 1296) * t ^ 10 := by ring
    have hcos_rem :
        |z * t ^ 2 * (Real.cos v - 1)| ≤ (Z * b ^ 2 * g ^ 2 / 72) * t ^ 8 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
      calc
        |z| * t ^ 2 * |Real.cos v - 1| ≤ Z * t ^ 2 * (v ^ 2 / 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hz (sq_nonneg t))
            (abs_cos_sub_one_le_sq_div_two v) (abs_nonneg _) (by positivity)
        _ ≤ Z * t ^ 2 * ((b * g * t ^ 3 / 6) ^ 2 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
        _ = (Z * b ^ 2 * g ^ 2 / 72) * t ^ 8 := by ring
    linarith
  have hre_le :
      (|H| * t) * |a * t * Real.cos v + z * t ^ 2 * Real.sin v| ≤
        (|H| * A) * t ^ 2 + (|H| * Z * b * g / 6) * t ^ 6 := by
    have hinner :
        |a * t * Real.cos v + z * t ^ 2 * Real.sin v| ≤
          A * t + (Z * b * g / 6) * t ^ 5 := by
      have htri := abs_add_le (a * t * Real.cos v) (z * t ^ 2 * Real.sin v)
      have ht1 : |a * t * Real.cos v| ≤ A * t := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht]
        calc
          |a| * t * |Real.cos v| ≤ A * t * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right ha ht) (Real.abs_cos_le_one v)
              (abs_nonneg _) (by positivity)
          _ = A * t := by ring
      have ht2 : |z * t ^ 2 * Real.sin v| ≤ (Z * b * g / 6) * t ^ 5 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
        calc
          |z| * t ^ 2 * |Real.sin v| ≤ Z * t ^ 2 * |v| :=
            mul_le_mul (mul_le_mul_of_nonneg_right hz (sq_nonneg t))
              Real.abs_sin_le_abs (abs_nonneg _) (by positivity)
          _ ≤ Z * t ^ 2 * (b * g * t ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left hv_le (by positivity)
          _ = (Z * b * g / 6) * t ^ 5 := by ring
      linarith
    calc
      (|H| * t) * |a * t * Real.cos v + z * t ^ 2 * Real.sin v| ≤
          (|H| * t) * (A * t + (Z * b * g / 6) * t ^ 5) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = (|H| * A) * t ^ 2 + (|H| * Z * b * g / 6) * t ^ 6 := by ring
  linarith

/-- **Paired leading low-frequency bound (`j:fourier:low-paired-leading`, `sections/fourier.tex`,
eq. 2066–2069):**
for `1 < n` (in particular `2 < n`), `b = n - 1`, `I = √(π / 2)`, `|fourierCoeffA P| ≤ A`,
`|fourierCoeffZ P| ≤ Z`, and `|thirdSignedMoment P| ≤ g`,
`lowLeadingOscillatoryQ P n H` is bounded by the joint cancellation norm `J(z, c)` plus
the explicit `1 / b^(5/2)` and `|H| / b^(3/2)` Gaussian moment terms. -/
theorem lowLeadingOscillatoryQ_le_paired
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 < n) (H : ℝ)
    {A Z g : ℝ} (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hg : |thirdSignedMoment P| ≤ g) :
    let b := (n : ℝ) - 1
    let I := Real.sqrt (Real.pi / 2)
    lowLeadingOscillatoryQ P n H ≤
      (n : ℝ) / b ^ ((3 : ℝ) / 2) *
          pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) +
        (n : ℝ) * I / b ^ ((5 : ℝ) / 2) *
          (35 * A * g ^ 3 / 48 + 35 * Z * g ^ 2 / 24) +
        (n : ℝ) * I * |H| / b ^ ((3 : ℝ) / 2) *
          (A + 5 * Z * g / (2 * b)) := by
  dsimp only
  have hn1 : 1 ≤ n := le_of_lt hn
  set b := (n : ℝ) - 1
  set I := Real.sqrt (Real.pi / 2)
  set z := fourierCoeffZ P
  set c := pairedCancelCoeffC P
  have hb : 0 < b := by
    have hgt : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    dsimp [b]; linarith
  have hb2 : 0 < b / 2 := half_pos hb
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have hsb_sq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have h2b2 : 2 * (b / 2) = b := by ring
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  -- Step 1: Integrate the pointwise bound on `(0, 1/2]`.
  let g₁ : ℝ → ℝ := fun t => Real.exp (-(b / 2) * t ^ 2) * |z * t ^ 2 - c * b * t ^ 4|
  let g₂ : ℝ → ℝ := fun t =>
    (A * b ^ 3 * g ^ 3 / 1296) * (t ^ 10 * Real.exp (-(b / 2) * t ^ 2))
  let g₃ : ℝ → ℝ := fun t =>
    (Z * b ^ 2 * g ^ 2 / 72) * (t ^ 8 * Real.exp (-(b / 2) * t ^ 2))
  let g₄ : ℝ → ℝ := fun t =>
    (|H| * A) * (t ^ 2 * Real.exp (-(b / 2) * t ^ 2))
  let g₅ : ℝ → ℝ := fun t =>
    (|H| * Z * b * g / 6) * (t ^ 6 * Real.exp (-(b / 2) * t ^ 2))
  have hi_lhs := integrableOn_lowLeadingOscillatoryIntegrand P n H
  have hi_1 : IntegrableOn g₁ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    integrableOn_scaledPairedCancelIntegrand_Ioc z c b
  have hi_2 : IntegrableOn g₂ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowGaussianMoment 10 (b / 2)).const_mul (A * b ^ 3 * g ^ 3 / 1296)
  have hi_3 : IntegrableOn g₃ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowGaussianMoment 8 (b / 2)).const_mul (Z * b ^ 2 * g ^ 2 / 72)
  have hi_4 : IntegrableOn g₄ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowGaussianMoment 2 (b / 2)).const_mul (|H| * A)
  have hi_5 : IntegrableOn g₅ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowGaussianMoment 6 (b / 2)).const_mul (|H| * Z * b * g / 6)
  have hi_12 : IntegrableOn (fun t => g₁ t + g₂ t) (Set.Ioc (0 : ℝ) (1 / 2)) := hi_1.add hi_2
  have hi_123 : IntegrableOn (fun t => g₁ t + g₂ t + g₃ t) (Set.Ioc (0 : ℝ) (1 / 2)) :=
    hi_12.add hi_3
  have hi_1234 : IntegrableOn (fun t => g₁ t + g₂ t + g₃ t + g₄ t) (Set.Ioc (0 : ℝ) (1 / 2)) :=
    hi_123.add hi_4
  have hi_rhs :
      IntegrableOn (fun t => g₁ t + g₂ t + g₃ t + g₄ t + g₅ t) (Set.Ioc (0 : ℝ) (1 / 2)) :=
    hi_1234.add hi_5
  have hint_Ioc :
      (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (-(b / 2) * t ^ 2) *
            |fourierCoeffA P * t * Real.sin (H * t + b * thirdSignedMoment P * t ^ 3 / 6) -
              fourierCoeffZ P * t ^ 2 *
                Real.cos (H * t + b * thirdSignedMoment P * t ^ 3 / 6)|) ≤
        (∫ t in Set.Ioc (0 : ℝ) (1 / 2), g₁ t) +
          (A * b ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 10 (b / 2) +
          (Z * b ^ 2 * g ^ 2 / 72) * lowGaussianMoment 8 (b / 2) +
          (|H| * A) * lowGaussianMoment 2 (b / 2) +
          (|H| * Z * b * g / 6) * lowGaussianMoment 6 (b / 2) := by
    calc
      (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (-(b / 2) * t ^ 2) *
            |fourierCoeffA P * t * Real.sin (H * t + b * thirdSignedMoment P * t ^ 3 / 6) -
              fourierCoeffZ P * t ^ 2 *
                Real.cos (H * t + b * thirdSignedMoment P * t ^ 3 / 6)|) ≤
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2), (g₁ t + g₂ t + g₃ t + g₄ t + g₅ t) := by
        refine setIntegral_mono_on hi_lhs hi_rhs measurableSet_Ioc fun t ht => ?_
        have hpt := abs_lowLeadingOscillatory_le_paired P hn1 H ha hz hg ht.1.le
        dsimp only at hpt
        have hmul := mul_le_mul_of_nonneg_left hpt (Real.exp_pos (-(b / 2) * t ^ 2)).le
        dsimp [g₁, g₂, g₃, g₄, g₅, z, c, b] at hmul ⊢
        linarith
      _ = (∫ t in Set.Ioc (0 : ℝ) (1 / 2), g₁ t) +
            (A * b ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 10 (b / 2) +
            (Z * b ^ 2 * g ^ 2 / 72) * lowGaussianMoment 8 (b / 2) +
            (|H| * A) * lowGaussianMoment 2 (b / 2) +
            (|H| * Z * b * g / 6) * lowGaussianMoment 6 (b / 2) := by
        rw [integral_add hi_1234 hi_5, integral_add hi_123 hi_4,
          integral_add hi_12 hi_3, integral_add hi_1 hi_2]
        dsimp [g₂, g₃, g₄, g₅]
        rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
        rfl
  -- Step 2: Extend each `(0, 1/2]` integral to `(0, ∞)` and evaluate Gaussian moments.
  have hb_1 : (∫ t in Set.Ioc (0 : ℝ) (1 / 2), g₁ t) ≤
      pairedCancelNorm z c / b ^ ((3 : ℝ) / 2) :=
    integral_Ioc_scaledPairedCancelIntegrand_le z c hb
  have hb_10 :
      (A * b ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 10 (b / 2) ≤
        (I / b ^ ((5 : ℝ) / 2)) * (35 * A * g ^ 3 / 48) := by
    have hm10 := lowGaussianMoment_le_halfLine 10 hb2
    rw [integral_Ioi_zero_pow10_mul_exp, h2b2] at hm10
    have hpow11 : Real.sqrt b ^ 11 = b ^ 5 * Real.sqrt b := by
      calc
        Real.sqrt b ^ 11 = (Real.sqrt b ^ 2) ^ 5 * Real.sqrt b := by ring
        _ = b ^ 5 * Real.sqrt b := by rw [hsb_sq]
    rw [hpow11] at hm10
    calc
      (A * b ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 10 (b / 2) ≤
          (A * b ^ 3 * g ^ 3 / 1296) * ((945 * I) / (b ^ 5 * Real.sqrt b)) :=
        mul_le_mul_of_nonneg_left hm10 (by positivity)
      _ = (I / b ^ ((5 : ℝ) / 2)) * (35 * A * g ^ 3 / 48) := by
        rw [rpow_five_halves_eq_sq_mul_sqrt_low hb.le]
        field_simp [hb.ne', hsb.ne']
        ring
  have hb_8 :
      (Z * b ^ 2 * g ^ 2 / 72) * lowGaussianMoment 8 (b / 2) ≤
        (I / b ^ ((5 : ℝ) / 2)) * (35 * Z * g ^ 2 / 24) := by
    have hm8 := lowGaussianMoment_le_halfLine 8 hb2
    rw [integral_Ioi_zero_pow8_mul_exp, h2b2] at hm8
    have hpow9 : Real.sqrt b ^ 9 = b ^ 4 * Real.sqrt b := by
      calc
        Real.sqrt b ^ 9 = (Real.sqrt b ^ 2) ^ 4 * Real.sqrt b := by ring
        _ = b ^ 4 * Real.sqrt b := by rw [hsb_sq]
    rw [hpow9] at hm8
    calc
      (Z * b ^ 2 * g ^ 2 / 72) * lowGaussianMoment 8 (b / 2) ≤
          (Z * b ^ 2 * g ^ 2 / 72) * ((105 * I) / (b ^ 4 * Real.sqrt b)) :=
        mul_le_mul_of_nonneg_left hm8 (by positivity)
      _ = (I / b ^ ((5 : ℝ) / 2)) * (35 * Z * g ^ 2 / 24) := by
        rw [rpow_five_halves_eq_sq_mul_sqrt_low hb.le]
        field_simp [hb.ne', hsb.ne']
        ring
  have hb_2 :
      (|H| * A) * lowGaussianMoment 2 (b / 2) ≤
        (I * |H| / b ^ ((3 : ℝ) / 2)) * A := by
    have hm2 := lowGaussianMoment_two_le hb2
    rw [h2b2] at hm2
    calc
      (|H| * A) * lowGaussianMoment 2 (b / 2) ≤
          (|H| * A) * (I / b ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hm2 (by positivity)
      _ = (I * |H| / b ^ ((3 : ℝ) / 2)) * A := by ring
  have hb_6 :
      (|H| * Z * b * g / 6) * lowGaussianMoment 6 (b / 2) ≤
        (I * |H| / b ^ ((3 : ℝ) / 2)) * (5 * Z * g / (2 * b)) := by
    have hm6 := lowGaussianMoment_six_le hb2
    rw [h2b2] at hm6
    calc
      (|H| * Z * b * g / 6) * lowGaussianMoment 6 (b / 2) ≤
          (|H| * Z * b * g / 6) * (15 * I / b ^ ((7 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hm6 (by positivity)
      _ = (I * |H| / b ^ ((3 : ℝ) / 2)) * (5 * Z * g / (2 * b)) := by
        rw [rpow_seven_halves_eq_cube_mul_sqrt hb.le,
          rpow_three_halves_eq_mul_sqrt_low hb.le]
        field_simp [hb.ne', hsb.ne']
        ring
  have hsum_inner :
      (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (-(b / 2) * t ^ 2) *
            |fourierCoeffA P * t * Real.sin (H * t + b * thirdSignedMoment P * t ^ 3 / 6) -
              fourierCoeffZ P * t ^ 2 *
                Real.cos (H * t + b * thirdSignedMoment P * t ^ 3 / 6)|) ≤
        pairedCancelNorm z c / b ^ ((3 : ℝ) / 2) +
          (I / b ^ ((5 : ℝ) / 2)) * (35 * A * g ^ 3 / 48 + 35 * Z * g ^ 2 / 24) +
          (I * |H| / b ^ ((3 : ℝ) / 2)) * (A + 5 * Z * g / (2 * b)) := by
    have hstep := hint_Ioc.trans
      (add_le_add (add_le_add (add_le_add (add_le_add hb_1 hb_10) hb_8) hb_2) hb_6)
    refine hstep.trans_eq ?_
    ring
  unfold lowLeadingOscillatoryQ
  calc
    (n : ℝ) *
        (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) *
            |fourierCoeffA P * t *
                Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
              fourierCoeffZ P * t ^ 2 *
                Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|) ≤
      (n : ℝ) *
        (pairedCancelNorm z c / b ^ ((3 : ℝ) / 2) +
          (I / b ^ ((5 : ℝ) / 2)) * (35 * A * g ^ 3 / 48 + 35 * Z * g ^ 2 / 24) +
          (I * |H| / b ^ ((3 : ℝ) / 2)) * (A + 5 * Z * g / (2 * b))) :=
      mul_le_mul_of_nonneg_left hsum_inner (Nat.cast_nonneg n)
    _ = (n : ℝ) / b ^ ((3 : ℝ) / 2) * pairedCancelNorm z c +
          (n : ℝ) * I / b ^ ((5 : ℝ) / 2) * (35 * A * g ^ 3 / 48 + 35 * Z * g ^ 2 / 24) +
          (n : ℝ) * I * |H| / b ^ ((3 : ℝ) / 2) * (A + 5 * Z * g / (2 * b)) := by
      ring

/-! ## 3. Uniform paired LOW bound (`j:local:fourier:paired`) and rectangle corollary -/

/-- Nonnegativity of `pairedLowL0` when `N > 1` and all envelope parameters are nonnegative. -/
theorem pairedLowL0_nonneg {F_N J_u I_u aStar Z g N : ℝ}
    (hN1 : 1 < N) (hF : 0 ≤ F_N) (hJ : 0 ≤ J_u) (hI : 0 ≤ I_u)
    (ha : 0 ≤ aStar) (hZ : 0 ≤ Z) (hg : 0 ≤ g) :
    0 ≤ pairedLowL0 F_N J_u I_u aStar Z g N := by
  have hN_sub : 0 < N - 1 := by linarith
  unfold pairedLowL0
  positivity

/-- Nonnegativity of `pairedLowLH` when `N > 1` and all envelope parameters are nonnegative. -/
theorem pairedLowLH_nonneg {F_N I_u aStar Z g N : ℝ}
    (hN1 : 1 < N) (hF : 0 ≤ F_N) (hI : 0 ≤ I_u)
    (ha : 0 ≤ aStar) (hZ : 0 ≤ Z) (hg : 0 ≤ g) :
    0 ≤ pairedLowLH F_N I_u aStar Z g N := by
  have hN_sub : 0 < N - 1 := by linarith
  unfold pairedLowLH
  positivity

/-- **Uniform paired LOW transfer bound (`j:local:fourier:paired`, `sections/acquisition.tex`,
eq. 883–890; `main.tex`, eq. 4075–4083):**
combining `fourierLowIntegral_le_common_of_taylor` (`j:fourier:low-common`),
`lowLeadingOscillatoryQ_le_paired` (`j:fourier:low-paired-leading`),
`div_sub_one_rpow_three_halves_anti`, and `pairedLow_floor_mono`, for every `n ≥ N > 2`,
`fourierLowIntegral P n H` is bounded by the intact paired LOW triple
`(pairedLowL0 F_N J_u I_u A Z g N, pairedLowLH F_N I_u A Z g N, pairedLowL2 A Z M₆ g a₀ b₀)`. -/
theorem fourierLowIntegral_le_uniform_paired_of_taylor
    (P : ProbabilityMeasure ℝ) {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hg : |thirdSignedMoment P| ≤ g)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    (htaylor : ∃ r₆ : ℝ → ℂ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      marginalCharFun P t - cubicGaussianCharFun P t =
        -(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 -
          Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5 + r₆ t ∧
        ‖r₆ t‖ ≤ pairedLowE M₆ g * t ^ 6)
    (htele : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      ‖marginalCharFun P t ^ n - cubicGaussianCharFun P t ^ n -
          (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
            cubicGaussianCharFun P t ^ (n - 1)‖ ≤
        (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 * t ^ 8 *
          Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2)) :
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u I_u A Z g N + pairedLowLH F_N I_u A Z g N * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) := by
  have hn_gt2 : 2 < (n : ℝ) := hN2.trans_le hNn
  have hn_gt1 : 1 < n := by
    have hlt : (2 : ℕ) < n := by exact_mod_cast hn_gt2
    omega
  have hn1_nat : 1 ≤ n := le_of_lt hn_gt1
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set b := (n : ℝ) - 1
  have hb_pos : 0 < b := by dsimp [b]; linarith
  have hsb_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hE0 : 0 ≤ pairedLowE M₆ g := by
    obtain ⟨r₆, hr₆⟩ := htaylor
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have hnorm := (norm_nonneg (r₆ (1 / 2))).trans (hr₆ (1 / 2) hhalf).2
    nlinarith
  set F_n := ((n : ℝ) / b) ^ ((3 : ℝ) / 2)
  set J_act := pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P)
  set I_act := Real.sqrt (Real.pi / 2)
  have hFn_nn : 0 ≤ F_n := Real.rpow_nonneg (div_nonneg hn_pos.le hb_pos.le) _
  have hFn_le_FN : F_n ≤ F_N :=
    (div_sub_one_rpow_three_halves_anti (by linarith : 1 < N) hNn).trans hF_N
  have hFn_eq : F_n = ((n : ℝ) * Real.sqrt (n : ℝ)) / (b * Real.sqrt b) := by
    dsimp [F_n]
    rw [Real.div_rpow hn_pos.le hb_pos.le,
      rpow_three_halves_eq_mul_sqrt_low hn_pos.le,
      rpow_three_halves_eq_mul_sqrt_low hb_pos.le]
  -- Index-`n` paired identity before floor transfer.
  have hcommon := fourierLowIntegral_le_common_of_taylor P hn1_nat H hg htaylor htele
  have hpaired_Q := lowLeadingOscillatoryQ_le_paired P hn_gt1 H ha hz hg
  dsimp only at hpaired_Q
  have hedge6 := edgeworthLowCubic_le_uniform hn1_nat hg0
  have hedge4 := edgeworthLowSlope_le_uniform hn1_nat H g
  have htay2 := taylorLowRemainder_le_pairedLowL2 hN2 hNn A Z hE0 ha₀_pos ha₀ hb₀_pos hb₀
  have hlead_at_n :
      lowLeadingOscillatoryQ P n H +
          ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
          (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) ≤
        (pairedLowL0 F_n J_act I_act A Z g (n : ℝ) +
          pairedLowLH F_n I_act A Z g (n : ℝ) * |H|) / Real.sqrt (n : ℝ) := by
    refine (add_le_add (add_le_add hpaired_Q hedge6) hedge4).trans_eq ?_
    unfold pairedLowL0 pairedLowLH
    change (n : ℝ) / b ^ ((3 : ℝ) / 2) * J_act +
          (n : ℝ) * I_act / b ^ ((5 : ℝ) / 2) *
            (35 * A * g ^ 3 / 48 + 35 * Z * g ^ 2 / 24) +
          (n : ℝ) * I_act * |H| / b ^ ((3 : ℝ) / 2) * (A + 5 * Z * g / (2 * b)) +
        (251 * g ^ 3 / 17280) / Real.sqrt (n : ℝ) +
        ((251 * g ^ 2 / 4800) * |H|) / Real.sqrt (n : ℝ) =
      ((F_n * J_act + F_n * I_act / b * (35 * A * g ^ 3 / 48 + 35 * Z * g ^ 2 / 24) +
            251 * g ^ 3 / 17280) +
          (F_n * I_act * (A + 5 * Z * g / (2 * b)) + 251 * g ^ 2 / 4800) * |H|) /
        Real.sqrt (n : ℝ)
    rw [hFn_eq, rpow_three_halves_eq_mul_sqrt_low hb_pos.le,
      rpow_five_halves_eq_sq_mul_sqrt_low hb_pos.le]
    field_simp [hsqrt_pos.ne', hb_pos.ne', hsb_pos.ne']
    ring
  -- Floor monotonicity from `n` to `N` via `pairedLow_floor_mono`.
  obtain ⟨hL0_mono, hLH_mono, _⟩ :=
    pairedLow_floor_mono hN2 hNn hFn_nn hFn_le_FN
      (pairedCancelNorm_nonneg _ _) hJ_u (by positivity) hI_u
      hA0 le_rfl hZ0 le_rfl (le_refl (0 : ℝ)) (le_refl (0 : ℝ)) hg0
      ha₀_pos le_rfl hb₀_pos le_rfl
  have hnum_mono :
      (pairedLowL0 F_n J_act I_act A Z g (n : ℝ) +
          pairedLowLH F_n I_act A Z g (n : ℝ) * |H|) / Real.sqrt (n : ℝ) ≤
        (pairedLowL0 F_N J_u I_u A Z g N +
          pairedLowLH F_N I_u A Z g N * |H|) / Real.sqrt (n : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
    exact add_le_add hL0_mono (mul_le_mul_of_nonneg_right hLH_mono (abs_nonneg H))
  have hrearrange :
      fourierLowIntegral P n H ≤
        (lowLeadingOscillatoryQ P n H +
            ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
            (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2)) +
          ((n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 (((n : ℝ) - 1) / 2) +
            ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
              lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M) / 96)) := by
    linarith
  exact hrearrange.trans (add_le_add (hlead_at_n.trans hnum_mono) htay2)

/-- Specialization of `fourierLowIntegral_le_uniform_paired_of_taylor` with the certified
rational upper bound `I_u = 251 / 200` (`certFourierConstSqrtPi2_upper`). -/
theorem fourierLowIntegral_le_uniform_paired_of_taylor_cert
    (P : ProbabilityMeasure ℝ) {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hg : |thirdSignedMoment P| ≤ g)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    (htaylor : ∃ r₆ : ℝ → ℂ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      marginalCharFun P t - cubicGaussianCharFun P t =
        -(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 -
          Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5 + r₆ t ∧
        ‖r₆ t‖ ≤ pairedLowE M₆ g * t ^ 6)
    (htele : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      ‖marginalCharFun P t ^ n - cubicGaussianCharFun P t ^ n -
          (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
            cubicGaussianCharFun P t ^ (n - 1)‖ ≤
        (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 * t ^ 8 *
          Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2)) :
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u (251 / 200) A Z g N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) :=
  fourierLowIntegral_le_uniform_paired_of_taylor P hN2 hNn H ha hz hg hF_N hJ_u
    certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀ htaylor htele

/-- **End-to-end positive-rectangle uniform paired LOW bound on `StandardizedLaw P`**
(`j:local:fourier:paired` + `j:local:paired-rectangle` + `j:local:entry189:mills`):
instantiates `A = pairedRectAStar γ_l`, `Z = pairedRectZ R M E₅ g`, and
`M₆ = pairedRectM6 R M E₅ γ_l g` via `StandardizedLaw.paired_rectangle_exists_sign` and
bounds `pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P)` by the four rectangle
corners via `StandardizedLaw.pairedCancelNorm_le_rect_corners`. -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_paired_rect_of_taylor
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R M E₅ γ_l g F_N J_u I_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    (htaylor :
      |fourierCoeffA P| ≤ pairedRectAStar γ_l →
      |fourierCoeffZ P| ≤ pairedRectZ R M E₅ g →
      sixthMoment P ≤ pairedRectM6 R M E₅ γ_l g →
      ∃ r₆ : ℝ → ℂ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        marginalCharFun P t - cubicGaussianCharFun P t =
          -(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 -
            Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5 + r₆ t ∧
          ‖r₆ t‖ ≤ pairedLowE (pairedRectM6 R M E₅ γ_l g) g * t ^ 6)
    (htele :
      |fourierCoeffA P| ≤ pairedRectAStar γ_l →
      |fourierCoeffZ P| ≤ pairedRectZ R M E₅ g →
      sixthMoment P ≤ pairedRectM6 R M E₅ γ_l g →
      ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
        ‖marginalCharFun P t ^ n - cubicGaussianCharFun P t ^ n -
            (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
              cubicGaussianCharFun P t ^ (n - 1)‖ ≤
          (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) *
            pairedLowB (pairedRectAStar γ_l) (pairedRectZ R M E₅ g)
              (pairedRectM6 R M E₅ γ_l g) g ^ 2 *
            t ^ 8 * Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2)) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u I_u aStar Z g N + pairedLowLH F_N I_u aStar Z g N * |H|) /
          Real.sqrt (n : ℝ) +
        pairedLowL2 aStar Z M₆ g a₀ b₀ / (n : ℝ) := by
  dsimp only
  obtain ⟨_, ha, hz, hm6, _⟩ :=
    hP.paired_rectangle_exists_sign hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g
  have hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u :=
    (hP.pairedCancelNorm_le_rect_corners hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g).trans hJ_corners
  exact fourierLowIntegral_le_uniform_paired_of_taylor P hN2 hNn H ha hz hg hF_N hJ_u hI_u
    ha₀_pos ha₀ hb₀_pos hb₀ (htaylor ha hz hm6) (htele ha hz hm6)

/-! ## 4. Unconditional actual-law paired LOW bounds (`StandardizedLaw`) -/

/-- **Unconditional uniform paired LOW transfer bound (`j:local:fourier:paired`,
`sections/acquisition.tex`, eq. 883–890; `main.tex`, eq. 4075–4083)** for an actual
`StandardizedLaw P` with finite sixth moment across all `n ≥ N > 2`. -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_paired
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u I_u A Z g N + pairedLowLH F_N I_u A Z g N * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) := by
  have hn2 : 2 ≤ n := by
    have hlt : (2 : ℕ) < n := by exact_mod_cast (hN2.trans_le hNn)
    omega
  exact fourierLowIntegral_le_uniform_paired_of_taylor P hN2 hNn H ha hz hg
    hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀
    (hP.exists_charTaylorRem6_on_Icc hint6 hg hg_hi hM6)
    (hP.norm_marginalCharFun_pow_sub_on_Icc hint6 hn2 hM hg hg_hi hM6 ha hz)

/-- Bounded-support wrapper for `StandardizedLaw.fourierLowIntegral_le_uniform_paired`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_paired_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u I_u A Z g N + pairedLowLH F_N I_u A Z g N * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) :=
  hP.fourierLowIntegral_le_uniform_paired (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀

/-- Specialization of `StandardizedLaw.fourierLowIntegral_le_uniform_paired` with the certified
rational upper bound `I_u = 251 / 200` (`certFourierConstSqrtPi2_upper`). -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_paired_cert
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u (251 / 200) A Z g N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) :=
  hP.fourierLowIntegral_le_uniform_paired hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
    hF_N hJ_u certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀

/-- Bounded-support wrapper for `StandardizedLaw.fourierLowIntegral_le_uniform_paired_cert`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_paired_cert_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u (251 / 200) A Z g N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) :=
  hP.fourierLowIntegral_le_uniform_paired_cert (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀

/-- **Unconditional end-to-end positive-rectangle uniform paired LOW bound on `StandardizedLaw P`**
(`j:local:fourier:paired` + `j:local:paired-rectangle` + `j:local:entry189:mills`):
discharges sixth-moment integrability via `integrable_sixth_of_ae_abs_le hsupp`,
`g ≤ 37 / 20` via `g^2 < 2`, and both characteristic-function Taylor/telescoping premises
via `CharacteristicTaylor`. -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_paired_rect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R M E₅ γ_l g F_N J_u I_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u I_u aStar Z g N + pairedLowLH F_N I_u aStar Z g N * |H|) /
          Real.sqrt (n : ℝ) +
        pairedLowL2 aStar Z M₆ g a₀ b₀ / (n : ℝ) := by
  have hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ) :=
    integrable_sixth_of_ae_abs_le hsupp
  have hg_hi : g ≤ 37 / 20 := by
    have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
    nlinarith
  have hn2 : 2 ≤ n := by
    have hlt : (2 : ℕ) < n := by exact_mod_cast (hN2.trans_le hNn)
    omega
  exact hP.fourierLowIntegral_le_uniform_paired_rect_of_taylor
    hN2 hNn H hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g hF_N hJ_corners hI_u
    ha₀_pos ha₀ hb₀_pos hb₀
    (fun _ _ hm6 => hP.exists_charTaylorRem6_on_Icc hint6 hg hg_hi hm6)
    (fun ha hz hm6 => hP.norm_marginalCharFun_pow_sub_on_Icc hint6 hn2 hM hg hg_hi hm6 ha hz)

/-- Specialization of `StandardizedLaw.fourierLowIntegral_le_uniform_paired_rect` with the
certified rational upper bound `I_u = 251 / 200` (`certFourierConstSqrtPi2_upper`). -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_paired_rect_cert
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R M E₅ γ_l g F_N J_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    fourierLowIntegral P n H ≤
      (pairedLowL0 F_N J_u (251 / 200) aStar Z g N +
          pairedLowLH F_N (251 / 200) aStar Z g N * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 aStar Z M₆ g a₀ b₀ / (n : ℝ) :=
  hP.fourierLowIntegral_le_uniform_paired_rect hN2 hNn H hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g
    hF_N hJ_corners certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀

end BerryEsseen
