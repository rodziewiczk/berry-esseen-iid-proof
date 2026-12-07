module

public import BerryEsseen.Analysis.CharacteristicTaylor

/-!
# Low-Frequency Compensated Remainder (`j:fourier:low-common`, `j:fourier:low`)

This module proves the low-frequency smooth-payoff Fourier estimates on `(0, 1/2]`
from `sections/fourier.tex` (lines 1991–2056):

1. **Half-line Gaussian moments and `lowGaussianMoment` bounds (`r > 0`):**
   - Exact integration-by-parts recurrence on `(0, ∞)` for `∫_0^∞ x^j e^{-x^2/2} dx`,
     evaluating degrees `j = 1, 2, 3, 4, 5, 6, 8, 10`.
   - Change-of-variables formula on `(0, ∞)` for `∫_0^∞ t^j e^{-r t^2} dt` (`r > 0`)
     and upper bounds on `lowGaussianMoment j r = ∫_{t ∈ (0, 1/2]} t^j e^{-r t^2} dt`
     for `j = 2, 3, 4, 5, 6`.

2. **Cubic-Gaussian vs Edgeworth comparison and leading oscillatory rotation:**
   - Elementary Taylor remainder bounds `1 - cos u ≤ u^2 / 2` and `|sin u - u| ≤ |u|^3 / 6`,
     plus complex phase rotation `|Im(e^{-i t H} w)| ≤ |Im w| + |H| t |Re w|`.
   - Bound on `∫_{(0, 1/2]} |Im(e^{-i t H} (h(t)^n - e_n(t)))| / t^3 dt` in terms of
     `lowGaussianMoment 6 (n / 2)` and `lowGaussianMoment 4 (n / 2)`.
   - Exact identity equating the rotated leading Taylor term integral on `(0, 1/2]`
     with `lowLeadingOscillatoryQ P n H`.

3. **Proposition `j:fourier:low` (`j:fourier:low-common`, parts (i) and (ii)):**
   - Common remainder inequality `fourierLowIntegral_le_common_of_taylor` (`j:fourier:low-common`),
     with explicit `IntegrableOn` verification on `(0, 1/2]`.
   - Triangle bound `lowLeadingOscillatoryQ_le_triangle` on `Q_n(H)`.
   - Fixed-index finite-interval bound `fourierLowIntegral_le_finite_triple_of_taylor`
     (Proposition `j:fourier:low`(i)) and uniform floor-`N` bound
     `fourierLowIntegral_le_uniform_triangle_of_taylor` (Proposition `j:fourier:low`(ii)).

4. **Unconditional actual-law LOW bounds (`StandardizedLaw`):**
   - Discharges the Taylor (`exists_charTaylorRem6_on_Icc`) and telescoping
     (`norm_marginalCharFun_pow_sub_on_Icc`) premises directly from `StandardizedLaw P`
     and `Integrable (fun x => x ^ 6)` (with bounded-support `|x| ≤ R` a.e. wrappers).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Real

namespace BerryEsseen

/-! ## 1. Half-integer powers and half-line Gaussian moment recurrence -/

/-- Identity `u^(3/2) = u * √u` for `u ≥ 0`. -/
theorem rpow_three_halves_eq_mul_sqrt_low {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((3 : ℝ) / 2) = u * Real.sqrt u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num
  · rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_one, Real.sqrt_eq_rpow]

/-- Identity `u^(5/2) = u^2 * √u` for `u ≥ 0`. -/
theorem rpow_five_halves_eq_sq_mul_sqrt_low {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((5 : ℝ) / 2) = u ^ 2 * Real.sqrt u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num
  · rw [show ((5 : ℝ) / 2) = ((2 : ℕ) : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- Identity `u^(7/2) = u^3 * √u` for `u ≥ 0`. -/
theorem rpow_seven_halves_eq_cube_mul_sqrt {u : ℝ} (hu : 0 ≤ u) :
    u ^ ((7 : ℝ) / 2) = u ^ 3 * Real.sqrt u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · norm_num
  · rw [show ((7 : ℝ) / 2) = ((3 : ℕ) : ℝ) + (1 : ℝ) / 2 by norm_num, Real.rpow_add hpos,
      Real.rpow_natCast, Real.sqrt_eq_rpow]

/-- First half-line Gaussian moment `∫_0^∞ x e^{-x^2/2} dx = 1`. -/
theorem integral_Ioi_zero_id_mul_exp :
    (∫ x in Set.Ioi (0 : ℝ), x * Real.exp (-(x ^ 2 / 2))) = 1 := by
  let F : ℝ → ℝ := fun x => -Real.exp (-(x ^ 2 / 2))
  let F' : ℝ → ℝ := fun x => x * Real.exp (-(x ^ 2 / 2))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    convert (hasDerivAt_exp_neg_sq_div_two x).neg using 1
    dsimp [F']
    ring
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_neg_sq_div_two (le_refl 0)).neg
  have hF'_int : IntegrableOn F' (Set.Ioi (0 : ℝ)) := by
    simpa [F'] using integrableOn_pow_mul_exp_neg_sq_div_two 1 (le_refl 0)
  have htend : Tendsto F atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hderiv x) hF'_int hF_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hF'_int htend
  simpa [F, F'] using hftc

/-- Integration-by-parts recurrence `∫_0^∞ x^{k+2} e^{-x^2/2} dx = (k + 1) ∫_0^∞ x^k e^{-x^2/2} dx`. -/
theorem integral_Ioi_zero_pow_add_two_mul_exp (k : ℕ) :
    (∫ x in Set.Ioi (0 : ℝ), x ^ (k + 2) * Real.exp (-(x ^ 2 / 2))) =
      ((k + 1 : ℕ) : ℝ) * ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-(x ^ 2 / 2)) := by
  let F : ℝ → ℝ := fun x => -(x ^ (k + 1)) * Real.exp (-(x ^ 2 / 2))
  let F' : ℝ → ℝ := fun x =>
    x ^ (k + 2) * Real.exp (-(x ^ 2 / 2)) -
      ((k + 1 : ℕ) : ℝ) * (x ^ k * Real.exp (-(x ^ 2 / 2)))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hp : HasDerivAt (fun y : ℝ => -(y ^ (k + 1)))
        (-(((k + 1 : ℕ) : ℝ) * x ^ k)) x := by
      convert ((hasDerivAt_id' x).pow (k + 1)).neg using 1
      simp
    convert hp.mul (hasDerivAt_exp_neg_sq_div_two x) using 1
    dsimp [F']
    ring
  have hF_int : IntegrableOn F (Set.Ioi (0 : ℝ)) := by
    refine (integrableOn_pow_mul_exp_neg_sq_div_two (k + 1) (le_refl 0)).neg.congr_fun
      (fun x _ => by dsimp [F]; ring) measurableSet_Ioi
  have hi2 := integrableOn_pow_mul_exp_neg_sq_div_two (k + 2) (le_refl 0)
  have hi0 :=
    (integrableOn_pow_mul_exp_neg_sq_div_two k (le_refl 0)).const_mul ((k + 1 : ℕ) : ℝ)
  have hF'_int : IntegrableOn F' (Set.Ioi (0 : ℝ)) := hi2.sub hi0
  have htend : Tendsto F atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hderiv x) hF'_int hF_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hderiv x) hF'_int htend
  have hF0 : 0 - F 0 = 0 := by simp [F]
  rw [hF0] at hftc
  have hsplit :
      (∫ x in Set.Ioi (0 : ℝ), F' x) =
        (∫ x in Set.Ioi (0 : ℝ), x ^ (k + 2) * Real.exp (-(x ^ 2 / 2))) -
          ((k + 1 : ℕ) : ℝ) * ∫ x in Set.Ioi (0 : ℝ), x ^ k * Real.exp (-(x ^ 2 / 2)) := by
    dsimp [F']
    rw [integral_sub hi2 hi0, integral_const_mul]
  linarith

/-- Third half-line Gaussian moment `∫_0^∞ x^3 e^{-x^2/2} dx = 2`. -/
theorem integral_Ioi_zero_pow3_mul_exp :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 3 * Real.exp (-(x ^ 2 / 2))) = 2 := by
  rw [integral_Ioi_zero_pow_add_two_mul_exp 1]
  simp only [pow_one, integral_Ioi_zero_id_mul_exp]
  norm_num

/-- Fifth half-line Gaussian moment `∫_0^∞ x^5 e^{-x^2/2} dx = 8`. -/
theorem integral_Ioi_zero_pow5_mul_exp :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 5 * Real.exp (-(x ^ 2 / 2))) = 8 := by
  rw [integral_Ioi_zero_pow_add_two_mul_exp 3, integral_Ioi_zero_pow3_mul_exp]
  norm_num

/-- Sixth half-line Gaussian moment `∫_0^∞ x^6 e^{-x^2/2} dx = 15 √(π / 2)`. -/
theorem integral_Ioi_zero_pow6_mul_exp :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 6 * Real.exp (-(x ^ 2 / 2))) =
      15 * Real.sqrt (Real.pi / 2) := by
  rw [integral_Ioi_zero_pow_add_two_mul_exp 4, integral_Ioi_zero_pow4_mul_exp]
  ring

/-- Eighth half-line Gaussian moment `∫_0^∞ x^8 e^{-x^2/2} dx = 105 √(π / 2)`. -/
theorem integral_Ioi_zero_pow8_mul_exp :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 8 * Real.exp (-(x ^ 2 / 2))) =
      105 * Real.sqrt (Real.pi / 2) := by
  rw [integral_Ioi_zero_pow_add_two_mul_exp 6, integral_Ioi_zero_pow6_mul_exp]
  ring

/-- Tenth half-line Gaussian moment `∫_0^∞ x^{10} e^{-x^2/2} dx = 945 √(π / 2)`. -/
theorem integral_Ioi_zero_pow10_mul_exp :
    (∫ x in Set.Ioi (0 : ℝ), x ^ 10 * Real.exp (-(x ^ 2 / 2))) =
      945 * Real.sqrt (Real.pi / 2) := by
  rw [integral_Ioi_zero_pow_add_two_mul_exp 8, integral_Ioi_zero_pow8_mul_exp]
  ring

/-! ## 2. Scaled Gaussian integrals and `lowGaussianMoment` upper bounds (`r > 0`) -/

/-- Every continuous function on `ℝ` is integrable on `Set.Ioc a b` when `a ≤ b`. -/
theorem integrableOn_Ioc_of_continuous {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hab : a ≤ b) : IntegrableOn f (Set.Ioc a b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hf.intervalIntegrable a b)

/-- Integrability of `t ↦ t^j e^{-r t^2}` on `(0, 1/2]` for every `j : ℕ` and `r : ℝ`. -/
theorem integrableOn_lowGaussianMoment (j : ℕ) (r : ℝ) :
    IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-r * t ^ 2)) (Set.Ioc (0 : ℝ) (1 / 2)) :=
  integrableOn_Ioc_of_continuous (by fun_prop) (by norm_num)

/-- Integrability of `t ↦ t^j e^{-r t^2}` on `(0, ∞)` for `r > 0`. -/
theorem integrableOn_pow_mul_exp_neg_mul_sq (j : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-r * t ^ 2)) (Set.Ioi (0 : ℝ)) := by
  have h0 : IntegrableOn
      (fun t : ℝ => t ^ (j : ℝ) * Real.exp (-r * t ^ 2)) (Set.Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_sq hr
      (by linarith [Nat.cast_nonneg (α := ℝ) j] : (-1 : ℝ) < (j : ℝ))
  refine h0.congr_fun (fun t _ => ?_) measurableSet_Ioi
  dsimp only
  rw [Real.rpow_natCast]

/-- Exact scaled half-line Gaussian moment `∫_0^∞ t^j e^{-r t^2} dt` for `r > 0`
via the substitution `x = √(2 r) t`. -/
theorem integral_Ioi_zero_pow_mul_exp_neg_mul_sq (j : ℕ) {r : ℝ} (hr : 0 < r) :
    (∫ t in Set.Ioi (0 : ℝ), t ^ j * Real.exp (-r * t ^ 2)) =
      (∫ x in Set.Ioi (0 : ℝ), x ^ j * Real.exp (-(x ^ 2 / 2))) /
        Real.sqrt (2 * r) ^ (j + 1) := by
  set s := Real.sqrt (2 * r)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  let g : ℝ → ℝ := fun x => x ^ j * Real.exp (-(x ^ 2 / 2))
  have hcomp := integral_comp_mul_left_Ioi g 0 hs
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hlhs :
      (∫ t in Set.Ioi (0 : ℝ), g (s * t)) =
        s ^ j * ∫ t in Set.Ioi (0 : ℝ), t ^ j * Real.exp (-r * t ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    dsimp [g]
    have hexp : -((s * t) ^ 2 / 2) = -r * t ^ 2 := by
      rw [mul_pow, hs_sq]
      ring
    rw [mul_pow, hexp]
    ring
  rw [hlhs] at hcomp
  have hs_pow_ne : s ^ (j + 1) ≠ 0 := pow_ne_zero (j + 1) hs.ne'
  rw [eq_div_iff hs_pow_ne]
  calc
    (∫ t in Set.Ioi (0 : ℝ), t ^ j * Real.exp (-r * t ^ 2)) * s ^ (j + 1) =
        s * (s ^ j * ∫ t in Set.Ioi (0 : ℝ), t ^ j * Real.exp (-r * t ^ 2)) := by
      rw [pow_succ]; ring
    _ = s * (s⁻¹ * ∫ x in Set.Ioi (0 : ℝ), g x) := by rw [hcomp]
    _ = ∫ x in Set.Ioi (0 : ℝ), g x := by field_simp [hs.ne']

/-- Extending `lowGaussianMoment j r` from `(0, 1/2]` to `(0, ∞)` for `r > 0`. -/
theorem lowGaussianMoment_le_halfLine (j : ℕ) {r : ℝ} (hr : 0 < r) :
    lowGaussianMoment j r ≤
      (∫ x in Set.Ioi (0 : ℝ), x ^ j * Real.exp (-(x ^ 2 / 2))) /
        Real.sqrt (2 * r) ^ (j + 1) := by
  rw [← integral_Ioi_zero_pow_mul_exp_neg_mul_sq j hr]
  refine setIntegral_mono_set (integrableOn_pow_mul_exp_neg_mul_sq j hr) ?_
    Set.Ioc_subset_Ioi_self.eventuallyLE
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (pow_nonneg (le_of_lt ht) j) (Real.exp_pos _).le

/-- Upper bound `I_2(r) ≤ √(π / 2) / (2 r)^(3/2)` for `r > 0`. -/
theorem lowGaussianMoment_two_le {r : ℝ} (hr : 0 < r) :
    lowGaussianMoment 2 r ≤ Real.sqrt (Real.pi / 2) / (2 * r) ^ ((3 : ℝ) / 2) := by
  refine (lowGaussianMoment_le_halfLine 2 hr).trans_eq ?_
  rw [integral_Ioi_zero_sq_mul_exp, rpow_three_halves_eq_mul_sqrt_low (by positivity)]
  congr 1
  have hsq : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  calc
    Real.sqrt (2 * r) ^ 3 = Real.sqrt (2 * r) ^ 2 * Real.sqrt (2 * r) := by ring
    _ = 2 * r * Real.sqrt (2 * r) := by rw [hsq]

/-- Equivalent form `I_2(r) ≤ √π / (4 r^(3/2))` for `r > 0`. -/
theorem lowGaussianMoment_two_le_sqrt_pi {r : ℝ} (hr : 0 < r) :
    lowGaussianMoment 2 r ≤ Real.sqrt Real.pi / (4 * r ^ ((3 : ℝ) / 2)) := by
  refine (lowGaussianMoment_two_le hr).trans_eq ?_
  rw [Real.sqrt_div Real.pi_pos.le, rpow_three_halves_eq_mul_sqrt_low (by positivity),
    rpow_three_halves_eq_mul_sqrt_low hr.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  field_simp [hr.ne', hs2, hsr]
  nlinarith [h2]

/-- Upper bound `I_3(r) ≤ 1 / (2 r^2)` for `r > 0`. -/
theorem lowGaussianMoment_three_le {r : ℝ} (hr : 0 < r) :
    lowGaussianMoment 3 r ≤ 1 / (2 * r ^ 2) := by
  refine (lowGaussianMoment_le_halfLine 3 hr).trans_eq ?_
  rw [integral_Ioi_zero_pow3_mul_exp]
  have hsq : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  have hpow : Real.sqrt (2 * r) ^ 4 = 4 * r ^ 2 := by
    calc
      Real.sqrt (2 * r) ^ 4 = (Real.sqrt (2 * r) ^ 2) ^ 2 := by ring
      _ = (2 * r) ^ 2 := by rw [hsq]
      _ = 4 * r ^ 2 := by ring
  rw [hpow]
  field_simp [hr.ne']
  ring

/-- Upper bound `I_4(r) ≤ 3 √(π / 2) / (2 r)^(5/2)` for `r > 0`. -/
theorem lowGaussianMoment_four_le {r : ℝ} (hr : 0 < r) :
    lowGaussianMoment 4 r ≤ 3 * Real.sqrt (Real.pi / 2) / (2 * r) ^ ((5 : ℝ) / 2) := by
  refine (lowGaussianMoment_le_halfLine 4 hr).trans_eq ?_
  rw [integral_Ioi_zero_pow4_mul_exp, rpow_five_halves_eq_sq_mul_sqrt_low (by positivity)]
  congr 1
  have hsq : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  calc
    Real.sqrt (2 * r) ^ 5 = (Real.sqrt (2 * r) ^ 2) ^ 2 * Real.sqrt (2 * r) := by ring
    _ = (2 * r) ^ 2 * Real.sqrt (2 * r) := by rw [hsq]

/-- Upper bound `I_5(r) ≤ 1 / r^3` for `r > 0`. -/
theorem lowGaussianMoment_five_le {r : ℝ} (hr : 0 < r) :
    lowGaussianMoment 5 r ≤ 1 / r ^ 3 := by
  refine (lowGaussianMoment_le_halfLine 5 hr).trans_eq ?_
  rw [integral_Ioi_zero_pow5_mul_exp]
  have hsq : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  have hpow : Real.sqrt (2 * r) ^ 6 = 8 * r ^ 3 := by
    calc
      Real.sqrt (2 * r) ^ 6 = (Real.sqrt (2 * r) ^ 2) ^ 3 := by ring
      _ = (2 * r) ^ 3 := by rw [hsq]
      _ = 8 * r ^ 3 := by ring
  rw [hpow]
  field_simp [hr.ne']

/-- Upper bound `I_6(r) ≤ 15 √(π / 2) / (2 r)^(7/2)` for `r > 0`. -/
theorem lowGaussianMoment_six_le {r : ℝ} (hr : 0 < r) :
    lowGaussianMoment 6 r ≤ 15 * Real.sqrt (Real.pi / 2) / (2 * r) ^ ((7 : ℝ) / 2) := by
  refine (lowGaussianMoment_le_halfLine 6 hr).trans_eq ?_
  rw [integral_Ioi_zero_pow6_mul_exp, rpow_seven_halves_eq_cube_mul_sqrt (by positivity)]
  congr 1
  have hsq : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
  calc
    Real.sqrt (2 * r) ^ 7 = (Real.sqrt (2 * r) ^ 2) ^ 3 * Real.sqrt (2 * r) := by ring
    _ = (2 * r) ^ 3 * Real.sqrt (2 * r) := by rw [hsq]

/-! ## 3. Trigonometric Taylor bounds and complex phase rotation -/

/-- Nonnegativity `0 ≤ u - sin u` for `u ≥ 0`. -/
theorem sub_sin_nonneg_low {u : ℝ} (hu : 0 ≤ u) : 0 ≤ u - Real.sin u := by
  have h1 : Real.sin u ≤ |Real.sin u| := le_abs_self _
  have h2 : |Real.sin u| ≤ |u| := Real.abs_sin_le_abs
  rw [abs_of_nonneg hu] at h2
  linarith

/-- Quadratic cosine remainder `1 - cos u ≤ u^2 / 2` for all `u : ℝ`. -/
theorem one_sub_cos_le_sq_div_two_low (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have hnonneg : ∀ v : ℝ, 0 ≤ v → 1 - Real.cos v ≤ v ^ 2 / 2 := by
    intro v hv
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) v,
        HasDerivAt (fun y : ℝ => y ^ 2 / 2 + Real.cos y) (x - Real.sin x) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
        convert ((hasDerivAt_id' x).pow 2).div_const (2 : ℝ) using 1
        ring
      exact h1.add (Real.hasDerivAt_cos x)
    have hint : IntervalIntegrable (fun x : ℝ => x - Real.sin x) volume 0 v :=
      (by fun_prop : Continuous fun x : ℝ => x - Real.sin x).intervalIntegrable 0 v
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..v, (x - Real.sin x) :=
      intervalIntegral.integral_nonneg hv fun x hx => sub_sin_nonneg_low hx.1
    rw [hftc] at hnn
    simp only [Real.cos_zero] at hnn
    linarith
  rcases le_or_gt 0 u with hu | hu
  · exact hnonneg u hu
  · have hv : 0 ≤ -u := by linarith
    have h := hnonneg (-u) hv
    simpa [Real.cos_neg] using h

/-- Absolute quadratic cosine remainder `|cos u - 1| ≤ u^2 / 2` for all `u : ℝ`. -/
theorem abs_cos_sub_one_le_sq_div_two (u : ℝ) : |Real.cos u - 1| ≤ u ^ 2 / 2 := by
  have hnn : 0 ≤ 1 - Real.cos u := sub_nonneg.mpr (Real.cos_le_one u)
  rw [show Real.cos u - 1 = -(1 - Real.cos u) by ring, abs_neg, abs_of_nonneg hnn]
  exact one_sub_cos_le_sq_div_two_low u

/-- Cubic sine remainder `|sin u - u| ≤ |u|^3 / 6` for all `u : ℝ`. -/
theorem abs_sin_sub_id_le_cube_div_six (u : ℝ) : |Real.sin u - u| ≤ |u| ^ 3 / 6 := by
  have hnonneg : ∀ v : ℝ, 0 ≤ v → |Real.sin v - v| ≤ v ^ 3 / 6 := by
    intro v hv
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) v,
        HasDerivAt (fun y : ℝ => y ^ 3 / 6 - (y - Real.sin y))
          (x ^ 2 / 2 - (1 - Real.cos x)) x := by
      intro x _
      have h1 : HasDerivAt (fun y : ℝ => y ^ 3 / 6) (x ^ 2 / 2) x := by
        convert ((hasDerivAt_id' x).pow 3).div_const (6 : ℝ) using 1
        ring
      have h2 : HasDerivAt (fun y : ℝ => y - Real.sin y) (1 - Real.cos x) x :=
        (hasDerivAt_id' x).sub (Real.hasDerivAt_sin x)
      exact h1.sub h2
    have hint : IntervalIntegrable (fun x : ℝ => x ^ 2 / 2 - (1 - Real.cos x)) volume 0 v :=
      (by fun_prop : Continuous fun x : ℝ => x ^ 2 / 2 - (1 - Real.cos x)).intervalIntegrable 0 v
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..v, (x ^ 2 / 2 - (1 - Real.cos x)) :=
      intervalIntegral.integral_nonneg hv fun x _ => sub_nonneg.mpr (one_sub_cos_le_sq_div_two_low x)
    rw [hftc] at hnn
    simp only [Real.sin_zero] at hnn
    have hge0 : 0 ≤ v - Real.sin v := sub_sin_nonneg_low hv
    rw [show Real.sin v - v = -(v - Real.sin v) by ring, abs_neg, abs_of_nonneg hge0]
    linarith
  rcases le_or_gt 0 u with hu | hu
  · simpa [abs_of_nonneg hu] using hnonneg u hu
  · have hv : 0 ≤ -u := by linarith
    have h := hnonneg (-u) hv
    have hrew : Real.sin (-u) - (-u) = -(Real.sin u - u) := by rw [Real.sin_neg]; ring
    rw [hrew, abs_neg] at h
    simpa [abs_of_neg hu] using h

/-- Rectangular expansion of `exp(-i t H)`. -/
theorem cexp_neg_I_mul_eq (t H : ℝ) :
    Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) =
      (Real.cos (H * t) : ℂ) - (Real.sin (H * t) : ℂ) * Complex.I := by
  have harg : -Complex.I * (t : ℂ) * (H : ℂ) = ((-(H * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Unit-modulus identity `‖exp(-i t H)‖ = 1`. -/
theorem norm_cexp_neg_I_mul (t H : ℝ) :
    ‖Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ))‖ = 1 := by
  have harg : -Complex.I * (t : ℂ) * (H : ℂ) = ((-(H * t) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Exact imaginary part `(e^{-i t H} w).im = cos(H t) w.im - sin(H t) w.re`. -/
theorem im_cexp_neg_I_mul_mul (t H : ℝ) (w : ℂ) :
    (Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * w).im =
      Real.cos (H * t) * w.im - Real.sin (H * t) * w.re := by
  rw [cexp_neg_I_mul_eq]
  simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Phase-rotation imaginary bound `|Im(e^{-i t H} w)| ≤ |Im w| + |H| t |Re w|` for `t ≥ 0`. -/
theorem abs_im_cexp_neg_I_mul_le {t : ℝ} (ht : 0 ≤ t) (H : ℝ) (w : ℂ) :
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * w).im| ≤
      |w.im| + |H| * t * |w.re| := by
  rw [im_cexp_neg_I_mul_mul]
  have htri :
      |Real.cos (H * t) * w.im - Real.sin (H * t) * w.re| ≤
        |Real.cos (H * t)| * |w.im| + |Real.sin (H * t)| * |w.re| := by
    calc
      |Real.cos (H * t) * w.im - Real.sin (H * t) * w.re| =
          |Real.cos (H * t) * w.im + -(Real.sin (H * t) * w.re)| := by ring_nf
      _ ≤ |Real.cos (H * t) * w.im| + |-(Real.sin (H * t) * w.re)| := abs_add_le _ _
      _ = |Real.cos (H * t)| * |w.im| + |Real.sin (H * t)| * |w.re| := by
          rw [abs_neg, abs_mul, abs_mul]
  have hcos : |Real.cos (H * t)| * |w.im| ≤ 1 * |w.im| :=
    mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
  have hsin : |Real.sin (H * t)| * |w.re| ≤ (|H| * t) * |w.re| := by
    have hs : |Real.sin (H * t)| ≤ |H| * t := by
      calc
        |Real.sin (H * t)| ≤ |H * t| := Real.abs_sin_le_abs
        _ = |H| * t := by rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  linarith

/-- Modulus bound `|Im(e^{-i t H} w)| ≤ ‖w‖`. -/
theorem abs_im_cexp_neg_I_mul_le_norm (t H : ℝ) (w : ℂ) :
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * w).im| ≤ ‖w‖ := by
  calc
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * w).im| ≤
        ‖Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * w‖ := Complex.abs_im_le_norm _
    _ = ‖Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ))‖ * ‖w‖ := norm_mul _ _
    _ = ‖w‖ := by rw [norm_cexp_neg_I_mul, one_mul]

/-! ## 4. Leading oscillatory rotation and `h(t)^n - e_n(t)` bound -/

/-- Power formula `cubicGaussianCharFun P t ^ k = exp(-k t^2 / 2) * exp(-i k γ t^3 / 6)`. -/
theorem cubicGaussianCharFun_pow_eq (P : ProbabilityMeasure ℝ) (k : ℕ) (t : ℝ) :
    cubicGaussianCharFun P t ^ k =
      (Real.exp (-((k : ℝ) * t ^ 2 / 2)) : ℂ) *
        Complex.exp (((-((k : ℝ) * thirdSignedMoment P * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I) := by
  unfold cubicGaussianCharFun
  rw [← Complex.exp_nat_mul, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Leading low-frequency complex term
`w_lead(t) = -n (a t^4 + i z t^5) h(t)^(n - 1)` (`sections/fourier.tex`, line 2048). -/
def lowLeadingTerm (P : ProbabilityMeasure ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  -(n : ℂ) *
    ((fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 +
      Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5) *
    cubicGaussianCharFun P t ^ (n - 1)

/-- Pointwise rotation identity on `(0, ∞)` (`1 ≤ n`) equating `|Im(e^{-i t H} w_lead(t))| / t^3`
with the integrand of `lowLeadingOscillatoryQ P n H`. -/
theorem abs_im_lowLeadingTerm_div_cube_eq (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 ≤ n)
    (H : ℝ) {t : ℝ} (ht : 0 < t) :
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * lowLeadingTerm P n t).im| / t ^ 3 =
      (n : ℝ) *
        (Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) *
          |fourierCoeffA P * t *
              Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
            fourierCoeffZ P * t ^ 2 *
              Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|) := by
  have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
  set b := (n : ℝ) - 1
  set θ := H * t + b * thirdSignedMoment P * t ^ 3 / 6
  have hpow : cubicGaussianCharFun P t ^ (n - 1) =
      (Real.exp (-(b / 2 * t ^ 2)) : ℂ) *
        Complex.exp (((-(b * thirdSignedMoment P * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I) := by
    rw [cubicGaussianCharFun_pow_eq, hn_cast]
    rw [show -(b * t ^ 2 / 2) = -(b / 2 * t ^ 2) by ring]
  have hrot :
      Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
          Complex.exp (((-(b * thirdSignedMoment P * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I) =
        (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have harg : -Complex.I * (t : ℂ) * (H : ℂ) = ((-(H * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, ← Complex.exp_add]
    have hsum :
        ((-(H * t) : ℝ) : ℂ) * Complex.I +
            ((-(b * thirdSignedMoment P * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I =
          ((-θ : ℝ) : ℂ) * Complex.I := by
      dsimp [θ]
      push_cast
      ring
    rw [hsum, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have him :
      (Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * lowLeadingTerm P n t).im =
        (n : ℝ) * t ^ 3 * Real.exp (-(b / 2 * t ^ 2)) *
          (fourierCoeffA P * t * Real.sin θ - fourierCoeffZ P * t ^ 2 * Real.cos θ) := by
    unfold lowLeadingTerm
    rw [hpow]
    have reassoc :
        Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
          (-(n : ℂ) *
            ((fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 +
              Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5) *
            ((Real.exp (-(b / 2 * t ^ 2)) : ℂ) *
              Complex.exp (((-(b * thirdSignedMoment P * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I))) =
        -(n : ℂ) * (Real.exp (-(b / 2 * t ^ 2)) : ℂ) *
          ((fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 +
            Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5) *
          (Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            Complex.exp (((-(b * thirdSignedMoment P * t ^ 3 / 6) : ℝ) : ℂ) * Complex.I)) := by
      ring
    rw [reassoc, hrot, ← Complex.ofReal_pow t 4, ← Complex.ofReal_pow t 5]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re,
      Complex.sub_im, Complex.sub_re, Complex.neg_im, Complex.neg_re,
      Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [him]
  have hpos : 0 ≤ (n : ℝ) * t ^ 3 * Real.exp (-(b / 2 * t ^ 2)) := by positivity
  rw [abs_mul, abs_of_nonneg hpos]
  have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht.ne'
  have hexp_eq : -(b / 2 * t ^ 2) = -(b / 2) * t ^ 2 := by ring
  rw [hexp_eq]
  field_simp [ht3]

/-- Exact integral identity on `(0, 1/2]` equating the rotated `lowLeadingTerm` integral
with `lowLeadingOscillatoryQ P n H` (`sections/fourier.tex`, lines 2048–2049). -/
theorem integral_abs_im_lowLeadingTerm_eq (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * lowLeadingTerm P n t).im| / t ^ 3) =
      lowLeadingOscillatoryQ P n H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [lowLeadingTerm, lowLeadingOscillatoryQ]
  · unfold lowLeadingOscillatoryQ
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    exact abs_im_lowLeadingTerm_div_cube_eq P hn H ht.1

/-- Integrability on `(0, 1/2]` of the inner oscillatory integrand in `lowLeadingOscillatoryQ`. -/
theorem integrableOn_lowLeadingOscillatoryIntegrand (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    IntegrableOn
      (fun t : ℝ =>
        Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) *
          |fourierCoeffA P * t *
              Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
            fourierCoeffZ P * t ^ 2 *
              Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|)
      (Set.Ioc (0 : ℝ) (1 / 2)) :=
  integrableOn_Ioc_of_continuous (by fun_prop) (by norm_num)

/-- Pointwise bound on `|Im(e^{-i t H} (h(t)^n - e_n(t)))|` (`sections/fourier.tex`, lines 2050–2052):
for `t ≥ 0` and `u = n γ t^3 / 6`,
`|Im(e^{-i t H} (h(t)^n - e_n(t)))| ≤ e^{-n t^2 / 2} (|u|^3 / 6 + |H| t u^2 / 2)`. -/
theorem abs_im_cubicGaussian_sub_edgeworth_le (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let u := (n : ℝ) * thirdSignedMoment P * t ^ 3 / 6
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
        (cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t)).im| ≤
      Real.exp (-((n : ℝ) * t ^ 2 / 2)) * (|u| ^ 3 / 6 + |H| * t * u ^ 2 / 2) := by
  dsimp only
  set u := (n : ℝ) * thirdSignedMoment P * t ^ 3 / 6
  let w : ℂ := Complex.exp (((-u : ℝ) : ℂ) * Complex.I) - (1 - Complex.I * (u : ℂ))
  have hdiff :
      cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t =
        (Real.exp (-((n : ℝ) * t ^ 2 / 2)) : ℂ) * w := by
    rw [cubicGaussianCharFun_pow_eq]
    unfold edgeworthCharFun
    dsimp [w, u]
    have hu : (1 - Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6) =
        1 - Complex.I * (((n : ℝ) * thirdSignedMoment P * t ^ 3 / 6 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hu]
    ring
  have hw_eq : w = ((Real.cos u - 1 : ℝ) : ℂ) + ((u - Real.sin u : ℝ) : ℂ) * Complex.I := by
    dsimp [w]
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hw_re : |w.re| ≤ u ^ 2 / 2 := by
    have hre : w.re = Real.cos u - 1 := by
      rw [hw_eq]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hre]
    exact abs_cos_sub_one_le_sq_div_two u
  have hw_im : |w.im| ≤ |u| ^ 3 / 6 := by
    have him : w.im = -(Real.sin u - u) := by
      rw [hw_eq]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [him, abs_neg]
    exact abs_sin_sub_id_le_cube_div_six u
  have him_scale :
      (Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
          (cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t)).im =
        Real.exp (-((n : ℝ) * t ^ 2 / 2)) *
          (Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * w).im := by
    rw [hdiff]
    have hcomm :
        Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            ((Real.exp (-((n : ℝ) * t ^ 2 / 2)) : ℂ) * w) =
          (Real.exp (-((n : ℝ) * t ^ 2 / 2)) : ℂ) *
            (Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * w) := by
      ring
    rw [hcomm, Complex.im_ofReal_mul]
  rw [him_scale, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hrot := abs_im_cexp_neg_I_mul_le ht H w
  have hH_re : |H| * t * |w.re| ≤ |H| * t * (u ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hw_re (by positivity)
  linarith

/-- Pointwise bound on `|Im(e^{-i t H} (h(t)^n - e_n(t)))| / t^3` for `t > 0`
under `|thirdSignedMoment P| ≤ g`. -/
theorem abs_im_cubicGaussian_sub_edgeworth_div_cube_le (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    {g t : ℝ} (hg : |thirdSignedMoment P| ≤ g) (ht : 0 < t) :
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
        (cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t)).im| / t ^ 3 ≤
      ((n : ℝ) ^ 3 * g ^ 3 / 1296) * (t ^ 6 * Real.exp (-((n : ℝ) / 2) * t ^ 2)) +
        (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * (t ^ 4 * Real.exp (-((n : ℝ) / 2) * t ^ 2)) := by
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  set u := (n : ℝ) * thirdSignedMoment P * t ^ 3 / 6
  have hu_le : |u| ≤ (n : ℝ) * g * t ^ 3 / 6 := by
    dsimp [u]
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
      abs_of_pos (pow_pos ht 3), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n)) (by positivity)
  have hu3 : |u| ^ 3 ≤ ((n : ℝ) * g * t ^ 3 / 6) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg u) hu_le 3
  have hu2 : u ^ 2 ≤ ((n : ℝ) * g * t ^ 3 / 6) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg u) hu_le 2
  have hmain :
      |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
          (cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t)).im| ≤
        Real.exp (-((n : ℝ) * t ^ 2 / 2)) * (|u| ^ 3 / 6 + |H| * t * u ^ 2 / 2) :=
    abs_im_cubicGaussian_sub_edgeworth_le P n H ht.le
  have hstep :
      |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
          (cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t)).im| ≤
        Real.exp (-((n : ℝ) * t ^ 2 / 2)) *
          (((n : ℝ) * g * t ^ 3 / 6) ^ 3 / 6 +
            |H| * t * ((n : ℝ) * g * t ^ 3 / 6) ^ 2 / 2) := by
    refine hmain.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    have hHt : 0 ≤ |H| * t := by positivity
    have h2 : |H| * t * u ^ 2 ≤ |H| * t * ((n : ℝ) * g * t ^ 3 / 6) ^ 2 :=
      mul_le_mul_of_nonneg_left hu2 hHt
    linarith
  have hdiv := div_le_div_of_nonneg_right hstep (pow_pos ht 3).le
  refine hdiv.trans_eq ?_
  have ht3 : t ^ 3 ≠ 0 := pow_ne_zero 3 ht.ne'
  have hexp_eq : -((n : ℝ) * t ^ 2 / 2) = -((n : ℝ) / 2) * t ^ 2 := by ring
  rw [hexp_eq]
  field_simp [ht3]
  ring

/-- Integrated bound on `(0, 1/2]` for `h(t)^n - e_n(t)` (`sections/fourier.tex`, lines 2050–2052). -/
theorem integral_abs_im_cubicGaussian_sub_edgeworth_le (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ)
    {g : ℝ} (hg : |thirdSignedMoment P| ≤ g) :
    (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
            (cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t)).im| / t ^ 3) ≤
      ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
        (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) := by
  let lhs : ℝ → ℝ := fun t =>
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) *
        (cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t)).im| / t ^ 3
  let rhs : ℝ → ℝ := fun t =>
    ((n : ℝ) ^ 3 * g ^ 3 / 1296) * (t ^ 6 * Real.exp (-((n : ℝ) / 2) * t ^ 2)) +
      (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * (t ^ 4 * Real.exp (-((n : ℝ) / 2) * t ^ 2))
  have hi6 := (integrableOn_lowGaussianMoment 6 ((n : ℝ) / 2)).const_mul
    ((n : ℝ) ^ 3 * g ^ 3 / 1296)
  have hi4 := (integrableOn_lowGaussianMoment 4 ((n : ℝ) / 2)).const_mul
    (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72)
  have hrhs_int : IntegrableOn rhs (Set.Ioc (0 : ℝ) (1 / 2)) := hi6.add hi4
  have hlhs_meas : Measurable lhs := by
    unfold lhs cubicGaussianCharFun edgeworthCharFun
    fun_prop
  have hlhs_int : IntegrableOn lhs (Set.Ioc (0 : ℝ) (1 / 2)) := by
    refine hrhs_int.mono' hlhs_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnn : 0 ≤ lhs t := div_nonneg (abs_nonneg _) (pow_nonneg ht.1.le 3)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact abs_im_cubicGaussian_sub_edgeworth_div_cube_le P n H hg ht.1
  calc
    (∫ t in Set.Ioc (0 : ℝ) (1 / 2), lhs t) ≤
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2), rhs t :=
      setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc fun t ht =>
        abs_im_cubicGaussian_sub_edgeworth_div_cube_le P n H hg ht.1
    _ = ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
          (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) := by
      dsimp [rhs]
      rw [integral_add hi6 hi4, integral_const_mul, integral_const_mul]
      rfl

/-! ## 5. Common LOW remainder (`j:fourier:low-common`, eq. 2013–2014) -/

/-- Pointwise low-frequency compensated bound on `(0, 1/2]` from the Taylor remainder `r₆`
and telescoping bound (`sections/fourier.tex`, lines 2048–2052). -/
theorem fourierLowIntegrand_le_common_of_taylor
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 ≤ n) (H : ℝ)
    {A Z M M₆ g t : ℝ} (hg : |thirdSignedMoment P| ≤ g)
    (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2))
    {r₆ : ℝ → ℂ}
    (hr₆_eq : marginalCharFun P t - cubicGaussianCharFun P t =
      -(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 -
        Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5 + r₆ t)
    (hr₆_norm : ‖r₆ t‖ ≤ pairedLowE M₆ g * t ^ 6)
    (htele :
      ‖marginalCharFun P t ^ n - cubicGaussianCharFun P t ^ n -
          (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
            cubicGaussianCharFun P t ^ (n - 1)‖ ≤
        (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 * t ^ 8 *
          Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2)) :
    |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3 ≤
      (n : ℝ) *
          (Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) *
            |fourierCoeffA P * t *
                Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
              fourierCoeffZ P * t ^ 2 *
                Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|) +
        (n : ℝ) * pairedLowE M₆ g * (t ^ 3 * Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2)) +
        ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
          (t ^ 5 * Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2)) +
        ((n : ℝ) ^ 3 * g ^ 3 / 1296) * (t ^ 6 * Real.exp (-((n : ℝ) / 2) * t ^ 2)) +
        (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * (t ^ 4 * Real.exp (-((n : ℝ) / 2) * t ^ 2)) := by
  have ht0 : 0 < t := ht.1
  have ht3_pos : 0 < t ^ 3 := pow_pos ht0 3
  have ht3_ne : t ^ 3 ≠ 0 := ht3_pos.ne'
  set χ := Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ))
  let w_rem6 : ℂ := (n : ℂ) * r₆ t * cubicGaussianCharFun P t ^ (n - 1)
  let w_tele : ℂ :=
    marginalCharFun P t ^ n - cubicGaussianCharFun P t ^ n -
      (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
        cubicGaussianCharFun P t ^ (n - 1)
  let w_edge : ℂ := cubicGaussianCharFun P t ^ n - edgeworthCharFun P n t
  have hdecomp :
      compensatedCharDiff P n t =
        lowLeadingTerm P n t + w_rem6 + w_tele + w_edge := by
    unfold compensatedCharDiff lowLeadingTerm
    dsimp [w_rem6, w_tele, w_edge]
    have hlin :
        (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
            cubicGaussianCharFun P t ^ (n - 1) =
          -(n : ℂ) *
              ((fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 +
                Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5) *
              cubicGaussianCharFun P t ^ (n - 1) +
            (n : ℂ) * r₆ t * cubicGaussianCharFun P t ^ (n - 1) := by
      rw [hr₆_eq]
      ring
    linear_combination hlin
  have him_tri :
      |(χ * compensatedCharDiff P n t).im| ≤
        |(χ * lowLeadingTerm P n t).im| + |(χ * w_rem6).im| +
          |(χ * w_tele).im| + |(χ * w_edge).im| := by
    rw [hdecomp]
    have hmul :
        χ * (lowLeadingTerm P n t + w_rem6 + w_tele + w_edge) =
          χ * lowLeadingTerm P n t + χ * w_rem6 + χ * w_tele + χ * w_edge := by ring
    rw [hmul, Complex.add_im, Complex.add_im, Complex.add_im]
    have h1 := abs_add_le
      ((χ * lowLeadingTerm P n t).im + (χ * w_rem6).im + (χ * w_tele).im) (χ * w_edge).im
    have h2 := abs_add_le
      ((χ * lowLeadingTerm P n t).im + (χ * w_rem6).im) (χ * w_tele).im
    have h3 := abs_add_le (χ * lowLeadingTerm P n t).im (χ * w_rem6).im
    linarith
  have hdiv_tri :
      |(χ * compensatedCharDiff P n t).im| / t ^ 3 ≤
        |(χ * lowLeadingTerm P n t).im| / t ^ 3 +
          |(χ * w_rem6).im| / t ^ 3 +
          |(χ * w_tele).im| / t ^ 3 +
          |(χ * w_edge).im| / t ^ 3 := by
    have h := div_le_div_of_nonneg_right him_tri ht3_pos.le
    linarith [show (|(χ * lowLeadingTerm P n t).im| + |(χ * w_rem6).im| +
        |(χ * w_tele).im| + |(χ * w_edge).im|) / t ^ 3 =
        |(χ * lowLeadingTerm P n t).im| / t ^ 3 + |(χ * w_rem6).im| / t ^ 3 +
        |(χ * w_tele).im| / t ^ 3 + |(χ * w_edge).im| / t ^ 3 by ring]
  have h1 := abs_im_lowLeadingTerm_div_cube_eq P hn H ht0
  have h2 :
      |(χ * w_rem6).im| / t ^ 3 ≤
        (n : ℝ) * pairedLowE M₆ g * (t ^ 3 * Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2)) := by
    have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn]
    have hpow_norm :
        ‖cubicGaussianCharFun P t ^ (n - 1)‖ =
          Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) := by
      rw [norm_pow, norm_cubicGaussianCharFun, ← Real.exp_nat_mul, hn_cast]
      congr 1
      ring
    have hnorm_le :
        |(χ * w_rem6).im| ≤
          (n : ℝ) * (pairedLowE M₆ g * t ^ 6) * Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) := by
      calc
        |(χ * w_rem6).im| ≤ ‖w_rem6‖ := abs_im_cexp_neg_I_mul_le_norm t H w_rem6
        _ = (n : ℝ) * ‖r₆ t‖ * Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) := by
            dsimp [w_rem6]
            rw [norm_mul, norm_mul, Complex.norm_natCast, hpow_norm]
        _ ≤ (n : ℝ) * (pairedLowE M₆ g * t ^ 6) * Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hr₆_norm (Nat.cast_nonneg n)) (Real.exp_pos _).le
    refine (div_le_div_of_nonneg_right hnorm_le ht3_pos.le).trans_eq ?_
    field_simp [ht3_ne]
  have h3 :
      |(χ * w_tele).im| / t ^ 3 ≤
        ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
          (t ^ 5 * Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2)) := by
    have hnorm_le : |(χ * w_tele).im| ≤ ‖w_tele‖ :=
      abs_im_cexp_neg_I_mul_le_norm t H w_tele
    refine (div_le_div_of_nonneg_right (hnorm_le.trans htele) ht3_pos.le).trans_eq ?_
    field_simp [ht3_ne]
  have h4 := abs_im_cubicGaussian_sub_edgeworth_div_cube_le P n H hg ht0
  dsimp [χ, w_edge] at hdiv_tri h1 h2 h3 h4 ⊢
  linarith

/-- Explicit integrability of the `fourierLowIntegral` integrand on `(0, 1/2]`
under the Taylor and telescoping bounds. -/
theorem integrableOn_fourierLowIntegrand_of_taylor
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ} (hg : |thirdSignedMoment P| ≤ g)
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
    IntegrableOn
      (fun t : ℝ =>
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3)
      (Set.Ioc (0 : ℝ) (1 / 2)) := by
  obtain ⟨r₆, hr₆⟩ := htaylor
  let rhs : ℝ → ℝ := fun t =>
    (n : ℝ) *
        (Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2) *
          |fourierCoeffA P * t *
              Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
            fourierCoeffZ P * t ^ 2 *
              Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|) +
      (n : ℝ) * pairedLowE M₆ g * (t ^ 3 * Real.exp (-(((n : ℝ) - 1) / 2) * t ^ 2)) +
      ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
        (t ^ 5 * Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2)) +
      ((n : ℝ) ^ 3 * g ^ 3 / 1296) * (t ^ 6 * Real.exp (-((n : ℝ) / 2) * t ^ 2)) +
      (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * (t ^ 4 * Real.exp (-((n : ℝ) / 2) * t ^ 2))
  have hrhs_int : IntegrableOn rhs (Set.Ioc (0 : ℝ) (1 / 2)) :=
    integrableOn_Ioc_of_continuous (by fun_prop) (by norm_num)
  have hlhs_meas : Measurable (fun t : ℝ =>
      |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3) := by
    unfold compensatedCharDiff marginalCharFun edgeworthCharFun
    fun_prop
  refine hrhs_int.mono' hlhs_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_cc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
  have hnn :
      0 ≤ |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3 :=
    div_nonneg (abs_nonneg _) (pow_nonneg ht.1.le 3)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact fourierLowIntegrand_le_common_of_taylor P hn H hg ht (hr₆ t ht_cc).1
    (hr₆ t ht_cc).2 (htele t ht_cc)

/-- **Common low-frequency remainder bound (`j:fourier:low-common`, `sections/fourier.tex`,
eq. 2013–2014):**
under the order-5 Taylor remainder `htaylor` and telescoping bound `htele` on `[0, 1/2]`,
`I_0(P, n, H)` is bounded by `Q_n(P, n, H)` plus the four explicit truncated Gaussian moments. -/
theorem fourierLowIntegral_le_common_of_taylor
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ} (hg : |thirdSignedMoment P| ≤ g)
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
      lowLeadingOscillatoryQ P n H +
        (n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 (((n : ℝ) - 1) / 2) +
        ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
          lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M) / 96) +
        ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
        (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) := by
  have hlhs_int := integrableOn_fourierLowIntegrand_of_taylor P hn H hg htaylor htele
  obtain ⟨r₆, hr₆⟩ := htaylor
  set a_n := ((n : ℝ) - 1) / 2
  set b_n := ((n : ℝ) - 2) * (45 - M) / 96
  let f₁ : ℝ → ℝ := fun t =>
    (n : ℝ) *
      (Real.exp (-a_n * t ^ 2) *
        |fourierCoeffA P * t *
            Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
          fourierCoeffZ P * t ^ 2 *
            Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|)
  let f₂ : ℝ → ℝ := fun t =>
    (n : ℝ) * pairedLowE M₆ g * (t ^ 3 * Real.exp (-a_n * t ^ 2))
  let f₃ : ℝ → ℝ := fun t =>
    ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
      (t ^ 5 * Real.exp (-b_n * t ^ 2))
  let f₄ : ℝ → ℝ := fun t =>
    ((n : ℝ) ^ 3 * g ^ 3 / 1296) * (t ^ 6 * Real.exp (-((n : ℝ) / 2) * t ^ 2))
  let f₅ : ℝ → ℝ := fun t =>
    (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * (t ^ 4 * Real.exp (-((n : ℝ) / 2) * t ^ 2))
  have hi_1 : IntegrableOn f₁ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowLeadingOscillatoryIntegrand P n H).const_mul (n : ℝ)
  have hi_2 : IntegrableOn f₂ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowGaussianMoment 3 a_n).const_mul ((n : ℝ) * pairedLowE M₆ g)
  have hi_3 : IntegrableOn f₃ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowGaussianMoment 5 b_n).const_mul
      ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2)
  have hi_4 : IntegrableOn f₄ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowGaussianMoment 6 ((n : ℝ) / 2)).const_mul ((n : ℝ) ^ 3 * g ^ 3 / 1296)
  have hi_5 : IntegrableOn f₅ (Set.Ioc (0 : ℝ) (1 / 2)) :=
    (integrableOn_lowGaussianMoment 4 ((n : ℝ) / 2)).const_mul (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72)
  have hi_12 : IntegrableOn (fun t => f₁ t + f₂ t) (Set.Ioc (0 : ℝ) (1 / 2)) := hi_1.add hi_2
  have hi_123 : IntegrableOn (fun t => f₁ t + f₂ t + f₃ t) (Set.Ioc (0 : ℝ) (1 / 2)) :=
    hi_12.add hi_3
  have hi_1234 : IntegrableOn (fun t => f₁ t + f₂ t + f₃ t + f₄ t) (Set.Ioc (0 : ℝ) (1 / 2)) :=
    hi_123.add hi_4
  have hrhs_int :
      IntegrableOn (fun t => f₁ t + f₂ t + f₃ t + f₄ t + f₅ t) (Set.Ioc (0 : ℝ) (1 / 2)) :=
    hi_1234.add hi_5
  unfold fourierLowIntegral
  calc
    (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3) ≤
      ∫ t in Set.Ioc (0 : ℝ) (1 / 2), (f₁ t + f₂ t + f₃ t + f₄ t + f₅ t) := by
      refine setIntegral_mono_on hlhs_int hrhs_int measurableSet_Ioc fun t ht => ?_
      have ht_cc : t ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1.le, ht.2⟩
      exact fourierLowIntegrand_le_common_of_taylor P hn H hg ht (hr₆ t ht_cc).1
        (hr₆ t ht_cc).2 (htele t ht_cc)
    _ = lowLeadingOscillatoryQ P n H +
          (n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 a_n +
          ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) * lowGaussianMoment 5 b_n +
          ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
          (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) := by
      rw [integral_add hi_1234 hi_5, integral_add hi_123 hi_4,
        integral_add hi_12 hi_3, integral_add hi_1 hi_2]
      dsimp [f₁, f₂, f₃, f₄, f₅]
      rw [integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul]
      rfl

/-! ## 6. Triangle bound on `Q_n(H)` and Proposition `j:fourier:low` (i) & (ii) -/

/-- Triangle bound on the leading oscillatory integral (`sections/fourier.tex`, line 2016):
`Q_n(P, n, H) ≤ n (Z + A |H|) I_2(a_n) + (n (n - 1) A g / 6) I_4(a_n)`. -/
theorem lowLeadingOscillatoryQ_le_triangle
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 ≤ n) (H : ℝ)
    {A Z g : ℝ} (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hg : |thirdSignedMoment P| ≤ g) :
    lowLeadingOscillatoryQ P n H ≤
      (n : ℝ) * (Z + A * |H|) * lowGaussianMoment 2 (((n : ℝ) - 1) / 2) +
        ((n : ℝ) * ((n : ℝ) - 1) * A * g / 6) * lowGaussianMoment 4 (((n : ℝ) - 1) / 2) := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  set a_n := ((n : ℝ) - 1) / 2
  have hi_lhs := integrableOn_lowLeadingOscillatoryIntegrand P n H
  have hi_2 := (integrableOn_lowGaussianMoment 2 a_n).const_mul (Z + A * |H|)
  have hi_4 := (integrableOn_lowGaussianMoment 4 a_n).const_mul
    (((n : ℝ) - 1) * A * g / 6)
  have hint :
      (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (-a_n * t ^ 2) *
            |fourierCoeffA P * t *
                Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
              fourierCoeffZ P * t ^ 2 *
                Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|) ≤
        (Z + A * |H|) * lowGaussianMoment 2 a_n +
          (((n : ℝ) - 1) * A * g / 6) * lowGaussianMoment 4 a_n := by
    calc
      (∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          Real.exp (-a_n * t ^ 2) *
            |fourierCoeffA P * t *
                Real.sin (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6) -
              fourierCoeffZ P * t ^ 2 *
                Real.cos (H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6)|) ≤
        ∫ t in Set.Ioc (0 : ℝ) (1 / 2),
          ((Z + A * |H|) * (t ^ 2 * Real.exp (-a_n * t ^ 2)) +
            (((n : ℝ) - 1) * A * g / 6) * (t ^ 4 * Real.exp (-a_n * t ^ 2))) := by
        refine setIntegral_mono_on hi_lhs (hi_2.add hi_4) measurableSet_Ioc fun t ht => ?_
        have ht0 : 0 ≤ t := ht.1.le
        set θ := H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6
        have hθ : |θ| ≤ |H| * t + ((n : ℝ) - 1) * g * t ^ 3 / 6 := by
          dsimp [θ]
          calc
            |H * t + ((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6| ≤
                |H * t| + |((n : ℝ) - 1) * thirdSignedMoment P * t ^ 3 / 6| := abs_add_le _ _
            _ = |H| * t + ((n : ℝ) - 1) * |thirdSignedMoment P| * t ^ 3 / 6 := by
                rw [abs_mul, abs_of_nonneg ht0, abs_div, abs_mul, abs_mul,
                  abs_of_nonneg hn1, abs_of_nonneg (pow_nonneg ht0 3),
                  abs_of_pos (by norm_num : (0 : ℝ) < 6)]
            _ ≤ |H| * t + ((n : ℝ) - 1) * g * t ^ 3 / 6 := by
                gcongr
        have htri :
            |fourierCoeffA P * t * Real.sin θ - fourierCoeffZ P * t ^ 2 * Real.cos θ| ≤
              A * t * |θ| + Z * t ^ 2 := by
          calc
            |fourierCoeffA P * t * Real.sin θ - fourierCoeffZ P * t ^ 2 * Real.cos θ| =
                |fourierCoeffA P * t * Real.sin θ + -(fourierCoeffZ P * t ^ 2 * Real.cos θ)| := by
                ring_nf
            _ ≤ |fourierCoeffA P * t * Real.sin θ| +
                  |-(fourierCoeffZ P * t ^ 2 * Real.cos θ)| := abs_add_le _ _
            _ = |fourierCoeffA P| * t * |Real.sin θ| +
                  |fourierCoeffZ P| * t ^ 2 * |Real.cos θ| := by
                rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg ht0,
                  abs_mul, abs_mul, abs_of_nonneg (sq_nonneg t)]
            _ ≤ A * t * |θ| + Z * t ^ 2 * 1 := by
                refine add_le_add ?_ ?_
                · exact mul_le_mul
                    (mul_le_mul_of_nonneg_right ha ht0) Real.abs_sin_le_abs
                    (abs_nonneg _) (by positivity)
                · exact mul_le_mul
                    (mul_le_mul_of_nonneg_right hz (sq_nonneg t)) (Real.abs_cos_le_one θ)
                    (abs_nonneg _) (by positivity)
            _ = A * t * |θ| + Z * t ^ 2 := by ring
        have hpoly :
            A * t * |θ| + Z * t ^ 2 ≤
              (Z + A * |H|) * t ^ 2 + (((n : ℝ) - 1) * A * g / 6) * t ^ 4 := by
          have h1 : A * t * |θ| ≤ A * t * (|H| * t + ((n : ℝ) - 1) * g * t ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left hθ (by positivity)
          linarith
        have hmul := mul_le_mul_of_nonneg_left (htri.trans hpoly) (Real.exp_pos (-a_n * t ^ 2)).le
        linarith
      _ = (Z + A * |H|) * lowGaussianMoment 2 a_n +
            (((n : ℝ) - 1) * A * g / 6) * lowGaussianMoment 4 a_n := by
        rw [integral_add hi_2 hi_4, integral_const_mul, integral_const_mul]
        rfl
  unfold lowLeadingOscillatoryQ
  have hmul := mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg n)
  linarith

/-- Finite-interval LOW constant term `L_0` at fixed index `n`
(`sections/fourier.tex`, eq. 2024). -/
def finiteLowL0 (n : ℕ) (Z A g : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) *
    ((n : ℝ) * Z * lowGaussianMoment 2 (((n : ℝ) - 1) / 2) +
      ((n : ℝ) * ((n : ℝ) - 1) * A * g / 6) * lowGaussianMoment 4 (((n : ℝ) - 1) / 2) +
      ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2))

/-- Finite-interval LOW threshold slope `L_H` at fixed index `n`
(`sections/fourier.tex`, eq. 2025). -/
def finiteLowLH (n : ℕ) (A g : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) *
    ((n : ℝ) * A * lowGaussianMoment 2 (((n : ℝ) - 1) / 2) +
      ((n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2))

/-- Finite-interval LOW higher-order coefficient `L_2` at fixed index `n`
(`sections/fourier.tex`, eq. 2026). -/
def finiteLowL2 (n : ℕ) (A Z M M₆ g : ℝ) : ℝ :=
  (n : ℝ) *
    ((n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 (((n : ℝ) - 1) / 2) +
      ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
        lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M) / 96))

/-- Nonnegativity of `finiteLowL0`. -/
theorem finiteLowL0_nonneg {n : ℕ} (hn : 1 ≤ n) {Z A g : ℝ}
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hg : 0 ≤ g) : 0 ≤ finiteLowL0 n Z A g := by
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold finiteLowL0
  have h2 := lowGaussianMoment_nonneg 2 (((n : ℝ) - 1) / 2)
  have h4 := lowGaussianMoment_nonneg 4 (((n : ℝ) - 1) / 2)
  have h6 := lowGaussianMoment_nonneg 6 ((n : ℝ) / 2)
  positivity

/-- Nonnegativity of `finiteLowLH`. -/
theorem finiteLowLH_nonneg (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (g : ℝ) :
    0 ≤ finiteLowLH n A g := by
  unfold finiteLowLH
  have h2 := lowGaussianMoment_nonneg 2 (((n : ℝ) - 1) / 2)
  have h4 := lowGaussianMoment_nonneg 4 ((n : ℝ) / 2)
  positivity

/-- Nonnegativity of `finiteLowL2`. -/
theorem finiteLowL2_nonneg {n : ℕ} (hn : 1 ≤ n) (A Z M : ℝ) {M₆ g : ℝ}
    (hE : 0 ≤ pairedLowE M₆ g) : 0 ≤ finiteLowL2 n A Z M M₆ g := by
  have hn1 : 0 ≤ (n : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  unfold finiteLowL2
  have h3 := lowGaussianMoment_nonneg 3 (((n : ℝ) - 1) / 2)
  have h5 := lowGaussianMoment_nonneg 5 (((n : ℝ) - 2) * (45 - M) / 96)
  positivity

/-- **Proposition `j:fourier:low`(i) (`sections/fourier.tex`, lines 2018–2027):**
at any fixed integer `n` (`1 ≤ n`, in particular `2 < n`), `fourierLowIntegral P n H` is bounded
by `(finiteLowL0 + finiteLowLH |H|) / √n + finiteLowL2 / n`. -/
theorem fourierLowIntegral_le_finite_triple_of_taylor
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 1 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hg : |thirdSignedMoment P| ≤ g)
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
      (finiteLowL0 n Z A g + finiteLowLH n A g * |H|) / Real.sqrt (n : ℝ) +
        finiteLowL2 n A Z M M₆ g / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hcommon := fourierLowIntegral_le_common_of_taylor P hn H hg htaylor htele
  have htri := lowLeadingOscillatoryQ_le_triangle P hn H ha hz hg
  calc
    fourierLowIntegral P n H ≤
        ((n : ℝ) * (Z + A * |H|) * lowGaussianMoment 2 (((n : ℝ) - 1) / 2) +
            ((n : ℝ) * ((n : ℝ) - 1) * A * g / 6) * lowGaussianMoment 4 (((n : ℝ) - 1) / 2)) +
          (n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 (((n : ℝ) - 1) / 2) +
          ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
            lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M) / 96) +
          ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
          (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) := by
      linarith
    _ = (finiteLowL0 n Z A g + finiteLowLH n A g * |H|) / Real.sqrt (n : ℝ) +
          finiteLowL2 n A Z M M₆ g / (n : ℝ) := by
      unfold finiteLowL0 finiteLowLH finiteLowL2
      field_simp [hsqrt_ne, hn_pos.ne']
      ring

/-! ## 7. Uniform half-line remainder bounds and Proposition `j:fourier:low`(ii) -/

/-- Antitonicity of `x ↦ (x / (x - 1))^(3/2)` on `(1, ∞)`. -/
theorem div_sub_one_rpow_three_halves_anti {N x : ℝ} (hN1 : 1 < N) (hNx : N ≤ x) :
    (x / (x - 1)) ^ ((3 : ℝ) / 2) ≤ (N / (N - 1)) ^ ((3 : ℝ) / 2) := by
  have hN_sub : 0 < N - 1 := by linarith
  have hx_sub : 0 < x - 1 := by linarith
  have hx_pos : 0 < x := by linarith
  have hfrac_le : x / (x - 1) ≤ N / (N - 1) := by
    rw [div_le_div_iff₀ hx_sub hN_sub]
    nlinarith
  exact Real.rpow_le_rpow (div_nonneg hx_pos.le hx_sub.le) hfrac_le (by positivity)

/-- Antitonicity `lowLambda x ≤ lowLambda N` for `1 < N ≤ x`. -/
theorem lowLambda_anti {N x : ℝ} (hN1 : 1 < N) (hNx : N ≤ x) :
    lowLambda x ≤ lowLambda N := by
  unfold lowLambda
  exact mul_le_mul_of_nonneg_left (div_sub_one_rpow_three_halves_anti hN1 hNx) (by positivity)

/-- Uniform Edgeworth cubic remainder bound (`sections/fourier.tex`, lines 2030 and 2054–2055):
`(n^3 g^3 / 1296) I_6(n / 2) ≤ (251 g^3 / 17280) / √n` for `1 ≤ n` and `0 ≤ g`. -/
theorem edgeworthLowCubic_le_uniform {n : ℕ} (hn : 1 ≤ n) {g : ℝ} (hg0 : 0 ≤ g) :
    ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) ≤
      (251 * g ^ 3 / 17280) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hr : 0 < (n : ℝ) / 2 := by positivity
  have hi6 := lowGaussianMoment_six_le hr
  have h2r : 2 * ((n : ℝ) / 2) = (n : ℝ) := by ring
  rw [h2r, rpow_seven_halves_eq_cube_mul_sqrt hn_pos.le] at hi6
  calc
    ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) ≤
        ((n : ℝ) ^ 3 * g ^ 3 / 1296) *
          (15 * Real.sqrt (Real.pi / 2) / ((n : ℝ) ^ 3 * Real.sqrt (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hi6 (by positivity)
    _ = (5 / 432 * Real.sqrt (Real.pi / 2) * g ^ 3) / Real.sqrt (n : ℝ) := by
      field_simp [hn_pos.ne', hsqrt_pos.ne']
      ring
    _ ≤ (5 / 432 * (251 / 200 : ℝ) * g ^ 3) / Real.sqrt (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left certFourierConstSqrtPi2_upper.le (by positivity))
        (by positivity)
    _ = (251 * g ^ 3 / 17280) / Real.sqrt (n : ℝ) := by ring

/-- Uniform Edgeworth threshold-slope bound (`sections/fourier.tex`, lines 2031 and 2054–2055):
`(|H| n^2 g^2 / 72) I_4(n / 2) ≤ ((251 g^2 / 4800) |H|) / √n` for `1 ≤ n`. -/
theorem edgeworthLowSlope_le_uniform {n : ℕ} (hn : 1 ≤ n) (H g : ℝ) :
    (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) ≤
      ((251 * g ^ 2 / 4800) * |H|) / Real.sqrt (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hn)
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hr : 0 < (n : ℝ) / 2 := by positivity
  have hi4 := lowGaussianMoment_four_le hr
  have h2r : 2 * ((n : ℝ) / 2) = (n : ℝ) := by ring
  rw [h2r, rpow_five_halves_eq_sq_mul_sqrt_low hn_pos.le] at hi4
  calc
    (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) ≤
        (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) *
          (3 * Real.sqrt (Real.pi / 2) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) :=
      mul_le_mul_of_nonneg_left hi4 (by positivity)
    _ = ((1 / 24 * Real.sqrt (Real.pi / 2) * g ^ 2) * |H|) / Real.sqrt (n : ℝ) := by
      field_simp [hn_pos.ne', hsqrt_pos.ne']
      ring
    _ ≤ ((1 / 24 * (251 / 200 : ℝ) * g ^ 2) * |H|) / Real.sqrt (n : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg H)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left certFourierConstSqrtPi2_upper.le (by positivity))
        (sq_nonneg g)
    _ = ((251 * g ^ 2 / 4800) * |H|) / Real.sqrt (n : ℝ) := by ring

/-- Uniform bound on the `1 / n` Taylor and telescoping remainders (`sections/fourier.tex`,
lines 2032 and 2054–2055): for `2 < N ≤ n`, `0 < a₀ ≤ (N - 1) / (2 N)`, and
`0 < b₀ ≤ (45 - M) (1 - 2 / N) / 96`,
`n E I_3(a_n) + (n (n - 1) B^2 / 2) I_5(b_n) ≤ pairedLowL2 A Z M₆ g a₀ b₀ / n`. -/
theorem taylorLowRemainder_le_pairedLowL2
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ))
    (A Z : ℝ) {M M₆ g a₀ b₀ : ℝ}
    (hE0 : 0 ≤ pairedLowE M₆ g)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    (n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 (((n : ℝ) - 1) / 2) +
        ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
          lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M) / 96) ≤
      pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) := by
  have hN_pos : 0 < N := by linarith
  have hn_gt2 : 2 < (n : ℝ) := hN2.trans_le hNn
  have hn_pos : 0 < (n : ℝ) := by linarith
  set a_n := ((n : ℝ) - 1) / 2
  set b_n := ((n : ℝ) - 2) * (45 - M) / 96
  have ha_n_ge : a₀ * (n : ℝ) ≤ a_n := by
    have hstep : (N - 1) / (2 * N) * (n : ℝ) ≤ a_n := by
      dsimp [a_n]
      have hden : 0 < 2 * N := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    exact (mul_le_mul_of_nonneg_right ha₀ hn_pos.le).trans hstep
  have ha_n_pos : 0 < a_n := (mul_pos ha₀_pos hn_pos).trans_le ha_n_ge
  have h45M_pos : 0 < 45 - M := by
    have h1m2N : 0 < 1 - 2 / N := by
      rw [sub_pos, div_lt_one hN_pos]
      exact hN2
    have hprod_pos : 0 < (45 - M) * (1 - 2 / N) / 96 := hb₀_pos.trans_le hb₀
    have hnum_pos : 0 < (45 - M) * (1 - 2 / N) := by linarith
    exact pos_of_mul_pos_left hnum_pos h1m2N.le
  have hb_n_ge : b₀ * (n : ℝ) ≤ b_n := by
    have hstep : ((45 - M) * (1 - 2 / N) / 96) * (n : ℝ) ≤ b_n := by
      dsimp [b_n]
      have h1 : (1 - 2 / N) * (n : ℝ) ≤ (n : ℝ) - 2 := by
        have hid : ((n : ℝ) - 2) - (1 - 2 / N) * (n : ℝ) = 2 * ((n : ℝ) - N) / N := by
          field_simp [hN_pos.ne']
          ring
        have hnn : 0 ≤ 2 * ((n : ℝ) - N) / N :=
          div_nonneg (by linarith) hN_pos.le
        linarith
      have hmul := mul_le_mul_of_nonneg_left h1 h45M_pos.le
      linarith
    exact (mul_le_mul_of_nonneg_right hb₀ hn_pos.le).trans hstep
  have hb_n_pos : 0 < b_n := (mul_pos hb₀_pos hn_pos).trans_le hb_n_ge
  have ht1 :
      (n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 a_n ≤
        (pairedLowE M₆ g / (2 * a₀ ^ 2)) / (n : ℝ) := by
    have hi3 : lowGaussianMoment 3 a_n ≤ 1 / (2 * (a₀ * (n : ℝ)) ^ 2) := by
      refine (lowGaussianMoment_three_le ha_n_pos).trans ?_
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      nlinarith [pow_le_pow_left₀ (by positivity) ha_n_ge 2]
    calc
      (n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 a_n ≤
          (n : ℝ) * pairedLowE M₆ g * (1 / (2 * (a₀ * (n : ℝ)) ^ 2)) :=
        mul_le_mul_of_nonneg_left hi3 (mul_nonneg hn_pos.le hE0)
      _ = (pairedLowE M₆ g / (2 * a₀ ^ 2)) / (n : ℝ) := by
        field_simp [ha₀_pos.ne', hn_pos.ne']
  have ht2 :
      ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) * lowGaussianMoment 5 b_n ≤
        (pairedLowB A Z M₆ g ^ 2 / (2 * b₀ ^ 3)) / (n : ℝ) := by
    have hi5 : lowGaussianMoment 5 b_n ≤ 1 / (b₀ * (n : ℝ)) ^ 3 := by
      refine (lowGaussianMoment_five_le hb_n_pos).trans ?_
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ (by positivity) hb_n_ge 3)
    have hn_le : (n : ℝ) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hcoeff_nn :
        0 ≤ (n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2 := by
      have hn1 : 0 ≤ (n : ℝ) - 1 := by linarith
      positivity
    calc
      ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) * lowGaussianMoment 5 b_n ≤
          ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
            (1 / (b₀ * (n : ℝ)) ^ 3) :=
        mul_le_mul_of_nonneg_left hi5 hcoeff_nn
      _ ≤ ((n : ℝ) ^ 2 * pairedLowB A Z M₆ g ^ 2 / 2) * (1 / (b₀ * (n : ℝ)) ^ 3) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hB2 : 0 ≤ pairedLowB A Z M₆ g ^ 2 := sq_nonneg _
        nlinarith
      _ = (pairedLowB A Z M₆ g ^ 2 / (2 * b₀ ^ 3)) / (n : ℝ) := by
        field_simp [hb₀_pos.ne', hn_pos.ne']
  unfold pairedLowL2
  linarith [show (pairedLowE M₆ g / (2 * a₀ ^ 2) + pairedLowB A Z M₆ g ^ 2 / (2 * b₀ ^ 3)) /
      (n : ℝ) =
      (pairedLowE M₆ g / (2 * a₀ ^ 2)) / (n : ℝ) +
        (pairedLowB A Z M₆ g ^ 2 / (2 * b₀ ^ 3)) / (n : ℝ) by ring]

/-- Nonnegativity of `triangleLowL0` when `c₀, c₁, Z, A, g ≥ 0`. -/
theorem triangleLowL0_nonneg {c₀ c₁ Z A g : ℝ}
    (hc₀ : 0 ≤ c₀) (hc₁ : 0 ≤ c₁) (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hg : 0 ≤ g) :
    0 ≤ triangleLowL0 c₀ c₁ Z A g := by
  unfold triangleLowL0
  positivity

/-- Nonnegativity of `triangleLowLH` when `c₀, A ≥ 0`. -/
theorem triangleLowLH_nonneg {c₀ A : ℝ} (hc₀ : 0 ≤ c₀) (hA : 0 ≤ A) (g : ℝ) :
    0 ≤ triangleLowLH c₀ A g := by
  unfold triangleLowLH
  positivity

/-- Nonnegativity of `pairedLowL2` when `pairedLowE M₆ g ≥ 0` and `a₀, b₀ > 0`. -/
theorem pairedLowL2_nonneg (A Z : ℝ) {M₆ g a₀ b₀ : ℝ}
    (hE : 0 ≤ pairedLowE M₆ g) (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    0 ≤ pairedLowL2 A Z M₆ g a₀ b₀ := by
  unfold pairedLowL2
  positivity

/-- **Proposition `j:fourier:low`(ii) (`sections/fourier.tex`, lines 2028–2033):**
uniform triangle LOW bound across all `n ≥ N > 2` with `triangleLowL0 c₀ c₁ Z A g`,
`triangleLowLH c₀ A g`, and `pairedLowL2 A Z M₆ g a₀ b₀`. -/
theorem fourierLowIntegral_le_uniform_triangle_of_taylor
    (P : ProbabilityMeasure ℝ) {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hg : |thirdSignedMoment P| ≤ g)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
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
      (triangleLowL0 c₀ c₁ Z A g + triangleLowLH c₀ A g * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) := by
  have hn_gt2 : 2 < (n : ℝ) := hN2.trans_le hNn
  have hn1_nat : 1 ≤ n := by
    have hlt : (0 : ℕ) < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
    omega
  have hn_pos : 0 < (n : ℝ) := by linarith
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hb_pos : 0 < (n : ℝ) - 1 := by linarith
  have hsqrt_b_pos : 0 < Real.sqrt ((n : ℝ) - 1) := Real.sqrt_pos.mpr hb_pos
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hE0 : 0 ≤ pairedLowE M₆ g := by
    obtain ⟨r₆, hr₆⟩ := htaylor
    have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
    have hnorm := (norm_nonneg (r₆ (1 / 2))).trans (hr₆ (1 / 2) hhalf).2
    nlinarith
  have hcommon := fourierLowIntegral_le_common_of_taylor P hn1_nat H hg htaylor htele
  have htri := lowLeadingOscillatoryQ_le_triangle P hn1_nat H ha hz hg
  have hlam_mono : lowLambda (n : ℝ) ≤ lowLambda N :=
    lowLambda_anti (by linarith : 1 < N) hNn
  have hlam_eq :
      lowLambda (n : ℝ) =
        Real.sqrt (Real.pi / 2) * ((n : ℝ) * Real.sqrt (n : ℝ)) /
          (((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1)) := by
    unfold lowLambda
    rw [Real.div_rpow hn_pos.le hb_pos.le,
      rpow_three_halves_eq_mul_sqrt_low hn_pos.le,
      rpow_three_halves_eq_mul_sqrt_low hb_pos.le]
    ring
  have han_pos : 0 < ((n : ℝ) - 1) / 2 := by positivity
  have hi2_bound :
      (n : ℝ) * (Z + A * |H|) * lowGaussianMoment 2 (((n : ℝ) - 1) / 2) ≤
        (c₀ * Z + c₀ * A * |H|) / Real.sqrt (n : ℝ) := by
    have hi2 := lowGaussianMoment_two_le han_pos
    have h2an : 2 * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 := by ring
    rw [h2an, rpow_three_halves_eq_mul_sqrt_low hb_pos.le] at hi2
    calc
      (n : ℝ) * (Z + A * |H|) * lowGaussianMoment 2 (((n : ℝ) - 1) / 2) ≤
          (n : ℝ) * (Z + A * |H|) *
            (Real.sqrt (Real.pi / 2) / (((n : ℝ) - 1) * Real.sqrt ((n : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hi2 (by positivity)
      _ = (lowLambda (n : ℝ) * (Z + A * |H|)) / Real.sqrt (n : ℝ) := by
        rw [hlam_eq]
        field_simp [hsqrt_pos.ne', hb_pos.ne', hsqrt_b_pos.ne']
      _ ≤ (c₀ * (Z + A * |H|)) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hlam_mono.trans hc₀) (by positivity))
          hsqrt_pos.le
      _ = (c₀ * Z + c₀ * A * |H|) / Real.sqrt (n : ℝ) := by ring
  have hi4_bound :
      ((n : ℝ) * ((n : ℝ) - 1) * A * g / 6) * lowGaussianMoment 4 (((n : ℝ) - 1) / 2) ≤
        (c₁ * A * g) / Real.sqrt (n : ℝ) := by
    have hi4 := lowGaussianMoment_four_le han_pos
    have h2an : 2 * (((n : ℝ) - 1) / 2) = (n : ℝ) - 1 := by ring
    rw [h2an, rpow_five_halves_eq_sq_mul_sqrt_low hb_pos.le] at hi4
    calc
      ((n : ℝ) * ((n : ℝ) - 1) * A * g / 6) * lowGaussianMoment 4 (((n : ℝ) - 1) / 2) ≤
          ((n : ℝ) * ((n : ℝ) - 1) * A * g / 6) *
            (3 * Real.sqrt (Real.pi / 2) / (((n : ℝ) - 1) ^ 2 * Real.sqrt ((n : ℝ) - 1))) :=
        mul_le_mul_of_nonneg_left hi4 (by positivity)
      _ = ((lowLambda (n : ℝ) / 2) * A * g) / Real.sqrt (n : ℝ) := by
        rw [hlam_eq]
        field_simp [hsqrt_pos.ne', hb_pos.ne', hsqrt_b_pos.ne']
        ring
      _ ≤ (c₁ * A * g) / Real.sqrt (n : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hsqrt_pos.le
        have hc1_step : lowLambda (n : ℝ) / 2 ≤ c₁ :=
          (div_le_div_of_nonneg_right hlam_mono (by positivity)).trans hc₁
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc1_step hA0) hg0
  have hedge6 := edgeworthLowCubic_le_uniform hn1_nat hg0
  have hedge4 := edgeworthLowSlope_le_uniform hn1_nat H g
  have htay2 := taylorLowRemainder_le_pairedLowL2 hN2 hNn A Z hE0 ha₀_pos ha₀ hb₀_pos hb₀
  have hQ_unif :
      lowLeadingOscillatoryQ P n H ≤
        (c₀ * Z + c₀ * A * |H| + c₁ * A * g) / Real.sqrt (n : ℝ) := by
    calc
      lowLeadingOscillatoryQ P n H ≤
          (c₀ * Z + c₀ * A * |H|) / Real.sqrt (n : ℝ) +
            (c₁ * A * g) / Real.sqrt (n : ℝ) := htri.trans (add_le_add hi2_bound hi4_bound)
      _ = (c₀ * Z + c₀ * A * |H| + c₁ * A * g) / Real.sqrt (n : ℝ) := by ring
  calc
    fourierLowIntegral P n H ≤
        lowLeadingOscillatoryQ P n H +
          ((n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 (((n : ℝ) - 1) / 2) +
            ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
              lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M) / 96)) +
          ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
          (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) := by
      linarith
    _ ≤ (c₀ * Z + c₀ * A * |H| + c₁ * A * g) / Real.sqrt (n : ℝ) +
          pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) +
          (251 * g ^ 3 / 17280) / Real.sqrt (n : ℝ) +
          ((251 * g ^ 2 / 4800) * |H|) / Real.sqrt (n : ℝ) :=
      add_le_add (add_le_add (add_le_add hQ_unif htay2) hedge6) hedge4
    _ = (triangleLowL0 c₀ c₁ Z A g + triangleLowLH c₀ A g * |H|) / Real.sqrt (n : ℝ) +
          pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) := by
      unfold triangleLowL0 triangleLowLH
      ring

/-! ## 8. Unconditional actual-law LOW bounds (`StandardizedLaw`) -/

/-- Unconditional integrability of the `fourierLowIntegral` integrand on `(0, 1/2]`
for an actual standardized law `P` with finite sixth moment and `|γ| ≤ 37/20`. -/
theorem StandardizedLaw.integrableOn_fourierLowIntegrand
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    (hγ_hi : |thirdSignedMoment P| ≤ 37 / 20) :
    IntegrableOn
      (fun t : ℝ =>
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3)
      (Set.Ioc (0 : ℝ) (1 / 2)) :=
  integrableOn_fourierLowIntegrand_of_taylor P (by omega) H le_rfl
    (hP.exists_charTaylorRem6_on_Icc hint6 le_rfl hγ_hi le_rfl)
    (hP.norm_marginalCharFun_pow_sub_on_Icc hint6 hn le_rfl le_rfl hγ_hi le_rfl le_rfl le_rfl)

/-- Bounded-support wrapper for `StandardizedLaw.integrableOn_fourierLowIntegrand`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.integrableOn_fourierLowIntegrand_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    (hγ_hi : |thirdSignedMoment P| ≤ 37 / 20) :
    IntegrableOn
      (fun t : ℝ =>
        |(Complex.exp (-Complex.I * (t : ℂ) * (H : ℂ)) * compensatedCharDiff P n t).im| / t ^ 3)
      (Set.Ioc (0 : ℝ) (1 / 2)) :=
  hP.integrableOn_fourierLowIntegrand (integrable_sixth_of_ae_abs_le hsupp) hn H hγ_hi

/-- **Unconditional common low-frequency remainder bound (`j:fourier:low-common`,
`sections/fourier.tex`, eq. 2013–2014)** for an actual `StandardizedLaw P` with finite
sixth moment. -/
theorem StandardizedLaw.fourierLowIntegral_le_common
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20) :
    fourierLowIntegral P n H ≤
      lowLeadingOscillatoryQ P n H +
        (n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 (((n : ℝ) - 1) / 2) +
        ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
          lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M) / 96) +
        ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
        (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) :=
  fourierLowIntegral_le_common_of_taylor P (by omega) H hg
    (hP.exists_charTaylorRem6_on_Icc hint6 hg hg_hi hM6)
    (hP.norm_marginalCharFun_pow_sub_on_Icc hint6 hn hM hg hg_hi hM6 ha hz)

/-- Bounded-support wrapper for `StandardizedLaw.fourierLowIntegral_le_common`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.fourierLowIntegral_le_common_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20) :
    fourierLowIntegral P n H ≤
      lowLeadingOscillatoryQ P n H +
        (n : ℝ) * pairedLowE M₆ g * lowGaussianMoment 3 (((n : ℝ) - 1) / 2) +
        ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 / 2) *
          lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M) / 96) +
        ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lowGaussianMoment 6 ((n : ℝ) / 2) +
        (|H| * (n : ℝ) ^ 2 * g ^ 2 / 72) * lowGaussianMoment 4 ((n : ℝ) / 2) :=
  hP.fourierLowIntegral_le_common (integrable_sixth_of_ae_abs_le hsupp) hn H ha hz hM hM6 hg hg_hi

/-- **Unconditional Proposition `j:fourier:low`(i) (`sections/fourier.tex`, lines 2018–2027)**
for an actual `StandardizedLaw P` with finite sixth moment at fixed `n ≥ 2`. -/
theorem StandardizedLaw.fourierLowIntegral_le_finite_triple
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20) :
    fourierLowIntegral P n H ≤
      (finiteLowL0 n Z A g + finiteLowLH n A g * |H|) / Real.sqrt (n : ℝ) +
        finiteLowL2 n A Z M M₆ g / (n : ℝ) :=
  fourierLowIntegral_le_finite_triple_of_taylor P (by omega) H ha hz hg
    (hP.exists_charTaylorRem6_on_Icc hint6 hg hg_hi hM6)
    (hP.norm_marginalCharFun_pow_sub_on_Icc hint6 hn hM hg hg_hi hM6 ha hz)

/-- Bounded-support wrapper for `StandardizedLaw.fourierLowIntegral_le_finite_triple`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.fourierLowIntegral_le_finite_triple_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20) :
    fourierLowIntegral P n H ≤
      (finiteLowL0 n Z A g + finiteLowLH n A g * |H|) / Real.sqrt (n : ℝ) +
        finiteLowL2 n A Z M M₆ g / (n : ℝ) :=
  hP.fourierLowIntegral_le_finite_triple (integrable_sixth_of_ae_abs_le hsupp)
    hn H ha hz hM hM6 hg hg_hi

/-- **Unconditional Proposition `j:fourier:low`(ii) (`sections/fourier.tex`, lines 2028–2033)**
for an actual `StandardizedLaw P` with finite sixth moment across all `n ≥ N > 2`. -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_triangle
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    fourierLowIntegral P n H ≤
      (triangleLowL0 c₀ c₁ Z A g + triangleLowLH c₀ A g * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) := by
  have hn2 : 2 ≤ n := by
    have hlt : (2 : ℕ) < n := by exact_mod_cast (hN2.trans_le hNn)
    omega
  exact fourierLowIntegral_le_uniform_triangle_of_taylor P hN2 hNn H ha hz hg
    hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    (hP.exists_charTaylorRem6_on_Icc hint6 hg hg_hi hM6)
    (hP.norm_marginalCharFun_pow_sub_on_Icc hint6 hn2 hM hg hg_hi hM6 ha hz)

/-- Bounded-support wrapper for `StandardizedLaw.fourierLowIntegral_le_uniform_triangle`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.fourierLowIntegral_le_uniform_triangle_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    fourierLowIntegral P n H ≤
      (triangleLowL0 c₀ c₁ Z A g + triangleLowLH c₀ A g * |H|) / Real.sqrt (n : ℝ) +
        pairedLowL2 A Z M₆ g a₀ b₀ / (n : ℝ) :=
  hP.fourierLowIntegral_le_uniform_triangle (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀

end BerryEsseen
