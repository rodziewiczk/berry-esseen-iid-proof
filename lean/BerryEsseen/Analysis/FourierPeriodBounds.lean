module

public import BerryEsseen.Analysis.FourierExponentialTail
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Trigonometric Sine/Cosine Bounds, Infinite Series Majorants, and Period Decomposition (`j:fourier:high`)

This module proves the deterministic frequency-period estimates on `(highCutoffB, ∞)` for
Proposition `j:fourier:high` (`sections/fourier.tex`, lines 2170–2196):

1. **Elementary trigonometric Taylor and chord bounds:**
   - `sub_cube_div_six_le_sin` (`x - x^3 / 6 ≤ sin x` for `0 ≤ x`) and
     `cos_le_one_sub_sq_div_two_add_pow4_div_24` (`cos x ≤ 1 - x^2 / 2 + x^4 / 24` for all `x : ℝ`).
   - Positivity `0 < highCoreSineSlope r` (`0 < r ≤ 1 / 4`), core bound
     `highCoreSineSlope r * |v| ≤ |sin(π v)|` (`|v| ≤ r`), and wing bound
     `highCoreSineSlope r * r ≤ |sin(π v)|` (`r ≤ |v| ≤ 1 / 2`) via `C6` (`333 / 106 < π < 22 / 7`).
   - Initial half-period lower bounds `23 * u / 24 ≤ sin u` on `[0, 1 / 2]` and
     `23 / 48 ≤ sin u` on `[1 / 2, π / 2]`.

2. **Paired inverse-cube inequality and infinite series remainders (`S_3`, `S_5`):**
   - `paired_inv_cube_zpow_le`: for `1 ≤ j`, `0 < r ≤ 1 / 4`, and `|v| ≤ r`,
     `((j - v)^{-3} + (j + v)^{-3}) / 2 ≤ j^{-3} + 6 * (j - r)^{-5} * v^2`.
   - `tsum_inv_succ_cube_le_highSeriesS3` (`∑_{j ≥ 1} j^{-3} ≤ S_3`) and
     `tsum_inv_succ_sub_pow5_le_highSeriesS5` (`∑_{j ≥ 1} (j - r)^{-5} ≤ S_5(r)`).

3. **Period covering and fixed-`D` half-line integral bound (`T_2`, `T_3`, `T_4`, `T_{4,opt}`, `T_5`):**
   - Measurable covering `highCutoff_Ici_eq_period_cover` of `[highCutoffB, ∞)` by `[0, ℓ / 2]`
     and `⋃_{j ≥ 1} [ℓ(j - 1/2), ℓ(j + 1/2)]` at `ℓ = 2 π / D`.
   - Complete basic and refined bounds on
     `∫_{t > highCutoffB} exp(-v α sin^2(t D / 2)) / t^3 dt` for fixed `D ≥ d > 0`, handling
     possibly empty interval intersections with zero extra assumptions and isolating the exact
     `D^2`-linear factor for conditional expectation on `𝓔`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace BerryEsseen

/-! ## 1. Trigonometric Taylor and sine-slope bounds -/

/-- `sin x ≤ x` for `0 ≤ x`. -/
theorem sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  let f : ℝ → ℝ := fun y => y - Real.sin y
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun y _ => ?_
    have hd : HasDerivAt f (1 - Real.cos y) y :=
      (hasDerivAt_id' y).sub (Real.hasDerivAt_sin y)
    rw [hd.deriv]
    linarith [Real.cos_le_one y]
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0
  linarith [Real.sin_zero]

/-- `1 - x^2 / 2 ≤ cos x` for all `x : ℝ`. -/
theorem one_sub_sq_div_two_le_cos (x : ℝ) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  suffices hnn : ∀ y : ℝ, 0 ≤ y → 1 - y ^ 2 / 2 ≤ Real.cos y by
    have h := hnn |x| (abs_nonneg x)
    rwa [sq_abs, Real.cos_abs] at h
  intro y hy
  let f : ℝ → ℝ := fun t => Real.cos t - (1 - t ^ 2 / 2)
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    have hquad : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (-t) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ) using 1
        dsimp; ring
      convert (hasDerivAt_const t (1 : ℝ)).sub hp using 1
      ring
    have hd : HasDerivAt f (-Real.sin t - (-t)) t := (Real.hasDerivAt_cos t).sub hquad
    rw [hd.deriv]
    linarith [sin_le_self_of_nonneg ht.le]
  have h0 : f 0 ≤ f y := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
  dsimp [f] at h0
  linarith [Real.cos_zero]

/-- Cubic lower bound `x - x^3 / 6 ≤ sin x` for `0 ≤ x`. -/
theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - (t - t ^ 3 / 6)
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t _ => ?_
    have hcub : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - t ^ 2 / 2) t := by
      have hp : HasDerivAt (fun u : ℝ => u ^ 3 / 6) (t ^ 2 / 2) t := by
        convert ((hasDerivAt_id' t).pow 3).div_const (6 : ℝ) using 1
        dsimp; ring
      exact (hasDerivAt_id' t).sub hp
    have hd : HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2)) t :=
      (Real.hasDerivAt_sin t).sub hcub
    rw [hd.deriv]
    linarith [one_sub_sq_div_two_le_cos t]
  have h0 : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0
  linarith [Real.sin_zero]

/-- Quartic upper bound `cos x ≤ 1 - x^2 / 2 + x^4 / 24` for every `x : ℝ`. -/
theorem cos_le_one_sub_sq_div_two_add_pow4_div_24 (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  suffices hnn : ∀ y : ℝ, 0 ≤ y → Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 by
    have h := hnn |x| (abs_nonneg x)
    have h4 : |x| ^ 4 = x ^ 4 := by
      calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
        _ = x ^ 4 := by rw [sq_abs]; ring
    rwa [sq_abs, h4, Real.cos_abs] at h
  intro y hy
  let f : ℝ → ℝ := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t
  have hcont : ContinuousOn f (Set.Ici 0) := by unfold f; fun_prop
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont (by unfold f; fun_prop) fun t ht => ?_
    rw [interior_Ici] at ht
    have hpoly : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
      have hp2 : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := by
        convert ((hasDerivAt_id' t).pow 2).div_const (2 : ℝ) using 1
        dsimp; ring
      have hp4 : HasDerivAt (fun u : ℝ => u ^ 4 / 24) (t ^ 3 / 6) t := by
        convert ((hasDerivAt_id' t).pow 4).div_const (24 : ℝ) using 1
        dsimp; ring
      convert ((hasDerivAt_const t (1 : ℝ)).sub hp2).add hp4 using 1
      ring
    have hd : HasDerivAt f ((-t + t ^ 3 / 6) - (-Real.sin t)) t :=
      hpoly.sub (Real.hasDerivAt_cos t)
    rw [hd.deriv]
    linarith [sub_cube_div_six_le_sin ht.le]
  have h0 : f 0 ≤ f y := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
  dsimp [f] at h0
  linarith [Real.cos_zero]

/-- Monotonicity of `Real.sin` on `[0, π / 2]`. -/
theorem monotoneOn_sin_Icc_zero_pi_div_two :
    MonotoneOn Real.sin (Set.Icc 0 (Real.pi / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
    Real.continuous_sin.continuousOn (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [Real.deriv_sin]
  exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hx.1], hx.2.le⟩

/-- Strict positivity `0 < highCoreSineSlope r` for `|r| ≤ 1 / 4`. -/
theorem highCoreSineSlope_pos_of_abs_le {r : ℝ} (hr : |r| ≤ 1 / 4) :
    0 < highCoreSineSlope r := by
  unfold highCoreSineSlope
  have hr2 : r ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg r]
  have hnum : (22 / 7 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 2 / 6 < 333 / 106 := by norm_num
  have hle : (22 / 7 : ℝ) ^ 3 * r ^ 2 / 6 ≤ (22 / 7 : ℝ) ^ 3 * (1 / 4 : ℝ) ^ 2 / 6 := by
    gcongr
  linarith

/-- Strict positivity `0 < highCoreSineSlope r` for `0 < r ≤ 1 / 4` (`sections/fourier.tex`,
line 2107). -/
theorem highCoreSineSlope_pos {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    0 < highCoreSineSlope r :=
  highCoreSineSlope_pos_of_abs_le (by rw [abs_of_pos hr0]; exact hr)

/-- Core sine bound `highCoreSineSlope r * |v| ≤ |sin(π v)|` for `0 < r ≤ 1 / 4` and `|v| ≤ r`
(`sections/fourier.tex`, lines 2179–2180). -/
theorem highCoreSineSlope_mul_abs_le_abs_sin_pi {r v : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hv : |v| ≤ r) :
    highCoreSineSlope r * |v| ≤ |Real.sin (Real.pi * v)| := by
  set w := |v|
  have hw0 : 0 ≤ w := abs_nonneg v
  have habs_sin : |Real.sin (Real.pi * v)| = |Real.sin (Real.pi * w)| := by
    dsimp only [w]
    rcases le_total 0 v with hv_nn | hv_np
    · rw [abs_of_nonneg hv_nn]
    · rw [abs_of_nonpos hv_np, mul_neg, Real.sin_neg, abs_neg]
  rw [habs_sin]
  have hpi_w_nn : 0 ≤ Real.pi * w := mul_nonneg Real.pi_pos.le hw0
  have hpi_w_le : Real.pi * w ≤ Real.pi / 2 := by
    have h1 : w ≤ 1 / 2 := hv.trans (hr.trans (by norm_num))
    nlinarith [Real.pi_pos]
  have hsin_nn : 0 ≤ Real.sin (Real.pi * w) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_w_nn (by linarith [Real.pi_pos])
  rw [abs_of_nonneg hsin_nn]
  have hcub := sub_cube_div_six_le_sin hpi_w_nn
  have hpi_hi : Real.pi ^ 3 ≤ (22 / 7 : ℝ) ^ 3 := by
    gcongr
    exact pi_lt_twenty_two_div_seven.le
  have hw2 : w ^ 2 ≤ r ^ 2 := by gcongr
  have hprod : Real.pi ^ 3 * w ^ 2 ≤ (22 / 7 : ℝ) ^ 3 * r ^ 2 :=
    mul_le_mul hpi_hi hw2 (sq_nonneg w) (by positivity)
  have hslope : highCoreSineSlope r ≤ Real.pi - Real.pi ^ 3 * w ^ 2 / 6 := by
    unfold highCoreSineSlope
    linarith [certConstPi_lower, hr0]
  calc
    highCoreSineSlope r * w ≤ (Real.pi - Real.pi ^ 3 * w ^ 2 / 6) * w :=
      mul_le_mul_of_nonneg_right hslope hw0
    _ = Real.pi * w - (Real.pi * w) ^ 3 / 6 := by ring
    _ ≤ Real.sin (Real.pi * w) := hcub

/-- Wing sine bound `highCoreSineSlope r * r ≤ |sin(π v)|` for `0 < r ≤ 1 / 4` and
`r ≤ |v| ≤ 1 / 2` (`sections/fourier.tex`, line 2185). -/
theorem highCoreSineSlope_mul_le_abs_sin_pi_of_wing {r v : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hvr : r ≤ |v|) (hv : |v| ≤ 1 / 2) :
    highCoreSineSlope r * r ≤ |Real.sin (Real.pi * v)| := by
  set w := |v|
  have habs_sin : |Real.sin (Real.pi * v)| = |Real.sin (Real.pi * w)| := by
    dsimp only [w]
    rcases le_total 0 v with hv_nn | hv_np
    · rw [abs_of_nonneg hv_nn]
    · rw [abs_of_nonpos hv_np, mul_neg, Real.sin_neg, abs_neg]
  rw [habs_sin]
  have hpi_r_mem : Real.pi * r ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hpi_w_mem : Real.pi * w ∈ Set.Icc 0 (Real.pi / 2) :=
    ⟨by positivity, by nlinarith [Real.pi_pos]⟩
  have hmono : Real.sin (Real.pi * r) ≤ Real.sin (Real.pi * w) :=
    monotoneOn_sin_Icc_zero_pi_div_two hpi_r_mem hpi_w_mem
      (mul_le_mul_of_nonneg_left hvr Real.pi_pos.le)
  have hsin_r_nn : 0 ≤ Real.sin (Real.pi * r) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_r_mem.1 (by linarith [Real.pi_pos, hpi_r_mem.2])
  have hsin_w_nn : 0 ≤ Real.sin (Real.pi * w) := hsin_r_nn.trans hmono
  rw [abs_of_nonneg hsin_w_nn]
  have hcore := highCoreSineSlope_mul_abs_le_abs_sin_pi hr0 hr (by rw [abs_of_pos hr0])
  rw [abs_of_pos hr0, abs_of_nonneg hsin_r_nn] at hcore
  exact hcore.trans hmono

/-- Initial half-period lower piece bound `23 * u / 24 ≤ sin u` for `u ∈ [0, 1 / 2]`
(`sections/fourier.tex`, line 2191). -/
theorem sin_ge_23_mul_div_24 {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    23 * u / 24 ≤ Real.sin u := by
  have hcub := sub_cube_div_six_le_sin hu.1
  have hu2 : u ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
  have hu3 : u ^ 3 ≤ u / 4 := by nlinarith [hu.1, hu2]
  linarith

/-- Initial half-period upper piece bound `23 / 48 ≤ sin u` for `u ∈ [1 / 2, π / 2]`
(`sections/fourier.tex`, line 2194). -/
theorem sin_ge_23_div_48 {u : ℝ} (hu : u ∈ Set.Icc (1 / 2 : ℝ) (Real.pi / 2)) :
    (23 / 48 : ℝ) ≤ Real.sin u := by
  have hhalf_le_pi2 : (1 / 2 : ℝ) ≤ Real.pi / 2 := by linarith [certConstPi_lower]
  have hmono : Real.sin (1 / 2 : ℝ) ≤ Real.sin u :=
    monotoneOn_sin_Icc_zero_pi_div_two ⟨by norm_num, hhalf_le_pi2⟩
      ⟨by linarith [hu.1], hu.2⟩ hu.1
  have hhalf : (23 / 48 : ℝ) ≤ Real.sin (1 / 2 : ℝ) := by
    have h := sin_ge_23_mul_div_24 (u := (1 / 2 : ℝ)) ⟨by norm_num, le_rfl⟩
    linarith
  exact hhalf.trans hmono

/-! ## 2. Paired inverse-cube bound and infinite series bounds `S_3`, `S_5` -/

/-- Paired inverse-cube bound (`inv`/`pow` form): for `1 ≤ j`, `0 < r ≤ 1 / 4`, and `|v| ≤ r`,
`(((j - v)^3)⁻¹ + ((j + v)^3)⁻¹) / 2 ≤ (j^3)⁻¹ + 6 * ((j - r)^5)⁻¹ * v^2`. -/
theorem paired_inv_cube_le {j : ℕ} (hj : 1 ≤ j) {r v : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hv : |v| ≤ r) :
    ((((j : ℝ) - v) ^ 3)⁻¹ + (((j : ℝ) + v) ^ 3)⁻¹) / 2 ≤
      ((j : ℝ) ^ 3)⁻¹ + 6 * (((j : ℝ) - r) ^ 5)⁻¹ * v ^ 2 := by
  set x : ℝ := (j : ℝ)
  have hx1 : 1 ≤ x := by dsimp [x]; exact_mod_cast hj
  have hv_le : -r ≤ v ∧ v ≤ r := abs_le.mp hv
  have hxr : 0 < x - r := by linarith
  have hxm : 0 < x - v := by linarith
  have hxp : 0 < x + v := by linarith
  have hx0 : 0 < x := by linarith
  have hv2_r2 : v ^ 2 ≤ r ^ 2 := by
    rw [← sq_abs]
    gcongr
  have hv2_x2 : v ^ 2 ≤ x ^ 2 := hv2_r2.trans (by nlinarith)
  have hnum_le :
      (((x + v) ^ 3 + (x - v) ^ 3) * x ^ 3 - 2 * ((x - v) * (x + v)) ^ 3) ≤
        12 * x ^ 4 * v ^ 2 := by
    have hid :
        12 * x ^ 4 * v ^ 2 -
            (((x + v) ^ 3 + (x - v) ^ 3) * x ^ 3 - 2 * ((x - v) * (x + v)) ^ 3) =
          2 * v ^ 4 * (3 * x ^ 2 - v ^ 2) := by ring
    have hnn : 0 ≤ 2 * v ^ 4 * (3 * x ^ 2 - v ^ 2) :=
      mul_nonneg (by positivity) (by nlinarith)
    linarith
  have hden_ge : x * (x - r) ^ 5 ≤ ((x - v) * (x + v)) ^ 3 := by
    have hstep1 : x * (x - r) ^ 2 ≤ (x + r) ^ 3 := by
      have hid : (x + r) ^ 3 - x * (x - r) ^ 2 = 5 * x ^ 2 * r + 2 * x * r ^ 2 + r ^ 3 := by
        ring
      have hnn : 0 ≤ 5 * x ^ 2 * r + 2 * x * r ^ 2 + r ^ 3 := by positivity
      linarith
    have hstep2 : x * (x - r) ^ 5 ≤ (x ^ 2 - r ^ 2) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 (pow_nonneg hxr.le 3)
      calc
        x * (x - r) ^ 5 = (x - r) ^ 3 * (x * (x - r) ^ 2) := by ring
        _ ≤ (x - r) ^ 3 * (x + r) ^ 3 := hmul
        _ = (x ^ 2 - r ^ 2) ^ 3 := by ring
    have hstep3 : (x ^ 2 - r ^ 2) ^ 3 ≤ (x ^ 2 - v ^ 2) ^ 3 := by
      have hsub : 0 ≤ x ^ 2 - r ^ 2 := by nlinarith
      gcongr
    calc
      x * (x - r) ^ 5 ≤ (x ^ 2 - v ^ 2) ^ 3 := hstep2.trans hstep3
      _ = ((x - v) * (x + v)) ^ 3 := by ring
  have hcross :
      (((x + v) ^ 3 + (x - v) ^ 3) * x ^ 3 - 2 * ((x - v) * (x + v)) ^ 3) * (x - r) ^ 5 ≤
        12 * v ^ 2 * x ^ 3 * ((x - v) * (x + v)) ^ 3 := by
    calc
      (((x + v) ^ 3 + (x - v) ^ 3) * x ^ 3 - 2 * ((x - v) * (x + v)) ^ 3) * (x - r) ^ 5 ≤
          (12 * x ^ 4 * v ^ 2) * (x - r) ^ 5 :=
        mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = 12 * v ^ 2 * x ^ 3 * (x * (x - r) ^ 5) := by ring
      _ ≤ 12 * v ^ 2 * x ^ 3 * ((x - v) * (x + v)) ^ 3 :=
        mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hden_pos : 0 < 2 * x ^ 3 * (x - v) ^ 3 * (x + v) ^ 3 * (x - r) ^ 5 := by positivity
  suffices hdiff :
      0 ≤ (x ^ 3)⁻¹ + 6 * ((x - r) ^ 5)⁻¹ * v ^ 2 -
        ((((x - v) ^ 3)⁻¹ + ((x + v) ^ 3)⁻¹) / 2) by
    linarith
  have hrew :
      (x ^ 3)⁻¹ + 6 * ((x - r) ^ 5)⁻¹ * v ^ 2 -
          ((((x - v) ^ 3)⁻¹ + ((x + v) ^ 3)⁻¹) / 2) =
        (12 * v ^ 2 * x ^ 3 * ((x - v) * (x + v)) ^ 3 -
          (((x + v) ^ 3 + (x - v) ^ 3) * x ^ 3 - 2 * ((x - v) * (x + v)) ^ 3) * (x - r) ^ 5) /
          (2 * x ^ 3 * (x - v) ^ 3 * (x + v) ^ 3 * (x - r) ^ 5) := by
    field_simp [hx0.ne', hxm.ne', hxp.ne', hxr.ne']
    ring
  rw [hrew]
  exact div_nonneg (by linarith) hden_pos.le

/-- Paired inverse-cube bound (`zpow` form, `sections/fourier.tex`, line 2181):
for `1 ≤ j`, `0 < r ≤ 1 / 4`, and `|v| ≤ r`,
`(((j - v)^{-3} + (j + v)^{-3}) / 2 ≤ j^{-3} + 6 * (j - r)^{-5} * v^2`. -/
theorem paired_inv_cube_zpow_le {j : ℕ} (hj : 1 ≤ j) {r v : ℝ}
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hv : |v| ≤ r) :
    (((j : ℝ) - v) ^ (-3 : ℤ) + ((j : ℝ) + v) ^ (-3 : ℤ)) / 2 ≤
      (j : ℝ) ^ (-3 : ℤ) + 6 * ((j : ℝ) - r) ^ (-5 : ℤ) * v ^ 2 := by
  have hz3 : ∀ y : ℝ, y ^ (-3 : ℤ) = (y ^ 3)⁻¹ := fun y => by
    rw [show (-3 : ℤ) = -(3 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  have hz5 : ∀ y : ℝ, y ^ (-5 : ℤ) = (y ^ 5)⁻¹ := fun y => by
    rw [show (-5 : ℤ) = -(5 : ℕ) by norm_num, zpow_neg, zpow_natCast]
  rw [hz3, hz3, hz3, hz5]
  exact paired_inv_cube_le hj hr0 hr hv

/-- Helper: reindex `Finset.range 20` sum `(j + 1)` to `Finset.Icc 1 20`. -/
private theorem sum_range_twenty_succ_eq_Icc (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range 20, f (j + 1)) = ∑ j ∈ Finset.Icc (1 : ℕ) 20, f j := by
  have h1 : Finset.Icc (1 : ℕ) 20 = (Finset.range 20).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · intro hm; exact ⟨m - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [h1, Finset.sum_map]
  rfl

/-- Helper telescoping bound for the inverse-cube tail beyond `20`. -/
private theorem sum_range_inv_cube_tail_le (K : ℕ) :
    (∑ k ∈ Finset.range K, (((k + 20 + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤ 1 / 800 := by
  let g : ℕ → ℝ := fun k => 1 / (2 * ((k + 20 : ℕ) : ℝ) ^ 2)
  have hterm : ∀ k : ℕ, (((k + 20 + 1 : ℕ) : ℝ) ^ 3)⁻¹ ≤ g k - g (k + 1) := by
    intro k
    dsimp only [g]
    set y : ℝ := ((k + 20 : ℕ) : ℝ)
    have hy : 20 ≤ y := by dsimp [y]; exact_mod_cast Nat.le_add_left 20 k
    have hy0 : 0 < y := by linarith
    have hy1 : 0 < y + 1 := by linarith
    have hcast1 : ((k + 20 + 1 : ℕ) : ℝ) = y + 1 := by dsimp [y]; push_cast; ring
    rw [hcast1]
    suffices hdiff : 0 ≤ 1 / (2 * y ^ 2) - 1 / (2 * (y + 1) ^ 2) - ((y + 1) ^ 3)⁻¹ by linarith
    have hrew :
        1 / (2 * y ^ 2) - 1 / (2 * (y + 1) ^ 2) - ((y + 1) ^ 3)⁻¹ =
          (3 * y + 1) / (2 * y ^ 2 * (y + 1) ^ 3) := by
      field_simp [hy0.ne', hy1.ne']; ring
    rw [hrew]; positivity
  calc
    (∑ k ∈ Finset.range K, (((k + 20 + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤
        ∑ k ∈ Finset.range K, (g k - g (k + 1)) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = g 0 - g K := Finset.sum_range_sub' g K
    _ ≤ 1 / 800 := by
      dsimp only [g]
      have hnn : 0 ≤ 1 / (2 * ((K + 20 : ℕ) : ℝ) ^ 2) := by positivity
      have h0 : (1 / (2 * ((0 + 20 : ℕ) : ℝ) ^ 2) : ℝ) = 1 / 800 := by norm_num
      linarith

/-- Summability of `j ↦ ((j + 1 : ℝ)^3)⁻¹`. -/
theorem summable_inv_succ_cube :
    Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ 3)⁻¹) := by
  suffices htail : Summable (fun k : ℕ => (((k + 20 + 1 : ℕ) : ℝ) ^ 3)⁻¹) by
    exact (summable_nat_add_iff 20).mp htail
  exact summable_of_sum_range_le (fun k => by positivity) sum_range_inv_cube_tail_le

/-- Infinite series bound `∑_{j ≥ 1} j^{-3} ≤ highSeriesS3` (`sections/fourier.tex`, line 2108). -/
theorem tsum_inv_succ_cube_le_highSeriesS3 :
    (∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 3)⁻¹) ≤ highSeriesS3 := by
  rw [← summable_inv_succ_cube.sum_add_tsum_nat_add 20]
  unfold highSeriesS3
  rw [sum_range_twenty_succ_eq_Icc (fun j => ((j : ℝ) ^ 3)⁻¹)]
  gcongr
  have htail : Summable (fun k : ℕ => (((k + 20 + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
    (summable_nat_add_iff 20).mpr summable_inv_succ_cube
  exact htail.tsum_le_of_sum_range_le sum_range_inv_cube_tail_le

/-- Helper telescoping inequality `((y + 1)^5)⁻¹ ≤ ((y^4)⁻¹ - ((y + 1)^4)⁻¹) / 4` for `0 < y`. -/
private theorem inv_pow5_le_quarter_sub_inv_pow4 {y : ℝ} (hy : 0 < y) :
    ((y + 1) ^ 5)⁻¹ ≤ ((y ^ 4)⁻¹ - ((y + 1) ^ 4)⁻¹) / 4 := by
  have hy1 : 0 < y + 1 := by linarith
  suffices hdiff : 0 ≤ ((y ^ 4)⁻¹ - ((y + 1) ^ 4)⁻¹) / 4 - ((y + 1) ^ 5)⁻¹ by linarith
  have hrew :
      ((y ^ 4)⁻¹ - ((y + 1) ^ 4)⁻¹) / 4 - ((y + 1) ^ 5)⁻¹ =
        (10 * y ^ 3 + 10 * y ^ 2 + 5 * y + 1) / (4 * y ^ 4 * (y + 1) ^ 5) := by
    field_simp [hy.ne', hy1.ne']
    ring
  rw [hrew]
  positivity

/-- Helper telescoping bound for the shifted inverse-fifth tail beyond `20`. -/
private theorem sum_range_inv_sub_pow5_tail_le {r : ℝ} (hr : r ≤ 1 / 4) (K : ℕ) :
    (∑ k ∈ Finset.range K, ((((k + 20 + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹) ≤ ((20 - r) ^ 4)⁻¹ / 4 := by
  let g : ℕ → ℝ := fun k => ((((k + 20 : ℕ) : ℝ) - r) ^ 4)⁻¹ / 4
  have hterm : ∀ k : ℕ, ((((k + 20 + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹ ≤ g k - g (k + 1) := by
    intro k
    dsimp only [g]
    set y : ℝ := ((k + 20 : ℕ) : ℝ) - r
    have hy : 0 < y := by
      have hk : (20 : ℝ) ≤ ((k + 20 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 20 k
      dsimp [y]; linarith
    have hc1 : ((k + 20 + 1 : ℕ) : ℝ) - r = y + 1 := by dsimp [y]; push_cast; ring
    rw [hc1]
    linarith [inv_pow5_le_quarter_sub_inv_pow4 hy]
  calc
    (∑ k ∈ Finset.range K, ((((k + 20 + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹) ≤
        ∑ k ∈ Finset.range K, (g k - g (k + 1)) :=
      Finset.sum_le_sum fun k _ => hterm k
    _ = g 0 - g K := Finset.sum_range_sub' g K
    _ ≤ ((20 - r) ^ 4)⁻¹ / 4 := by
      dsimp only [g]
      have hk : (20 : ℝ) ≤ ((K + 20 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 20 K
      have hpos : 0 < ((K + 20 : ℕ) : ℝ) - r := by linarith
      have hnn : 0 ≤ ((((K + 20 : ℕ) : ℝ) - r) ^ 4)⁻¹ / 4 := by positivity
      have h0 : (((0 + 20 : ℕ) : ℝ) - r) = 20 - r := by push_cast; ring
      rw [h0]
      linarith

/-- Summability of `j ↦ (((j + 1 : ℝ) - r)^5)⁻¹` for `r ≤ 1 / 4`. -/
theorem summable_inv_succ_sub_pow5 {r : ℝ} (hr : r ≤ 1 / 4) :
    Summable (fun j : ℕ => ((((j + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹) := by
  suffices htail : Summable (fun k : ℕ => ((((k + 20 + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹) by
    exact (summable_nat_add_iff 20).mp htail
  refine summable_of_sum_range_le
    (fun k => by
      have hk : (1 : ℝ) ≤ ((k + 20 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
      have : 0 < ((k + 20 + 1 : ℕ) : ℝ) - r := by linarith
      positivity)
    (sum_range_inv_sub_pow5_tail_le hr)

/-- Shifted inverse-fifth series bound `∑_{j ≥ 1} (j - r)^{-5} ≤ highSeriesS5 r` for `0 < r ≤ 1 / 4`
(`sections/fourier.tex`, line 2109). -/
theorem tsum_inv_succ_sub_pow5_le_highSeriesS5 {r : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    (∑' j : ℕ, ((((j + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹) ≤ highSeriesS5 r := by
  rcases lt_iff_le_and_ne.mp hr0 with ⟨_, _⟩
  have hsum := summable_inv_succ_sub_pow5 hr
  rw [← hsum.sum_add_tsum_nat_add 20]
  unfold highSeriesS5
  rw [sum_range_twenty_succ_eq_Icc (fun j => (((j : ℝ) - r) ^ 5)⁻¹)]
  gcongr
  have htail : Summable (fun k : ℕ => ((((k + 20 + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹) :=
    (summable_nat_add_iff 20).mpr hsum
  exact htail.tsum_le_of_sum_range_le (sum_range_inv_sub_pow5_tail_le hr)

/-- Strict positivity `0 < highSeriesS3`. -/
theorem highSeriesS3_pos : 0 < highSeriesS3 := by
  unfold highSeriesS3
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 20, ((j : ℝ) ^ 3)⁻¹ :=
    Finset.sum_nonneg fun j _ => by positivity
  linarith

/-- Strict positivity `0 < highSeriesS5 r` for `r ≤ 1 / 4`. -/
theorem highSeriesS5_pos {r : ℝ} (hr : r ≤ 1 / 4) : 0 < highSeriesS5 r := by
  unfold highSeriesS5
  have hsum : 0 ≤ ∑ j ∈ Finset.Icc (1 : ℕ) 20, (((j : ℝ) - r) ^ 5)⁻¹ := by
    refine Finset.sum_nonneg fun j hj => ?_
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have : 0 < (j : ℝ) - r := by linarith
    positivity
  have h20 : 0 < 20 - r := by linarith
  have hrem : 0 < ((20 - r) ^ 4)⁻¹ / 4 := by positivity
  linarith

/-! ## 3. Half-line Gaussian second moment and period covering -/

/-- Exact half-line Gaussian second moment `∫_{0}^{∞} w^2 exp(-β w^2) dw = √(π / β) / (4 β)`
for `0 < β`. -/
theorem integral_Ioi_zero_sq_mul_exp_neg_mul_sq {β : ℝ} (hβ : 0 < β) :
    (∫ w in Set.Ioi (0 : ℝ), w ^ 2 * Real.exp (-β * w ^ 2)) =
      Real.sqrt (Real.pi / β) / (4 * β) := by
  let F : ℝ → ℝ := fun w => -w * Real.exp (-β * w ^ 2) / (2 * β)
  let F' : ℝ → ℝ := fun w => (w ^ 2 - 1 / (2 * β)) * Real.exp (-β * w ^ 2)
  have hderiv : ∀ w ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' w) w := by
    intro w _
    have h1 : HasDerivAt (fun y : ℝ => -y) (-1) w := by
      convert (hasDerivAt_id' w).const_mul (-1 : ℝ) using 1
      · funext y; ring
      · ring
    have hprod := (h1.mul (hasDerivAt_exp_neg_mul_sq β w)).div_const (2 * β)
    convert hprod using 1
    dsimp [F']
    field_simp [hβ.ne']
    ring
  have hF_int : IntegrableOn F (Set.Ioi 0) := by
    have h1 : IntegrableOn (fun x : ℝ => -1 / (2 * β) * (x ^ 1 * Real.exp (-β * x ^ 2)))
        (Set.Ioi 0) :=
      (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1 hβ le_rfl).const_mul (-1 / (2 * β))
    refine h1.congr_fun (fun w _ => ?_) measurableSet_Ioi
    dsimp [F]; ring
  have h2 := integrableOn_pow_mul_exp_neg_mul_sq_Ioi 2 hβ le_rfl
  have h0 : IntegrableOn (fun x : ℝ => 1 / (2 * β) * (x ^ 0 * Real.exp (-β * x ^ 2)))
      (Set.Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 0 hβ le_rfl).const_mul (1 / (2 * β))
  have hF'_int : IntegrableOn F' (Set.Ioi 0) := by
    refine (h2.sub h0).congr_fun (fun w _ => ?_) measurableSet_Ioi
    dsimp [F']; ring
  have htend : Tendsto F atTop (nhds 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (fun w hw => hderiv w (le_of_lt hw)) hF'_int hF_int
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hF'_int htend
  have h0_eval : 0 - F 0 = 0 := by simp [F]
  rw [h0_eval] at hftc
  have h0_int : IntegrableOn (fun w : ℝ => Real.exp (-β * w ^ 2)) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_exp_neg_mul_sq_Ioi 0 hβ le_rfl
  have hsub :
      (∫ w in Set.Ioi (0 : ℝ), F' w) =
        (∫ w in Set.Ioi (0 : ℝ), w ^ 2 * Real.exp (-β * w ^ 2)) -
          (1 / (2 * β)) * (∫ w in Set.Ioi (0 : ℝ), Real.exp (-β * w ^ 2)) := by
    have heq : F' = fun w : ℝ =>
        w ^ 2 * Real.exp (-β * w ^ 2) - (1 / (2 * β)) * Real.exp (-β * w ^ 2) := by
      funext w; dsimp [F']; ring
    rw [heq, integral_sub h2 (h0_int.const_mul _), integral_const_mul]
  rw [hsub, integral_gaussian_Ioi β] at hftc
  have hrew : 1 / (2 * β) * (Real.sqrt (Real.pi / β) / 2) =
      Real.sqrt (Real.pi / β) / (4 * β) := by ring
  linarith [hftc, hrew]

/-- Helper: every `t > ℓ / 2` (`0 < ℓ`) lies in a unique half-open period
`Set.Ioc (ℓ * ((j + 1) - 1 / 2)) (ℓ * ((j + 1) + 1 / 2))`. -/
private theorem mem_iUnion_period_Ioc_of_gt {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : ℓ / 2 < t) :
    ∃ j : ℕ, t ∈ Set.Ioc (ℓ * (((j + 1 : ℕ) : ℝ) - 1 / 2))
      (ℓ * (((j + 1 : ℕ) : ℝ) + 1 / 2)) := by
  set u : ℝ := t / ℓ - 1 / 2
  have hu : 0 < u := by
    dsimp [u]
    have hdiv : 1 / 2 < t / ℓ := by
      rw [lt_div_iff₀ hℓ]
      linarith
    linarith
  set m : ℕ := ⌈u⌉₊
  have hm_pos : 0 < m := Nat.ceil_pos.mpr hu
  refine ⟨m - 1, ?_, ?_⟩
  · have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    rw [hm_eq]
    have hlt_u : ((m - 1 : ℕ) : ℝ) < u := by
      by_contra hle
      push Not at hle
      have hceil : m ≤ m - 1 := Nat.ceil_le.mpr hle
      omega
    have hcast : ((m : ℝ) - 1 / 2) = ((m - 1 : ℕ) : ℝ) + 1 / 2 := by
      have : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast hm_eq.symm
      linarith
    have hdiv_lt : (m : ℝ) - 1 / 2 < t / ℓ := by
      dsimp [u] at hlt_u
      linarith
    rw [lt_div_iff₀ hℓ] at hdiv_lt
    linarith
  · have hm_eq : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    rw [hm_eq]
    have hle_m : u ≤ (m : ℝ) := Nat.le_ceil u
    have hdiv_le : t / ℓ ≤ (m : ℝ) + 1 / 2 := by
      dsimp [u] at hle_m
      linarith
    rw [div_le_iff₀ hℓ] at hdiv_le
    linarith

/-- Measurable closed-period covering of `[highCutoffB, ∞)` by `[0, ℓ / 2]` and
`⋃_{j ≥ 1} [ℓ(j - 1/2), ℓ(j + 1/2)]` at `ℓ = 2 π / D` (`sections/fourier.tex`, lines 2177–2179). -/
theorem highCutoff_Ici_eq_period_cover {D : ℝ} (hD : 0 < D) :
    let ℓ := 2 * Real.pi / D
    Set.Ici highCutoffB =
      (Set.Ici highCutoffB ∩ Set.Icc 0 (ℓ / 2)) ∪
        ⋃ j : ℕ,
          (Set.Ici highCutoffB ∩
            Set.Icc (ℓ * (((j + 1 : ℕ) : ℝ) - 1 / 2)) (ℓ * (((j + 1 : ℕ) : ℝ) + 1 / 2))) := by
  intro ℓ
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  ext t
  constructor
  · intro ht
    have ht_nn : 0 ≤ t := by
      unfold highCutoffB at ht
      linarith [Set.mem_Ici.mp ht]
    rcases le_or_gt t (ℓ / 2) with hle | hgt
    · exact Or.inl ⟨ht, ⟨ht_nn, hle⟩⟩
    · obtain ⟨j, hj1, hj2⟩ := mem_iUnion_period_Ioc_of_gt hℓ hgt
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨ht, ⟨hj1.le, hj2⟩⟩⟩)
  · rintro (⟨ht, _⟩ | ht)
    · exact ht
    · rcases Set.mem_iUnion.mp ht with ⟨_, ht_b, _⟩
      exact ht_b

/-- Integrability of `t ↦ exp(-v * α * sin(t * D / 2)^2) / t^3` on `(highCutoffB, ∞)` for
`0 ≤ v` and `0 ≤ α`. -/
theorem integrableOn_exp_neg_sin_sq_div_cube {v α : ℝ} (hv : 0 ≤ v) (hα : 0 ≤ α) (D : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3)
      (Set.Ioi highCutoffB) := by
  have hb : 0 < highCutoffB := by unfold highCutoffB; norm_num
  have hdom := integrableOn_inv_cube_Ioi hb
  have hm : Measurable (fun t : ℝ => Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3) := by
    measurability
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := hb.trans ht
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos ht_pos 3))]
  have hexp_le : Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ v * α * Real.sin (t * D / 2) ^ 2 := by positivity
    linarith
  exact div_le_div_of_nonneg_right hexp_le (pow_pos ht_pos 3).le

/-! ## 4. First half-period (`T_4`, `T_{4,opt}`, `T_5`) and period core/wings (`T_2`, `T_3`) -/

/-- First half-period refined bound (`T_4`/`T_{4,opt}` and `T_5`, `sections/fourier.tex`,
lines 2188–2195), handling possibly empty intersections without extra hypotheses. -/
theorem integral_halfPeriod_refined_le {v α d D : ℝ}
    (hv : 0 < v) (hα : 0 < α) (hd : 0 < d) (hdD : d ≤ D) :
    let ℓ := 2 * Real.pi / D
    (∫ t in Set.Ioi highCutoffB ∩ Set.Iic (ℓ / 2),
        Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3) ≤
      (min (highTerm4 α d v) (highTerm4Opt α d v) + highTerm5 α v) / Real.sqrt v := by
  intro ℓ
  have hD : 0 < D := hd.trans_le hdD
  have hb : 0 < highCutoffB := by unfold highCutoffB; norm_num
  set g : ℝ → ℝ := fun t => Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3
  set S₀ : Set ℝ := Set.Ioi highCutoffB ∩ Set.Iic (ℓ / 2)
  set S_low : Set ℝ := S₀ ∩ Set.Iic (1 / D)
  set S_high : Set ℝ := S₀ ∩ Set.Ioi (1 / D)
  have hS_union : S₀ = S_low ∪ S_high := by
    ext t
    simp only [S₀, S_low, S_high, Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
    exact ⟨fun ht => (le_or_gt t (1 / D)).imp (fun h => ⟨ht, h⟩) (fun h => ⟨ht, h⟩),
      fun h => h.elim And.left And.left⟩
  have hS_disj : Disjoint S_low S_high :=
    Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h1.2 h2.2
  have hg_int_b : IntegrableOn g (Set.Ioi highCutoffB) :=
    integrableOn_exp_neg_sin_sq_div_cube hv.le hα.le D
  have hsplit : (∫ t in S₀, g t) = (∫ t in S_low, g t) + (∫ t in S_high, g t) := by
    rw [hS_union, setIntegral_union hS_disj (measurableSet_Ioi.inter measurableSet_Iic |>.inter measurableSet_Ioi)
      (hg_int_b.mono_set (Set.inter_subset_left.trans Set.inter_subset_left))
      (hg_int_b.mono_set (Set.inter_subset_left.trans Set.inter_subset_left))]
  -- Bound `S_low` by `min(T_4, T_{4,opt}) / √v`:
  set κ := highHalfPeriodKappa α d
  have hκ : 0 < κ := by unfold κ highHalfPeriodKappa; positivity
  have hlow_to_gauss :
      (∫ t in S_low, g t) ≤ ∫ t in Set.Ioi highCutoffB, Real.exp (-v * κ * t ^ 2) / t ^ 3 := by
    have hmajor_int : IntegrableOn (fun t : ℝ => Real.exp (-v * κ * t ^ 2) / t ^ 3)
        (Set.Ioi highCutoffB) := integrableOn_exp_div_cube hv hκ hb
    have hstep1 : (∫ t in S_low, g t) ≤
        ∫ t in S_low, Real.exp (-v * κ * t ^ 2) / t ^ 3 := by
      refine setIntegral_mono_on
        (hg_int_b.mono_set (Set.inter_subset_left.trans Set.inter_subset_left))
        (hmajor_int.mono_set (Set.inter_subset_left.trans Set.inter_subset_left))
        ((measurableSet_Ioi.inter measurableSet_Iic).inter measurableSet_Iic) fun t ht => ?_
      have ht_b : highCutoffB < t := ht.1.1
      have ht_pos : 0 < t := hb.trans ht_b
      have ht_1D : t ≤ 1 / D := ht.2
      have hu_mem : t * D / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := by
        refine ⟨by positivity, ?_⟩
        have hmul : t * D ≤ 1 := (le_div_iff₀ hD).mp ht_1D
        linarith
      have hsin_ge : (23 / 48 : ℝ) * D * t ≤ Real.sin (t * D / 2) := by
        have h23 := sin_ge_23_mul_div_24 hu_mem
        linarith
      have hsin_sq : ((23 / 48 : ℝ) * d * t) ^ 2 ≤ Real.sin (t * D / 2) ^ 2 := by
        have hd_le : (23 / 48 : ℝ) * d * t ≤ (23 / 48 : ℝ) * D * t := by gcongr
        have hnn : 0 ≤ (23 / 48 : ℝ) * d * t := by positivity
        exact sq_le_sq' (by linarith [hnn, hd_le.trans hsin_ge]) (hd_le.trans hsin_ge)
      have hκ_le : κ * t ^ 2 ≤ α * Real.sin (t * D / 2) ^ 2 := by
        calc
          κ * t ^ 2 = α * ((23 / 48 : ℝ) * d * t) ^ 2 := by
            unfold κ highHalfPeriodKappa; ring
          _ ≤ α * Real.sin (t * D / 2) ^ 2 := mul_le_mul_of_nonneg_left hsin_sq hα.le
      have hexp : Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) ≤ Real.exp (-v * κ * t ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact div_le_div_of_nonneg_right hexp (pow_pos ht_pos 3).le
    refine hstep1.trans (setIntegral_mono_set hmajor_int ?_ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hb.trans ht
      positivity
    · exact Filter.Eventually.of_forall fun t ht => ht.1.1
  have hI_le_T4 :
      (∫ t in Set.Ioi highCutoffB, Real.exp (-v * κ * t ^ 2) / t ^ 3) ≤
        highTerm4 α d v / Real.sqrt v := by
    have h1 := integrableOn_exp_div_cube hv hκ hb
    have h2 : IntegrableOn (fun t : ℝ => (1 / highCutoffB ^ 4) * (t * Real.exp (-(v * κ) * t ^ 2)))
        (Set.Ioi highCutoffB) :=
      ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1 (mul_pos hv hκ) hb.le).congr_fun
        (fun t _ => by ring) measurableSet_Ioi).const_mul (1 / highCutoffB ^ 4)
    have hmono :
        (∫ t in Set.Ioi highCutoffB, Real.exp (-v * κ * t ^ 2) / t ^ 3) ≤
          ∫ t in Set.Ioi highCutoffB,
            (1 / highCutoffB ^ 4) * (t * Real.exp (-(v * κ) * t ^ 2)) := by
      refine setIntegral_mono_on h1 h2 measurableSet_Ioi fun t ht => ?_
      have hbt : highCutoffB ≤ t := le_of_lt ht
      have ht_pos : 0 < t := hb.trans ht
      have hb4_le : highCutoffB ^ 4 ≤ t ^ 4 := by gcongr
      have hinv : 1 / t ^ 3 ≤ t / highCutoffB ^ 4 := by
        rw [div_le_div_iff₀ (pow_pos ht_pos 3) (pow_pos hb 4)]
        linarith
      have hexp_eq : Real.exp (-(v * κ) * t ^ 2) = Real.exp (-v * κ * t ^ 2) := by
        congr 1; ring
      rw [hexp_eq]
      calc
        Real.exp (-v * κ * t ^ 2) / t ^ 3 = (1 / t ^ 3) * Real.exp (-v * κ * t ^ 2) := by ring
        _ ≤ (t / highCutoffB ^ 4) * Real.exp (-v * κ * t ^ 2) :=
          mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
        _ = (1 / highCutoffB ^ 4) * (t * Real.exp (-v * κ * t ^ 2)) := by ring
    rw [integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq (mul_pos hv hκ) hb.le] at hmono
    refine hmono.trans_eq ?_
    have hexp_eq : Real.exp (-(v * κ) * highCutoffB ^ 2) =
        Real.exp (-v * κ * highCutoffB ^ 2) := by congr 1; ring
    rw [hexp_eq]
    unfold highTerm4
    dsimp only [κ]
    have hsq_v : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
    have hsqrt_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    field_simp [hb.ne', hκ.ne', hv.ne', hsqrt_ne]
    rw [hsq_v]
  have hI_le_T4Opt :
      (∫ t in Set.Ioi highCutoffB, Real.exp (-v * κ * t ^ 2) / t ^ 3) ≤
        highTerm4Opt α d v / Real.sqrt v := by
    have htail := sqrt_mul_integral_exp_div_cube_le_rationalL hv hκ hb
    dsimp only at htail
    have hsqrt_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
    rw [le_div_iff₀ hsqrt_pos, mul_comm _ (Real.sqrt v)]
    refine htail.trans_eq ?_
    unfold highTerm4Opt
    dsimp only [κ]
    have hexp_eq : Real.exp (-(v * κ * highCutoffB ^ 2)) =
        Real.exp (-v * κ * highCutoffB ^ 2) := by congr 1; ring
    rw [hexp_eq]
    ring
  have hlow_bound :
      (∫ t in S_low, g t) ≤ min (highTerm4 α d v) (highTerm4Opt α d v) / Real.sqrt v := by
    have hmin : (∫ t in S_low, g t) ≤
        min (highTerm4 α d v / Real.sqrt v) (highTerm4Opt α d v / Real.sqrt v) :=
      le_min (hlow_to_gauss.trans hI_le_T4) (hlow_to_gauss.trans hI_le_T4Opt)
    refine hmin.trans_eq ?_
    rcases le_total (highTerm4 α d v) (highTerm4Opt α d v) with hle | hle
    · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg v))]
    · rw [min_eq_right hle, min_eq_right (div_le_div_of_nonneg_right hle (Real.sqrt_nonneg v))]
  -- Bound `S_high` by `T_5 / √v`:
  have hhigh_bound : (∫ t in S_high, g t) ≤ highTerm5 α v / Real.sqrt v := by
    set c₅ : ℝ := Real.exp (-v * α * (23 / 48 : ℝ) ^ 2)
    have hmajor_int : IntegrableOn (fun t : ℝ => c₅ * (1 / t ^ 3)) (Set.Ioi highCutoffB) :=
      (integrableOn_inv_cube_Ioi hb).const_mul c₅
    have hstep1 : (∫ t in S_high, g t) ≤ ∫ t in S_high, c₅ * (1 / t ^ 3) := by
      refine setIntegral_mono_on
        (hg_int_b.mono_set (Set.inter_subset_left.trans Set.inter_subset_left))
        (hmajor_int.mono_set (Set.inter_subset_left.trans Set.inter_subset_left))
        ((measurableSet_Ioi.inter measurableSet_Iic).inter measurableSet_Ioi) fun t ht => ?_
      have ht_pos : 0 < t := hb.trans ht.1.1
      have ht_gt : 1 / D < t := ht.2
      have ht_le : t ≤ ℓ / 2 := ht.1.2
      have hu_mem : t * D / 2 ∈ Set.Icc (1 / 2 : ℝ) (Real.pi / 2) := by
        refine ⟨?_, ?_⟩
        · have h1 : 1 < t * D := (div_lt_iff₀ hD).mp ht_gt
          linarith
        · have hℓ_half : ℓ / 2 = Real.pi / D := by dsimp [ℓ]; ring
          rw [hℓ_half] at ht_le
          have h2 : t * D ≤ Real.pi := (le_div_iff₀ hD).mp ht_le
          linarith
      have hsin_ge := sin_ge_23_div_48 hu_mem
      have hsin_sq : (23 / 48 : ℝ) ^ 2 ≤ Real.sin (t * D / 2) ^ 2 :=
        sq_le_sq' (by linarith) hsin_ge
      have hexp : Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) ≤ c₅ := by
        have hmul := mul_le_mul_of_nonneg_left hsin_sq (mul_pos hv hα).le
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        g t = Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) * (1 / t ^ 3) := by
          dsimp [g]; ring
        _ ≤ c₅ * (1 / t ^ 3) := mul_le_mul_of_nonneg_right hexp (by positivity)
    have hstep2 : (∫ t in S_high, c₅ * (1 / t ^ 3)) ≤
        ∫ t in Set.Ioi highCutoffB, c₅ * (1 / t ^ 3) := by
      refine setIntegral_mono_set hmajor_int ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hb.trans ht
        dsimp [c₅]; positivity
      · exact Filter.Eventually.of_forall fun t ht => ht.1.1
    have hrhs : (∫ t in Set.Ioi highCutoffB, c₅ * (1 / t ^ 3)) =
        c₅ * (1 / (2 * highCutoffB ^ 2)) := by
      rw [integral_const_mul, integral_Ioi_inv_cube hb]
    refine (hstep1.trans (hstep2.trans_eq hrhs)).trans_eq ?_
    unfold highTerm5
    dsimp [c₅]
    have hsqrt_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    field_simp [hb.ne', hsqrt_ne]
  rw [hsplit, add_div]
  exact add_le_add hlow_bound hhigh_bound

/-- First half-period basic bound (`(highTerm4 + highTerm5) / √v`). -/
theorem integral_halfPeriod_basic_le {v α d D : ℝ}
    (hv : 0 < v) (hα : 0 < α) (hd : 0 < d) (hdD : d ≤ D) :
    let ℓ := 2 * Real.pi / D
    (∫ t in Set.Ioi highCutoffB ∩ Set.Iic (ℓ / 2),
        Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3) ≤
      (highTerm4 α d v + highTerm5 α v) / Real.sqrt v := by
  refine (integral_halfPeriod_refined_le hv hα hd hdD).trans ?_
  gcongr
  exact min_le_left _ _

/-- Coefficient of `D^2 / √v` in the combined core + wings period bound (`T_2 + T_3`), satisfying
`M_E * highPeriodCoeff α r v = highTerm2 α r M_E v + highTerm3 α r M_E v`. -/
def highPeriodCoeff (α r v : ℝ) : ℝ :=
  let h := highCoreSineSlope r
  1 / (4 * Real.pi ^ ((3 : ℝ) / 2) * h * Real.sqrt α) *
      (highSeriesS3 + 3 * highSeriesS5 r / (v * α * h ^ 2)) +
    Real.sqrt v / (2 * Real.pi ^ 2) * Real.exp (-v * α * h ^ 2 * r ^ 2)

/-- Nonnegativity `0 ≤ highPeriodCoeff α r v` for `0 < v`, `0 < α`, and `0 < r ≤ 1 / 4`. -/
theorem highPeriodCoeff_nonneg {α r v : ℝ}
    (hv : 0 < v) (hα : 0 < α) (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    0 ≤ highPeriodCoeff α r v := by
  unfold highPeriodCoeff
  dsimp only
  have hh : 0 < highCoreSineSlope r := highCoreSineSlope_pos hr0 hr
  have hS3 : 0 < highSeriesS3 := highSeriesS3_pos
  have hS5 : 0 < highSeriesS5 r := highSeriesS5_pos hr
  positivity

/-- Linear scaling `M_E * highPeriodCoeff α r v = highTerm2 α r M_E v + highTerm3 α r M_E v`. -/
theorem mul_highPeriodCoeff_eq (α r M_E v : ℝ) :
    M_E * highPeriodCoeff α r v = highTerm2 α r M_E v + highTerm3 α r M_E v := by
  unfold highPeriodCoeff highTerm2 highTerm3
  dsimp only
  ring

/-- Single core-period integral bound on `Set.Icc (ℓ * (j' - r)) (ℓ * (j' + r))` for `j' ≥ 1`. -/
private theorem integral_corePeriod_le {v α D r : ℝ}
    (hv : 0 < v) (hα : 0 < α) (hD : 0 < D) (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    {j' : ℕ} (hj' : 1 ≤ j') :
    let ℓ := 2 * Real.pi / D
    let h := highCoreSineSlope r
    (∫ t in Set.Icc (ℓ * ((j' : ℝ) - r)) (ℓ * ((j' : ℝ) + r)),
        Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3) ≤
      (D ^ 2 / (4 * Real.pi ^ ((3 : ℝ) / 2) * h * Real.sqrt α * Real.sqrt v)) *
        (((j' : ℝ) ^ 3)⁻¹ + 3 * (((j' : ℝ) - r) ^ 5)⁻¹ / (v * α * h ^ 2)) := by
  intro ℓ h
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  have hh : 0 < h := highCoreSineSlope_pos hr0 hr
  have hj'1 : 1 ≤ (j' : ℝ) := by exact_mod_cast hj'
  have hj'r_pos : 0 < (j' : ℝ) - r := by linarith
  set g : ℝ → ℝ := fun t => Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3
  have hab_le : ℓ * ((j' : ℝ) - r) ≤ ℓ * ((j' : ℝ) + r) := by nlinarith
  have hg_cont : ContinuousOn g (Set.Icc (ℓ * ((j' : ℝ) - r)) (ℓ * ((j' : ℝ) + r))) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
    have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    positivity
  -- Rewrite setIntegral on Icc as intervalIntegral on (-r)..r via `t = ℓ * w + ℓ * j'`:
  have hsub_lin :
      (∫ t in Set.Icc (ℓ * ((j' : ℝ) - r)) (ℓ * ((j' : ℝ) + r)), g t) =
        ℓ * ∫ w in (-r)..r, g (ℓ * ((j' : ℝ) + w)) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab_le]
    have hcomp :=
      intervalIntegral.integral_comp_mul_add (a := -r) (b := r) g hℓ.ne' (ℓ * (j' : ℝ))
    have ha : ℓ * -r + ℓ * (j' : ℝ) = ℓ * ((j' : ℝ) - r) := by ring
    have hb : ℓ * r + ℓ * (j' : ℝ) = ℓ * ((j' : ℝ) + r) := by ring
    rw [ha, hb, smul_eq_mul] at hcomp
    have hcongr : (∫ x in (-r)..r, g (ℓ * x + ℓ * (j' : ℝ))) =
        ∫ w in (-r)..r, g (ℓ * ((j' : ℝ) + w)) := by
      refine intervalIntegral.integral_congr fun w _ => ?_
      congr 1; ring
    rw [hcongr] at hcomp
    field_simp [hℓ.ne'] at hcomp
    linarith
  rw [hsub_lin]
  set β : ℝ := v * α * h ^ 2
  have hβ : 0 < β := by positivity
  -- Bound `g(ℓ * (j' + w))` on `[-r, r]` using `|sin(π(j' + w))| = |sin(π w)| ≥ h |w|`:
  have hpointwise : ∀ w ∈ Set.uIcc (-r) r,
      ℓ * g (ℓ * ((j' : ℝ) + w)) ≤
        (1 / ℓ ^ 2) * (Real.exp (-β * w ^ 2) / ((j' : ℝ) + w) ^ 3) := by
    intro w hw
    rw [Set.uIcc_of_le (by linarith : -r ≤ r)] at hw
    have hw_abs : |w| ≤ r := abs_le.mpr hw
    have hjw_pos : 0 < (j' : ℝ) + w := by linarith [hw.1]
    have harg : ℓ * ((j' : ℝ) + w) * D / 2 = Real.pi * w + (j' : ℝ) * Real.pi := by
      dsimp [ℓ]
      field_simp [hD.ne']
      ring
    have hsin_eq : Real.sin (ℓ * ((j' : ℝ) + w) * D / 2) ^ 2 = Real.sin (Real.pi * w) ^ 2 := by
      rw [harg, Real.sin_add_nat_mul_pi]
      rcases Nat.even_or_odd' j' with ⟨k, rfl | rfl⟩ <;> simp [pow_add, pow_mul]
    have hcore := highCoreSineSlope_mul_abs_le_abs_sin_pi hr0 hr hw_abs
    have hsin_sq : h ^ 2 * w ^ 2 ≤ Real.sin (Real.pi * w) ^ 2 := by
      have hsq : (h * |w|) ^ 2 ≤ |Real.sin (Real.pi * w)| ^ 2 :=
        sq_le_sq' (by linarith [mul_nonneg hh.le (abs_nonneg w), abs_nonneg (Real.sin (Real.pi * w))])
          hcore
      simpa [mul_pow, sq_abs] using hsq
    have hexp : Real.exp (-v * α * Real.sin (ℓ * ((j' : ℝ) + w) * D / 2) ^ 2) ≤
        Real.exp (-β * w ^ 2) := by
      rw [hsin_eq]
      have hmul := mul_le_mul_of_nonneg_left hsin_sq (mul_pos hv hα).le
      have hβ_eq : β * w ^ 2 = v * α * (h ^ 2 * w ^ 2) := by dsimp [β]; ring
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      ℓ * g (ℓ * ((j' : ℝ) + w)) =
          (1 / ℓ ^ 2) *
            (Real.exp (-v * α * Real.sin (ℓ * ((j' : ℝ) + w) * D / 2) ^ 2) /
              ((j' : ℝ) + w) ^ 3) := by
        dsimp [g]
        field_simp [hℓ.ne', hjw_pos.ne']
      _ ≤ (1 / ℓ ^ 2) * (Real.exp (-β * w ^ 2) / ((j' : ℝ) + w) ^ 3) := by
        gcongr
  have hint_lhs : IntervalIntegrable (fun w => g (ℓ * ((j' : ℝ) + w))) volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : -r ≤ r)]
    refine hg_cont.comp (by fun_prop) fun w hw => ?_
    exact ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
  have hint_rhs : IntervalIntegrable
      (fun w => Real.exp (-β * w ^ 2) / ((j' : ℝ) + w) ^ 3) volume (-r) r := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (by linarith : -r ≤ r)]
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    have hjw : 0 < (j' : ℝ) + w := by linarith [hw.1]
    positivity
  have hstep1 :
      ℓ * (∫ w in (-r)..r, g (ℓ * ((j' : ℝ) + w))) ≤
        (1 / ℓ ^ 2) * ∫ w in (-r)..r, Real.exp (-β * w ^ 2) / ((j' : ℝ) + w) ^ 3 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith)
      (hint_lhs.const_mul ℓ) (hint_rhs.const_mul (1 / ℓ ^ 2)) fun w hw =>
      hpointwise w (by rwa [Set.uIcc_of_le (by linarith : -r ≤ r)])
  -- Pair `±w` on `[0, r]`:
  have hpair_eq :
      (∫ w in (-r)..r, Real.exp (-β * w ^ 2) / ((j' : ℝ) + w) ^ 3) =
        ∫ w in (0 : ℝ)..r,
          2 * Real.exp (-β * w ^ 2) *
            ((((j' : ℝ) - w) ^ 3)⁻¹ + (((j' : ℝ) + w) ^ 3)⁻¹) / 2 := by
    have hint_neg0 : IntervalIntegrable
        (fun w : ℝ => Real.exp (-β * w ^ 2) / ((j' : ℝ) + w) ^ 3) volume (-r) 0 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le (by linarith : -r ≤ 0)]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
      have hjw : 0 < (j' : ℝ) + w := by linarith [hw.1]
      positivity
    have hint02 : IntervalIntegrable
        (fun w : ℝ => Real.exp (-β * w ^ 2) / ((j' : ℝ) + w) ^ 3) volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hr0.le]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
      have hjw : 0 < (j' : ℝ) + w := by linarith [hw.1]
      positivity
    have hadj := (intervalIntegral.integral_add_adjacent_intervals hint_neg0 hint02).symm
    rw [hadj]
    have hneg := intervalIntegral.integral_comp_neg
      (f := fun w : ℝ => Real.exp (-β * w ^ 2) / ((j' : ℝ) + w) ^ 3) (a := (0 : ℝ)) (b := r)
    simp only [neg_zero] at hneg
    rw [← hneg]
    have hint01 : IntervalIntegrable
        (fun w : ℝ => Real.exp (-β * (-w) ^ 2) / ((j' : ℝ) + -w) ^ 3) volume 0 r := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hr0.le]
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
      have : 0 < (j' : ℝ) + -w := by linarith [hw.2]
      positivity
    rw [← intervalIntegral.integral_add hint01 hint02]
    refine intervalIntegral.integral_congr fun w _ => ?_
    rw [neg_sq]
    have hsub_eq : (j' : ℝ) + -w = (j' : ℝ) - w := by ring
    rw [hsub_eq]
    ring
  rw [hpair_eq, intervalIntegral.integral_of_le hr0.le] at hstep1
  -- Apply `paired_inv_cube_le` and extend `Set.Ioc 0 r` to `Set.Ioi 0`:
  have hmajor_Ioi : IntegrableOn
      (fun w : ℝ =>
        2 * ((j' : ℝ) ^ 3)⁻¹ * Real.exp (-β * w ^ 2) +
          12 * (((j' : ℝ) - r) ^ 5)⁻¹ * (w ^ 2 * Real.exp (-β * w ^ 2)))
      (Set.Ioi 0) := by
    have h0 : IntegrableOn (fun w : ℝ => Real.exp (-β * w ^ 2)) (Set.Ioi 0) := by
      simpa using integrableOn_pow_mul_exp_neg_mul_sq_Ioi 0 hβ le_rfl
    have h2 := integrableOn_pow_mul_exp_neg_mul_sq_Ioi 2 hβ le_rfl
    exact (h0.const_mul _).add (h2.const_mul _)
  have hstep2 :
      (∫ w in Set.Ioc (0 : ℝ) r,
          2 * Real.exp (-β * w ^ 2) *
            ((((j' : ℝ) - w) ^ 3)⁻¹ + (((j' : ℝ) + w) ^ 3)⁻¹) / 2) ≤
        ∫ w in Set.Ioi (0 : ℝ),
          (2 * ((j' : ℝ) ^ 3)⁻¹ * Real.exp (-β * w ^ 2) +
            12 * (((j' : ℝ) - r) ^ 5)⁻¹ * (w ^ 2 * Real.exp (-β * w ^ 2))) := by
    have hpair_int : IntegrableOn
        (fun w : ℝ =>
          2 * Real.exp (-β * w ^ 2) *
            ((((j' : ℝ) - w) ^ 3)⁻¹ + (((j' : ℝ) + w) ^ 3)⁻¹) / 2)
        (Set.Ioc 0 r) := by
      refine (ContinuousOn.integrableOn_Icc ?_).mono_set Set.Ioc_subset_Icc_self
      refine ContinuousOn.div_const (ContinuousOn.mul (by fun_prop) ?_) 2
      refine ContinuousOn.add ?_ ?_
      · refine ContinuousOn.inv₀ (by fun_prop) fun w hw => ?_
        have : 0 < (j' : ℝ) - w := by linarith [hw.2]
        positivity
      · refine ContinuousOn.inv₀ (by fun_prop) fun w hw => ?_
        have : 0 < (j' : ℝ) + w := by linarith [hw.1]
        positivity
    have hm1 :
        (∫ w in Set.Ioc (0 : ℝ) r,
            2 * Real.exp (-β * w ^ 2) *
              ((((j' : ℝ) - w) ^ 3)⁻¹ + (((j' : ℝ) + w) ^ 3)⁻¹) / 2) ≤
          ∫ w in Set.Ioc (0 : ℝ) r,
            (2 * ((j' : ℝ) ^ 3)⁻¹ * Real.exp (-β * w ^ 2) +
              12 * (((j' : ℝ) - r) ^ 5)⁻¹ * (w ^ 2 * Real.exp (-β * w ^ 2))) := by
      refine setIntegral_mono_on hpair_int (hmajor_Ioi.mono_set Set.Ioc_subset_Ioi_self)
        measurableSet_Ioc fun w hw => ?_
      have hw_abs : |w| ≤ r := by rw [abs_of_pos hw.1]; exact hw.2
      have hp := paired_inv_cube_le hj' hr0 hr hw_abs
      have hmul := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * Real.exp (-β * w ^ 2))
      linarith
    refine hm1.trans (setIntegral_mono_set hmajor_Ioi ?_ ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w _
      positivity
    · exact Filter.Eventually.of_forall fun w hw => hw.1
  have h0_int : IntegrableOn (fun w : ℝ => Real.exp (-β * w ^ 2)) (Set.Ioi 0) := by
    simpa using integrableOn_pow_mul_exp_neg_mul_sq_Ioi 0 hβ le_rfl
  have h2_int := integrableOn_pow_mul_exp_neg_mul_sq_Ioi 2 hβ le_rfl
  rw [integral_add (h0_int.const_mul _) (h2_int.const_mul _),
    integral_const_mul, integral_const_mul,
    integral_gaussian_Ioi β, integral_Ioi_zero_sq_mul_exp_neg_mul_sq hβ] at hstep2
  have hcomb :
      ℓ * (∫ w in (-r)..r, g (ℓ * ((j' : ℝ) + w))) ≤
        (1 / ℓ ^ 2) *
          (2 * ((j' : ℝ) ^ 3)⁻¹ * (Real.sqrt (Real.pi / β) / 2) +
            12 * (((j' : ℝ) - r) ^ 5)⁻¹ * (Real.sqrt (Real.pi / β) / (4 * β))) :=
    hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (by positivity))
  refine hcomb.trans_eq ?_
  have hsqrt_β : Real.sqrt (Real.pi / β) = Real.sqrt Real.pi / (h * Real.sqrt α * Real.sqrt v) := by
    rw [Real.sqrt_div Real.pi_pos.le]
    congr 1
    dsimp [β]
    rw [Real.sqrt_mul (mul_nonneg hv.le hα.le), Real.sqrt_mul hv.le, Real.sqrt_sq hh.le]
    ring
  rw [hsqrt_β, pi_rpow_three_halves]
  dsimp [ℓ, β]
  have hsq_pi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hspi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsα_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hsv_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  field_simp [hD.ne', hpi_ne, hspi_ne, hh.ne', hsα_ne, hsv_ne, hv.ne', hα.ne']
  rw [hsq_pi]
  ring

/-- **Complete fixed-`D` half-line period bound (refined `min(T_4, T_{4,opt})` form,
`sections/fourier.tex`, lines 2170–2196):**
for `0 < v`, `0 < α`, `0 < d ≤ D`, and `0 < r ≤ 1 / 4`,
`∫_{t > highCutoffB} exp(-v α sin^2(t D / 2)) / t^3 dt ≤
  (min(T_4, T_{4,opt}) + T_5) / √v + D^2 * (highPeriodCoeff α r v / √v)`. -/
theorem integral_Ioi_highCutoffB_sin_sq_refined_le {v α d D r : ℝ}
    (hv : 0 < v) (hα : 0 < α) (hd : 0 < d) (hdD : d ≤ D)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    (∫ t in Set.Ioi highCutoffB, Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3) ≤
      (min (highTerm4 α d v) (highTerm4Opt α d v) + highTerm5 α v) / Real.sqrt v +
        D ^ 2 * (highPeriodCoeff α r v / Real.sqrt v) := by
  have hD : 0 < D := hd.trans_le hdD
  have hb : 0 < highCutoffB := by unfold highCutoffB; norm_num
  set ℓ : ℝ := 2 * Real.pi / D
  have hℓ : 0 < ℓ := by dsimp [ℓ]; positivity
  set h : ℝ := highCoreSineSlope r
  have hh : 0 < h := highCoreSineSlope_pos hr0 hr
  set g : ℝ → ℝ := fun t => Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3
  have hg_int : IntegrableOn g (Set.Ioi highCutoffB) :=
    integrableOn_exp_neg_sin_sq_div_cube hv.le hα.le D
  -- Partition `Set.Ioi highCutoffB` into `S₀`, `⋃ j, C j`, and `⋃ j, W j`:
  set S₀ : Set ℝ := Set.Ioi highCutoffB ∩ Set.Iic (ℓ / 2)
  let P : ℕ → Set ℝ := fun j =>
    Set.Ioi highCutoffB ∩
      Set.Ioc (ℓ * (((j + 1 : ℕ) : ℝ) - 1 / 2)) (ℓ * (((j + 1 : ℕ) : ℝ) + 1 / 2))
  let C : ℕ → Set ℝ := fun j =>
    P j ∩ Set.Icc (ℓ * (((j + 1 : ℕ) : ℝ) - r)) (ℓ * (((j + 1 : ℕ) : ℝ) + r))
  let W : ℕ → Set ℝ := fun j =>
    P j \ Set.Icc (ℓ * (((j + 1 : ℕ) : ℝ) - r)) (ℓ * (((j + 1 : ℕ) : ℝ) + r))
  have hP_meas : ∀ j, MeasurableSet (P j) := fun _ => measurableSet_Ioi.inter measurableSet_Ioc
  have hC_meas : ∀ j, MeasurableSet (C j) := fun j => (hP_meas j).inter measurableSet_Icc
  have hW_meas : ∀ j, MeasurableSet (W j) := fun j => (hP_meas j).diff measurableSet_Icc
  have hP_disj : Pairwise (fun i j => Disjoint (P i) (P j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun t hti htj => ?_
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : ((i + 1 : ℕ) : ℝ) + 1 / 2 ≤ ((j + 1 : ℕ) : ℝ) - 1 / 2 := by
        have hnat : i + 2 ≤ j + 1 := by omega
        have hreal : ((i + 2 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hreal ⊢
        linarith
      have hmul : ℓ * (((i + 1 : ℕ) : ℝ) + 1 / 2) ≤ ℓ * (((j + 1 : ℕ) : ℝ) - 1 / 2) :=
        mul_le_mul_of_nonneg_left hle hℓ.le
      linarith [hti.2.2, htj.2.1]
    · have hle : ((j + 1 : ℕ) : ℝ) + 1 / 2 ≤ ((i + 1 : ℕ) : ℝ) - 1 / 2 := by
        have hnat : j + 2 ≤ i + 1 := by omega
        have hreal : ((j + 2 : ℕ) : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hreal ⊢
        linarith
      have hmul : ℓ * (((j + 1 : ℕ) : ℝ) + 1 / 2) ≤ ℓ * (((i + 1 : ℕ) : ℝ) - 1 / 2) :=
        mul_le_mul_of_nonneg_left hle hℓ.le
      linarith [htj.2.2, hti.2.1]
  have hC_disj : Pairwise (fun i j => Disjoint (C i) (C j)) :=
    fun i j hij => (hP_disj hij).mono Set.inter_subset_left Set.inter_subset_left
  have hCW_disj : Disjoint (⋃ j, C j) (⋃ j, W j) := by
    refine Set.disjoint_left.mpr fun t htC htW => ?_
    rcases Set.mem_iUnion.mp htC with ⟨i, hti⟩
    rcases Set.mem_iUnion.mp htW with ⟨j, htj⟩
    by_cases hij : i = j
    · subst hij
      exact htj.2 hti.2
    · exact Set.disjoint_left.mp (hP_disj hij) hti.1 htj.1
  have hS₀_disj : Disjoint S₀ ((⋃ j, C j) ∪ (⋃ j, W j)) := by
    refine Set.disjoint_left.mpr fun t ht0 htu => ?_
    have htP : ∃ j, t ∈ P j := by
      rcases htu with htC | htW
      · rcases Set.mem_iUnion.mp htC with ⟨j, hj⟩; exact ⟨j, hj.1⟩
      · rcases Set.mem_iUnion.mp htW with ⟨j, hj⟩; exact ⟨j, hj.1⟩
    rcases htP with ⟨j, hj⟩
    have h1 : (1 / 2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      linarith
    have h2 : ℓ / 2 ≤ ℓ * (((j + 1 : ℕ) : ℝ) - 1 / 2) := by nlinarith
    have ht0_le : t ≤ ℓ / 2 := ht0.2
    have hj_gt : ℓ * (((j + 1 : ℕ) : ℝ) - 1 / 2) < t := hj.2.1
    linarith
  have hcover_Ioi : Set.Ioi highCutoffB = S₀ ∪ ((⋃ j, C j) ∪ (⋃ j, W j)) := by
    ext t
    constructor
    · intro ht
      rcases le_or_gt t (ℓ / 2) with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · obtain ⟨j, hj⟩ := mem_iUnion_period_Ioc_of_gt hℓ hgt
        have htP : t ∈ P j := ⟨ht, hj⟩
        by_cases hcore : t ∈ Set.Icc (ℓ * (((j + 1 : ℕ) : ℝ) - r)) (ℓ * (((j + 1 : ℕ) : ℝ) + r))
        · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨j, ⟨htP, hcore⟩⟩))
        · exact Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j, ⟨htP, hcore⟩⟩))
    · rintro (ht0 | htC | htW)
      · exact ht0.1
      · rcases Set.mem_iUnion.mp htC with ⟨j, hj⟩; exact hj.1.1
      · rcases Set.mem_iUnion.mp htW with ⟨j, hj⟩; exact hj.1.1
  have hC_sub : (⋃ j, C j) ⊆ Set.Ioi highCutoffB :=
    Set.iUnion_subset fun _ t ht => ht.1.1
  have hW_sub : (⋃ j, W j) ⊆ Set.Ioi highCutoffB :=
    Set.iUnion_subset fun _ t ht => ht.1.1
  have hsplit_all :
      (∫ t in Set.Ioi highCutoffB, g t) =
        (∫ t in S₀, g t) + (∫ t in ⋃ j, C j, g t) + (∫ t in ⋃ j, W j, g t) := by
    have h1 := setIntegral_union hS₀_disj
      ((MeasurableSet.iUnion hC_meas).union (MeasurableSet.iUnion hW_meas))
      (hg_int.mono_set Set.inter_subset_left)
      (hg_int.mono_set (Set.union_subset hC_sub hW_sub))
    rw [← hcover_Ioi] at h1
    have h2 := setIntegral_union hCW_disj (MeasurableSet.iUnion hW_meas)
      (hg_int.mono_set hC_sub) (hg_int.mono_set hW_sub)
    rw [h1, h2, add_assoc]
  -- 1. First half-period `S₀`:
  have hS₀_bound := integral_halfPeriod_refined_le hv hα hd hdD
  -- 2. Core union `⋃ j, C j` (`T_2`):
  have hC_iUnion : (∫ t in ⋃ j, C j, g t) = ∑' j : ℕ, ∫ t in C j, g t :=
    integral_iUnion hC_meas hC_disj (hg_int.mono_set hC_sub)
  set K_core : ℝ := D ^ 2 / (4 * Real.pi ^ ((3 : ℝ) / 2) * h * Real.sqrt α * Real.sqrt v)
  have hK_core_nn : 0 ≤ K_core := by dsimp [K_core]; positivity
  have hC_term : ∀ j : ℕ,
      (∫ t in C j, g t) ≤
        K_core * ((((j + 1 : ℕ) : ℝ) ^ 3)⁻¹ +
          3 * ((((j + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹ / (v * α * h ^ 2)) := by
    intro j
    have hj1 : 1 ≤ j + 1 := Nat.succ_pos j
    have hIcc_int : IntegrableOn g
        (Set.Icc (ℓ * (((j + 1 : ℕ) : ℝ) - r)) (ℓ * (((j + 1 : ℕ) : ℝ) + r))) := by
      apply ContinuousOn.integrableOn_Icc
      refine ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht => ?_
      have hjr : 0 < ((j + 1 : ℕ) : ℝ) - r := by
        have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj1
        linarith
      have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      positivity
    have hdrop : (∫ t in C j, g t) ≤
        ∫ t in Set.Icc (ℓ * (((j + 1 : ℕ) : ℝ) - r)) (ℓ * (((j + 1 : ℕ) : ℝ) + r)), g t := by
      refine setIntegral_mono_set hIcc_int ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hjr : 0 < ((j + 1 : ℕ) : ℝ) - r := by
          have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hj1
          linarith
        have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
        dsimp [g]; positivity
      · exact Filter.Eventually.of_forall fun t ht => ht.2
    exact hdrop.trans (integral_corePeriod_le hv hα hD hr0 hr hj1)
  have hC_lhs_sum : Summable (fun j : ℕ => ∫ t in C j, g t) := by
    have hhas := hasSum_integral_iUnion hC_meas hC_disj (hg_int.mono_set hC_sub)
    exact hhas.summable
  have hC_rhs_sum : Summable (fun j : ℕ =>
      K_core * ((((j + 1 : ℕ) : ℝ) ^ 3)⁻¹ +
        3 * ((((j + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹ / (v * α * h ^ 2))) :=
    (summable_inv_succ_cube.add
      ((summable_inv_succ_sub_pow5 hr).mul_left 3 |>.div_const (v * α * h ^ 2))).mul_left K_core
  have hC_bound :
      (∫ t in ⋃ j, C j, g t) ≤
        K_core * (highSeriesS3 + 3 * highSeriesS5 r / (v * α * h ^ 2)) := by
    rw [hC_iUnion]
    have htsum_le : (∑' j : ℕ, ∫ t in C j, g t) ≤
        ∑' j : ℕ, K_core * ((((j + 1 : ℕ) : ℝ) ^ 3)⁻¹ +
          3 * ((((j + 1 : ℕ) : ℝ) - r) ^ 5)⁻¹ / (v * α * h ^ 2)) :=
      hC_lhs_sum.tsum_le_tsum hC_term hC_rhs_sum
    refine htsum_le.trans ?_
    rw [tsum_mul_left,
      (summable_inv_succ_cube).tsum_add
        ((summable_inv_succ_sub_pow5 hr).mul_left 3 |>.div_const (v * α * h ^ 2)),
      tsum_div_const, tsum_mul_left]
    refine mul_le_mul_of_nonneg_left ?_ hK_core_nn
    exact add_le_add tsum_inv_succ_cube_le_highSeriesS3
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (tsum_inv_succ_sub_pow5_le_highSeriesS5 hr0 hr) (by norm_num))
        (by positivity))
  -- 3. Wings union `⋃ j, W j` (`T_3`):
  have hW_sub_half : (⋃ j, W j) ⊆ Set.Ioi (ℓ / 2) := by
    refine Set.iUnion_subset fun j t ht => ?_
    have h1 : (1 / 2 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) - 1 / 2 := by
      have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
      linarith
    have h2 : ℓ / 2 ≤ ℓ * (((j + 1 : ℕ) : ℝ) - 1 / 2) := by nlinarith
    exact lt_of_le_of_lt h2 ht.1.2.1
  set c_wing : ℝ := Real.exp (-v * α * h ^ 2 * r ^ 2)
  have hW_bound : (∫ t in ⋃ j, W j, g t) ≤ D ^ 2 / (2 * Real.pi ^ 2) * c_wing := by
    have hℓ2_pos : 0 < ℓ / 2 := by positivity
    have hmajor_wing : IntegrableOn (fun t : ℝ => c_wing * (1 / t ^ 3)) (Set.Ioi (ℓ / 2)) :=
      (integrableOn_inv_cube_Ioi hℓ2_pos).const_mul c_wing
    have hstep1 : (∫ t in ⋃ j, W j, g t) ≤ ∫ t in ⋃ j, W j, c_wing * (1 / t ^ 3) := by
      refine setIntegral_mono_on (hg_int.mono_set hW_sub) (hmajor_wing.mono_set hW_sub_half)
        (MeasurableSet.iUnion hW_meas) fun t ht => ?_
      rcases Set.mem_iUnion.mp ht with ⟨j, htj⟩
      have ht_pos : 0 < t := hb.trans htj.1.1
      set w : ℝ := t / ℓ - ((j + 1 : ℕ) : ℝ)
      have hw_lo : -1 / 2 < w := by
        dsimp [w]
        have hlt : (((j + 1 : ℕ) : ℝ) - 1 / 2) * ℓ < t := by linarith [htj.1.2.1]
        have hdiv : ((j + 1 : ℕ) : ℝ) - 1 / 2 < t / ℓ := (lt_div_iff₀ hℓ).mpr hlt
        linarith
      have hw_hi : w ≤ 1 / 2 := by
        dsimp [w]
        have hle : t ≤ (((j + 1 : ℕ) : ℝ) + 1 / 2) * ℓ := by linarith [htj.1.2.2]
        have hdiv : t / ℓ ≤ ((j + 1 : ℕ) : ℝ) + 1 / 2 := (div_le_iff₀ hℓ).mpr hle
        linarith
      have hw_abs_le : |w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hw_hi⟩
      have hw_abs_ge : r ≤ |w| := by
        by_contra hlt
        push Not at hlt
        have hw_r := abs_le.mp hlt.le
        apply htj.2
        refine ⟨?_, ?_⟩
        · have hdiv : ((j + 1 : ℕ) : ℝ) - r ≤ t / ℓ := by dsimp [w] at hw_r; linarith [hw_r.1]
          have hmul := (le_div_iff₀ hℓ).mp hdiv
          linarith
        · have hdiv : t / ℓ ≤ ((j + 1 : ℕ) : ℝ) + r := by dsimp [w] at hw_r; linarith [hw_r.2]
          have hmul := (div_le_iff₀ hℓ).mp hdiv
          linarith
      have harg : t * D / 2 = Real.pi * w + ((j + 1 : ℕ) : ℝ) * Real.pi := by
        dsimp [w, ℓ]
        field_simp [hD.ne', Real.pi_pos.ne']
        ring
      have hsin_eq : Real.sin (t * D / 2) ^ 2 = Real.sin (Real.pi * w) ^ 2 := by
        rw [harg, Real.sin_add_nat_mul_pi]
        rcases Nat.even_or_odd' (j + 1) with ⟨k, hk | hk⟩ <;> rw [hk] <;> simp [pow_add, pow_mul]
      have hwing := highCoreSineSlope_mul_le_abs_sin_pi_of_wing hr0 hr hw_abs_ge hw_abs_le
      have hsin_sq : h ^ 2 * r ^ 2 ≤ Real.sin (Real.pi * w) ^ 2 := by
        have hsq : (h * r) ^ 2 ≤ |Real.sin (Real.pi * w)| ^ 2 :=
          sq_le_sq' (by linarith [mul_pos hh hr0, abs_nonneg (Real.sin (Real.pi * w))]) hwing
        simpa [mul_pow, sq_abs] using hsq
      have hexp : Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) ≤ c_wing := by
        rw [hsin_eq]
        have hmul := mul_le_mul_of_nonneg_left hsin_sq (mul_pos hv hα).le
        exact Real.exp_le_exp.mpr (by linarith)
      calc
        g t = Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) * (1 / t ^ 3) := by dsimp [g]; ring
        _ ≤ c_wing * (1 / t ^ 3) := mul_le_mul_of_nonneg_right hexp (by positivity)
    have hstep2 : (∫ t in ⋃ j, W j, c_wing * (1 / t ^ 3)) ≤
        ∫ t in Set.Ioi (ℓ / 2), c_wing * (1 / t ^ 3) := by
      refine setIntegral_mono_set hmajor_wing ?_ ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := hℓ2_pos.trans ht
        dsimp [c_wing]; positivity
      · exact Filter.Eventually.of_forall fun t ht => hW_sub_half ht
    have hrhs_wing : (∫ t in Set.Ioi (ℓ / 2), c_wing * (1 / t ^ 3)) =
        c_wing * (1 / (2 * (ℓ / 2) ^ 2)) := by
      rw [integral_const_mul, integral_Ioi_inv_cube hℓ2_pos]
    refine (hstep1.trans (hstep2.trans_eq hrhs_wing)).trans_eq ?_
    dsimp [ℓ]
    field_simp [hD.ne', Real.pi_pos.ne']
  -- Assemble all three parts:
  rw [hsplit_all]
  have hsum_le := add_le_add (add_le_add hS₀_bound hC_bound) hW_bound
  refine hsum_le.trans_eq ?_
  rw [add_assoc]
  congr 1
  unfold highPeriodCoeff
  dsimp only [K_core, h, c_wing]
  have hsv_ne : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
  have hsα_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  have hpi32_ne : Real.pi ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hsv_ne, hsα_ne, hh.ne', hpi32_ne, hpi_ne, hv.ne', hα.ne']

/-- **Complete fixed-`D` half-line period bound (basic `T_4` form):**
for `0 < v`, `0 < α`, `0 < d ≤ D`, and `0 < r ≤ 1 / 4`,
`∫_{t > highCutoffB} exp(-v α sin^2(t D / 2)) / t^3 dt ≤
  (T_4 + T_5) / √v + D^2 * (highPeriodCoeff α r v / √v)`. -/
theorem integral_Ioi_highCutoffB_sin_sq_basic_le {v α d D r : ℝ}
    (hv : 0 < v) (hα : 0 < α) (hd : 0 < d) (hdD : d ≤ D)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) :
    (∫ t in Set.Ioi highCutoffB, Real.exp (-v * α * Real.sin (t * D / 2) ^ 2) / t ^ 3) ≤
      (highTerm4 α d v + highTerm5 α v) / Real.sqrt v +
        D ^ 2 * (highPeriodCoeff α r v / Real.sqrt v) := by
  refine (integral_Ioi_highCutoffB_sin_sq_refined_le hv hα hd hdD hr0 hr).trans ?_
  gcongr
  exact min_le_left _ _

end BerryEsseen
