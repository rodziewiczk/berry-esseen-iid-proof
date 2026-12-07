module

public import BerryEsseen.Probability.FiveToNineCountBounds
public import BerryEsseen.Probability.AcquisitionSignedCell
public import BerryEsseen.Probability.Floor42MomentSides
public import BerryEsseen.Analysis.FourierClosedRouteActual
public import BerryEsseen.Analysis.FourierActualRemainder
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Coupled Defect, Fourier Enclosures, and Conservation Feedback for `n = 5..9`

This module completes the analytic and probabilistic theorems connecting the sign-partition
box parameters `(p, s₀, s₁, a₀, a₁)` to:

1. **Tight rational constant enclosures:**
   `σ_lo < √10 < σ_hi`, `√3 < 17320508076 / 10^10`, `esseenConstant < 4097322 / 10^7`,
   `39894228 / 10^8 < gaussianPDFReal 0 1 0`, and `2 / π < 63661978 / 10^8`.

2. **Coupled inward-width & defect lower bounds (`j:finite:filters`):**
   - `coupled_tangent_rho_excess_le`: coupled lower bound on `ρ h^3 - r_cap h^3` over
     `p ∈ [p_l, p_u], s₀ ∈ [s0l, s0u], s₁ ∈ [s1l, s1u]` under `U₀ ≤ u₀, -u₁ ≤ U₁` a.e.
   - `defect_rect_lb_and_hp_const_le`: lower bounds on `supportGapDefect P * h^3` (sharp scalar)
     and the halfplane constant part over `a₀ ∈ [a0l, a0u], a₁ ∈ [a1l, a1u]`.
   - `coupled_defect_excess_le`: coupled lower bound on `(supportGapDefect P - D_cap) * h^3`.

3. **4D Trapezoid Lagrangian penalties `H_rho` and `H_def`:**
   - Nonpositivity at the true law moments when `thirdAbsoluteMoment P ≤ r_cap` (resp.
     `supportGapDefect P ≤ D_cap`) and concavity over convex combinations via
     `rpow_three_halves_le_convex_comb` (`H_rho_nonpos_and_concave`, `H_def_nonpos_and_concave`).

4. **`|γ|`-bucketed high-frequency strip cap and paired finite-`n` Fourier remainder:**
   - `fourierHighIntegral_le_skew_bucket_mesh`: refines `fourierHighIntegral_le_actual_compensated_mesh`
     with `G = min (compensatedSkewCapG r Z) G_skew` whenever `thirdSignedMoment P ^ 2 ≤ G_skew`.
   - `lowGaussianMoment_anti` and `lowGaussianMoment_le_even_taylor`: antitonicity and alternating
     even-degree polynomial upper bound on `lowGaussianMoment j a` (`0 ≤ a`).
   - `abs_fourierRemainderE_le_paired_finite_cell`: combines Pearson / fallback moment bounds
     with `fourierLowIntegral_le_finite_triple_of_ae_abs_le` and `abs_fourierRemainderE_le_of_low_high`.

5. **4-corner biconvex conservation feedback with `J_hi` (`supportGapDefect_le_of_attains_box`):**
   - Sharpens `supportGapJ P ≤ J_hi` using `D_lb ≤ supportGapDefect P`, proves unconditional
     one-sided fourth-moment `sidePriceReal` bounds on `k1Moment P`, and establishes the exact
     4-corner `(c, r)` sign-license and net phase-price bound for `supportGapDefect P`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal

namespace BerryEsseen

/-! ## 1. Tight Rational Constant Enclosures -/

/-- Tight lower bound `31622776601 / 10000000000 < √10`. -/
theorem sigmaLo_lt_sqrt10 : (31622776601 / 10000000000 : ℝ) < Real.sqrt 10 :=
  Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Tight upper bound `√10 < 31622776602 / 10000000000`. -/
theorem sqrt10_lt_sigmaHi : Real.sqrt 10 < (31622776602 / 10000000000 : ℝ) :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Tight upper bound `√3 < 17320508076 / 10000000000`. -/
theorem sqrt3_lt_17320508076 : Real.sqrt 3 < (17320508076 / 10000000000 : ℝ) :=
  (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)

/-- Tight upper bound on the outgoing quartic constant `9 / 4 + 3 √3 / 2`. -/
theorem outgoingQuarticK_lt_hi :
    (9 / 4 : ℝ) + 3 * Real.sqrt 3 / 2 <
      (9 / 4 : ℝ) + 3 * (17320508076 / 10000000000 : ℝ) / 2 := by
  linarith [sqrt3_lt_17320508076]

/-- Tight upper bound `esseenConstant < 4097322 / 10000000`. -/
theorem esseenConstant_lt_4097322 : esseenConstant < (4097322 / 10000000 : ℝ) := by
  unfold esseenConstant
  have hden : 0 < 6 * Real.sqrt (2 * Real.pi) := by positivity
  rw [div_lt_iff₀ hden]
  have hsq_pi : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hpi : (3141592653589793 / 1000000000000000 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d20]
  have hnum :
      (3 + (31622776602 / 10000000000 : ℝ)) ^ 2 <
        (4097322 / 10000000 : ℝ) ^ 2 * 36 *
          (2 * (3141592653589793 / 1000000000000000 : ℝ)) := by norm_num
  have hrhs :
      (3 + Real.sqrt 10) ^ 2 <
        ((4097322 / 10000000 : ℝ) * (6 * Real.sqrt (2 * Real.pi))) ^ 2 := by
    calc
      (3 + Real.sqrt 10) ^ 2 < (3 + (31622776602 / 10000000000 : ℝ)) ^ 2 := by
        have hpos : 0 ≤ 3 + Real.sqrt 10 := by positivity
        nlinarith [sqrt10_lt_sigmaHi]
      _ < (4097322 / 10000000 : ℝ) ^ 2 * 36 *
            (2 * (3141592653589793 / 1000000000000000 : ℝ)) := hnum
      _ < (4097322 / 10000000 : ℝ) ^ 2 * 36 * (2 * Real.pi) := by gcongr
      _ = ((4097322 / 10000000 : ℝ) * (6 * Real.sqrt (2 * Real.pi))) ^ 2 := by
        rw [mul_pow, mul_pow, hsq_pi]; ring
  have hpos1 : 0 ≤ 3 + Real.sqrt 10 := by positivity
  have hpos2 : 0 ≤ (4097322 / 10000000 : ℝ) * (6 * Real.sqrt (2 * Real.pi)) := by positivity
  nlinarith

/-- Tight lower bound `39894228 / 100000000 < gaussianPDFReal 0 1 0`. -/
theorem phi0_gt_39894228 : (39894228 / 100000000 : ℝ) < gaussianPDFReal 0 1 0 := by
  rw [gaussianPDFReal_zero_eq, lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hnn : 0 ≤ Real.sqrt (2 * Real.pi) := Real.sqrt_nonneg _
  have hpi : Real.pi < (3141592653589794 / 1000000000000000 : ℝ) := by
    linarith [Real.pi_lt_d20]
  have hnum :
      (39894228 / 100000000 : ℝ) ^ 2 *
        (2 * (3141592653589794 / 1000000000000000 : ℝ)) < 1 := by norm_num
  have hprod : ((39894228 / 100000000 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 < 1 := by
    calc
      ((39894228 / 100000000 : ℝ) * Real.sqrt (2 * Real.pi)) ^ 2 =
          (39894228 / 100000000 : ℝ) ^ 2 * (2 * Real.pi) := by rw [mul_pow, hsq]
      _ < (39894228 / 100000000 : ℝ) ^ 2 *
            (2 * (3141592653589794 / 1000000000000000 : ℝ)) := by gcongr
      _ < 1 := hnum
  nlinarith

/-- Tight upper bound `2 / π < 63661978 / 100000000`. -/
theorem two_div_pi_lt_63661978 : 2 / Real.pi < (63661978 / 100000000 : ℝ) := by
  rw [div_lt_iff₀ Real.pi_pos]
  have hpi : (3141592653589793 / 1000000000000000 : ℝ) < Real.pi := by
    linarith [Real.pi_gt_d20]
  linarith

/-! ## 2. Coupled Inward-Width & Physical-Defect Enclosures -/

/-- Exact 4-corner rectangle minimum of `inwardConcaveF x y = x + y - x^2 - y^2 - x y`
on `[x_l, x_u] × [y_l, y_u]`. -/
theorem inwardConcaveF_ge_min_corners {x_l x_u y_l y_u x y : ℝ}
    (hx : x ∈ Icc x_l x_u) (hy : y ∈ Icc y_l y_u) :
    min (min (inwardConcaveF x_l y_l) (inwardConcaveF x_l y_u))
        (min (inwardConcaveF x_u y_l) (inwardConcaveF x_u y_u)) ≤
      inwardConcaveF x y := by
  have hx_conc : ∀ z : ℝ, min (inwardConcaveF x_l z) (inwardConcaveF x_u z) ≤ inwardConcaveF x z := by
    intro z
    rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
    · have hxx : x = x_l := by linarith [hx.1, hx.2]
      rw [hxx]; exact min_le_left _ _
    · have hw : 0 < x_u - x_l := sub_pos.mpr hlt
      set t : ℝ := (x - x_l) / (x_u - x_l)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hw.le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (x_u - x) / (x_u - x_l) := by dsimp [t]; field_simp [hw.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hx.2) hw.le
      have hid :
          inwardConcaveF x z - ((1 - t) * inwardConcaveF x_l z + t * inwardConcaveF x_u z) =
            (x - x_l) * (x_u - x) := by
        unfold inwardConcaveF; dsimp [t]; field_simp [hw.ne']; ring
      have hnn : 0 ≤ (x - x_l) * (x_u - x) := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
      set m := min (inwardConcaveF x_l z) (inwardConcaveF x_u z)
      have hm1 : (1 - t) * m ≤ (1 - t) * inwardConcaveF x_l z :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht1
      have hm2 : t * m ≤ t * inwardConcaveF x_u z :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      linarith
  have hy_conc : ∀ w : ℝ, min (inwardConcaveF w y_l) (inwardConcaveF w y_u) ≤ inwardConcaveF w y := by
    intro w
    rcases eq_or_lt_of_le (hy.1.trans hy.2) with heq | hlt
    · have hyy : y = y_l := by linarith [hy.1, hy.2]
      rw [hyy]; exact min_le_left _ _
    · have hw_pos : 0 < y_u - y_l := sub_pos.mpr hlt
      set t : ℝ := (y - y_l) / (y_u - y_l)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) hw_pos.le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (y_u - y) / (y_u - y_l) := by dsimp [t]; field_simp [hw_pos.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hy.2) hw_pos.le
      have hid :
          inwardConcaveF w y - ((1 - t) * inwardConcaveF w y_l + t * inwardConcaveF w y_u) =
            (y - y_l) * (y_u - y) := by
        unfold inwardConcaveF; dsimp [t]; field_simp [hw_pos.ne']; ring
      have hnn : 0 ≤ (y - y_l) * (y_u - y) := mul_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy.2)
      set m := min (inwardConcaveF w y_l) (inwardConcaveF w y_u)
      have hm1 : (1 - t) * m ≤ (1 - t) * inwardConcaveF w y_l :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht1
      have hm2 : t * m ≤ t * inwardConcaveF w y_u :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      linarith
  exact (min_le_min (hy_conc x_l) (hy_conc x_u)).trans (hx_conc y)

/-- Convex quadratic minimum expression on `[s_l, s_u]` (`A > 0`). -/
def convexQuadMinOnIcc (A B s_l s_u : ℝ) : ℝ :=
  let v_end := min (A * s_l ^ 2 + B * s_l) (A * s_u ^ 2 + B * s_u)
  let xs := -B / (2 * A)
  if s_l < xs ∧ xs < s_u then min v_end (A * xs ^ 2 + B * xs) else v_end

theorem convexQuadMinOnIcc_le {A B s_l s_u x : ℝ}
    (hA : 0 < A) (hx : x ∈ Icc s_l s_u) :
    convexQuadMinOnIcc A B s_l s_u ≤ A * x ^ 2 + B * x := by
  obtain ⟨hlo, hhi, hvert⟩ := convex_quad_ge_on_Icc (B := B) (s_l := s_l) (s_u := s_u) hA.le hx
  unfold convexQuadMinOnIcc
  dsimp only
  split_ifs with hmid
  · refine (min_le_right _ _).trans ?_
    have hxs : A * (-B / (2 * A)) ^ 2 + B * (-B / (2 * A)) = -B ^ 2 / (4 * A) := by
      field_simp [hA.ne']; ring
    rw [hxs]
    exact hvert hA
  · by_cases hl : -B / (2 * A) ≤ s_l
    · refine (min_le_left _ _).trans (hlo ?_)
      have h2A : 0 < 2 * A := by linarith
      have := (div_le_iff₀ h2A).mp hl
      linarith
    · refine (min_le_right _ _).trans (hhi ?_)
      have hgt : s_l < -B / (2 * A) := lt_of_not_ge hl
      have hsu : s_u ≤ -B / (2 * A) := le_of_not_gt fun hlt => hmid ⟨hgt, hlt⟩
      have h2A : 0 < 2 * A := by linarith
      have := (le_div_iff₀ h2A).mp hsu
      linarith

private theorem sq_zero_of_centered_le_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint1 : Integrable (fun u : ℝ => u) ν) (hc : (∫ u : ℝ, u ∂ν) = 0)
    (hle : ∀ᵐ u ∂ν, u ≤ 0) : (∫ u : ℝ, u ^ 2 ∂ν) = 0 := by
  have hnn : ∀ᵐ u ∂ν, 0 ≤ -u := hle.mono fun u hu => by linarith
  have hi0 : (∫ u : ℝ, -u ∂ν) = 0 := by rw [integral_neg, hc, neg_zero]
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hint1.neg).mp hi0
  have heq : (fun u : ℝ => u ^ 2) =ᵐ[ν] (fun _ => (0 : ℝ)) :=
    hz.mono fun u hu => by
      have hu0 : u = 0 := by simp only [Pi.zero_apply] at hu; linarith
      simp [hu0]
  rw [integral_congr_ae heq, integral_zero]

private theorem sq_zero_of_centered_ge_zero {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hint1 : Integrable (fun u : ℝ => u) ν) (hc : (∫ u : ℝ, u ∂ν) = 0)
    (hge : ∀ᵐ u ∂ν, 0 ≤ u) : (∫ u : ℝ, u ^ 2 ∂ν) = 0 := by
  have hz := (integral_eq_zero_iff_of_nonneg_ae hge hint1).mp hc
  have heq : (fun u : ℝ => u ^ 2) =ᵐ[ν] (fun _ => (0 : ℝ)) :=
    hz.mono fun u hu => by
      have hu0 : u = 0 := hu
      simp [hu0]
  rw [integral_congr_ae heq, integral_zero]

/-- Coupled tangent lower bound on `(thirdAbsoluteMoment P - r_cap) * (signScaleH P)^3`
over `p ∈ [p_l, p_u]`, `s₀ ∈ [s0l, s0u]`, `s₁ ∈ [s1l, s1u]` under `U₀ ≤ u₀` and `-u₁ ≤ U₁` a.e. -/
theorem coupled_tangent_rho_excess_le {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {p_l p_u s0l s0u s1l s1u u₀ u₁ r_cap v_l v_u : ℝ}
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (_hv_lo : 0 ≤ v_l)
    (hv : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc v_l v_u)
    (hvl_mid : v_l ≤ ((p_l + p_u) / 2) * (1 - (p_l + p_u) / 2))
    (hs0l : 0 ≤ s0l)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u)
    (hs1l : 0 ≤ s1l)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u)
    (hu₀_pos : 0 < u₀) (hU₀ : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ u₀)
    (hu₁_pos : 0 < u₁) (hU₁ : ∀ᵐ u ∂Mixture.positiveSignNoise P, -u₁ ≤ u)
    (hrcap : 0 ≤ r_cap)
    (hX_pos : 0 < v_l + (1 - p_u) * s0l + p_l * s1l) :
    let q_l := 1 - p_u
    let q_u := 1 - p_l
    let p_m := (p_l + p_u) / 2
    let q_m := 1 - p_m
    let ep := (p_u - p_l) / 2
    let v_m := p_m * q_m
    let s0m := (s0l + s0u) / 2
    let s1m := (s1l + s1u) / 2
    let X_lo := v_l + q_l * s0l + p_l * s1l
    let X_hi := v_u + q_u * s0u + p_u * s1u
    let X_m := v_m + q_m * s0m + p_m * s1m
    let sqXm := Real.sqrt X_m
    let dX_max := max |X_hi - X_m| |X_m - X_lo|
    let rem_X := (3 / (8 * Real.sqrt X_lo)) * dX_max ^ 2
    let v1m2v_m := v_m * (1 - 2 * v_m)
    let dv1m2v_m := (1 - 4 * v_m) * (1 - 2 * p_m)
    let c_p_mid :=
      dv1m2v_m + (3 * (q_m - p_m) + u₀) * s0m + (3 * (q_m - p_m) - u₁) * s1m -
        (3 / 2 : ℝ) * r_cap * sqXm * ((1 - 2 * p_m) - s0m + s1m)
    let p_err :=
      |c_p_mid| * ep +
        ep * (|3 * (q_m - p_m) + u₀ + (3 / 2 : ℝ) * r_cap * sqXm| * ((s0u - s0l) / 2) +
          |3 * (q_m - p_m) - u₁ - (3 / 2 : ℝ) * r_cap * sqXm| * ((s1u - s1l) / 2)) +
        (3 + 3 * (s0u + s1u)) * ep ^ 2
    let c_const :=
      v1m2v_m -
        r_cap * (X_m ^ (3 / 2 : ℝ) - (3 / 2 : ℝ) * sqXm * (q_m * s0m + p_m * s1m) + rem_X) -
        p_err
    let B0 := q_m * (3 * p_m - u₀) - (3 / 2 : ℝ) * r_cap * sqXm * q_m
    let B1 := p_m * (3 * q_m - u₁) - (3 / 2 : ℝ) * r_cap * sqXm * p_m
    (0 < q_l → 0 < p_l →
      c_const + convexQuadMinOnIcc (q_l / u₀) B0 s0l s0u +
        convexQuadMinOnIcc (p_l / u₁) B1 s1l s1u ≤
        (thirdAbsoluteMoment P - r_cap) * (signScaleH P) ^ 3) := by
  dsimp only
  intro hql_pos hpl_pos
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set v : ℝ := p * q
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set h : ℝ := signScaleH P
  have hp0 : 0 ≤ p := hpl0.trans hp.1
  have hp1 : p ≤ 1 := hp.2.trans hpu1
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hq_mem : q ∈ Icc (1 - p_u) (1 - p_l) := ⟨by dsimp [q]; linarith [hp.2], by dsimp [q]; linarith [hp.1]⟩
  have hs₀_nn : 0 ≤ s₀ := hs0l.trans hs₀.1
  have hs₁_nn : 0 ≤ s₁ := hs1l.trans hs₁.1
  -- One-sided cubic lower bounds from `(u₀ - u)(u + s₀/u₀)^2 ≥ 0` and `(u + u₁)(u - s₁/u₁)^2 ≥ 0`:
  have hcub0 : s₀ ^ 2 / u₀ - u₀ * s₀ ≤ -μ₀ := by
    set c : ℝ := s₀ / u₀
    have hae : ∀ᵐ u ∂Mixture.negativeSignNoise P, 0 ≤ (u₀ - u) * (u + c) ^ 2 :=
      hU₀.mono fun u hu => mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun u : ℝ => (u₀ - u) * (u + c) ^ 2) =
        fun u : ℝ => (-1) * u ^ 3 + (u₀ - 2 * c) * u ^ 2 + ((2 * u₀ * c - c ^ 2) * u + u₀ * c ^ 2) := by
      funext u; ring
    have hi3 := (Mixture.signNoises_integrable_cube hP).1.const_mul (-1)
    have hi2 := (Mixture.signNoises_integrable_sq hP).1.const_mul (u₀ - 2 * c)
    have hi1 := (Mixture.signNoises_integrable hP).1.const_mul (2 * u₀ * c - c ^ 2)
    have hi0 := integrable_const (u₀ * c ^ 2) (μ := (Mixture.negativeSignNoise P : Measure ℝ))
    have hi32 : Integrable (fun x : ℝ => (-1) * x ^ 3 + (u₀ - 2 * c) * x ^ 2)
        (Mixture.negativeSignNoise P) := hi3.add hi2
    have hi10 : Integrable (fun x : ℝ => (2 * u₀ * c - c ^ 2) * x + u₀ * c ^ 2)
        (Mixture.negativeSignNoise P) := hi1.add hi0
    rw [hexp, integral_add hi32 hi10, integral_add hi3 hi2, integral_add hi1 hi0,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (Mixture.signNoises_centered hP).1, integral_const, probReal_univ, one_smul] at hnn
    change 0 ≤ (-1) * μ₀ + (u₀ - 2 * c) * s₀ + ((2 * u₀ * c - c ^ 2) * 0 + u₀ * c ^ 2) at hnn
    have halg : (u₀ - 2 * c) * s₀ + u₀ * c ^ 2 = u₀ * s₀ - s₀ ^ 2 / u₀ := by
      dsimp [c]; field_simp [hu₀_pos.ne']; ring
    linarith
  have hcub1 : s₁ ^ 2 / u₁ - u₁ * s₁ ≤ μ₁ := by
    set c : ℝ := s₁ / u₁
    have hae : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ (u + u₁) * (u - c) ^ 2 :=
      hU₁.mono fun u hu => mul_nonneg (by linarith) (sq_nonneg _)
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun u : ℝ => (u + u₁) * (u - c) ^ 2) =
        fun u : ℝ => 1 * u ^ 3 + (u₁ - 2 * c) * u ^ 2 + ((c ^ 2 - 2 * u₁ * c) * u + u₁ * c ^ 2) := by
      funext u; ring
    have hi3 := (Mixture.signNoises_integrable_cube hP).2.const_mul 1
    have hi2 := (Mixture.signNoises_integrable_sq hP).2.const_mul (u₁ - 2 * c)
    have hi1 := (Mixture.signNoises_integrable hP).2.const_mul (c ^ 2 - 2 * u₁ * c)
    have hi0 := integrable_const (u₁ * c ^ 2) (μ := (Mixture.positiveSignNoise P : Measure ℝ))
    have hi32 : Integrable (fun x : ℝ => 1 * x ^ 3 + (u₁ - 2 * c) * x ^ 2)
        (Mixture.positiveSignNoise P) := hi3.add hi2
    have hi10 : Integrable (fun x : ℝ => (c ^ 2 - 2 * u₁ * c) * x + u₁ * c ^ 2)
        (Mixture.positiveSignNoise P) := hi1.add hi0
    rw [hexp, integral_add hi32 hi10, integral_add hi3 hi2, integral_add hi1 hi0,
      integral_const_mul, integral_const_mul, integral_const_mul,
      (Mixture.signNoises_centered hP).2, integral_const, probReal_univ, one_smul] at hnn
    change 0 ≤ 1 * μ₁ + (u₁ - 2 * c) * s₁ + ((c ^ 2 - 2 * u₁ * c) * 0 + u₁ * c ^ 2) at hnn
    have halg : (u₁ - 2 * c) * s₁ + u₁ * c ^ 2 = u₁ * s₁ - s₁ ^ 2 / u₁ := by
      dsimp [c]; field_simp [hu₁_pos.ne']; ring
    linarith
  have hrho_ge :
      v * (1 - 2 * v) + q * (3 * p - u₀) * s₀ + q * (s₀ ^ 2 / u₀) +
          p * (3 * q - u₁) * s₁ + p * (s₁ ^ 2 / u₁) ≤
        thirdAbsoluteMoment P * h ^ 3 := by
    rw [rho_mul_signScaleH_cube_eq hP]
    have hq_cub := mul_le_mul_of_nonneg_left hcub0 hq0
    have hp_cub := mul_le_mul_of_nonneg_left hcub1 hp0
    have hid :
        v * (1 - 2 * v) + q * (3 * p - u₀) * s₀ + q * (s₀ ^ 2 / u₀) +
            p * (3 * q - u₁) * s₁ + p * (s₁ ^ 2 / u₁) =
          v * (1 - 2 * v) + 3 * v * (s₀ + s₁) + q * (s₀ ^ 2 / u₀ - u₀ * s₀) +
            p * (s₁ ^ 2 / u₁ - u₁ * s₁) := by
      dsimp [v]; ring
    rw [hid]
    change _ ≤ v * (1 - 2 * v) + 3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁
    linarith
  -- Midpoint variables:
  set p_m : ℝ := (p_l + p_u) / 2
  set q_m : ℝ := 1 - p_m
  set ep : ℝ := (p_u - p_l) / 2
  set v_m : ℝ := p_m * q_m
  set s0m : ℝ := (s0l + s0u) / 2
  set s1m : ℝ := (s1l + s1u) / 2
  set dp : ℝ := p - p_m
  set ds0 : ℝ := s₀ - s0m
  set ds1 : ℝ := s₁ - s1m
  have hep_nn : 0 ≤ ep := by dsimp [ep]; linarith [hp.1, hp.2]
  have hdp_abs : |dp| ≤ ep := abs_le.mpr ⟨by dsimp [dp, p_m, ep]; linarith [hp.1], by dsimp [dp, p_m, ep]; linarith [hp.2]⟩
  have hdp_sq : dp ^ 2 ≤ ep ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg dp) hdp_abs 2
    rwa [sq_abs] at this
  have hds0_abs : |ds0| ≤ (s0u - s0l) / 2 :=
    abs_le.mpr ⟨by dsimp [ds0, s0m]; linarith [hs₀.1], by dsimp [ds0, s0m]; linarith [hs₀.2]⟩
  have hds1_abs : |ds1| ≤ (s1u - s1l) / 2 :=
    abs_le.mpr ⟨by dsimp [ds1, s1m]; linarith [hs₁.1], by dsimp [ds1, s1m]; linarith [hs₁.2]⟩
  -- 1) SOS bound on `v * (1 - 2 * v)`:
  have hpm0 : 0 ≤ p_m := by dsimp [p_m]; linarith [hp.1, hp.2]
  have hpm1 : p_m ≤ 1 := by dsimp [p_m]; linarith [hp.1, hp.2]
  have hv1m2v_sos :
      v_m * (1 - 2 * v_m) + (1 - 4 * v_m) * (1 - 2 * p_m) * dp - 3 * dp ^ 2 ≤
        v * (1 - 2 * v) := by
    have hid :
        v * (1 - 2 * v) -
            (v_m * (1 - 2 * v_m) + (1 - 4 * v_m) * (1 - 2 * p_m) * dp - 3 * dp ^ 2) =
          dp ^ 2 * (2 * p * (1 - p) + 6 * p_m * (1 - p_m) +
            2 * p * (1 - p_m) + 2 * p_m * (1 - p)) := by
      dsimp [v, q, v_m, q_m, dp]; ring
    have hnn :
        0 ≤ dp ^ 2 * (2 * p * (1 - p) + 6 * p_m * (1 - p_m) +
          2 * p * (1 - p_m) + 2 * p_m * (1 - p)) :=
      mul_nonneg (sq_nonneg dp) (by
        have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        have h1mpm : 0 ≤ 1 - p_m := sub_nonneg.mpr hpm1
        positivity)
    linarith
  -- 2) Exact `X = h^2` enclosure and `X^{3/2}` Taylor upper bound:
  set X : ℝ := v + q * s₀ + p * s₁
  set X_lo : ℝ := v_l + (1 - p_u) * s0l + p_l * s1l
  set X_hi : ℝ := v_u + (1 - p_l) * s0u + p_u * s1u
  set X_m : ℝ := v_m + q_m * s0m + p_m * s1m
  have hX_eq_h2 : X = h ^ 2 := by
    rw [signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance Mixture.signNoiseBudget
    obtain ⟨_, _, hpq_add⟩ := hP.signMass_pos_and_add_one
    have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
    dsimp [X, v, s₀, s₁, q, p]
    rw [hqc]; ring
  have hh3_eq_X : h ^ 3 = X ^ (3 / 2 : ℝ) := by
    have hh_pos : 0 < h := signScaleH_pos hP
    have hX_pos_cur : 0 < X := by rw [hX_eq_h2]; exact sq_pos_of_pos hh_pos
    rw [rpow_three_halves_eq_mul_sqrt hX_pos_cur.le, hX_eq_h2, Real.sqrt_sq hh_pos.le]
    ring
  have hX_mem : X ∈ Icc X_lo X_hi := by
    refine ⟨?_, ?_⟩
    · have h1 : (1 - p_u) * s0l ≤ q * s₀ := mul_le_mul hq_mem.1 hs₀.1 hs0l hq0
      have h2 : p_l * s1l ≤ p * s₁ := mul_le_mul hp.1 hs₁.1 hs1l hp0
      dsimp [X, X_lo]; linarith [hv.1]
    · have h1 : q * s₀ ≤ (1 - p_l) * s0u :=
        mul_le_mul hq_mem.2 hs₀.2 hs₀_nn (by linarith [hpl0, hp.1, hp.2, hpu1])
      have h2 : p * s₁ ≤ p_u * s1u := mul_le_mul hp.2 hs₁.2 hs₁_nn (hpl0.trans (hp.1.trans hp.2))
      dsimp [X, X_hi]; linarith [hv.2]
  have hXm_ge : X_lo ≤ X_m := by
    have hqm_ge : 1 - p_u ≤ q_m := by dsimp [q_m, p_m]; linarith [hp.1, hp.2]
    have hs0m_ge : s0l ≤ s0m := by dsimp [s0m]; linarith [hs₀.1, hs₀.2]
    have hp_ge : p_l ≤ p_m := by dsimp [p_m]; linarith [hp.1, hp.2]
    have hs1m_ge : s1l ≤ s1m := by dsimp [s1m]; linarith [hs₁.1, hs₁.2]
    have hqm0 : 0 ≤ q_m := sub_nonneg.mpr hpm1
    have h1 : (1 - p_u) * s0l ≤ q_m * s0m := mul_le_mul hqm_ge hs0m_ge hs0l hqm0
    have h2 : p_l * s1l ≤ p_m * s1m := mul_le_mul hp_ge hs1m_ge hs1l hpm0
    have hv_mid_le : v_l ≤ v_m := hvl_mid
    dsimp only [X_lo, X_m]
    linarith only [hv_mid_le, h1, h2]
  set dX_max : ℝ := max |X_hi - X_m| |X_m - X_lo|
  have hdX_le : |X - X_m| ≤ dX_max := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : X_m - X ≤ |X_m - X_lo| := (by linarith [hX_mem.1] : X_m - X ≤ X_m - X_lo).trans (le_abs_self _)
      linarith [le_max_right |X_hi - X_m| |X_m - X_lo|]
    · have : X - X_m ≤ |X_hi - X_m| := (by linarith [hX_mem.2] : X - X_m ≤ X_hi - X_m).trans (le_abs_self _)
      linarith [le_max_left |X_hi - X_m| |X_m - X_lo|]
  set sqXm : ℝ := Real.sqrt X_m
  set rem_X : ℝ := (3 / (8 * Real.sqrt X_lo)) * dX_max ^ 2
  have hX32_tay := rpow_three_halves_taylor_le hX_pos hX_mem.1 hXm_ge hdX_le
  change X ^ (3 / 2 : ℝ) ≤ X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * sqXm * (X - X_m) + rem_X at hX32_tay
  have hrcap_X := mul_le_mul_of_nonneg_left hX32_tay hrcap
  -- Algebraic decomposition of the combined excess:
  set c_p_mid : ℝ :=
    (1 - 4 * v_m) * (1 - 2 * p_m) + (3 * (q_m - p_m) + u₀) * s0m +
      (3 * (q_m - p_m) - u₁) * s1m - (3 / 2 : ℝ) * r_cap * sqXm * ((1 - 2 * p_m) - s0m + s1m)
  set k_ds0 : ℝ := 3 * (q_m - p_m) + u₀ + (3 / 2 : ℝ) * r_cap * sqXm
  set k_ds1 : ℝ := 3 * (q_m - p_m) - u₁ - (3 / 2 : ℝ) * r_cap * sqXm
  set B0 : ℝ := q_m * (3 * p_m - u₀) - (3 / 2 : ℝ) * r_cap * sqXm * q_m
  set B1 : ℝ := p_m * (3 * q_m - u₁) - (3 / 2 : ℝ) * r_cap * sqXm * p_m
  have hdecomp :
      (v_m * (1 - 2 * v_m) + (1 - 4 * v_m) * (1 - 2 * p_m) * dp - 3 * dp ^ 2) +
        q * (3 * p - u₀) * s₀ + q * (s₀ ^ 2 / u₀) +
        p * (3 * q - u₁) * s₁ + p * (s₁ ^ 2 / u₁) -
        r_cap * (X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * sqXm * (X - X_m) + rem_X) =
      (v_m * (1 - 2 * v_m) -
        r_cap * (X_m ^ (3 / 2 : ℝ) - (3 / 2 : ℝ) * sqXm * (q_m * s0m + p_m * s1m) + rem_X)) +
        (q * (s₀ ^ 2 / u₀) + B0 * s₀) +
        (p * (s₁ ^ 2 / u₁) + B1 * s₁) +
        c_p_mid * dp + k_ds0 * dp * ds0 + k_ds1 * dp * ds1 -
        (3 + 3 * (s₀ + s₁)) * dp ^ 2 +
        (3 / 2 : ℝ) * r_cap * sqXm * dp ^ 2 := by
    dsimp [X, v, q, q_m, dp, ds0, ds1, c_p_mid, k_ds0, k_ds1, B0, B1]
    ring
  -- Bound each piece below:
  have hq_sq0 : ((1 - p_u) / u₀) * s₀ ^ 2 ≤ q * (s₀ ^ 2 / u₀) := by
    have : (1 - p_u) * (s₀ ^ 2 / u₀) ≤ q * (s₀ ^ 2 / u₀) :=
      mul_le_mul_of_nonneg_right hq_mem.1 (div_nonneg (sq_nonneg s₀) hu₀_pos.le)
    linarith [show ((1 - p_u) / u₀) * s₀ ^ 2 = (1 - p_u) * (s₀ ^ 2 / u₀) by ring]
  have hp_sq1 : (p_l / u₁) * s₁ ^ 2 ≤ p * (s₁ ^ 2 / u₁) := by
    have : p_l * (s₁ ^ 2 / u₁) ≤ p * (s₁ ^ 2 / u₁) :=
      mul_le_mul_of_nonneg_right hp.1 (div_nonneg (sq_nonneg s₁) hu₁_pos.le)
    linarith [show (p_l / u₁) * s₁ ^ 2 = p_l * (s₁ ^ 2 / u₁) by ring]
  have hq_min0 := convexQuadMinOnIcc_le (B := B0) (div_pos hql_pos hu₀_pos) hs₀
  have hp_min1 := convexQuadMinOnIcc_le (B := B1) (div_pos hpl_pos hu₁_pos) hs₁
  have herr1 : -(|c_p_mid| * ep) ≤ c_p_mid * dp := by
    have h1 : -(c_p_mid * dp) ≤ |c_p_mid * dp| := neg_le_abs _
    rw [abs_mul] at h1
    have h2 : |c_p_mid| * |dp| ≤ |c_p_mid| * ep := mul_le_mul_of_nonneg_left hdp_abs (abs_nonneg _)
    linarith
  have herr2 : -(ep * (|k_ds0| * ((s0u - s0l) / 2))) ≤ k_ds0 * dp * ds0 := by
    have h1 : -(k_ds0 * dp * ds0) ≤ |k_ds0 * dp * ds0| := neg_le_abs _
    rw [abs_mul, abs_mul] at h1
    have h2 : |k_ds0| * |dp| * |ds0| ≤ |k_ds0| * ep * ((s0u - s0l) / 2) := by
      have ha : |k_ds0| * |dp| ≤ |k_ds0| * ep := mul_le_mul_of_nonneg_left hdp_abs (abs_nonneg _)
      exact mul_le_mul ha hds0_abs (abs_nonneg _) (mul_nonneg (abs_nonneg _) hep_nn)
    linarith
  have herr3 : -(ep * (|k_ds1| * ((s1u - s1l) / 2))) ≤ k_ds1 * dp * ds1 := by
    have h1 : -(k_ds1 * dp * ds1) ≤ |k_ds1 * dp * ds1| := neg_le_abs _
    rw [abs_mul, abs_mul] at h1
    have h2 : |k_ds1| * |dp| * |ds1| ≤ |k_ds1| * ep * ((s1u - s1l) / 2) := by
      have ha : |k_ds1| * |dp| ≤ |k_ds1| * ep := mul_le_mul_of_nonneg_left hdp_abs (abs_nonneg _)
      exact mul_le_mul ha hds1_abs (abs_nonneg _) (mul_nonneg (abs_nonneg _) hep_nn)
    linarith
  have herr4 : -((3 + 3 * (s0u + s1u)) * ep ^ 2) ≤ -((3 + 3 * (s₀ + s₁)) * dp ^ 2) := by
    have h1 : (3 + 3 * (s₀ + s₁)) * dp ^ 2 ≤ (3 + 3 * (s0u + s1u)) * ep ^ 2 :=
      mul_le_mul (by linarith [hs₀.2, hs₁.2]) hdp_sq (sq_nonneg dp)
        (by linarith [hs0l, hs₀.1, hs₀.2, hs1l, hs₁.1, hs₁.2])
    linarith
  have h0_quad : convexQuadMinOnIcc ((1 - p_u) / u₀) B0 s0l s0u ≤ q * (s₀ ^ 2 / u₀) + B0 * s₀ :=
    hq_min0.trans (add_le_add hq_sq0 le_rfl)
  have h1_quad : convexQuadMinOnIcc (p_l / u₁) B1 s1l s1u ≤ p * (s₁ ^ 2 / u₁) + B1 * s₁ :=
    hp_min1.trans (add_le_add hp_sq1 le_rfl)
  have herr23 :
      -(ep * (|k_ds0| * ((s0u - s0l) / 2) + |k_ds1| * ((s1u - s1l) / 2))) ≤
        k_ds0 * dp * ds0 + k_ds1 * dp * ds1 := by
    rw [mul_add]; linarith only [herr2, herr3]
  have hbonus : 0 ≤ (3 / 2 : ℝ) * r_cap * sqXm * dp ^ 2 := by
    dsimp [sqXm]; positivity
  rw [hh3_eq_X] at hrho_ge
  rw [sub_mul (thirdAbsoluteMoment P) r_cap, hh3_eq_X]
  linarith only [hrho_ge, hv1m2v_sos, hrcap_X, hdecomp, h0_quad, h1_quad,
    herr1, herr23, herr4, hbonus]

/-- Monotone lower bound on `(3 p (σ + 3) - (σ + 7) a₀) s₀ + (σ + 1) s₀^2 / a₀` at `a₀ ≤ a0u` (`0 < a0u`),
covering BOTH `a₀ = 0` (where `s₀ = 0`) and `0 < a₀`. -/
private theorem neg_defect_s0_ge_at_upper {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {σ p a₀ a0u : ℝ} (_hσ1 : 1 ≤ σ) (ha₀_nn : 0 ≤ a₀) (ha₀_hi : a₀ ≤ a0u) (_ha0u_pos : 0 < a0u)
    (hb0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀) :
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    (3 * p * (σ + 3) - (σ + 7) * a0u) * s₀ + (σ + 1) * s₀ ^ 2 / a0u ≤
      (3 * p * (σ + 3) - (σ + 7) * a₀) * s₀ + (σ + 1) * s₀ ^ 2 / a₀ := by
  dsimp only
  set s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le ha₀_nn with rfl | ha₀_pos
  · have hs0_0 : s₀ = 0 := sq_zero_of_centered_le_zero
      (Mixture.signNoises_integrable hP).1 (Mixture.signNoises_centered hP).1 hb0
    simp [s₀, hs0_0]
  · have h1 : (3 * p * (σ + 3) - (σ + 7) * a0u) * s₀ ≤ (3 * p * (σ + 3) - (σ + 7) * a₀) * s₀ :=
      mul_le_mul_of_nonneg_right (by nlinarith) hs₀_nn
    have h2 : (σ + 1) * s₀ ^ 2 / a0u ≤ (σ + 1) * s₀ ^ 2 / a₀ :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) (sq_nonneg s₀)) ha₀_pos ha₀_hi
    exact add_le_add h1 h2

/-- Monotone lower bound on `(3 q (σ + 1) - (σ + 5) a₁) s₁ + (σ - 1) s₁^2 / a₁` at `a₁ ≤ a1u` (`0 < a1u`),
covering BOTH `a₁ = 0` (where `s₁ = 0`) and `0 < a₁`. -/
private theorem pos_defect_s1_ge_at_upper {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {σ q a₁ a1u : ℝ} (hσ1 : 1 ≤ σ) (ha₁_nn : 0 ≤ a₁) (ha₁_hi : a₁ ≤ a1u) (_ha1u_pos : 0 < a1u)
    (hb1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u) :
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    (3 * q * (σ + 1) - (σ + 5) * a1u) * s₁ + (σ - 1) * s₁ ^ 2 / a1u ≤
      (3 * q * (σ + 1) - (σ + 5) * a₁) * s₁ + (σ - 1) * s₁ ^ 2 / a₁ := by
  dsimp only
  set s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le ha₁_nn with rfl | ha₁_pos
  · have hb1' : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ u := hb1.mono fun u hu => by linarith
    have hs1_0 : s₁ = 0 := sq_zero_of_centered_ge_zero
      (Mixture.signNoises_integrable hP).2 (Mixture.signNoises_centered hP).2 hb1'
    simp [s₁, hs1_0]
  · have h1 : (3 * q * (σ + 1) - (σ + 5) * a1u) * s₁ ≤ (3 * q * (σ + 1) - (σ + 5) * a₁) * s₁ :=
      mul_le_mul_of_nonneg_right (by nlinarith) hs₁_nn
    have h2 : (σ - 1) * s₁ ^ 2 / a1u ≤ (σ - 1) * s₁ ^ 2 / a₁ :=
      div_le_div_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hσ1) (sq_nonneg s₁)) ha₁_pos ha₁_hi
    exact add_le_add h1 h2

/-- Rectangle lower bounds on `supportGapDefect P * h^3` (`sc_lb`) and on the halfplane constant
part (`hp_const_lb`) at `σ ∈ [3, √10]` (`cert_5_to_9_rigorous.py`, `defect_rect_lb_and_hp_const`). -/
theorem defect_rect_lb_and_hp_const_le {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {σ p_l p_u v_l v_u s0l s0u s1l s1u a0l a0u a1l a1u a₀ a₁ : ℝ}
    (hσ3 : 3 ≤ σ) (hσ10 : σ ≤ Real.sqrt 10)
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hv : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc v_l v_u)
    (hs0l : 0 ≤ s0l)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u)
    (hs1l : 0 ≤ s1l)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u)
    (ha0l_nn : 0 ≤ a0l) (ha0u_pos : 0 < a0u) (ha₀ : a₀ ∈ Icc a0l a0u)
    (ha1l_nn : 0 ≤ a1l) (ha1u_pos : 0 < a1u) (ha₁ : a₁ ∈ Icc a1l a1u)
    (hb0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hb1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u)
    (hsc_ineq :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let q := 1 - p
      let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
      let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
      bernoulliDefectSq σ p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
        q * ((3 * p * (σ + 3) - (σ + 7) * a₀) * s0v + (σ + 1) * s0v ^ 2 / a₀) +
        p * ((3 * q * (σ + 1) - (σ + 5) * a₁) * s1v + (σ - 1) * s1v ^ 2 / a₁) ≤
          supportGapDefect P * (signScaleH P) ^ 3) :
    let q_l := 1 - p_u
    let q_u := 1 - p_l
    let B_sig_lo :=
      min (bernoulliDefectSq σ p_l) (bernoulliDefectSq σ p_u) - (11 / 10 : ℝ) * (p_u - p_l) ^ 2
    let F_lo :=
      min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
        (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u))
    let tF := 6 * (if 0 ≤ F_lo then v_l else v_u) * F_lo
    let c0_lo := 3 * p_l * (σ + 3) - (σ + 7) * a0u
    let inner0 := convexQuadMinOnIcc ((σ + 1) / a0u) c0_lo s0l s0u
    let t0 := (if 0 ≤ inner0 then q_l else q_u) * inner0
    let c1_lo := 3 * q_l * (σ + 1) - (σ + 5) * a1u
    let inner1 := convexQuadMinOnIcc ((σ - 1) / a1u) c1_lo s1l s1u
    let t1 := (if 0 ≤ inner1 then p_l else p_u) * inner1
    let hp0_c := 3 * p_l * (σ + 3) - 6 * a0u
    let hp0 := (if 0 ≤ hp0_c then q_l * s0l else q_u * s0u) * hp0_c
    let hp1_c := 3 * q_l * (σ + 1) - 6 * a1u
    let hp1 := (if 0 ≤ hp1_c then p_l * s1l else p_u * s1u) * hp1_c
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    B_sig_lo + tF + t0 + t1 ≤ supportGapDefect P * (signScaleH P) ^ 3 ∧
      B_sig_lo + tF + hp0 + hp1 ≤
        bernoulliDefectSq σ p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
          q * s0v * (3 * p * (σ + 3) - 6 * a₀) +
          p * s1v * (3 * q * (σ + 1) - 6 * a₁) := by
  have _ := hσ10
  dsimp only at hsc_ineq ⊢
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set s0v : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1v : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  have hp0 : 0 ≤ p := hpl0.trans hp.1
  have hp1 : p ≤ 1 := hp.2.trans hpu1
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hq_mem : q ∈ Icc (1 - p_u) (1 - p_l) := ⟨by dsimp [q]; linarith [hp.2], by dsimp [q]; linarith [hp.1]⟩
  have hv_nn : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hs0_nn : 0 ≤ s0v := hs0l.trans hs₀.1
  have hs1_nn : 0 ≤ s1v := hs1l.trans hs₁.1
  have hB_sig :
      min (bernoulliDefectSq σ p_l) (bernoulliDefectSq σ p_u) - (11 / 10 : ℝ) * (p_u - p_l) ^ 2 ≤
        bernoulliDefectSq σ p := by
    have h := bernoulliDefectSq_ge_min_sub hσ3 hp
    have hsq := sq_nonneg (p_u - p_l)
    linarith only [h, hsq]
  set F_lo :=
    min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
      (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u))
  have hF_ge : F_lo ≤ inwardConcaveF a₀ a₁ := inwardConcaveF_ge_min_corners ha₀ ha₁
  have htF_le : 6 * (if 0 ≤ F_lo then v_l else v_u) * F_lo ≤ 6 * (p * q) * inwardConcaveF a₀ a₁ := by
    have hmul : (if 0 ≤ F_lo then v_l else v_u) * F_lo ≤ (p * q) * inwardConcaveF a₀ a₁ := by
      split_ifs with hF0
      · exact (mul_le_mul_of_nonneg_right hv.1 hF0).trans (mul_le_mul_of_nonneg_left hF_ge hv_nn)
      · have hF_neg : F_lo ≤ 0 := le_of_not_ge hF0
        exact (mul_le_mul_of_nonpos_right hv.2 hF_neg).trans (mul_le_mul_of_nonneg_left hF_ge hv_nn)
    linarith only [hmul]
  -- Part 1: sharp scalar `t0 + t1`
  set c0_lo := 3 * p_l * (σ + 3) - (σ + 7) * a0u
  set inner0 := convexQuadMinOnIcc ((σ + 1) / a0u) c0_lo s0l s0u
  have hinner0_le :
      inner0 ≤ (3 * p * (σ + 3) - (σ + 7) * a₀) * s0v + (σ + 1) * s0v ^ 2 / a₀ := by
    have hq0_min := convexQuadMinOnIcc_le (B := c0_lo) (div_pos (by linarith only [hσ3] : 0 < σ + 1) ha0u_pos) hs₀
    have hc0_step : c0_lo ≤ 3 * p * (σ + 3) - (σ + 7) * a0u :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith only [hp.1]) (by linarith only [hσ3])) _
    have hc0_le : c0_lo * s0v ≤ (3 * p * (σ + 3) - (σ + 7) * a0u) * s0v :=
      mul_le_mul_of_nonneg_right hc0_step hs0_nn
    have hmono0 := neg_defect_s0_ge_at_upper (σ := σ) (p := p) hP
      (by linarith only [hσ3]) (ha0l_nn.trans ha₀.1) ha₀.2 ha0u_pos hb0
    dsimp only at hmono0
    have hrew : ((σ + 1) / a0u) * s0v ^ 2 = (σ + 1) * s0v ^ 2 / a0u := by ring
    linarith only [hq0_min, hc0_le, hmono0, hrew]
  have ht0_le :
      (if 0 ≤ inner0 then 1 - p_u else 1 - p_l) * inner0 ≤
        q * ((3 * p * (σ + 3) - (σ + 7) * a₀) * s0v + (σ + 1) * s0v ^ 2 / a₀) := by
    split_ifs with hi0
    · exact (mul_le_mul_of_nonneg_right hq_mem.1 hi0).trans (mul_le_mul_of_nonneg_left hinner0_le hq0)
    · exact (mul_le_mul_of_nonpos_right hq_mem.2 (le_of_not_ge hi0)).trans
        (mul_le_mul_of_nonneg_left hinner0_le hq0)
  set c1_lo := 3 * (1 - p_u) * (σ + 1) - (σ + 5) * a1u
  set inner1 := convexQuadMinOnIcc ((σ - 1) / a1u) c1_lo s1l s1u
  have hinner1_le :
      inner1 ≤ (3 * q * (σ + 1) - (σ + 5) * a₁) * s1v + (σ - 1) * s1v ^ 2 / a₁ := by
    have hq1_min := convexQuadMinOnIcc_le (B := c1_lo) (div_pos (by linarith only [hσ3] : 0 < σ - 1) ha1u_pos) hs₁
    have hc1_step : c1_lo ≤ 3 * q * (σ + 1) - (σ + 5) * a1u :=
      sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith only [hq_mem.1]) (by linarith only [hσ3])) _
    have hc1_le : c1_lo * s1v ≤ (3 * q * (σ + 1) - (σ + 5) * a1u) * s1v :=
      mul_le_mul_of_nonneg_right hc1_step hs1_nn
    have hmono1 := pos_defect_s1_ge_at_upper (σ := σ) (q := q) hP
      (by linarith only [hσ3]) (ha1l_nn.trans ha₁.1) ha₁.2 ha1u_pos hb1
    dsimp only at hmono1
    have hrew : ((σ - 1) / a1u) * s1v ^ 2 = (σ - 1) * s1v ^ 2 / a1u := by ring
    linarith only [hq1_min, hc1_le, hmono1, hrew]
  have ht1_le :
      (if 0 ≤ inner1 then p_l else p_u) * inner1 ≤
        p * ((3 * q * (σ + 1) - (σ + 5) * a₁) * s1v + (σ - 1) * s1v ^ 2 / a₁) := by
    split_ifs with hi1
    · exact (mul_le_mul_of_nonneg_right hp.1 hi1).trans (mul_le_mul_of_nonneg_left hinner1_le hp0)
    · exact (mul_le_mul_of_nonpos_right hp.2 (le_of_not_ge hi1)).trans
        (mul_le_mul_of_nonneg_left hinner1_le hp0)
  -- Part 2: halfplane constant `hp0 + hp1`
  set hp0_c := 3 * p_l * (σ + 3) - 6 * a0u
  have hhp0_c_le : hp0_c ≤ 3 * p * (σ + 3) - 6 * a₀ :=
    sub_le_sub (mul_le_mul_of_nonneg_right (by linarith only [hp.1]) (by linarith only [hσ3]))
      (by linarith only [ha₀.2])
  have hqs0_mem : q * s0v ∈ Icc ((1 - p_u) * s0l) ((1 - p_l) * s0u) :=
    ⟨by
      rcases le_or_gt 0 (1 - p_u) with hql0 | hql_neg
      · exact mul_le_mul hq_mem.1 hs₀.1 hs0l hq0
      · exact (mul_nonpos_of_nonpos_of_nonneg hql_neg.le hs0l).trans (mul_nonneg hq0 hs0_nn),
     mul_le_mul hq_mem.2 hs₀.2 hs0_nn (by linarith only [hpl0, hp.1, hp.2, hpu1])⟩
  have hhp0_le :
      (if 0 ≤ hp0_c then (1 - p_u) * s0l else (1 - p_l) * s0u) * hp0_c ≤
        q * s0v * (3 * p * (σ + 3) - 6 * a₀) := by
    split_ifs with hc
    · exact (mul_le_mul_of_nonneg_right hqs0_mem.1 hc).trans
        (mul_le_mul_of_nonneg_left hhp0_c_le (mul_nonneg hq0 hs0_nn))
    · exact (mul_le_mul_of_nonpos_right hqs0_mem.2 (le_of_not_ge hc)).trans
        (mul_le_mul_of_nonneg_left hhp0_c_le (mul_nonneg hq0 hs0_nn))
  set hp1_c := 3 * (1 - p_u) * (σ + 1) - 6 * a1u
  have hhp1_c_le : hp1_c ≤ 3 * q * (σ + 1) - 6 * a₁ :=
    sub_le_sub (mul_le_mul_of_nonneg_right (by linarith only [hq_mem.1]) (by linarith only [hσ3]))
      (by linarith only [ha₁.2])
  have hps1_mem : p * s1v ∈ Icc (p_l * s1l) (p_u * s1u) :=
    ⟨mul_le_mul hp.1 hs₁.1 hs1l hp0,
     mul_le_mul hp.2 hs₁.2 hs1_nn (hpl0.trans (hp.1.trans hp.2))⟩
  have hhp1_le :
      (if 0 ≤ hp1_c then p_l * s1l else p_u * s1u) * hp1_c ≤
        p * s1v * (3 * q * (σ + 1) - 6 * a₁) := by
    split_ifs with hc
    · exact (mul_le_mul_of_nonneg_right hps1_mem.1 hc).trans
        (mul_le_mul_of_nonneg_left hhp1_c_le (mul_nonneg hp0 hs1_nn))
    · exact (mul_le_mul_of_nonpos_right hps1_mem.2 (le_of_not_ge hc)).trans
        (mul_le_mul_of_nonneg_left hhp1_c_le (mul_nonneg hp0 hs1_nn))
  exact ⟨by linarith only [hsc_ineq, hB_sig, htF_le, ht0_le, ht1_le],
    by linarith only [hB_sig, htF_le, hhp0_le, hhp1_le]⟩

/-- Coupled lower bound on `(supportGapDefect P - D_cap) * (signScaleH P)^3`
over `(p, s₀, s₁, a₀, a₁)` (`cert_5_to_9_rigorous.py`, `coupled_defect_excess_lb`). -/
theorem coupled_defect_excess_le {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {σ p_l p_u v_l v_u s0l s0u s1l s1u a0l a0u a1l a1u a₀ a₁ D_cap : ℝ}
    (hσ3 : 3 ≤ σ) (_hσ10 : σ ≤ Real.sqrt 10)
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hv : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc v_l v_u)
    (hs0l : 0 ≤ s0l)
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc s0l s0u)
    (hs1l : 0 ≤ s1l)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc s1l s1u)
    (ha0l_nn : 0 ≤ a0l) (ha0u_pos : 0 < a0u) (ha₀ : a₀ ∈ Icc a0l a0u)
    (ha1l_nn : 0 ≤ a1l) (ha1u_pos : 0 < a1u) (ha₁ : a₁ ∈ Icc a1l a1u)
    (hb0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hb1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u)
    (hDcap : 0 ≤ D_cap)
    (hX_pos : 0 < v_l + (1 - p_u) * s0l + p_l * s1l)
    (hsc_ineq :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let q := 1 - p
      let s0v := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
      let s1v := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
      bernoulliDefectSq σ p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
        q * ((3 * p * (σ + 3) - (σ + 7) * a₀) * s0v + (σ + 1) * s0v ^ 2 / a₀) +
        p * ((3 * q * (σ + 1) - (σ + 5) * a₁) * s1v + (σ - 1) * s1v ^ 2 / a₁) ≤
          supportGapDefect P * (signScaleH P) ^ 3) :
    let q_l := 1 - p_u
    let q_u := 1 - p_l
    let X_lo := v_l + q_l * s0l + p_l * s1l
    let X_hi := v_u + q_u * s0u + p_u * s1u
    let X_m := (X_lo + X_hi) / 2
    let sqXm := Real.sqrt X_m
    let rem_X := (3 / (8 * Real.sqrt X_lo)) * ((X_hi - X_lo) / 2) ^ 2
    let rhs_0 := D_cap * (X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * sqXm * (v_u - X_m) + rem_X)
    let B_sig_lo :=
      min (bernoulliDefectSq σ p_l) (bernoulliDefectSq σ p_u) - (11 / 10 : ℝ) * (p_u - p_l) ^ 2
    let F_lo :=
      min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
        (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u))
    let tF := 6 * (if 0 ≤ F_lo then v_l else v_u) * F_lo
    let c0_lo := 3 * p_l * (σ + 3) - (σ + 7) * a0u
    let B0 := (if 0 ≤ c0_lo then q_l else q_u) * c0_lo - (3 / 2 : ℝ) * D_cap * sqXm * q_u
    let A0 := q_l * (σ + 1) / a0u
    let c1_lo := 3 * q_l * (σ + 1) - (σ + 5) * a1u
    let B1 := (if 0 ≤ c1_lo then p_l else p_u) * c1_lo - (3 / 2 : ℝ) * D_cap * sqXm * p_u
    let A1 := p_l * (σ - 1) / a1u
    (0 < q_l → 0 < p_l →
      B_sig_lo + tF - rhs_0 + convexQuadMinOnIcc A0 B0 s0l s0u +
        convexQuadMinOnIcc A1 B1 s1l s1u ≤
        (supportGapDefect P - D_cap) * (signScaleH P) ^ 3) := by
  dsimp only at hsc_ineq ⊢
  intro hql_pos hpl_pos
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set s0v : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s1v : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set h : ℝ := signScaleH P
  have hp0 : 0 ≤ p := hpl0.trans hp.1
  have hp1 : p ≤ 1 := hp.2.trans hpu1
  have hq0 : 0 ≤ q := sub_nonneg.mpr hp1
  have hq_mem : q ∈ Icc (1 - p_u) (1 - p_l) := ⟨by dsimp [q]; linarith [hp.2], by dsimp [q]; linarith [hp.1]⟩
  have hv_nn : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hs0_nn : 0 ≤ s0v := hs0l.trans hs₀.1
  have hs1_nn : 0 ≤ s1v := hs1l.trans hs₁.1
  have hB_sig :
      min (bernoulliDefectSq σ p_l) (bernoulliDefectSq σ p_u) - (11 / 10 : ℝ) * (p_u - p_l) ^ 2 ≤
        bernoulliDefectSq σ p := by
    have h := bernoulliDefectSq_ge_min_sub hσ3 hp
    have hsq := sq_nonneg (p_u - p_l)
    linarith only [h, hsq]
  set F_lo :=
    min (min (inwardConcaveF a0l a1l) (inwardConcaveF a0l a1u))
      (min (inwardConcaveF a0u a1l) (inwardConcaveF a0u a1u))
  have hF_ge : F_lo ≤ inwardConcaveF a₀ a₁ := inwardConcaveF_ge_min_corners ha₀ ha₁
  have htF_le : 6 * (if 0 ≤ F_lo then v_l else v_u) * F_lo ≤ 6 * (p * q) * inwardConcaveF a₀ a₁ := by
    have hmul : (if 0 ≤ F_lo then v_l else v_u) * F_lo ≤ (p * q) * inwardConcaveF a₀ a₁ := by
      split_ifs with hF0
      · exact (mul_le_mul_of_nonneg_right hv.1 hF0).trans (mul_le_mul_of_nonneg_left hF_ge hv_nn)
      · exact (mul_le_mul_of_nonpos_right hv.2 (le_of_not_ge hF0)).trans
          (mul_le_mul_of_nonneg_left hF_ge hv_nn)
    linarith only [hmul]
  -- Bound `h^3 = X^{3/2}`:
  set X : ℝ := p * q + q * s0v + p * s1v
  set X_lo : ℝ := v_l + (1 - p_u) * s0l + p_l * s1l
  set X_hi : ℝ := v_u + (1 - p_l) * s0u + p_u * s1u
  set X_m : ℝ := (X_lo + X_hi) / 2
  have hX_eq_h2 : X = h ^ 2 := by
    rw [signScaleH_sq_eq hP]
    unfold Mixture.signTotalVariance Mixture.signNoiseBudget
    obtain ⟨_, _, hpq_add⟩ := hP.signMass_pos_and_add_one
    have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
    dsimp [X, s0v, s1v, q, p]
    rw [hqc]; ring
  have hh3_eq_X : h ^ 3 = X ^ (3 / 2 : ℝ) := by
    have hh_pos : 0 < h := signScaleH_pos hP
    have hX_pos_cur : 0 < X := by rw [hX_eq_h2]; exact sq_pos_of_pos hh_pos
    rw [rpow_three_halves_eq_mul_sqrt hX_pos_cur.le, hX_eq_h2, Real.sqrt_sq hh_pos.le]
    ring
  have hX_mem : X ∈ Icc X_lo X_hi :=
    ⟨by
      have h1 : (1 - p_u) * s0l ≤ q * s0v := mul_le_mul hq_mem.1 hs₀.1 hs0l hq0
      have h2 : p_l * s1l ≤ p * s1v := mul_le_mul hp.1 hs₁.1 hs1l hp0
      dsimp [X, X_lo]; linarith [hv.1],
     by
      have h1 : q * s0v ≤ (1 - p_l) * s0u :=
        mul_le_mul hq_mem.2 hs₀.2 hs0_nn (by linarith [hpl0, hp.1, hp.2, hpu1])
      have h2 : p * s1v ≤ p_u * s1u := mul_le_mul hp.2 hs₁.2 hs1_nn (hpl0.trans (hp.1.trans hp.2))
      dsimp [X, X_hi]; linarith [hv.2]⟩
  have hXm_ge : X_lo ≤ X_m := by dsimp [X_m]; linarith [hX_mem.1, hX_mem.2]
  have hdX_le : |X - X_m| ≤ (X_hi - X_lo) / 2 :=
    abs_le.mpr ⟨by dsimp [X_m]; linarith [hX_mem.1], by dsimp [X_m]; linarith [hX_mem.2]⟩
  set sqXm : ℝ := Real.sqrt X_m
  set rem_X : ℝ := (3 / (8 * Real.sqrt X_lo)) * ((X_hi - X_lo) / 2) ^ 2
  have hX32 := rpow_three_halves_taylor_le hX_pos hX_mem.1 hXm_ge hdX_le
  change X ^ (3 / 2 : ℝ) ≤ X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * sqXm * (X - X_m) + rem_X at hX32
  have hX_up : X - X_m ≤ (v_u - X_m) + (1 - p_l) * s0v + p_u * s1v := by
    have h1 : q * s0v ≤ (1 - p_l) * s0v := mul_le_mul_of_nonneg_right hq_mem.2 hs0_nn
    have h2 : p * s1v ≤ p_u * s1v := mul_le_mul_of_nonneg_right hp.2 hs1_nn
    dsimp [X]; linarith [hv.2]
  have hD_X :
      D_cap * h ^ 3 ≤
        D_cap * (X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * sqXm * (v_u - X_m) + rem_X) +
          (3 / 2 : ℝ) * D_cap * sqXm * (1 - p_l) * s0v +
          (3 / 2 : ℝ) * D_cap * sqXm * p_u * s1v := by
    rw [hh3_eq_X]
    have hlin : (3 / 2 : ℝ) * sqXm * (X - X_m) ≤
        (3 / 2 : ℝ) * sqXm * ((v_u - X_m) + (1 - p_l) * s0v + p_u * s1v) :=
      mul_le_mul_of_nonneg_left hX_up (by dsimp [sqXm]; positivity)
    have hX32_up : X ^ (3 / 2 : ℝ) ≤
        X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * sqXm * ((v_u - X_m) + (1 - p_l) * s0v + p_u * s1v) + rem_X := by
      linarith only [hX32, hlin]
    have hmul := mul_le_mul_of_nonneg_left hX32_up hDcap
    have hid :
        D_cap * (X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * sqXm * ((v_u - X_m) + (1 - p_l) * s0v + p_u * s1v) + rem_X) =
          D_cap * (X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * sqXm * (v_u - X_m) + rem_X) +
            (3 / 2 : ℝ) * D_cap * sqXm * (1 - p_l) * s0v +
            (3 / 2 : ℝ) * D_cap * sqXm * p_u * s1v := by ring
    linarith only [hmul, hid]
  -- `s0v` and `s1v` quadratics:
  have hmono0 := neg_defect_s0_ge_at_upper (σ := σ) (p := p) hP
    (by linarith only [hσ3]) (ha0l_nn.trans ha₀.1) ha₀.2 ha0u_pos hb0
  have hmono1 := pos_defect_s1_ge_at_upper (σ := σ) (q := q) hP
    (by linarith only [hσ3]) (ha1l_nn.trans ha₁.1) ha₁.2 ha1u_pos hb1
  dsimp only at hmono0 hmono1
  set c0_lo := 3 * p_l * (σ + 3) - (σ + 7) * a0u
  set A0 := (1 - p_u) * (σ + 1) / a0u
  set B0 := (if 0 ≤ c0_lo then 1 - p_u else 1 - p_l) * c0_lo - (3 / 2 : ℝ) * D_cap * sqXm * (1 - p_l)
  have hq0_term :
      A0 * s0v ^ 2 + B0 * s0v ≤
        q * ((3 * p * (σ + 3) - (σ + 7) * a₀) * s0v + (σ + 1) * s0v ^ 2 / a₀) -
          (3 / 2 : ℝ) * D_cap * sqXm * (1 - p_l) * s0v := by
    have hq_m0 := mul_le_mul_of_nonneg_left hmono0 hq0
    have h1 : (if 0 ≤ c0_lo then 1 - p_u else 1 - p_l) * c0_lo * s0v ≤
        q * (3 * p * (σ + 3) - (σ + 7) * a0u) * s0v := by
      have hc_le : c0_lo ≤ 3 * p * (σ + 3) - (σ + 7) * a0u :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith only [hp.1]) (by linarith only [hσ3])) _
      have hqc_le : (if 0 ≤ c0_lo then 1 - p_u else 1 - p_l) * c0_lo ≤
          q * (3 * p * (σ + 3) - (σ + 7) * a0u) := by
        split_ifs with hc
        · exact (mul_le_mul_of_nonneg_right hq_mem.1 hc).trans (mul_le_mul_of_nonneg_left hc_le hq0)
        · exact (mul_le_mul_of_nonpos_right hq_mem.2 (le_of_not_ge hc)).trans
            (mul_le_mul_of_nonneg_left hc_le hq0)
      exact mul_le_mul_of_nonneg_right hqc_le hs0_nn
    have h2 : A0 * s0v ^ 2 ≤ q * ((σ + 1) * s0v ^ 2 / a0u) := by
      have hstep : (1 - p_u) * ((σ + 1) * s0v ^ 2 / a0u) ≤ q * ((σ + 1) * s0v ^ 2 / a0u) :=
        mul_le_mul_of_nonneg_right hq_mem.1
          (div_nonneg (mul_nonneg (by linarith only [hσ3]) (sq_nonneg s0v)) ha0u_pos.le)
      have hrew : A0 * s0v ^ 2 = (1 - p_u) * ((σ + 1) * s0v ^ 2 / a0u) := by dsimp [A0]; ring
      rwa [← hrew] at hstep
    have hb0_mul : B0 * s0v =
        (if 0 ≤ c0_lo then 1 - p_u else 1 - p_l) * c0_lo * s0v -
          (3 / 2 : ℝ) * D_cap * sqXm * (1 - p_l) * s0v := by dsimp [B0]; ring
    have hqm0_dist :
        q * ((3 * p * (σ + 3) - (σ + 7) * a0u) * s0v + (σ + 1) * s0v ^ 2 / a0u) =
          q * (3 * p * (σ + 3) - (σ + 7) * a0u) * s0v + q * ((σ + 1) * s0v ^ 2 / a0u) := by ring
    linarith only [hq_m0, hqm0_dist, h1, h2, hb0_mul]
  set c1_lo := 3 * (1 - p_u) * (σ + 1) - (σ + 5) * a1u
  set A1 := p_l * (σ - 1) / a1u
  set B1 := (if 0 ≤ c1_lo then p_l else p_u) * c1_lo - (3 / 2 : ℝ) * D_cap * sqXm * p_u
  have hp1_term :
      A1 * s1v ^ 2 + B1 * s1v ≤
        p * ((3 * q * (σ + 1) - (σ + 5) * a₁) * s1v + (σ - 1) * s1v ^ 2 / a₁) -
          (3 / 2 : ℝ) * D_cap * sqXm * p_u * s1v := by
    have hp_m1 := mul_le_mul_of_nonneg_left hmono1 hp0
    have h1 : (if 0 ≤ c1_lo then p_l else p_u) * c1_lo * s1v ≤
        p * (3 * q * (σ + 1) - (σ + 5) * a1u) * s1v := by
      have hc_le : c1_lo ≤ 3 * q * (σ + 1) - (σ + 5) * a1u :=
        sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith only [hq_mem.1]) (by linarith only [hσ3])) _
      have hpc_le : (if 0 ≤ c1_lo then p_l else p_u) * c1_lo ≤
          p * (3 * q * (σ + 1) - (σ + 5) * a1u) := by
        split_ifs with hc
        · exact (mul_le_mul_of_nonneg_right hp.1 hc).trans (mul_le_mul_of_nonneg_left hc_le hp0)
        · exact (mul_le_mul_of_nonpos_right hp.2 (le_of_not_ge hc)).trans
            (mul_le_mul_of_nonneg_left hc_le hp0)
      exact mul_le_mul_of_nonneg_right hpc_le hs1_nn
    have h2 : A1 * s1v ^ 2 ≤ p * ((σ - 1) * s1v ^ 2 / a1u) := by
      have hstep : p_l * ((σ - 1) * s1v ^ 2 / a1u) ≤ p * ((σ - 1) * s1v ^ 2 / a1u) :=
        mul_le_mul_of_nonneg_right hp.1
          (div_nonneg (mul_nonneg (by linarith only [hσ3]) (sq_nonneg s1v)) ha1u_pos.le)
      have hrew : A1 * s1v ^ 2 = p_l * ((σ - 1) * s1v ^ 2 / a1u) := by dsimp [A1]; ring
      rwa [← hrew] at hstep
    have hb1_mul : B1 * s1v =
        (if 0 ≤ c1_lo then p_l else p_u) * c1_lo * s1v -
          (3 / 2 : ℝ) * D_cap * sqXm * p_u * s1v := by dsimp [B1]; ring
    have hpm1_dist :
        p * ((3 * q * (σ + 1) - (σ + 5) * a1u) * s1v + (σ - 1) * s1v ^ 2 / a1u) =
          p * (3 * q * (σ + 1) - (σ + 5) * a1u) * s1v + p * ((σ - 1) * s1v ^ 2 / a1u) := by ring
    linarith only [hp_m1, hpm1_dist, h1, h2, hb1_mul]
  have hmin0 := convexQuadMinOnIcc_le (B := B0) (div_pos (mul_pos hql_pos (by linarith only [hσ3] : 0 < σ + 1)) ha0u_pos) hs₀
  have hmin1 := convexQuadMinOnIcc_le (B := B1) (div_pos (mul_pos hpl_pos (by linarith only [hσ3] : 0 < σ - 1)) ha1u_pos) hs₁
  have h0_quad := hmin0.trans hq0_term
  have h1_quad := hmin1.trans hp1_term
  rw [sub_mul (supportGapDefect P) D_cap]
  linarith only [hsc_ineq, hB_sig, htF_le, hD_X, h0_quad, h1_quad]

/-! ## 3. 4D Trapezoid Lagrangian Penalties `H_rho` and `H_def` -/

/-- Concave Lagrangian excess `H_rho` evaluated on a 4D moment point `(s₀, s₁, μ₀, μ₁)`. -/
def lagrangianHRho (v1m2v_lo v_l v_u q_u p_u q_m p_m ep r_cap s₀ s₁ μ₀ μ₁ : ℝ) : ℝ :=
  v1m2v_lo + 3 * v_l * (s₀ + s₁) - q_m * μ₀ + p_m * μ₁ - ep * |μ₀ + μ₁| -
    r_cap * (v_u + q_u * s₀ + p_u * s₁) ^ (3 / 2 : ℝ)

/-- Concave Lagrangian excess `H_def` evaluated on a 4D moment point `(s₀, s₁, μ₀, μ₁)`. -/
def lagrangianHDef (B0_def cs0 cs1 σ_lo v_u q_u p_u q_m p_m ep D_cap s₀ s₁ μ₀ μ₁ : ℝ) : ℝ :=
  B0_def + cs0 * s₀ + cs1 * s₁ -
    (σ_lo + 1) * q_m * μ₀ + (σ_lo - 1) * p_m * μ₁ -
    ep * ((σ_lo + 1) * |μ₀| + (σ_lo - 1) * |μ₁|) -
    D_cap * (v_u + q_u * s₀ + p_u * s₁) ^ (3 / 2 : ℝ)

/-- Nonpositivity of `lagrangianHRho` at the true law moments (under `thirdAbsoluteMoment P ≤ r_cap`)
and concavity over any finite convex combination. -/
theorem lagrangianHRho_nonpos_and_concave {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {p_l p_u v_l v_u r_cap : ℝ}
    (_hpl0 : 0 ≤ p_l) (_hpu1 : p_u ≤ 1)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hv_lo : 0 ≤ v_l) (hv_hi : v_u ≤ 1 / 4)
    (hv : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc v_l v_u)
    (hrcap_nn : 0 ≤ r_cap) (hrho_le : thirdAbsoluteMoment P ≤ r_cap) :
    let q_u := 1 - p_l
    let p_m := (p_l + p_u) / 2
    let q_m := 1 - p_m
    let ep := (p_u - p_l) / 2
    let v1m2v_lo := v_l * (1 - 2 * v_l)
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    lagrangianHRho v1m2v_lo v_l v_u q_u p_u q_m p_m ep r_cap s₀ s₁ μ₀ μ₁ ≤ 0 ∧
      ∀ {ι : Type*} (V : Finset ι) (w : ι → ℝ) (vS₀ vS₁ vM₀ vM₁ : ι → ℝ),
        (∀ i ∈ V, 0 ≤ w i) → (∑ i ∈ V, w i) = 1 →
        (∀ i ∈ V, 0 ≤ v_u + q_u * vS₀ i + p_u * vS₁ i) →
        s₀ = (∑ i ∈ V, w i * vS₀ i) → s₁ = (∑ i ∈ V, w i * vS₁ i) →
        μ₀ = (∑ i ∈ V, w i * vM₀ i) → μ₁ = (∑ i ∈ V, w i * vM₁ i) →
        (∑ i ∈ V, w i * lagrangianHRho v1m2v_lo v_l v_u q_u p_u q_m p_m ep r_cap
            (vS₀ i) (vS₁ i) (vM₀ i) (vM₁ i)) ≤
          lagrangianHRho v1m2v_lo v_l v_u q_u p_u q_m p_m ep r_cap s₀ s₁ μ₀ μ₁ := by
  dsimp only
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set v : ℝ := p * q
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set h : ℝ := signScaleH P
  have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun _ => sq_nonneg _
  have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun _ => sq_nonneg _
  have hep_nn : 0 ≤ (p_u - p_l) / 2 := by linarith [hp.1, hp.2]
  refine ⟨?_, ?_⟩
  · -- Part 1: Nonpositivity at true moments
    have hv1m2v := (v_one_sub_two_v_mem_Icc hv_lo hv_hi hv).1
    have h3v : 3 * v_l * (s₀ + s₁) ≤ 3 * v * (s₀ + s₁) :=
      mul_le_mul_of_nonneg_right (by linarith [hv.1]) (add_nonneg hs₀_nn hs₁_nn)
    set p_m := (p_l + p_u) / 2
    set q_m := 1 - p_m
    set ep := (p_u - p_l) / 2
    have hdp : |p - p_m| ≤ ep := abs_le.mpr ⟨by dsimp [p_m, ep]; linarith [hp.1], by dsimp [p_m, ep]; linarith [hp.2]⟩
    have hmu_lin : -q_m * μ₀ + p_m * μ₁ - ep * |μ₀ + μ₁| ≤ -q * μ₀ + p * μ₁ := by
      have hid : -q * μ₀ + p * μ₁ - (-q_m * μ₀ + p_m * μ₁) = (p - p_m) * (μ₀ + μ₁) := by
        dsimp [q, q_m]; ring
      have habs : -((p - p_m) * (μ₀ + μ₁)) ≤ ep * |μ₀ + μ₁| := by
        calc
          -((p - p_m) * (μ₀ + μ₁)) ≤ |(p - p_m) * (μ₀ + μ₁)| := neg_le_abs _
          _ = |p - p_m| * |μ₀ + μ₁| := abs_mul _ _
          _ ≤ ep * |μ₀ + μ₁| := mul_le_mul_of_nonneg_right hdp (abs_nonneg _)
      linarith
    have hh2_le : h ^ 2 ≤ v_u + (1 - p_l) * s₀ + p_u * s₁ := by
      rw [signScaleH_sq_eq hP]
      unfold Mixture.signTotalVariance Mixture.signNoiseBudget
      obtain ⟨_, _, hpq_add⟩ := hP.signMass_pos_and_add_one
      have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
      rw [hqc]
      have h1 : q * s₀ ≤ (1 - p_l) * s₀ := mul_le_mul_of_nonneg_right (by dsimp [q]; linarith [hp.1]) hs₀_nn
      have h2 : p * s₁ ≤ p_u * s₁ := mul_le_mul_of_nonneg_right hp.2 hs₁_nn
      linarith [hv.2]
    have hh3_le : h ^ 3 ≤ (v_u + (1 - p_l) * s₀ + p_u * s₁) ^ (3 / 2 : ℝ) := by
      have hh_pos : 0 < h := signScaleH_pos hP
      have hh3_rpow : h ^ 3 = (h ^ 2) ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_eq_mul_sqrt (sq_nonneg h), Real.sqrt_sq hh_pos.le]; ring
      rw [hh3_rpow]
      exact Real.rpow_le_rpow (sq_nonneg h) hh2_le (by positivity)
    have hrcap_h3 := mul_le_mul_of_nonneg_left hh3_le hrcap_nn
    have hrho_h3 : thirdAbsoluteMoment P * h ^ 3 ≤ r_cap * h ^ 3 :=
      mul_le_mul_of_nonneg_right hrho_le (pow_nonneg (signScaleH_pos hP).le 3)
    have hid_rho := rho_mul_signScaleH_cube_eq hP
    dsimp only at hid_rho
    unfold lagrangianHRho
    linarith
  · -- Part 2: Concavity over convex combinations
    intro ι V w vS₀ vS₁ vM₀ vM₁ hw_nn hw_sum hvX_nn hs₀_eq hs₁_eq hμ₀_eq hμ₁_eq
    set q_u := 1 - p_l
    set p_m := (p_l + p_u) / 2
    set q_m := 1 - p_m
    set ep := (p_u - p_l) / 2
    have hX_comb :
        v_u + q_u * s₀ + p_u * s₁ = ∑ i ∈ V, w i * (v_u + q_u * vS₀ i + p_u * vS₁ i) := by
      have hv_sum : v_u = ∑ i ∈ V, w i * v_u := by rw [← Finset.sum_mul, hw_sum, one_mul]
      conv_lhs => rw [hv_sum, hs₀_eq, hs₁_eq]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hrpow_conv :
        (v_u + q_u * s₀ + p_u * s₁) ^ (3 / 2 : ℝ) ≤
          ∑ i ∈ V, w i * (v_u + q_u * vS₀ i + p_u * vS₁ i) ^ (3 / 2 : ℝ) := by
      rw [hX_comb]
      exact rpow_three_halves_le_convex_comb V w _ hw_nn hw_sum hvX_nn
    have habs_conv : |μ₀ + μ₁| ≤ ∑ i ∈ V, w i * |vM₀ i + vM₁ i| := by
      have hm_sum : μ₀ + μ₁ = ∑ i ∈ V, w i * (vM₀ i + vM₁ i) := by
        rw [hμ₀_eq, hμ₁_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hm_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_of_nonneg (hw_nn i hi)]
    have hlin_eq :
        (∑ i ∈ V, w i * (v_l * (1 - 2 * v_l) + 3 * v_l * (vS₀ i + vS₁ i) - q_m * vM₀ i + p_m * vM₁ i)) =
          v_l * (1 - 2 * v_l) + 3 * v_l * (s₀ + s₁) - q_m * μ₀ + p_m * μ₁ := by
      have hc_sum : v_l * (1 - 2 * v_l) = ∑ i ∈ V, w i * (v_l * (1 - 2 * v_l)) := by
        rw [← Finset.sum_mul, hw_sum, one_mul]
      have hs01_eq : s₀ + s₁ = ∑ i ∈ V, w i * (vS₀ i + vS₁ i) := by
        rw [hs₀_eq, hs₁_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      conv_rhs => rw [hc_sum, hs01_eq, hμ₀_eq, hμ₁_eq]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hlhs_split :
        (∑ i ∈ V, w i * lagrangianHRho (v_l * (1 - 2 * v_l)) v_l v_u q_u p_u q_m p_m ep r_cap
            (vS₀ i) (vS₁ i) (vM₀ i) (vM₁ i)) =
          (∑ i ∈ V, w i * (v_l * (1 - 2 * v_l) + 3 * v_l * (vS₀ i + vS₁ i) - q_m * vM₀ i + p_m * vM₁ i)) -
            ep * (∑ i ∈ V, w i * |vM₀ i + vM₁ i|) -
            r_cap * (∑ i ∈ V, w i * (v_u + q_u * vS₀ i + p_u * vS₁ i) ^ (3 / 2 : ℝ)) := by
      unfold lagrangianHRho
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs_split, hlin_eq]
    unfold lagrangianHRho
    have hm1 := mul_le_mul_of_nonneg_left habs_conv hep_nn
    have hm2 := mul_le_mul_of_nonneg_left hrpow_conv hrcap_nn
    linarith

/-- Nonpositivity of `lagrangianHDef` at the true law moments (under `supportGapDefect P ≤ D_cap`)
and concavity over any finite convex combination. -/
theorem lagrangianHDef_nonpos_and_concave {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {B0_def cs0 cs1 σ_lo p_l p_u v_u D_cap a₀ a₁ : ℝ}
    (hσ1 : 1 ≤ σ_lo)
    (_hpl0 : 0 ≤ p_l) (_hpu1 : p_u ≤ 1)
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hv_hi : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ≤ v_u)
    (hDcap_nn : 0 ≤ D_cap) (hD_le : supportGapDefect P ≤ D_cap)
    (hhp_const :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let q := 1 - p
      let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
      let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
      B0_def + cs0 * s₀ + cs1 * s₁ ≤
        bernoulliDefectSq σ_lo p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
          q * s₀ * (3 * p * (σ_lo + 3) - 6 * a₀) +
          p * s₁ * (3 * q * (σ_lo + 1) - 6 * a₁))
    (hhp_ineq :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let q := 1 - p
      let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
      let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
      let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
      let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
      bernoulliDefectSq σ_lo p + 6 * (p * q) * inwardConcaveF a₀ a₁ +
        q * s₀ * (3 * p * (σ_lo + 3) - 6 * a₀) +
        p * s₁ * (3 * q * (σ_lo + 1) - 6 * a₁) -
        (σ_lo + 1) * q * μ₀ + (σ_lo - 1) * p * μ₁ ≤
          supportGapDefect P * (signScaleH P) ^ 3) :
    let q_u := 1 - p_l
    let p_m := (p_l + p_u) / 2
    let q_m := 1 - p_m
    let ep := (p_u - p_l) / 2
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    lagrangianHDef B0_def cs0 cs1 σ_lo v_u q_u p_u q_m p_m ep D_cap s₀ s₁ μ₀ μ₁ ≤ 0 ∧
      ∀ {ι : Type*} (V : Finset ι) (w : ι → ℝ) (vS₀ vS₁ vM₀ vM₁ : ι → ℝ),
        (∀ i ∈ V, 0 ≤ w i) → (∑ i ∈ V, w i) = 1 →
        (∀ i ∈ V, 0 ≤ v_u + q_u * vS₀ i + p_u * vS₁ i) →
        s₀ = (∑ i ∈ V, w i * vS₀ i) → s₁ = (∑ i ∈ V, w i * vS₁ i) →
        μ₀ = (∑ i ∈ V, w i * vM₀ i) → μ₁ = (∑ i ∈ V, w i * vM₁ i) →
        (∑ i ∈ V, w i * lagrangianHDef B0_def cs0 cs1 σ_lo v_u q_u p_u q_m p_m ep D_cap
            (vS₀ i) (vS₁ i) (vM₀ i) (vM₁ i)) ≤
          lagrangianHDef B0_def cs0 cs1 σ_lo v_u q_u p_u q_m p_m ep D_cap s₀ s₁ μ₀ μ₁ := by
  dsimp only at hhp_const hhp_ineq ⊢
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  set h : ℝ := signScaleH P
  have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun _ => sq_nonneg _
  have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun _ => sq_nonneg _
  have hep_nn : 0 ≤ (p_u - p_l) / 2 := by linarith [hp.1, hp.2]
  have hσp1_nn : 0 ≤ σ_lo + 1 := by linarith
  have hσm1_nn : 0 ≤ σ_lo - 1 := sub_nonneg.mpr hσ1
  refine ⟨?_, ?_⟩
  · set p_m := (p_l + p_u) / 2
    set q_m := 1 - p_m
    set ep := (p_u - p_l) / 2
    have hdp : |p - p_m| ≤ ep := abs_le.mpr ⟨by dsimp [p_m, ep]; linarith [hp.1], by dsimp [p_m, ep]; linarith [hp.2]⟩
    have hmu_lin :
        -(σ_lo + 1) * q_m * μ₀ + (σ_lo - 1) * p_m * μ₁ -
            ep * ((σ_lo + 1) * |μ₀| + (σ_lo - 1) * |μ₁|) ≤
          -(σ_lo + 1) * q * μ₀ + (σ_lo - 1) * p * μ₁ := by
      have hid :
          (-(σ_lo + 1) * q * μ₀ + (σ_lo - 1) * p * μ₁) -
            (-(σ_lo + 1) * q_m * μ₀ + (σ_lo - 1) * p_m * μ₁) =
            (p - p_m) * ((σ_lo + 1) * μ₀ + (σ_lo - 1) * μ₁) := by
        dsimp [q, q_m]; ring
      have htri :
          |(σ_lo + 1) * μ₀ + (σ_lo - 1) * μ₁| ≤ (σ_lo + 1) * |μ₀| + (σ_lo - 1) * |μ₁| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hσp1_nn, abs_mul, abs_of_nonneg hσm1_nn]
      have habs :
          -((p - p_m) * ((σ_lo + 1) * μ₀ + (σ_lo - 1) * μ₁)) ≤
            ep * ((σ_lo + 1) * |μ₀| + (σ_lo - 1) * |μ₁|) := by
        calc
          -((p - p_m) * ((σ_lo + 1) * μ₀ + (σ_lo - 1) * μ₁))
            ≤ |(p - p_m) * ((σ_lo + 1) * μ₀ + (σ_lo - 1) * μ₁)| := neg_le_abs _
          _ = |p - p_m| * |(σ_lo + 1) * μ₀ + (σ_lo - 1) * μ₁| := abs_mul _ _
          _ ≤ ep * ((σ_lo + 1) * |μ₀| + (σ_lo - 1) * |μ₁|) :=
            mul_le_mul hdp htri (abs_nonneg _) hep_nn
      linarith
    have hh2_le : h ^ 2 ≤ v_u + (1 - p_l) * s₀ + p_u * s₁ := by
      rw [signScaleH_sq_eq hP]
      unfold Mixture.signTotalVariance Mixture.signNoiseBudget
      obtain ⟨_, _, hpq_add⟩ := hP.signMass_pos_and_add_one
      have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
      rw [hqc]
      have h1 : q * s₀ ≤ (1 - p_l) * s₀ := mul_le_mul_of_nonneg_right (by dsimp [q]; linarith [hp.1]) hs₀_nn
      have h2 : p * s₁ ≤ p_u * s₁ := mul_le_mul_of_nonneg_right hp.2 hs₁_nn
      linarith [hv_hi]
    have hh3_le : h ^ 3 ≤ (v_u + (1 - p_l) * s₀ + p_u * s₁) ^ (3 / 2 : ℝ) := by
      have hh_pos : 0 < h := signScaleH_pos hP
      have hh3_rpow : h ^ 3 = (h ^ 2) ^ (3 / 2 : ℝ) := by
        rw [rpow_three_halves_eq_mul_sqrt (sq_nonneg h), Real.sqrt_sq hh_pos.le]; ring
      rw [hh3_rpow]
      exact Real.rpow_le_rpow (sq_nonneg h) hh2_le (by positivity)
    have hDcap_h3 := mul_le_mul_of_nonneg_left hh3_le hDcap_nn
    have hD_h3 : supportGapDefect P * h ^ 3 ≤ D_cap * h ^ 3 :=
      mul_le_mul_of_nonneg_right hD_le (pow_nonneg (signScaleH_pos hP).le 3)
    unfold lagrangianHDef
    linarith [hhp_const, hhp_ineq, hmu_lin, hDcap_h3, hD_h3]
  · intro ι V w vS₀ vS₁ vM₀ vM₁ hw_nn hw_sum hvX_nn hs₀_eq hs₁_eq hμ₀_eq hμ₁_eq
    set q_u := 1 - p_l
    set p_m := (p_l + p_u) / 2
    set q_m := 1 - p_m
    set ep := (p_u - p_l) / 2
    have hX_comb :
        v_u + q_u * s₀ + p_u * s₁ = ∑ i ∈ V, w i * (v_u + q_u * vS₀ i + p_u * vS₁ i) := by
      have hv_sum : v_u = ∑ i ∈ V, w i * v_u := by rw [← Finset.sum_mul, hw_sum, one_mul]
      conv_lhs => rw [hv_sum, hs₀_eq, hs₁_eq]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hrpow_conv :
        (v_u + q_u * s₀ + p_u * s₁) ^ (3 / 2 : ℝ) ≤
          ∑ i ∈ V, w i * (v_u + q_u * vS₀ i + p_u * vS₁ i) ^ (3 / 2 : ℝ) := by
      rw [hX_comb]
      exact rpow_three_halves_le_convex_comb V w _ hw_nn hw_sum hvX_nn
    have habs0 : |μ₀| ≤ ∑ i ∈ V, w i * |vM₀ i| := by
      rw [hμ₀_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_of_nonneg (hw_nn i hi)]
    have habs1 : |μ₁| ≤ ∑ i ∈ V, w i * |vM₁ i| := by
      rw [hμ₁_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_of_nonneg (hw_nn i hi)]
    have habs_comb :
        (σ_lo + 1) * |μ₀| + (σ_lo - 1) * |μ₁| ≤
          ∑ i ∈ V, w i * ((σ_lo + 1) * |vM₀ i| + (σ_lo - 1) * |vM₁ i|) := by
      have h0 := mul_le_mul_of_nonneg_left habs0 hσp1_nn
      have h1 := mul_le_mul_of_nonneg_left habs1 hσm1_nn
      have hrhs :
          (∑ i ∈ V, w i * ((σ_lo + 1) * |vM₀ i| + (σ_lo - 1) * |vM₁ i|)) =
            (σ_lo + 1) * (∑ i ∈ V, w i * |vM₀ i|) + (σ_lo - 1) * (∑ i ∈ V, w i * |vM₁ i|) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hrhs]
      exact add_le_add h0 h1
    have hlin_eq :
        (∑ i ∈ V, w i * (B0_def + cs0 * vS₀ i + cs1 * vS₁ i -
            (σ_lo + 1) * q_m * vM₀ i + (σ_lo - 1) * p_m * vM₁ i)) =
          B0_def + cs0 * s₀ + cs1 * s₁ - (σ_lo + 1) * q_m * μ₀ + (σ_lo - 1) * p_m * μ₁ := by
      have hc_sum : B0_def = ∑ i ∈ V, w i * B0_def := by rw [← Finset.sum_mul, hw_sum, one_mul]
      conv_rhs => rw [hc_sum, hs₀_eq, hs₁_eq, hμ₀_eq, hμ₁_eq]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hlhs_split :
        (∑ i ∈ V, w i * lagrangianHDef B0_def cs0 cs1 σ_lo v_u q_u p_u q_m p_m ep D_cap
            (vS₀ i) (vS₁ i) (vM₀ i) (vM₁ i)) =
          (∑ i ∈ V, w i * (B0_def + cs0 * vS₀ i + cs1 * vS₁ i -
              (σ_lo + 1) * q_m * vM₀ i + (σ_lo - 1) * p_m * vM₁ i)) -
            ep * (∑ i ∈ V, w i * ((σ_lo + 1) * |vM₀ i| + (σ_lo - 1) * |vM₁ i|)) -
            D_cap * (∑ i ∈ V, w i * (v_u + q_u * vS₀ i + p_u * vS₁ i) ^ (3 / 2 : ℝ)) := by
      unfold lagrangianHDef
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hlhs_split, hlin_eq]
    unfold lagrangianHDef
    have hm1 := mul_le_mul_of_nonneg_left habs_comb hep_nn
    have hm2 := mul_le_mul_of_nonneg_left hrpow_conv hDcap_nn
    linarith

/-- Vertex pruning rule: if a concave penalty `H` satisfies `H_mu ≤ 0` and
`(∑ i ∈ V, w i * H i) ≤ H_mu` with `w ≥ 0`, `∑ w = 1`, and `∀ i ∈ V, 0 < H i`, then `False`. -/
theorem false_of_all_vertices_pos {ι : Type*} (V : Finset ι) (w H : ι → ℝ) {H_mu : ℝ}
    (hw_nn : ∀ i ∈ V, 0 ≤ w i) (hw_sum : (∑ i ∈ V, w i) = 1)
    (hconc : (∑ i ∈ V, w i * H i) ≤ H_mu) (hmu : H_mu ≤ 0)
    (hpos : ∀ i ∈ V, 0 < H i) : False := by
  have hsum_pos : 0 < ∑ i ∈ V, w i * H i := by
    by_contra hle
    have hle0 : (∑ i ∈ V, w i * H i) ≤ 0 := not_lt.mp hle
    have hall0 : ∀ i ∈ V, w i * H i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (hw_nn i hi) (hpos i hi).le).mp
        (le_antisymm hle0 (Finset.sum_nonneg fun i hi => mul_nonneg (hw_nn i hi) (hpos i hi).le))
    have hw0 : ∀ i ∈ V, w i = 0 := fun i hi =>
      (mul_eq_zero.mp (hall0 i hi)).resolve_right (hpos i hi).ne'
    have : (∑ i ∈ V, w i) = 0 := Finset.sum_eq_zero hw0
    linarith
  linarith

/-! ## 4. `|γ|`-Bucketed High-Frequency Mesh & Paired Finite-`n` Fourier Cap -/

/-- `|γ|`-bucketed compensated high-frequency envelope (`j:fourier:compensated`), replacing the
skewness variance cap in `compensatedImagGapB` and `compensatedTelescopeBound` by
`G = min (compensatedSkewCapG r Z) G_skew`. -/
def skewBucketCompensatedEnvelope (n : ℕ) (R r D Z G_skew u : ℝ) : ℝ :=
  let G := min (compensatedSkewCapG r Z) G_skew
  compensatedTelescopeBound n
    (actualModulusCap r D Z u)
    (compensatedRealGapA r u)
    (compensatedImagGapB (compensatedRadialM4 R r) (compensatedRadialM5 R r) G u)
    G u

/-- Finite-mesh `fourierHighIntegral` bound refining `fourierHighIntegral_le_actual_compensated_mesh`
with an explicit `|γ|^2 ≤ G_skew` cap (`0 ≤ G_skew`) on `[ℓ, r]`. -/
theorem StandardizedLaw.fourierHighIntegral_le_skew_bucket_mesh
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n K : ℕ} (hn : 2 ≤ n) {T ℓ r G_skew : ℝ}
    {pts caps : ℕ → ℝ}
    (h0 : pts 0 = 1 / 2) (hK : pts K = T)
    (hmono : ∀ k < K, pts k ≤ pts (k + 1))
    (hT_hi : T ≤ Real.pi)
    (hℓ : 0 ≤ ℓ) (hρ : thirdAbsoluteMoment P ∈ Icc ℓ r)
    (hG_nn : 0 ≤ G_skew) (hγ_sq : thirdSignedMoment P ^ 2 ≤ G_skew)
    (hcap : ∀ k < K, ∀ u ∈ Ioc (pts k) (pts (k + 1)),
      skewBucketCompensatedEnvelope n R r (surrogateStripD R ℓ r) (surrogateB r) G_skew u ≤
        caps k) :
    fourierHighIntegral P n ≤
      (∑ k ∈ Finset.range K,
          caps k * ((pts k ^ (-2 : ℤ) - pts (k + 1) ^ (-2 : ℤ)) / 2)) +
        compensatedTailBound n T
          (min (compensatedSkewCapG r (surrogateB r)) G_skew) := by
  set Z := surrogateB r
  set D := surrogateStripD R ℓ r
  set G := min (compensatedSkewCapG r Z) G_skew
  have hZ0 : 0 ≤ Z := (surrogateB_pos r).le
  have hZ : Z ≤ surrogateZeta P := (antitone_surrogateB hρ.2).trans hP.surrogateB_le_surrogateZeta
  have hD : thirdAbsoluteMoment P + surrogateEta P ≤ D := hP.add_surrogateEta_le_stripD hsupp hℓ hρ
  have hG0 : 0 ≤ G := le_min (hP.compensatedSkewCapG_nonneg_of_bounds hρ.2 hZ0 hZ) hG_nn
  have hG_gamma : thirdSignedMoment P ^ 2 ≤ G :=
    le_min (hP.thirdSignedMoment_sq_le_compensatedSkewCapG hρ.2 hZ0 hZ) hγ_sq
  have hpts_ge : ∀ m ≤ K, (1 / 2 : ℝ) ≤ pts m := by
    intro m hm
    induction m with
    | zero => rw [h0]
    | succ k ih => exact (ih (Nat.le_of_succ_le hm)).trans (hmono k (Nat.lt_of_succ_le hm))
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
  have hT : (1 / 2 : ℝ) ≤ T := hK ▸ hpts_ge K le_rfl
  have hT_pos : 0 < T := by linarith
  have hint_half :=
    integrableOn_norm_compensatedCharDiff_div_cube P (by omega : 0 < n) (by norm_num : (0 : ℝ) < 1 / 2)
  have hdisj : ∀ {u v w : ℝ}, Disjoint (Ioc u v) (Ioc v w) := fun {_ _ _} =>
    Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2.1
  have hmesh : ∀ m ≤ K,
      (∫ u in Ioc (pts 0) (pts m), ‖compensatedCharDiff P n u‖ / u ^ 3) ≤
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
      have hunion : Ioc (pts 0) (pts (k + 1)) = Ioc (pts 0) (pts k) ∪ Ioc (pts k) (pts (k + 1)) :=
        (Set.Ioc_union_Ioc_eq_Ioc h0_le_k (hmono k hk_lt)).symm
      rw [hunion, setIntegral_union hdisj measurableSet_Ioc
        (hint_half.mono_set (by rw [h0]; exact Set.Ioc_subset_Ioi_self))
        (hint_half.mono_set (fun u hu => (hpts_ge k hk_le).trans_lt hu.1)),
        Finset.sum_range_succ]
      have hcell := integral_Ioc_compensatedCharDiff_div_cube_le P (by omega : 0 < n)
        hk_pos (hmono k hk_lt) fun u hu => by
          have hu_mem : u ∈ Icc (0 : ℝ) Real.pi :=
            ⟨by linarith [hpts_ge k hk_le, hu.1], (hu.2.trans (hpts_le (k + 1) hk_lt)).trans hT_hi⟩
          have hpt := hP.norm_compensatedCharDiff_le_compensatedTelescopeBound
            (hP.integrable_abs_pow_five_of_ae_abs_le hsupp) hn hu_mem.1 hG0 hG_gamma
            (hP.norm_marginalCharFun_le_actualModulusCap hu_mem hρ.2 hD hZ0 hZ)
            (hP.abs_re_marginalCharFun_sub_exp_le_compensatedRealGapA hu_mem hρ.2)
            (hP.fourthMoment_le_compensatedRadialM4 hsupp hρ.2)
            (hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp hρ.2)
          simpa [compensatedCharDiff] using hpt.trans (hcap k hk_lt u hu)
      exact add_le_add (ih hk_le) (by simpa [compensatedCharDiff] using hcell)
  have hunion_T : Ioi (1 / 2 : ℝ) = Ioc (1 / 2 : ℝ) T ∪ Ioi T :=
    (Set.Ioc_union_Ioi_eq_Ioi hT).symm
  unfold fourierHighIntegral compensatedTailBound
  rw [hunion_T, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hint_half.mono_set Set.Ioc_subset_Ioi_self)
    (hint_half.mono_set (Set.Ioi_subset_Ioi hT))]
  have hwin := hmesh K le_rfl
  rw [h0, hK] at hwin
  have htail := integral_Ioi_compensatedCharDiff_div_cube_le P (by omega : 0 < n) hT_pos hG0 hG_gamma
  exact add_le_add hwin (by simpa [compensatedCharDiff, G, Z] using htail)

/-- Antitonicity of `lowGaussianMoment j a` in `a`. -/
theorem lowGaussianMoment_anti (j : ℕ) {a₁ a₂ : ℝ} (ha : a₁ ≤ a₂) :
    lowGaussianMoment j a₂ ≤ lowGaussianMoment j a₁ := by
  unfold lowGaussianMoment
  refine setIntegral_mono_on (integrableOn_lowGaussianMoment j a₂)
    (integrableOn_lowGaussianMoment j a₁) measurableSet_Ioc fun t ht => ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg ht.1.le j)
  nlinarith [sq_nonneg t]

/-- Alternating Taylor enclosure for `e^{-x}` on `x ≥ 0`: even partial sums bound `e^{-x}` above,
and odd partial sums bound `e^{-x}` below. -/
private theorem exp_neg_alternating_taylor :
    ∀ K : ℕ, ∀ x : ℝ, 0 ≤ x →
      Real.exp (-x) ≤ (∑ k ∈ Finset.range (2 * K + 1), (-x) ^ k / (k.factorial : ℝ)) ∧
        (∑ k ∈ Finset.range (2 * K + 2), (-x) ^ k / (k.factorial : ℝ)) ≤ Real.exp (-x) := by
  intro K
  induction K with
  | zero =>
    intro x hx
    simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one]
    refine ⟨Real.exp_le_one_iff.mpr (by linarith), ?_⟩
    rw [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
    linarith [Real.add_one_le_exp (-x)]
  | succ K ih =>
    -- Prove via FTC: `R_m(x) = (∑_{k=0}^m (-x)^k / k!) - e^{-x}` satisfies `R_{m+1}'(x) = -R_m(x)`.
    have hderiv_R : ∀ (m : ℕ) (t : ℝ),
        HasDerivAt
          (fun y : ℝ => (∑ k ∈ Finset.range (m + 2), (-y) ^ k / (k.factorial : ℝ)) - Real.exp (-y))
          (-((∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ)) - Real.exp (-t))) t := by
      intro m t
      have hterm : ∀ k : ℕ,
          HasDerivAt (fun y : ℝ => (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
            (-((-t) ^ k / (k.factorial : ℝ))) t := by
        intro k
        have hp : HasDerivAt (fun y : ℝ => (-y) ^ (k + 1))
            (((k + 1 : ℕ) : ℝ) * (-t) ^ (k + 1 - 1) * (-1)) t :=
          (hasDerivAt_neg t).pow (k + 1)
        have hd : HasDerivAt (fun y : ℝ => (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
            ((((k + 1 : ℕ) : ℝ) * (-t) ^ (k + 1 - 1) * (-1)) / ((k + 1).factorial : ℝ)) t :=
          hp.div_const _
        refine hd.congr_deriv ?_
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
        have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hkf, hk1]
      have hsum_all : ∀ n : ℕ, HasDerivAt
          (fun y : ℝ => ∑ k ∈ Finset.range (n + 1), (-y) ^ k / (k.factorial : ℝ))
          (-(∑ k ∈ Finset.range n, (-t) ^ k / (k.factorial : ℝ))) t := by
        intro n
        induction n with
        | zero =>
          have hfn : (fun y : ℝ => ∑ k ∈ Finset.range 1, (-y) ^ k / (k.factorial : ℝ)) =
              fun _ : ℝ => (1 : ℝ) := by
            funext y; simp
          rw [hfn, Finset.range_zero, Finset.sum_empty, neg_zero]
          exact hasDerivAt_const t (1 : ℝ)
        | succ j ih_j =>
          have hfn : (fun y : ℝ => ∑ k ∈ Finset.range (j + 2), (-y) ^ k / (k.factorial : ℝ)) =
              fun y : ℝ => (∑ k ∈ Finset.range (j + 1), (-y) ^ k / (k.factorial : ℝ)) +
                (-y) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
            funext y; exact Finset.sum_range_succ _ (j + 1)
          rw [hfn]
          have hadd : HasDerivAt
              (fun y : ℝ => (∑ k ∈ Finset.range (j + 1), (-y) ^ k / (k.factorial : ℝ)) +
                (-y) ^ (j + 1) / ((j + 1).factorial : ℝ))
              (-(∑ k ∈ Finset.range j, (-t) ^ k / (k.factorial : ℝ)) +
                (-((-t) ^ j / (j.factorial : ℝ)))) t :=
            ih_j.add (hterm j)
          refine hadd.congr_deriv ?_
          rw [Finset.sum_range_succ]
          ring
      have hexp_d : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-t) * (-1)) t :=
        HasDerivAt.exp (hasDerivAt_neg t)
      have hsub : HasDerivAt
          (fun y : ℝ => (∑ k ∈ Finset.range (m + 2), (-y) ^ k / (k.factorial : ℝ)) - Real.exp (-y))
          (-(∑ k ∈ Finset.range (m + 1), (-t) ^ k / (k.factorial : ℝ)) - Real.exp (-t) * (-1)) t :=
        (hsum_all (m + 1)).sub hexp_d
      exact hsub.congr_deriv (by ring)
    intro x hx
    -- Step A: `m = 2 K + 1` gives `R_{2K+2}'(t) = -R_{2K+1}(t) ≥ 0` on `[0, x]`, so `R_{2K+2}(x) ≥ 0`.
    have h_even : 0 ≤ (∑ k ∈ Finset.range (2 * (K + 1) + 1), (-x) ^ k / (k.factorial : ℝ)) - Real.exp (-x) := by
      have hm_eq : 2 * (K + 1) + 1 = (2 * K + 1) + 2 := by omega
      rw [hm_eq]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (∑ k ∈ Finset.range ((2 * K + 1) + 2), (-y) ^ k / (k.factorial : ℝ)) - Real.exp (-y))
        (f' := fun t : ℝ => -((∑ k ∈ Finset.range ((2 * K + 1) + 1), (-t) ^ k / (k.factorial : ℝ)) - Real.exp (-t)))
        (fun t _ => hderiv_R (2 * K + 1) t)
        ((show Continuous _ by fun_prop).intervalIntegrable 0 x)
      have h0_val : (∑ k ∈ Finset.range ((2 * K + 1) + 2), (-(0 : ℝ)) ^ k / (k.factorial : ℝ)) - Real.exp (-(0 : ℝ)) = 0 := by
        rw [Finset.sum_range_succ' _ (2 * K + 2)]
        simp
      rw [h0_val, sub_zero] at hftc
      rw [← hftc]
      exact intervalIntegral.integral_nonneg hx fun t ht => by
        have hodd := (ih t ht.1).2
        linarith
    -- Step B: `m = 2 K + 2` gives `R_{2K+3}'(t) = -R_{2K+2}(t) ≤ 0` on `[0, x]`, so `R_{2K+3}(x) ≤ 0`.
    have h_odd : (∑ k ∈ Finset.range (2 * (K + 1) + 2), (-x) ^ k / (k.factorial : ℝ)) - Real.exp (-x) ≤ 0 := by
      -- Notice `h_even` holds for EVERY `t ≥ 0`! Let's re-apply the exact same FTC argument on `[0, t]`:
      have h_even_all : ∀ t : ℝ, 0 ≤ t →
          0 ≤ (∑ k ∈ Finset.range ((2 * K + 2) + 1), (-t) ^ k / (k.factorial : ℝ)) - Real.exp (-t) := by
        intro t ht
        have hftc_t := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y : ℝ => (∑ k ∈ Finset.range ((2 * K + 1) + 2), (-y) ^ k / (k.factorial : ℝ)) - Real.exp (-y))
          (f' := fun u : ℝ => -((∑ k ∈ Finset.range ((2 * K + 1) + 1), (-u) ^ k / (k.factorial : ℝ)) - Real.exp (-u)))
          (fun u _ => hderiv_R (2 * K + 1) u)
          ((show Continuous _ by fun_prop).intervalIntegrable 0 t)
        have h0_val : (∑ k ∈ Finset.range ((2 * K + 1) + 2), (-(0 : ℝ)) ^ k / (k.factorial : ℝ)) - Real.exp (-(0 : ℝ)) = 0 := by
          rw [Finset.sum_range_succ' _ (2 * K + 2)]
          simp
        rw [h0_val, sub_zero] at hftc_t
        rw [show (2 * K + 2) + 1 = (2 * K + 1) + 2 by omega, ← hftc_t]
        exact intervalIntegral.integral_nonneg ht fun u hu => by linarith [(ih u hu.1).2]
      have hm_eq : 2 * (K + 1) + 2 = (2 * K + 2) + 2 := by omega
      rw [hm_eq]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (∑ k ∈ Finset.range ((2 * K + 2) + 2), (-y) ^ k / (k.factorial : ℝ)) - Real.exp (-y))
        (f' := fun t : ℝ => -((∑ k ∈ Finset.range ((2 * K + 2) + 1), (-t) ^ k / (k.factorial : ℝ)) - Real.exp (-t)))
        (fun t _ => hderiv_R (2 * K + 2) t)
        ((show Continuous _ by fun_prop).intervalIntegrable 0 x)
      have h0_val : (∑ k ∈ Finset.range ((2 * K + 2) + 2), (-(0 : ℝ)) ^ k / (k.factorial : ℝ)) - Real.exp (-(0 : ℝ)) = 0 := by
        rw [Finset.sum_range_succ' _ (2 * K + 3)]
        simp
      rw [h0_val, sub_zero] at hftc
      rw [← hftc, ← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hx fun t ht => by
        simp only [neg_neg]
        exact h_even_all t ht.1
    exact ⟨by linarith, by linarith⟩

/-- Alternating even-degree polynomial upper bound on `lowGaussianMoment j a` (`0 ≤ a`). -/
theorem lowGaussianMoment_le_even_taylor (j K : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    lowGaussianMoment j a ≤
      ∑ k ∈ Finset.range (2 * K + 1),
        (-a) ^ k / ((k.factorial : ℝ) * ((j + 2 * k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j + 2 * k + 1)) := by
  unfold lowGaussianMoment
  have hpoly_int : IntegrableOn
      (fun t : ℝ => ∑ k ∈ Finset.range (2 * K + 1), ((-a) ^ k / (k.factorial : ℝ)) * t ^ (j + 2 * k))
      (Ioc (0 : ℝ) (1 / 2)) :=
    integrableOn_Ioc_of_continuous (by fun_prop) (by norm_num)
  have hmono :
      (∫ t in Ioc (0 : ℝ) (1 / 2), t ^ j * Real.exp (-a * t ^ 2)) ≤
        ∫ t in Ioc (0 : ℝ) (1 / 2),
          ∑ k ∈ Finset.range (2 * K + 1), ((-a) ^ k / (k.factorial : ℝ)) * t ^ (j + 2 * k) := by
    refine setIntegral_mono_on (integrableOn_lowGaussianMoment j a) hpoly_int
      measurableSet_Ioc fun t ht => ?_
    have hexp_le := (exp_neg_alternating_taylor K (a * t ^ 2) (mul_nonneg ha (sq_nonneg t))).1
    have hrew : -a * t ^ 2 = -(a * t ^ 2) := by ring
    rw [hrew]
    refine (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg ht.1.le j)).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpow : (-(a * t ^ 2)) ^ k = (-a) ^ k * t ^ (2 * k) := by
      rw [show -(a * t ^ 2) = (-a) * t ^ 2 by ring, mul_pow, ← pow_mul]
    rw [hpow, pow_add t j (2 * k)]
    ring
  refine hmono.trans_eq ?_
  rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2),
    intervalIntegral.integral_finsetSum (fun k _ =>
      (show Continuous (fun t : ℝ => ((-a) ^ k / (k.factorial : ℝ)) * t ^ (j + 2 * k)) by
        fun_prop).intervalIntegrable 0 (1 / 2))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul]
  have hd : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ => u ^ (j + 2 * k + 1) / ((j + 2 * k + 1 : ℕ) : ℝ))
      (t ^ (j + 2 * k)) t := by
    intro t
    convert (hasDerivAt_pow (j + 2 * k + 1) t).div_const ((j + 2 * k + 1 : ℕ) : ℝ) using 1
    simp only [Nat.add_sub_cancel]
    have hne : ((j + 2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => t ^ (j + 2 * k)) by fun_prop).intervalIntegrable 0 (1 / 2)),
    zero_pow (Nat.succ_ne_zero _), zero_div, sub_zero, one_div_pow]
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hm : ((j + 2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2p : (2 : ℝ) ^ (j + 2 * k + 1) ≠ 0 := by positivity
  field_simp [hkf, hm, h2p]

/-- Paired finite-`n` cell bound on `|fourierRemainderE P n H|` (`cert_5_to_9_rigorous.py`, `cell_KF_sF`),
handling both the Pearson paired-rectangle branch (`M4 < 3 ∧ g^2 < 2 ∧ 2 * g < R`) and the general
fallback branch. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_paired_finite_cell
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {ru_c g_lo_abs g_hi_abs I_high c_pi sqn_lo sqn_hi : ℝ}
    {lg2_nm1 lg4_nm1 lg6_n lg4_n lg3_nm1 lg5_min M4_cap : ℝ}
    (hru_le : thirdAbsoluteMoment P ≤ ru_c) (hru_cap : ru_c ≤ 37 / 20)
    (hg_lo : g_lo_abs ≤ |thirdSignedMoment P|)
    (hg_hi : |thirdSignedMoment P| ≤ g_hi_abs)
    (hhigh : fourierHighIntegral P n ≤ I_high)
    (hc_pi : 2 / Real.pi ≤ c_pi)
    (hsqn_pos : 0 < sqn_lo) (hsqn_lo : sqn_lo ≤ Real.sqrt (n : ℝ))
    (hsqn_hi : Real.sqrt (n : ℝ) ≤ sqn_hi)
    (hM4_cap : compensatedRadialM4 R ru_c ≤ M4_cap)
    (hlg2 : lowGaussianMoment 2 (((n : ℝ) - 1) / 2) ≤ lg2_nm1)
    (hlg4_1 : lowGaussianMoment 4 (((n : ℝ) - 1) / 2) ≤ lg4_nm1)
    (hlg6 : lowGaussianMoment 6 ((n : ℝ) / 2) ≤ lg6_n)
    (hlg4 : lowGaussianMoment 4 ((n : ℝ) / 2) ≤ lg4_n)
    (hlg3 : lowGaussianMoment 3 (((n : ℝ) - 1) / 2) ≤ lg3_nm1)
    (hlg5 : lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M4_cap) / 96) ≤ lg5_min) :
    let M4 := compensatedRadialM4 R ru_c
    let M5 := compensatedRadialM5 R ru_c
    let g := min ru_c g_hi_abs
    let gl := max 0 (min g g_lo_abs)
    let (A_low, Z_low, M6) :=
      if M4 < 3 ∧ g ^ 2 < 2 ∧ 2 * g < R then
        ((2 - gl ^ 2) / 24,
         pairedRectZ R M4 M5 g,
         pairedRectM6 R M4 M5 gl g)
      else
        (max 2 (M4 - 3) / 24,
         (10 * g + M5) / 120,
         R ^ 2 * M4)
    let E_low := pairedLowE M6 g
    let B_low := pairedLowB A_low Z_low M6 g
    let L0_hi := sqn_hi * ((n : ℝ) * Z_low * lg2_nm1 +
      ((n : ℝ) * ((n : ℝ) - 1) * A_low * g / 6) * lg4_nm1 +
      ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lg6_n)
    let LH_hi := sqn_hi * ((n : ℝ) * A_low * lg2_nm1 +
      ((n : ℝ) ^ 2 * g ^ 2 / 72) * lg4_n)
    let L2_hi := (n : ℝ) * ((n : ℝ) * E_low * lg3_nm1 +
      ((n : ℝ) * ((n : ℝ) - 1) * B_low ^ 2 / 2) * lg5_min)
    |fourierRemainderE P n H| ≤
      c_pi * (L0_hi + sqn_hi * I_high + L2_hi / sqn_lo) + (c_pi * LH_hi) * |H| := by
  dsimp only
  set M4 := compensatedRadialM4 R ru_c
  set M5 := compensatedRadialM5 R ru_c
  set g := min ru_c g_hi_abs
  set gl := max 0 (min g g_lo_abs)
  have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp
  have hM4 : fourthMoment P ≤ M4 := hP.fourthMoment_le_compensatedRadialM4 hsupp hru_le
  have hM5 : fifthAbsoluteMoment P ≤ M5 := hP.fifthAbsoluteMoment_le_compensatedRadialM5 hsupp hru_le
  have hg_abs : |thirdSignedMoment P| ≤ g :=
    le_min ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hru_le) hg_hi
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg_abs
  have hg_37 : g ≤ 37 / 20 := (min_le_left ru_c g_hi_abs).trans hru_cap
  have hgl0 : 0 ≤ gl := le_max_left 0 _
  have hgl_le : gl ≤ |thirdSignedMoment P| := max_le (abs_nonneg _) ((min_le_iff.mpr (Or.inr le_rfl)).trans (by linarith [hg_lo]))
  -- Establish `(A_low, Z_low, M6)` bounds in both branches:
  set triple : ℝ × ℝ × ℝ :=
    if M4 < 3 ∧ g ^ 2 < 2 ∧ 2 * g < R then
      ((2 - gl ^ 2) / 24, pairedRectZ R M4 M5 g, pairedRectM6 R M4 M5 gl g)
    else
      (max 2 (M4 - 3) / 24, (10 * g + M5) / 120, R ^ 2 * M4)
  have hbounds :
      |fourierCoeffA P| ≤ triple.1 ∧ |fourierCoeffZ P| ≤ triple.2.1 ∧ sixthMoment P ≤ triple.2.2 := by
    dsimp only [triple]
    split_ifs with hcond
    · obtain ⟨_, ha, hz, hm6, _⟩ :=
        hP.paired_rectangle_exists_sign hsupp hM4 hcond.1 hM5 hgl0 hgl_le hg_abs hcond.2.1 hcond.2.2
      exact ⟨by simpa only [pairedRectAStar] using ha, hz, hm6⟩
    · refine ⟨?_, ?_, ?_⟩
      · unfold fourierCoeffA
        have hm4_1 : 1 ≤ fourthMoment P := by
          have h4 := BerryEsseen.integrable_fourth_of_ae_abs_le hsupp
          have hnn : 0 ≤ ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂(P : Measure ℝ) :=
            integral_nonneg fun _ => sq_nonneg _
          have hexp : (fun x : ℝ => (x ^ 2 - 1) ^ 2) =
              fun x : ℝ => (x ^ 4 + (-2) * x ^ 2) + 1 := by
            funext x; ring
          have hi42 : Integrable (fun x : ℝ => x ^ 4 + (-2) * x ^ 2) (P : Measure ℝ) :=
            h4.add (hP.integrable_sq.const_mul (-2))
          rw [hexp, integral_add hi42 (integrable_const 1),
            integral_add h4 (hP.integrable_sq.const_mul (-2)), integral_const_mul,
            hP.second_moment_one, integral_const, probReal_univ, one_smul] at hnn
          change 0 ≤ fourthMoment P + (-2) * 1 + 1 at hnn
          linarith
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
        refine div_le_div_of_nonneg_right (abs_le.mpr ⟨?_, ?_⟩) (by positivity)
        · have : M4 - 3 ≤ max 2 (M4 - 3) := le_max_right _ _
          linarith
        · have : (2 : ℝ) ≤ max 2 (M4 - 3) := le_max_left _ _
          linarith
      · unfold fourierCoeffZ
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have htri : |10 * thirdSignedMoment P - fifthSignedMoment P| ≤
            10 * |thirdSignedMoment P| + |fifthSignedMoment P| := by
          calc
            |10 * thirdSignedMoment P - fifthSignedMoment P|
              = |10 * thirdSignedMoment P + -fifthSignedMoment P| := by ring_nf
            _ ≤ |10 * thirdSignedMoment P| + |-fifthSignedMoment P| := abs_add_le _ _
            _ = 10 * |thirdSignedMoment P| + |fifthSignedMoment P| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10), abs_neg]
        linarith [abs_fifthSignedMoment_le_fifthAbsoluteMoment P]
      · have h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ) := integrable_sixth_of_ae_abs_le hsupp
        have h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) :=
          integrable_abs_pow_of_ae_abs_le hsupp 5
        have hae : ∀ᵐ x ∂(P : Measure ℝ), x ^ 6 ≤ R * |x| ^ 5 := by
          filter_upwards [hsupp] with x hx
          have hx6 : x ^ 6 = |x| * |x| ^ 5 := by
            have hid : |x| * |x| ^ 5 = (|x| ^ 2) ^ 3 := by ring
            rw [hid, sq_abs]; ring
          rw [hx6]; exact mul_le_mul_of_nonneg_right hx (by positivity)
        have hm6_re5 : sixthMoment P ≤ R * M5 := by
          calc
            sixthMoment P ≤ ∫ x : ℝ, R * |x| ^ 5 ∂(P : Measure ℝ) :=
              integral_mono_ae h6 (h5.const_mul R) hae
            _ = R * fifthAbsoluteMoment P := by rw [integral_const_mul]; rfl
            _ ≤ R * M5 := mul_le_mul_of_nonneg_left hM5 (by linarith)
        have hM5_rm4 : M5 ≤ R * M4 := min_le_left _ _
        calc
          sixthMoment P ≤ R * M5 := hm6_re5
          _ ≤ R * (R * M4) := mul_le_mul_of_nonneg_left hM5_rm4 (by linarith)
          _ = R ^ 2 * M4 := by ring
  set A_low := triple.1
  set Z_low := triple.2.1
  set M6 := triple.2.2
  have hA0 : 0 ≤ A_low := (abs_nonneg _).trans hbounds.1
  have hZ0 : 0 ≤ Z_low := (abs_nonneg _).trans hbounds.2.1
  have hM6_0 : 0 ≤ M6 := (sixthMoment_nonneg P).trans hbounds.2.2
  have hlow := hP.fourierLowIntegral_le_finite_triple_of_ae_abs_le hsupp hn H
    hbounds.1 hbounds.2.1 hM4 hbounds.2.2 hg_abs hg_37
  have hhigh_scaled : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ sqn_hi * I_high := by
    have hI0 : 0 ≤ I_high := (fourierHighIntegral_nonneg P n).trans hhigh
    exact mul_le_mul hsqn_hi hhigh (fourierHighIntegral_nonneg P n) (Real.sqrt_nonneg _ |>.trans hsqn_hi)
  have hrem := hP.abs_fourierRemainderE_le_of_low_high (by omega : 0 < n) H hlow hhigh_scaled
  -- Upper bound `finiteLowL0`, `finiteLowLH`, `finiteLowL2`:
  have hn1_nn : 0 ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_nn : 0 ≤ (n : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlg2_0 : 0 ≤ lowGaussianMoment 2 (((n : ℝ) - 1) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg4_1_0 : 0 ≤ lowGaussianMoment 4 (((n : ℝ) - 1) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg6_0 : 0 ≤ lowGaussianMoment 6 ((n : ℝ) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg4_0 : 0 ≤ lowGaussianMoment 4 ((n : ℝ) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg3_0 : 0 ≤ lowGaussianMoment 3 (((n : ℝ) - 1) / 2) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg5_0 : 0 ≤ lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M4) / 96) :=
    setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (pow_nonneg ht.1.le _) (Real.exp_pos _).le
  have hlg5_step : lowGaussianMoment 5 (((n : ℝ) - 2) * (45 - M4) / 96) ≤ lg5_min :=
    (lowGaussianMoment_anti 5 (by
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hn2_nn) (by positivity))).trans hlg5
  have hL0_le :
      finiteLowL0 n Z_low A_low g ≤
        sqn_hi * ((n : ℝ) * Z_low * lg2_nm1 +
          ((n : ℝ) * ((n : ℝ) - 1) * A_low * g / 6) * lg4_nm1 +
          ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lg6_n) := by
    unfold finiteLowL0
    refine mul_le_mul hsqn_hi ?_ (by positivity) (Real.sqrt_nonneg _ |>.trans hsqn_hi)
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_left hlg2 (by positivity))
        (mul_le_mul_of_nonneg_left hlg4_1 (by positivity)))
      (mul_le_mul_of_nonneg_left hlg6 (by positivity))
  have hLH_le :
      finiteLowLH n A_low g ≤
        sqn_hi * ((n : ℝ) * A_low * lg2_nm1 + ((n : ℝ) ^ 2 * g ^ 2 / 72) * lg4_n) := by
    unfold finiteLowLH
    refine mul_le_mul hsqn_hi ?_ (by positivity) (Real.sqrt_nonneg _ |>.trans hsqn_hi)
    exact add_le_add (mul_le_mul_of_nonneg_left hlg2 (by positivity))
      (mul_le_mul_of_nonneg_left hlg4 (by positivity))
  have hE0 : 0 ≤ pairedLowE M6 g := pairedLowE_nonneg hM6_0 g
  have hL2_le :
      finiteLowL2 n A_low Z_low M4 M6 g ≤
        (n : ℝ) * ((n : ℝ) * pairedLowE M6 g * lg3_nm1 +
          ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A_low Z_low M6 g ^ 2 / 2) * lg5_min) := by
    unfold finiteLowL2
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    exact add_le_add (mul_le_mul_of_nonneg_left hlg3 (by positivity))
      (mul_le_mul_of_nonneg_left hlg5_step (by positivity))
  have hL2_div :
      finiteLowL2 n A_low Z_low M4 M6 g / Real.sqrt (n : ℝ) ≤
        ((n : ℝ) * ((n : ℝ) * pairedLowE M6 g * lg3_nm1 +
          ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A_low Z_low M6 g ^ 2 / 2) * lg5_min)) / sqn_lo := by
    have hL2_nn : 0 ≤ finiteLowL2 n A_low Z_low M4 M6 g :=
      finiteLowL2_nonneg_of_M6 (by omega) A_low Z_low M4 hM6_0 g
    exact (div_le_div_of_nonneg_left hL2_nn hsqn_pos hsqn_lo).trans
      (div_le_div_of_nonneg_right hL2_le hsqn_pos.le)
  have hsum_le :
      finiteLowL0 n Z_low A_low g + sqn_hi * I_high +
        finiteLowL2 n A_low Z_low M4 M6 g / Real.sqrt (n : ℝ) +
        finiteLowLH n A_low g * |H| ≤
      (sqn_hi * ((n : ℝ) * Z_low * lg2_nm1 +
          ((n : ℝ) * ((n : ℝ) - 1) * A_low * g / 6) * lg4_nm1 +
          ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lg6_n) +
        sqn_hi * I_high +
        ((n : ℝ) * ((n : ℝ) * pairedLowE M6 g * lg3_nm1 +
          ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A_low Z_low M6 g ^ 2 / 2) * lg5_min)) / sqn_lo) +
      (sqn_hi * ((n : ℝ) * A_low * lg2_nm1 + ((n : ℝ) ^ 2 * g ^ 2 / 72) * lg4_n)) * |H| := by
    have hmH := mul_le_mul_of_nonneg_right hLH_le (abs_nonneg H)
    linarith
  have htot_nn :
      0 ≤ finiteLowL0 n Z_low A_low g + sqn_hi * I_high +
        finiteLowL2 n A_low Z_low M4 M6 g / Real.sqrt (n : ℝ) +
        finiteLowLH n A_low g * |H| := by
    have h1 := finiteLowL0_nonneg (n := n) (by omega) hZ0 hA0 hg0
    have h2 : 0 ≤ sqn_hi * I_high :=
      mul_nonneg (Real.sqrt_nonneg _ |>.trans hsqn_hi) ((fourierHighIntegral_nonneg P n).trans hhigh)
    have h3 : 0 ≤ finiteLowL2 n A_low Z_low M4 M6 g / Real.sqrt (n : ℝ) :=
      div_nonneg (finiteLowL2_nonneg_of_M6 (by omega) A_low Z_low M4 hM6_0 g) (Real.sqrt_nonneg _)
    have h4 : 0 ≤ finiteLowLH n A_low g * |H| :=
      mul_nonneg (finiteLowLH_nonneg n hA0 g) (abs_nonneg H)
    linarith
  have hc_pi_pos : 0 ≤ c_pi := (by positivity : 0 ≤ 2 / Real.pi).trans hc_pi
  calc
    |fourierRemainderE P n H|
      ≤ (2 / Real.pi) *
          (finiteLowL0 n Z_low A_low g + sqn_hi * I_high +
            finiteLowL2 n A_low Z_low M4 M6 g / Real.sqrt (n : ℝ) +
            finiteLowLH n A_low g * |H|) := hrem
    _ ≤ c_pi *
          (finiteLowL0 n Z_low A_low g + sqn_hi * I_high +
            finiteLowL2 n A_low Z_low M4 M6 g / Real.sqrt (n : ℝ) +
            finiteLowLH n A_low g * |H|) := mul_le_mul_of_nonneg_right hc_pi htot_nn
    _ ≤ c_pi *
          ((sqn_hi * ((n : ℝ) * Z_low * lg2_nm1 +
              ((n : ℝ) * ((n : ℝ) - 1) * A_low * g / 6) * lg4_nm1 +
              ((n : ℝ) ^ 3 * g ^ 3 / 1296) * lg6_n) +
            sqn_hi * I_high +
            ((n : ℝ) * ((n : ℝ) * pairedLowE M6 g * lg3_nm1 +
              ((n : ℝ) * ((n : ℝ) - 1) * pairedLowB A_low Z_low M6 g ^ 2 / 2) * lg5_min)) / sqn_lo) +
          (sqn_hi * ((n : ℝ) * A_low * lg2_nm1 + ((n : ℝ) ^ 2 * g ^ 2 / 72) * lg4_n)) * |H|) :=
        mul_le_mul_of_nonneg_left hsum_le hc_pi_pos
    _ = _ := by
      have hlet :
          triple =
            if M4 < 3 ∧ g ^ 2 < 2 ∧ 2 * g < R then
              ((2 - gl ^ 2) / 24, pairedRectZ R M4 M5 g, pairedRectM6 R M4 M5 gl g)
            else
              (max 2 (M4 - 3) / 24, (10 * g + M5) / 120, R ^ 2 * M4) := rfl
      dsimp only [A_low, Z_low, M6]
      rw [hlet]
      split_ifs <;> ring

/-! ## 5. Four-Corner Biconvex Conservation Feedback (`raw_cap_box_with_J`) -/

/-- Safe real one-sided Cauchy–Schwarz fourth-moment price (`0` when `a ≤ 0`). -/
def sidePriceReal (a b : ℝ) : ℝ :=
  if 0 < a then max 0 b ^ 2 / a else 0

private theorem side_fourth_bounds_real {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R rl ru bl bu gl gu : ℝ} (hR0 : 0 ≤ R) (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hr : thirdAbsoluteMoment P ∈ Icc rl ru)
    (hb : signedSecondMoment P ∈ Icc bl bu)
    (hg : thirdSignedMoment P ∈ Icc gl gu) :
    sidePriceReal ((1 + bu) / 2) ((rl + gl) / 2) ≤ posFourthMoment P ∧
      posFourthMoment P ≤ R * (ru + gu) / 2 ∧
      sidePriceReal ((1 - bl) / 2) ((rl - gu) / 2) ≤ negFourthMoment P ∧
      negFourthMoment P ≤ R * (ru - gl) / 2 := by
  have h4 := integrable_fourth_of_ae_abs_le hS
  have hp_up := (hP.pos_hankel_bounds (hS.mono fun x hx _ => (le_abs_self x).trans hx)).2.1.2.2.2.1
  have hm_up := (hP.neg_hankel_bounds (hS.mono fun x hx _ => (neg_le_abs x).trans hx)).2.1.2.2.2.1
  have hlow_side : ∀ {s : Set ℝ} {ah b_lo : ℝ},
      0 < ah → (∫ x in s, x ^ 2 ∂(P : Measure ℝ)) ≤ ah →
      0 ≤ (∫ x in s, |x| ^ 3 ∂(P : Measure ℝ)) →
      b_lo ≤ (∫ x in s, |x| ^ 3 ∂(P : Measure ℝ)) →
      max 0 b_lo ^ 2 / ah ≤ ∫ x in s, x ^ 4 ∂(P : Measure ℝ) := by
    intro s ah b_lo hah ha hb0 hb'
    set t := max 0 b_lo / ah
    have ht0 : 0 ≤ t := div_nonneg (le_max_left 0 b_lo) hah.le
    have hh : (fun x : ℝ => x ^ 2 * (|x| - t) ^ 2) =
        fun x : ℝ => x ^ 4 - 2 * t * |x| ^ 3 + t ^ 2 * x ^ 2 := by
      funext x
      rw [show |x| ^ 3 = |x| ^ 2 * |x| by ring, sq_abs]
      nlinarith only [sq_abs x, show x ^ 2 * |x| ^ 2 = x ^ 4 by rw [sq_abs]; ring]
    have hnn := integral_nonneg (μ := (P : Measure ℝ).restrict s)
      (fun x : ℝ => mul_nonneg (sq_nonneg x) (sq_nonneg (|x| - t)))
    have hi1 : Integrable (fun x : ℝ => x ^ 4 - 2 * t * |x| ^ 3) ((P : Measure ℝ).restrict s) :=
      h4.restrict.sub (hP.integrable_abs_cube.restrict.const_mul (2 * t))
    rw [hh, integral_add hi1 (hP.integrable_sq.restrict.const_mul (t ^ 2)),
      integral_sub h4.restrict (hP.integrable_abs_cube.restrict.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnn
    have hu := mul_le_mul_of_nonneg_left (max_le hb0 hb') (by positivity : 0 ≤ 2 * t)
    have hA' := mul_le_mul_of_nonneg_left ha (sq_nonneg t)
    have hid : max 0 b_lo ^ 2 / ah = 2 * t * max 0 b_lo - t ^ 2 * ah := by
      dsimp [t]; field_simp [hah.ne']; ring
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sidePriceReal
    split_ifs with hpos
    · exact hlow_side (s := Ioi 0) hpos
        (by change posSecondMoment P ≤ (1 + bu) / 2; rw [posSecondMoment_eq hP]; linarith [hb.2])
        hP.pos_and_neg_thirdMoment_pos.1.le
        (by change (rl + gl) / 2 ≤ posThirdMoment P; rw [posThirdMoment_eq hP]; linarith [hr.1, hg.1])
    · exact integral_nonneg fun x => by positivity
  · rw [posThirdMoment_eq hP] at hp_up
    linarith [hp_up, mul_le_mul_of_nonneg_left (add_le_add hr.2 hg.2) hR0]
  · unfold sidePriceReal
    split_ifs with hpos
    · exact hlow_side (s := Iio 0) hpos
        (by change negSecondMoment P ≤ (1 - bl) / 2; rw [negSecondMoment_eq hP]; linarith [hb.1])
        hP.pos_and_neg_thirdMoment_pos.2.le
        (by change (rl - gu) / 2 ≤ negThirdMoment P; rw [negThirdMoment_eq hP]; linarith [hr.1, hg.2])
    · exact integral_nonneg fun x => by positivity
  · rw [negThirdMoment_eq hP] at hm_up
    linarith [hm_up, mul_le_mul_of_nonneg_left (sub_le_sub hr.2 hg.1) hR0]

/-- Completed-square 4-corner envelope value at `(c, r)` (`cert_5_to_9_rigorous.py`, `sq_cap`). -/
def fiveToNineCornerCap (A₁ M kLo kHi gl KF sF c r : ℝ) : ℝ :=
  KF + c * A₁ +
    (fourCornerB kLo kHi (-1 / 2) (2 * M / 3 - 1 / 2) 0 c + sF) ^ 2 /
      (4 * signedCellCurvature gl c r)

/-- Four-corner biconvexity of `KF + c A₁ + (B(c) + sF)^2 / (4 Q(c, r)) - S (c - α) r`
over `(c, r) ∈ [c₀, c₁] × [rl, ru]` and all `H ∈ ℝ`. -/
private theorem four_corner_shifted_envelope_le
    {A₁ kLo kHi M gl KF sF S α c₀ c₁ rl ru c r H : ℝ}
    (_hc₀_pos : 0 < c₀) (hc : c ∈ Icc c₀ c₁)
    (hrl_nn : 0 ≤ rl) (hr : r ∈ Icc rl ru)
    (hQ00 : 0 < signedCellCurvature gl c₀ rl) :
    let B := fourCornerB kLo kHi (-1 / 2) (2 * M / 3 - 1 / 2) 0
    let Q := signedCellCurvature gl
    let sqShift := fun c' r' => fiveToNineCornerCap A₁ M kLo kHi gl KF sF c' r' - S * (c' - α) * r'
    (KF + c * A₁ + (B c + sF) * |H| - Q c r * H ^ 2) - S * (c - α) * r ≤
      max (max (sqShift c₀ rl) (sqShift c₀ ru)) (max (sqShift c₁ rl) (sqShift c₁ ru)) := by
  dsimp only
  set B := fourCornerB kLo kHi (-1 / 2) (2 * M / 3 - 1 / 2) 0
  set Q := signedCellCurvature gl
  set val := fun c' r' => (KF + c' * A₁ + (B c' + sF) * |H| - Q c' r' * H ^ 2) - S * (c' - α) * r'
  set sqShift := fun c' r' => fiveToNineCornerCap A₁ M kLo kHi gl KF sF c' r' - S * (c' - α) * r'
  have hc_ord : c₀ ≤ c₁ := hc.1.trans hc.2
  have hr_ord : rl ≤ ru := hr.1.trans hr.2
  have hQ01 : 0 < Q c₀ ru := signedCellCurvature_pos_of_lower_corner _hc₀_pos.le le_rfl hrl_nn hr_ord hQ00
  have hQ10 : 0 < Q c₁ rl := signedCellCurvature_pos_of_lower_corner _hc₀_pos.le hc_ord hrl_nn le_rfl hQ00
  have hQ11 : 0 < Q c₁ ru := signedCellCurvature_pos_of_lower_corner _hc₀_pos.le hc_ord hrl_nn hr_ord hQ00
  have hr_aff : ∀ c' : ℝ, val c' r ≤ max (val c' rl) (val c' ru) := by
    intro c'
    rcases eq_or_lt_of_le hr_ord with heq | hlt
    · have hrr : r = rl := by linarith [hr.1, hr.2]
      rw [hrr]; exact le_max_left _ _
    · have hw : 0 < ru - rl := sub_pos.mpr hlt
      set t : ℝ := (r - rl) / (ru - rl)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hr.1) hw.le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (ru - r) / (ru - rl) := by dsimp [t]; field_simp [hw.ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hr.2) hw.le
      have hid : val c' r = (1 - t) * val c' rl + t * val c' ru := by
        dsimp [val, Q, signedCellCurvature, t]; field_simp [hw.ne']; ring
      rw [hid]
      set m := max (val c' rl) (val c' ru)
      have hm1 : (1 - t) * val c' rl ≤ (1 - t) * m := mul_le_mul_of_nonneg_left (le_max_left _ _) ht1
      have hm2 : t * val c' ru ≤ t * m := mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
      linarith
  have hc_conv : ∀ r' : ℝ, val c r' ≤ max (val c₀ r') (val c₁ r') := by
    intro r'
    rcases eq_or_lt_of_le hc_ord with heq | hlt
    · have hcc : c = c₀ := by linarith [hc.1, hc.2]
      rw [hcc]; exact le_max_left _ _
    · have hw : 0 < c₁ - c₀ := sub_pos.mpr hlt
      set t : ℝ := (c - c₀) / (c₁ - c₀)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc.1) hw.le
      have ht1_le : t ≤ 1 := (div_le_one hw).mpr (by linarith [hc.2])
      have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1_le
      have hc_comb : (1 - t) * c₀ + t * c₁ = c := by dsimp [t]; field_simp [hw.ne']; ring
      have hB_seg := fourCornerB_seg_le (k_l := kLo) (k_u := kHi)
        (u_l := -1 / 2) (u_u := 2 * M / 3 - 1 / 2) (φ_min := 0) (c₀ := c₀) (c₁ := c₁) ht0 ht1_le
      rw [hc_comb] at hB_seg
      have hBH : (B c + sF) * |H| ≤ (((1 - t) * B c₀ + t * B c₁) + sF) * |H| :=
        mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (abs_nonneg H)
      have haff_rest :
          (KF + c * A₁ - Q c r' * H ^ 2 - S * (c - α) * r') =
            (1 - t) * (KF + c₀ * A₁ - Q c₀ r' * H ^ 2 - S * (c₀ - α) * r') +
              t * (KF + c₁ * A₁ - Q c₁ r' * H ^ 2 - S * (c₁ - α) * r') := by
        rw [← hc_comb]; dsimp [Q, signedCellCurvature]; ring
      have hseg : val c r' ≤ (1 - t) * val c₀ r' + t * val c₁ r' := by
        dsimp [val]; linarith
      set m := max (val c₀ r') (val c₁ r')
      have hm1 : (1 - t) * val c₀ r' ≤ (1 - t) * m := mul_le_mul_of_nonneg_left (le_max_left _ _) ht1
      have hm2 : t * val c₁ r' ≤ t * m := mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
      linarith
  have hcsq : ∀ c' r' : ℝ, 0 < Q c' r' → val c' r' ≤ sqShift c' r' := by
    intro c' r' hQp
    dsimp [val, sqShift, fiveToNineCornerCap, B, Q]
    have hid :
        (B c' + sF) ^ 2 / (4 * Q c' r') - ((B c' + sF) * |H| - Q c' r' * H ^ 2) =
          Q c' r' * (|H| - (B c' + sF) / (2 * Q c' r')) ^ 2 := by
      have hHsq : H ^ 2 = |H| ^ 2 := (sq_abs H).symm
      rw [hHsq]; field_simp [hQp.ne']; ring
    have hnn : 0 ≤ Q c' r' * (|H| - (B c' + sF) / (2 * Q c' r')) ^ 2 := by positivity
    dsimp [B, Q] at hid hnn
    linarith
  have h1 : val c r ≤ max (val c rl) (val c ru) := hr_aff c
  have h2 : max (val c rl) (val c ru) ≤ max (max (val c₀ rl) (val c₁ rl)) (max (val c₀ ru) (val c₁ ru)) :=
    max_le_max (hc_conv rl) (hc_conv ru)
  have h3 : max (max (val c₀ rl) (val c₁ rl)) (max (val c₀ ru) (val c₁ ru)) ≤
      max (max (val c₀ rl) (val c₀ ru)) (max (val c₁ rl) (val c₁ ru)) :=
    max_le (max_le ((le_max_left _ _).trans (le_max_left _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
      (max_le ((le_max_right _ _).trans (le_max_left _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
  exact h1.trans (h2.trans (h3.trans (max_le_max (max_le_max (hcsq c₀ rl hQ00) (hcsq c₀ ru hQ01))
    (max_le_max (hcsq c₁ rl hQ10) (hcsq c₁ ru hQ11)))))

/-- Complete box conservation feedback with `J_hi` (`cert_5_to_9_rigorous.py`, `raw_cap_box_with_J`):
licenses the sign of `γ + 3 J` via the 4-corner check `sqCap c' r' < n * c' * r'` and bounds
`supportGapDefect P ≤ (6 / φ₀_lo) * best_net / n`. -/
theorem supportGapDefect_le_of_attains_box {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {H R rl ru bl bu gl gu KF sF D_lb c₀ c₁ σ_hi ce_hi phi0_lo best_net : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hRlo : (41 / 20 : ℝ) ≤ R)
    (hrl_pos : 0 < rl) (hr : thirdAbsoluteMoment P ∈ Icc rl ru) (hru : ru ≤ 37 / 20)
    (hb : signedSecondMoment P ∈ Icc bl bu)
    (hg : thirdSignedMoment P ∈ Icc gl gu)
    (hD_lb : D_lb ≤ supportGapDefect P)
    (hE : |fourierRemainderE P n H| ≤ KF + sF * |H|)
    (hc₀_pos : 0 < c₀) (hc : optimalConstant n ∈ Icc c₀ c₁)
    (hσ_hi : Real.sqrt 10 ≤ σ_hi)
    (hce_hi : esseenConstant ≤ ce_hi)
    (hphi0_pos : 0 < phi0_lo) (hphi0 : phi0_lo ≤ gaussianPDFReal 0 1 0)
    (hQ00 : 0 < signedCellCurvature gl c₀ rl) :
    let rbLo := signedRhoBetaLower rl ru bl
    let rbHi := signedRhoBetaUpper rl ru bu
    let dist := signedCellDefectLower rl ru bl bu gl gu
    let gam_pot := max 0 (R - rl) ^ 2 / 8
    let prod_bg := jointProductUpper bl bu gl gu
    let J_hi := max 0 (min (ru + 1) (((3 + σ_hi) * ru - gl - D_lb) / 3))
    let A₁ :=
      max 0 ((3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2) * J_hi +
        (3 / 2 : ℝ) * prod_bg + (3 / 2 : ℝ) * gam_pot * (ru - gl) +
        (1 / 4 : ℝ) * ru ^ 3 - (1 / 2 : ℝ) * rl - (1 / 4 : ℝ) * dist ^ 2
    let M := compensatedRadialM4 R ru
    let C_rad := R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1)
    let kLo :=
      max (-3 * rbHi - C_rad)
        (sidePriceReal ((1 + bu) / 2) ((rl + gl) / 2) - R * (ru - gl) / 2 - 3 * bu -
          (3 / 2 : ℝ) * jointProductUpper rl ru gl gu)
    let kHi :=
      min (-3 * rbLo + C_rad)
        (R * (ru + gu) / 2 - sidePriceReal ((1 - bl) / 2) ((rl - gu) / 2) - 3 * bl +
          (3 / 2 : ℝ) * jointProductUpper rl ru (-gu) (-gl))
    let sqCap := fiveToNineCornerCap A₁ M kLo kHi gl KF sF
    (sqCap c₀ rl < (n : ℝ) * c₀ * rl ∧ sqCap c₀ ru < (n : ℝ) * c₀ * ru ∧
      sqCap c₁ rl < (n : ℝ) * c₁ * rl ∧ sqCap c₁ ru < (n : ℝ) * c₁ * ru) →
    0 ≤ best_net →
    (sqCap c₀ rl - (n : ℝ) * (c₀ - ce_hi) * rl ≤ best_net ∧
      sqCap c₀ ru - (n : ℝ) * (c₀ - ce_hi) * ru ≤ best_net ∧
      sqCap c₁ rl - (n : ℝ) * (c₁ - ce_hi) * rl ≤ best_net ∧
      sqCap c₁ ru - (n : ℝ) * (c₁ - ce_hi) * ru ≤ best_net) →
    supportGapDefect P ≤ (6 / phi0_lo) * best_net / (n : ℝ) := by
  dsimp only
  intro hlic hbest_nn hnet
  have hR0 : 0 ≤ R := by linarith only [hRlo]
  have h4 := integrable_fourth_of_ae_abs_le hR
  -- 1) Bound `supportGapJ P ≤ J_hi`:
  obtain ⟨hJ0, _, hJ_ru1⟩ := hP.supportGapJ_bounds
  have hJ_def : supportGapJ P ≤ ((3 + σ_hi) * ru - gl - D_lb) / 3 := by
    have hdef_eq : supportGapDefect P =
        (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
    have hmul_sig : (3 + Real.sqrt 10) * thirdAbsoluteMoment P ≤ (3 + σ_hi) * ru :=
      mul_le_mul (by linarith only [hσ_hi]) hr.2 hP.thirdAbsoluteMoment_pos.le
        (by linarith [Real.sqrt_nonneg 10, hσ_hi])
    linarith only [hdef_eq, hmul_sig, hg.1, hD_lb]
  set J_hi := max 0 (min (ru + 1) (((3 + σ_hi) * ru - gl - D_lb) / 3))
  have hJ_le : supportGapJ P ≤ J_hi :=
    (le_min (hJ_ru1.trans (by linarith only [hr.2])) hJ_def).trans (le_max_right 0 _)
  -- 2) Constant term `≤ A₁`:
  set gam_pot := max 0 (R - rl) ^ 2 / 8
  have hgam_nn : 0 ≤ gam_pot := show 0 ≤ max 0 (R - rl) ^ 2 / 8 by positivity
  have hgap := hP.countable_negative_gap_charge (boundedSupportGaps P) hR
    (fun i => (boundedSupportGap_endpoints_of_ae_abs_le hR i).1) hrl_pos hr.1
    hgam_nn
    (fun v hv => by
      have hw := negGapPrimitive_div_sq_le_width (R := R) hrl_pos hv.1
      have hRr : R - rl ≤ max 0 (R - rl) := le_max_right 0 (R - rl)
      have hRr0 : 0 ≤ R - rl := by linarith only [hv.1, hv.2]
      exact hw.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hRr0 hRr 2) (by norm_num)))
  change 3 * (thirdAbsoluteMoment P * supportGapJ1 P - supportGapJ2 P) ≤
    (3 / 8) * thirdAbsoluteMoment P ^ 2 * supportGapJ P +
      (3 / 2) * gam_pot * (thirdAbsoluteMoment P - thirdSignedMoment P) at hgap
  have hsq_rho := pow_le_pow_left₀ hP.thirdAbsoluteMoment_pos.le hr.2 2
  have hcu_rho := pow_le_pow_left₀ hP.thirdAbsoluteMoment_pos.le hr.2 3
  have hcoefJ :
      (3 / 2 : ℝ) * signedSecondMoment P + (3 / 8 : ℝ) * thirdAbsoluteMoment P ^ 2 ≤
        max 0 ((3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2) :=
    (by linarith only [hb.2, hsq_rho] : _ ≤ (3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2).trans (le_max_right 0 _)
  have hJ_term := mul_le_mul hcoefJ hJ_le hJ0 (le_max_left 0 _)
  have hwidth := mul_le_mul_of_nonneg_left (sub_le_sub hr.2 hg.1)
    (mul_nonneg (by norm_num) hgam_nn : 0 ≤ (3 / 2 : ℝ) * gam_pot)
  have hbg := mul_le_jointProductUpper hb.1 hb.2 hg.1 hg.2
  have hkq := hP.neg_kqMoment_le_max_cubicLoss (integrable_abs_pow_of_ae_abs_le hR 5)
  have hloss := hP.signedCellDefect_sq_div_four_le_loss hrl_pos.le hr hb hg
  set A₁ :=
    max 0 ((3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2) * J_hi +
      (3 / 2 : ℝ) * jointProductUpper bl bu gl gu + (3 / 2 : ℝ) * gam_pot * (ru - gl) +
      (1 / 4 : ℝ) * ru ^ 3 - (1 / 2 : ℝ) * rl -
      (1 / 4 : ℝ) * signedCellDefectLower rl ru bl bu gl gu ^ 2
  have hA :
      3 * signedSecondMoment P * supportGapJ P / 2 +
        3 * thirdAbsoluteMoment P * supportGapJ1 P - 3 * supportGapJ2 P - kqMoment P ≤ A₁ := by
    have hA_def : A₁ =
        max 0 ((3 / 2 : ℝ) * bu + (3 / 8 : ℝ) * ru ^ 2) * J_hi +
          (3 / 2 : ℝ) * jointProductUpper bl bu gl gu + (3 / 2 : ℝ) * gam_pot * (ru - gl) +
          (1 / 4 : ℝ) * ru ^ 3 - (1 / 2 : ℝ) * rl -
          (1 / 4 : ℝ) * signedCellDefectLower rl ru bl bu gl gu ^ 2 := rfl
    linarith only [hA_def, hgap, hJ_term, hwidth, hbg, hkq, hcu_rho, hr.1, hloss]
  -- 3) Fourth moment `≤ M` and `kLo ≤ k1Moment P ≤ kHi`:
  set M := compensatedRadialM4 R ru
  have hM : fourthMoment P ≤ M := hP.fourthMoment_le_compensatedRadialM4 hR hr.2
  obtain ⟨hs₀, hs₁, hs₂, hs₃⟩ := side_fourth_bounds_real hP hR0 hR hr hb hg
  obtain ⟨hk₀_rad, hk₁_rad⟩ := hP.k1Moment_mem_Icc_of_support_signed_cell hR
    hRlo hrl_pos.le hr.1 hr.2 hru hb.1 hb.2
  set C_rad := R * (R + 2 - (3 / 2 : ℝ) * rl) / (R + 1 / 2) * (ru - 1)
  have hC_ge : supportK1Radius R ru ≤ C_rad := by
    unfold supportK1Radius
    dsimp [C_rad]
    have hru1 : 0 ≤ ru - 1 := by linarith only [hP.thirdAbsoluteMoment_ge_one, hr.2]
    refine mul_le_mul_of_nonneg_right ?_ hru1
    refine div_le_div_of_nonneg_right ?_ (by linarith only [hR0])
    exact mul_le_mul_of_nonneg_left (by linarith only [hr.1, hr.2]) hR0
  have hup_rg := mul_le_jointProductUpper hr.1 hr.2 hg.1 hg.2
  have hlow_rg := mul_le_jointProductUpper hr.1 hr.2 (neg_le_neg hg.2) (neg_le_neg hg.1)
  have h₄_eq := Floor42Moment.signedFourth_eq_difference h4
  have hk_id :
      k1Moment P = posFourthMoment P - negFourthMoment P - 3 * signedSecondMoment P -
        (3 / 2 : ℝ) * (thirdAbsoluteMoment P * thirdSignedMoment P) := by
    unfold k1Moment k1FromMoments
    rw [h₄_eq]; ring
  set kLo :=
    max (-3 * signedRhoBetaUpper rl ru bu - C_rad)
      (sidePriceReal ((1 + bu) / 2) ((rl + gl) / 2) - R * (ru - gl) / 2 - 3 * bu -
        (3 / 2 : ℝ) * jointProductUpper rl ru gl gu)
  set kHi :=
    min (-3 * signedRhoBetaLower rl ru bl + C_rad)
      (R * (ru + gu) / 2 - sidePriceReal ((1 - bl) / 2) ((rl - gu) / 2) - 3 * bl +
        (3 / 2 : ℝ) * jointProductUpper rl ru (-gu) (-gl))
  have hk_lo : kLo ≤ k1Moment P :=
    max_le (by linarith only [hk₀_rad, hC_ge]) (by linarith only [hk_id, hs₀, hs₃, hb.2, hup_rg])
  have hk_hi : k1Moment P ≤ kHi :=
    le_min (by linarith only [hk₁_rad, hC_ge]) (by
      have hneg_prod : -(thirdAbsoluteMoment P * thirdSignedMoment P) ≤ jointProductUpper rl ru (-gu) (-gl) := by
        simpa only [mul_neg] using hlow_rg
      linarith only [hk_id, hs₂, hs₁, hb.1, hneg_prod])
  -- 4) Envelope + 4-corner sign license & phase-price net bound:
  set c := optimalConstant n
  set r := thirdAbsoluteMoment P
  have hc_nn : 0 ≤ c := hc₀_pos.le.trans hc.1
  have henv := conservationRemainder_le_envelope P n H c A₁
    (fourCornerB kLo kHi (-1 / 2) (2 * M / 3 - 1 / 2) 0 c)
    (signedCellCurvature gl c r) KF sF hc_nn hA
    (hP.conservation_linearTerm_le_fourCornerB n H c h4 hM hc_nn hk_lo hk_hi)
    (conservation_curvature_lower_of_gamma_ge P n H c hg.1) hE
  -- Sign license (`α = 0`):
  have hshift0 := four_corner_shifted_envelope_le (A₁ := A₁) (kLo := kLo) (kHi := kHi)
    (M := M) (gl := gl) (KF := KF) (sF := sF) (S := (n : ℝ)) (α := 0) (H := H)
    hc₀_pos hc hrl_pos.le hr hQ00
  dsimp only at hshift0
  have hmax0_lt :
      max (max (fiveToNineCornerCap A₁ M kLo kHi gl KF sF c₀ rl - (n : ℝ) * (c₀ - 0) * rl)
            (fiveToNineCornerCap A₁ M kLo kHi gl KF sF c₀ ru - (n : ℝ) * (c₀ - 0) * ru))
        (max (fiveToNineCornerCap A₁ M kLo kHi gl KF sF c₁ rl - (n : ℝ) * (c₁ - 0) * rl)
            (fiveToNineCornerCap A₁ M kLo kHi gl KF sF c₁ ru - (n : ℝ) * (c₁ - 0) * ru)) < 0 := by
    refine max_lt (max_lt ?_ ?_) (max_lt ?_ ?_)
    · simpa only [sub_zero] using sub_neg.mpr hlic.1
    · simpa only [sub_zero] using sub_neg.mpr hlic.2.1
    · simpa only [sub_zero] using sub_neg.mpr hlic.2.2.1
    · simpa only [sub_zero] using sub_neg.mpr hlic.2.2.2
  have hfirst : conservationRemainder P n H c < (n : ℝ) * c * r := by
    have hstep := ((sub_le_sub_right henv ((n : ℝ) * (c - 0) * r)).trans hshift0).trans_lt hmax0_lt
    simpa only [sub_zero, sub_neg] using hstep
  -- Phase price + net cap (`α = ce_hi`):
  have hpaid := conservation_phase_price_of_attains hP n hn H hmax hfirst
  have hshift_ce := four_corner_shifted_envelope_le (A₁ := A₁) (kLo := kLo) (kHi := kHi)
    (M := M) (gl := gl) (KF := KF) (sF := sF) (S := (n : ℝ)) (α := ce_hi) (H := H)
    hc₀_pos hc hrl_pos.le hr hQ00
  dsimp only at hshift_ce
  have hmax_ce_le :
      max (max (fiveToNineCornerCap A₁ M kLo kHi gl KF sF c₀ rl - (n : ℝ) * (c₀ - ce_hi) * rl)
            (fiveToNineCornerCap A₁ M kLo kHi gl KF sF c₀ ru - (n : ℝ) * (c₀ - ce_hi) * ru))
        (max (fiveToNineCornerCap A₁ M kLo kHi gl KF sF c₁ rl - (n : ℝ) * (c₁ - ce_hi) * rl)
            (fiveToNineCornerCap A₁ M kLo kHi gl KF sF c₁ ru - (n : ℝ) * (c₁ - ce_hi) * ru)) ≤ best_net :=
    max_le (max_le hnet.1 hnet.2.1) (max_le hnet.2.2.1 hnet.2.2.2)
  have hrem_ce : conservationRemainder P n H c - (n : ℝ) * (c - ce_hi) * r ≤ best_net :=
    (sub_le_sub_right henv ((n : ℝ) * (c - ce_hi) * r)).trans (hshift_ce.trans hmax_ce_le)
  have hce_mono : (n : ℝ) * (c - ce_hi) * r ≤ (n : ℝ) * (c - esseenConstant) * r :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [hce_hi]) (Nat.cast_nonneg n))
      hP.thirdAbsoluteMoment_pos.le
  have hL_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
    positivity [hP.contactGapL_nonneg n H]
  have hphi_D :
      (n : ℝ) * phi0_lo * supportGapDefect P / 6 ≤ best_net := by
    have h1 : (n : ℝ) * phi0_lo * supportGapDefect P / 6 ≤
        (n : ℝ) * gaussianPDFReal 0 1 0 * supportGapDefect P / 6 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi0 (Nat.cast_nonneg n))
        hP.supportGapDefect_nonneg
      linarith only [hm]
    linarith only [h1, hpaid, hrem_ce, hce_mono, hL_nn]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv6 : supportGapDefect P * ((n : ℝ) * phi0_lo) ≤ 6 * best_net := by
    linarith only [hphi_D]
  have hstep1 : supportGapDefect P * (n : ℝ) ≤ 6 * best_net / phi0_lo :=
    (le_div_iff₀ hphi0_pos).mpr (by linarith only [hdiv6])
  have hfac : (6 / phi0_lo) * best_net = 6 * best_net / phi0_lo := by ring
  rw [le_div_iff₀ hn_pos, hfac]
  exact hstep1

end BerryEsseen

end
