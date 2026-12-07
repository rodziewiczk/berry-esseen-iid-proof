module

public import BerryEsseen.Certificates.Bernstein2D
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gap-potential, negative-gap charge, and central-rectangle certificates (`C45`–`C56`)

This file establishes the twelve analytic certificate obligations `C45`–`C56`
from `sections/acquisition.tex` (`j:local:moments`, `j:local:mom:gap-signs`,
`j:local:mom:oldgap`, `j:local:entry201:central`) together with their pure
real-analytic consequences on gap kernels, negative-gap primitives, central
polynomials, and the degree-`(4, 4)` tensor Bernstein convex envelope:

1. **`C45` (`CERT-ATLAS-A1-LINEAR-M`, `j:local:moments`):**
   `(x - a)^2 (R - x) = -x^3 + (R + 2 a) x^2 - a (2 R + a) x + R a^2`.
2. **`C46`–`C48` (`CERT-ATLAS-A4-GAP1`, `GAP2`, `GAP3`, `j:local:mom:gap-signs`):**
   exact `intervalIntegral` identities for the unlicensed gap combinations, plus
   sign-independent pointwise gap-interval bounds
   `-(1/2) ∫_u^v t^2 dt ≤ ∫_u^v (t - u) t dt ≤ (3/2) ∫_u^v t^2 dt` and
   `-3 ∫_u^v (t - u) t |t| dt ≤ ∫_u^v |t|^3 dt` for all `u ≤ v` (including
   positive, negative, and zero-crossing gaps).
3. **`C49`–`C50` (`CERT-ATLAS-A4-GAMMA-INT`, `GAMMA-5-2`, `j:local:mom:oldgap`):**
   exact primitive `K_{R,r}(v)` of `(R - x) x (x - r)` from `r` to `v`, subinterval
   clipped-vertex + reciprocal upper bound on `K_{R,r}(v) / v^2`, positivity
   `P(v) = 3 v^4 - 28 v^3 + 66 v^2 - 11 > 25 / 8 > 0` for all `v ≥ 1` (both via
   exact Lukács sum-of-squares and via `P'(v) = 12 v (v^2 - 7 v + 11)` at
   `v_* = (7 + √5)/2`), and universal `max(K_{R,r}(v) / v^2, 0) ≤ 5 / 2` across
   `1 ≤ r ≤ R ≤ 6` and `v ∈ [r, R]`.
4. **`C51`–`C56` (`CERT-ATLAS-A3-*`, `j:local:entry201:central`) and bivariate
   Bernstein central-rectangle envelope (`Lemma j:local:entry201:central`):**
   exact derivatives and diagonal evaluations of `P_1(A, B)`, `P_2(A, B)`, and
   `G(A, B; r) = r P_1 - P_2`, rectangle extrema on `[A_l, A_u] × [B_l, B_u]`,
   `G(A, B; ρ) ≤ G(A_u, ρ; ρ)` with convexity in `ρ`, and the exact degree-`(4, 4)`
   tensor Bernstein convex envelope `𝒢(ρ) = max_{i,j} {m_l b_{ij}(ρ), m_u b_{ij}(ρ)}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-! ## `C45`: Linear-`m` cubic pricing identity (`CERT-ATLAS-A1-LINEAR-M`) -/

/-- **`C45` (`CERT-ATLAS-A1-LINEAR-M`, anchor `j:local:moments`):**
exact cubic expansion of `(x - a)^2 * (R - x)`. -/
theorem certAtlasA1LinearM (x a R : ℝ) :
    (x - a) ^ 2 * (R - x) =
      -x ^ 3 + (R + 2 * a) * x ^ 2 - a * (2 * R + a) * x + R * a ^ 2 := by
  ring

/-- Nonnegativity of the `C45` cubic polynomial whenever `x ≤ R`. -/
theorem certAtlasA1LinearM_nonneg {x R : ℝ} (a : ℝ) (hx : x ≤ R) :
    0 ≤ -x ^ 3 + (R + 2 * a) * x ^ 2 - a * (2 * R + a) * x + R * a ^ 2 := by
  rw [← certAtlasA1LinearM]
  exact mul_nonneg (sq_nonneg (x - a)) (sub_nonneg.mpr hx)

/-! ## `C46`–`C48`: Unlicensed gap integral identities (`CERT-ATLAS-A4-GAP1..3`) -/

/-- Exact interval integral `∫_a^b (t - a) t dt = (b - a)^2 (2 b + a) / 6`. -/
theorem integral_sub_left_mul_self (a b : ℝ) :
    (∫ t in a..b, (t - a) * t) = (b - a) ^ 2 * (2 * b + a) / 6 := by
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ 3 / 3 - a * t ^ 2 / 2) ((x - a) * x) x := by
    convert (((hasDerivAt_id' x).pow 3).div_const 3).sub
        ((((hasDerivAt_id' x).pow 2).const_mul a).div_const 2) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => (t - a) * t) by fun_prop).intervalIntegrable a b)]
  ring

/-- Exact interval integral `∫_a^b t^2 dt = (b^3 - a^3) / 3`. -/
theorem integral_sq_interval (a b : ℝ) :
    (∫ t in a..b, t ^ 2) = (b ^ 3 - a ^ 3) / 3 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 / 3) (x ^ 2) x := by
    convert ((hasDerivAt_id' x).pow 3).div_const 3 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => t ^ 2) by fun_prop).intervalIntegrable a b)]
  ring

/-- Exact interval integral `∫_u^v x^3 dx = (v^4 - u^4) / 4`. -/
theorem integral_cube_interval (u v : ℝ) :
    (∫ x in u..v, x ^ 3) = (v ^ 4 - u ^ 4) / 4 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (x ^ 3) x := by
    convert ((hasDerivAt_id' x).pow 4).div_const 4 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => t ^ 3) by fun_prop).intervalIntegrable u v)]
  ring

/-- Exact interval integral `∫_u^v (v - x) x^2 dx = v (v^3 - u^3) / 3 - (v^4 - u^4) / 4`. -/
theorem integral_sub_right_mul_sq (u v : ℝ) :
    (∫ x in u..v, (v - x) * x ^ 2) =
      v * (v ^ 3 - u ^ 3) / 3 - (v ^ 4 - u ^ 4) / 4 := by
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => v * t ^ 3 / 3 - t ^ 4 / 4) ((v - x) * x ^ 2) x := by
    convert ((((hasDerivAt_id' x).pow 3).const_mul v).div_const 3).sub
        (((hasDerivAt_id' x).pow 4).div_const 4) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => (v - t) * t ^ 2) by fun_prop).intervalIntegrable u v)]
  ring

/-- **`C46` (`CERT-ATLAS-A4-GAP1`, anchor `j:local:mom:gap-signs`):**
`∫_a^b (t - a) t dt + (1/2) ∫_a^b t^2 dt = (1/2) (b - a) b^2`. -/
theorem certAtlasA4Gap1 (a b : ℝ) :
    (∫ t in a..b, (t - a) * t) + (1 / 2) * (∫ t in a..b, t ^ 2) =
      (1 / 2) * (b - a) * b ^ 2 := by
  rw [integral_sub_left_mul_self, integral_sq_interval]
  ring

/-- **`C47` (`CERT-ATLAS-A4-GAP2`, anchor `j:local:mom:gap-signs`):**
`(3/2) ∫_a^b t^2 dt - ∫_a^b (t - a) t dt = (1/6) (b - a) (2 a + b)^2`. -/
theorem certAtlasA4Gap2 (a b : ℝ) :
    (3 / 2) * (∫ t in a..b, t ^ 2) - (∫ t in a..b, (t - a) * t) =
      (1 / 6) * (b - a) * (2 * a + b) ^ 2 := by
  rw [integral_sq_interval, integral_sub_left_mul_self]
  ring

/-- **`C48` (`CERT-ATLAS-A4-GAP3`, anchor `j:local:mom:gap-signs`):**
`(1/3) ∫_u^v x^3 dx - ∫_u^v (v - x) x^2 dx = (1/3) u^3 (v - u)`. -/
theorem certAtlasA4Gap3 (u v : ℝ) :
    (1 / 3) * (∫ x in u..v, x ^ 3) - (∫ x in u..v, (v - x) * x ^ 2) =
      (1 / 3) * u ^ 3 * (v - u) := by
  rw [integral_cube_interval, integral_sub_right_mul_sq]
  ring

/-- Sign-independent `J_1` kernel bounds on any interval `[u, v]` (`u ≤ v`):
`-(1/2) ∫_u^v t^2 dt ≤ ∫_u^v (t - u) t dt ≤ (3/2) ∫_u^v t^2 dt`. -/
theorem gapKernel1_bounds {u v : ℝ} (huv : u ≤ v) :
    -(1 / 2) * (∫ t in u..v, t ^ 2) ≤ (∫ t in u..v, (t - u) * t) ∧
      (∫ t in u..v, (t - u) * t) ≤ (3 / 2) * (∫ t in u..v, t ^ 2) := by
  have h1 := certAtlasA4Gap1 u v
  have h2 := certAtlasA4Gap2 u v
  have hnn1 : 0 ≤ (1 / 2) * (v - u) * v ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr huv)) (sq_nonneg v)
  have hnn2 : 0 ≤ (1 / 6) * (v - u) * (2 * u + v) ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr huv)) (sq_nonneg (2 * u + v))
  exact ⟨by linarith, by linarith⟩

/-- Auxiliary integral of `(t - u) * t * |t|` on a nonpositive interval `[u, v] ⊆ (-∞, 0]`. -/
theorem integral_gapKernel2_of_nonpos {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 0) :
    (∫ t in u..v, (t - u) * t * |t|) = -(∫ x in (-v)..(-u), ((-u) - x) * x ^ 2) := by
  have hcongr : EqOn (fun t : ℝ => (t - u) * t * |t|)
      (fun t : ℝ => -((t - u) * t ^ 2)) (Set.uIcc u v) := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    dsimp only
    rw [abs_of_nonpos (ht.2.trans hv)]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hd1 (x : ℝ) :
      HasDerivAt (fun t : ℝ => -(t ^ 4 / 4 - u * t ^ 3 / 3)) (-((x - u) * x ^ 2)) x := by
    convert ((((hasDerivAt_id' x).pow 4).div_const 4).sub
        ((((hasDerivAt_id' x).pow 3).const_mul u).div_const 3)).neg using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd1 x)
    ((show Continuous (fun t : ℝ => -((t - u) * t ^ 2)) by fun_prop).intervalIntegrable u v)]
  rw [integral_sub_right_mul_sq (-v) (-u)]
  ring

/-- Auxiliary integral of `|t|^3` on `[u, v]` when `0 ≤ u ≤ v`. -/
theorem integral_abs_cube_of_nonneg {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    (∫ t in u..v, |t| ^ 3) = (v ^ 4 - u ^ 4) / 4 := by
  have hcongr : EqOn (fun t : ℝ => |t| ^ 3) (fun t : ℝ => t ^ 3) (Set.uIcc u v) := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    dsimp only
    rw [abs_of_nonneg (hu.trans ht.1)]
  rw [intervalIntegral.integral_congr hcongr, integral_cube_interval]

/-- Auxiliary integral of `|t|^3` on `[u, v]` when `u ≤ v ≤ 0`. -/
theorem integral_abs_cube_of_nonpos {u v : ℝ} (huv : u ≤ v) (hv : v ≤ 0) :
    (∫ t in u..v, |t| ^ 3) = ((-u) ^ 4 - (-v) ^ 4) / 4 := by
  have hcongr : EqOn (fun t : ℝ => |t| ^ 3) (fun t : ℝ => (-t) ^ 3) (Set.uIcc u v) := by
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    dsimp only
    rw [abs_of_nonpos (ht.2.trans hv)]
  rw [intervalIntegral.integral_congr hcongr]
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -((-t) ^ 4 / 4)) ((-x) ^ 3) x := by
    convert ((((hasDerivAt_id' x).neg).pow 4).div_const 4).neg using 1
    dsimp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => (-t) ^ 3) by fun_prop).intervalIntegrable u v)]
  ring

/-- Sign-independent `J_2` kernel bound (`j:local:mom:gap-signs`, `C48`):
for **every** `u ≤ v` in `ℝ` (positive, negative, or zero-crossing),
`-3 * ∫_u^v (t - u) t |t| dt ≤ ∫_u^v |t|^3 dt`. -/
theorem neg_three_mul_gapKernel2_le {u v : ℝ} (huv : u ≤ v) :
    -3 * (∫ t in u..v, (t - u) * t * |t|) ≤ ∫ t in u..v, |t| ^ 3 := by
  by_cases hu : 0 ≤ u
  · -- Positive gap `0 ≤ u ≤ v`: `(t - u) t |t| ≥ 0` and `|t|^3 ≥ 0`.
    have hpos1 : 0 ≤ ∫ t in u..v, (t - u) * t * |t| := by
      apply intervalIntegral.integral_nonneg huv
      intro t ht
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr ht.1) (hu.trans ht.1)) (abs_nonneg t)
    have hpos2 : 0 ≤ ∫ t in u..v, |t| ^ 3 := by
      apply intervalIntegral.integral_nonneg huv
      intro t _
      positivity
    linarith
  · have hu' : u < 0 := not_le.mp hu
    by_cases hv : v ≤ 0
    · -- Negative gap `u ≤ v ≤ 0`: direct application of `C48` on `[-v, -u]`.
      rw [integral_gapKernel2_of_nonpos huv hv, integral_abs_cube_of_nonpos huv hv]
      have hc48 := certAtlasA4Gap3 (-v) (-u)
      rw [integral_cube_interval] at hc48
      have hnn : 0 ≤ (1 / 3) * (-v) ^ 3 * (-u - -v) := by
        have h1 : 0 ≤ -v := by linarith
        have h2 : 0 ≤ -u - -v := by linarith
        positivity
      linarith
    · -- Zero-crossing gap `u < 0 < v`: split both integrals at `0`.
      have hv' : 0 < v := not_le.mp hv
      have hi_k : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (t - u) * t * |t|) volume a b :=
        fun a b => (show Continuous (fun t : ℝ => (t - u) * t * |t|) by fun_prop).intervalIntegrable a b
      have hi_a : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => |t| ^ 3) volume a b :=
        fun a b => (show Continuous (fun t : ℝ => |t| ^ 3) by fun_prop).intervalIntegrable a b
      rw [← intervalIntegral.integral_add_adjacent_intervals (hi_k u 0) (hi_k 0 v),
        ← intervalIntegral.integral_add_adjacent_intervals (hi_a u 0) (hi_a 0 v)]
      have hpos_half : 0 ≤ ∫ t in (0 : ℝ)..v, (t - u) * t * |t| := by
        apply intervalIntegral.integral_nonneg hv'.le
        intro t ht
        have htu : 0 ≤ t - u := by linarith [ht.1]
        exact mul_nonneg (mul_nonneg htu ht.1) (abs_nonneg t)
      have hpos_abs : 0 ≤ ∫ t in (0 : ℝ)..v, |t| ^ 3 := by
        apply intervalIntegral.integral_nonneg hv'.le
        intro t _
        positivity
      rw [integral_gapKernel2_of_nonpos hu'.le le_rfl, integral_abs_cube_of_nonpos hu'.le le_rfl]
      have hc48 := certAtlasA4Gap3 0 (-u)
      rw [integral_cube_interval] at hc48
      norm_num at hc48
      linarith

/-! ## `C49`–`C50`: Negative-gap primitive `K_{R,r}(v)` and `Γ(6, 1) ≤ 5/2` -/

/-- Negative-gap primitive `K_{R,r}(v) = -v^4/4 + (R + r) v^3 / 3 - R r v^2 / 2 + r^3 (2 R - r) / 12`
(`sections/acquisition.tex`, line 408; `CERT-ATLAS-A4-GAMMA-INT`). -/
def negGapPrimitive (R r v : ℝ) : ℝ :=
  -v ^ 4 / 4 + (R + r) * v ^ 3 / 3 - R * r * v ^ 2 / 2 + r ^ 3 * (2 * R - r) / 12

/-- Grouped representation matching the JSON target of `CERT-ATLAS-A4-GAMMA-INT` and
splitting `K_{R,r}(v) / v^2` into a concave quadratic plus reciprocal term. -/
theorem negGapPrimitive_eq_grouped (R r v : ℝ) :
    negGapPrimitive R r v =
      v ^ 2 * (-(1 / 4) * v ^ 2 + (1 / 3) * (R + r) * v - (1 / 2) * R * r) +
        (1 / 12) * r ^ 3 * (2 * R - r) := by
  unfold negGapPrimitive
  ring

/-- `K_{R,r}(r) = 0`. -/
theorem negGapPrimitive_at_r (R r : ℝ) : negGapPrimitive R r r = 0 := by
  unfold negGapPrimitive
  ring

/-- Exact `v`-derivative `∂_v K_{R,r}(v) = (R - v) * v * (v - r)`. -/
theorem hasDerivAt_negGapPrimitive (R r v : ℝ) :
    HasDerivAt (negGapPrimitive R r) ((R - v) * v * (v - r)) v := by
  unfold negGapPrimitive
  convert ((((((hasDerivAt_id' v).pow 4).neg).div_const 4).add
      ((((hasDerivAt_id' v).pow 3).const_mul (R + r)).div_const 3)).sub
      ((((hasDerivAt_id' v).pow 2).const_mul (R * r)).div_const 2)).add_const
      (r ^ 3 * (2 * R - r) / 12) using 1
  ring

/-- **`C49` (`CERT-ATLAS-A4-GAMMA-INT`, anchor `j:local:mom:oldgap`):**
`∫_r^v (R - x) x (x - r) dx = v^2 (-v^2/4 + ((R+r)/3) v - R r / 2) + r^3 (2 R - r) / 12`. -/
theorem certAtlasA4GammaInt (R r v : ℝ) :
    (∫ x in r..v, (R - x) * x * (x - r)) =
      v ^ 2 * (-(1 / 4) * v ^ 2 + (1 / 3) * (R + r) * v - (1 / 2) * R * r) +
        (1 / 12) * r ^ 3 * (2 * R - r) := by
  rw [← negGapPrimitive_eq_grouped,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => hasDerivAt_negGapPrimitive R r x)
      ((show Continuous (fun x : ℝ => (R - x) * x * (x - r)) by fun_prop).intervalIntegrable r v),
    negGapPrimitive_at_r, sub_zero]

/-- Subinterval upper enclosure of `K_{R,r}(v) / v^2` via the clipped concave vertex
`v_c = min (max (2 (R + r) / 3) v_0) v_1` plus left-endpoint reciprocal
(`sections/acquisition.tex`, lines 414–415). -/
theorem negGapPrimitive_div_sq_le_subinterval {R r v₀ v₁ v : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hv₀ : 0 < v₀) (hv : v ∈ Set.Icc v₀ v₁) :
    let v_c := min (max (2 * (R + r) / 3) v₀) v₁
    negGapPrimitive R r v / v ^ 2 ≤
      (-(1 / 4) * v_c ^ 2 + (1 / 3) * (R + r) * v_c - (1 / 2) * R * r) +
        r ^ 3 * (2 * R - r) / (12 * v₀ ^ 2) := by
  intro v_c
  have hv_pos : 0 < v := lt_of_lt_of_le hv₀ hv.1
  have hv2_pos : 0 < v ^ 2 := sq_pos_of_pos hv_pos
  have hv₀2_pos : 0 < v₀ ^ 2 := sq_pos_of_pos hv₀
  have hsplit : negGapPrimitive R r v / v ^ 2 =
      (-(1 / 4) * v ^ 2 + (1 / 3) * (R + r) * v - (1 / 2) * R * r) +
        r ^ 3 * (2 * R - r) / (12 * v ^ 2) := by
    rw [negGapPrimitive_eq_grouped]
    field_simp [hv2_pos.ne']
  rw [hsplit]
  set v_star : ℝ := 2 * (R + r) / 3
  have hvc_def : v_c = min (max v_star v₀) v₁ := rfl
  have hquad :
      -(1 / 4) * v ^ 2 + (1 / 3) * (R + r) * v - (1 / 2) * R * r ≤
        -(1 / 4) * v_c ^ 2 + (1 / 3) * (R + r) * v_c - (1 / 2) * R * r := by
    have hid :
        (-(1 / 4) * v_c ^ 2 + (1 / 3) * (R + r) * v_c - (1 / 2) * R * r) -
          (-(1 / 4) * v ^ 2 + (1 / 3) * (R + r) * v - (1 / 2) * R * r) =
          (1 / 4) * ((v - v_star) ^ 2 - (v_c - v_star) ^ 2) := by
      dsimp [v_star]
      ring
    suffices hsq : (v_c - v_star) ^ 2 ≤ (v - v_star) ^ 2 by linarith
    have hv₀₁ : v₀ ≤ v₁ := hv.1.trans hv.2
    by_cases h1 : v_star < v₀
    · have hvc : v_c = v₀ := by
        rw [hvc_def, max_eq_right h1.le, min_eq_left hv₀₁]
      rw [hvc]
      nlinarith [hv.1]
    · have h1' : v₀ ≤ v_star := not_lt.mp h1
      by_cases h2 : v₁ < v_star
      · have hvc : v_c = v₁ := by
          rw [hvc_def, max_eq_left h1', min_eq_right h2.le]
        rw [hvc]
        nlinarith [hv.2]
      · have h2' : v_star ≤ v₁ := not_lt.mp h2
        have hvc : v_c = v_star := by
          rw [hvc_def, max_eq_left h1', min_eq_left h2']
        rw [hvc, sub_self]
        nlinarith [sq_nonneg (v - v_star)]
  have hrec : r ^ 3 * (2 * R - r) / (12 * v ^ 2) ≤ r ^ 3 * (2 * R - r) / (12 * v₀ ^ 2) := by
    have hnum_nn : 0 ≤ r ^ 3 * (2 * R - r) := by
      have h2R : 0 ≤ 2 * R - r := by linarith
      positivity
    have hv_sq_le : 12 * v₀ ^ 2 ≤ 12 * v ^ 2 := by nlinarith [hv.1, hv₀]
    exact div_le_div_of_nonneg_left hnum_nn (by positivity) hv_sq_le
  linarith

/-- Quartic polynomial `P(v) = 3 v^4 - 28 v^3 + 66 v^2 - 11` from `CERT-ATLAS-A4-GAMMA-5-2`
(`sections/acquisition.tex`, line 418). -/
def gammaFiveHalvesPoly (v : ℝ) : ℝ :=
  3 * v ^ 4 - 28 * v ^ 3 + 66 * v ^ 2 - 11

/-- Exact relation `12 * ((5/2) v^2 - K_{6,1}(v)) = P(v)` linking `C50` to `Γ(6, 1) ≤ 5/2`. -/
theorem gammaFiveHalvesPoly_eq_negGapPrimitive (v : ℝ) :
    12 * ((5 / 2) * v ^ 2 - negGapPrimitive 6 1 v) = gammaFiveHalvesPoly v := by
  unfold negGapPrimitive gammaFiveHalvesPoly
  ring

/-- Exact derivative `P'(v) = 12 v (v^2 - 7 v + 11)` (`sections/acquisition.tex`, line 418). -/
theorem hasDerivAt_gammaFiveHalvesPoly (v : ℝ) :
    HasDerivAt gammaFiveHalvesPoly (12 * v * (v ^ 2 - 7 * v + 11)) v := by
  unfold gammaFiveHalvesPoly
  convert (((((hasDerivAt_id' v).pow 4).const_mul 3).sub
      (((hasDerivAt_id' v).pow 3).const_mul 28)).add
      (((hasDerivAt_id' v).pow 2).const_mul 66)).sub_const 11 using 1
  ring

/-- At the interior local minimizer `v_* = (7 + √5)/2`, `P(v_*) = 165 - 35 v_* > 25/8`
(`sections/acquisition.tex`, lines 419–420). -/
theorem gammaFiveHalvesPoly_at_minimizer :
    let v_star := (7 + Real.sqrt 5) / 2
    gammaFiveHalvesPoly v_star = 165 - 35 * v_star ∧
      25 / 8 < gammaFiveHalvesPoly v_star := by
  dsimp only
  set s := Real.sqrt 5
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs_lt : s < 9 / 4 := by
    have h94 : (0 : ℝ) ≤ 9 / 4 := by norm_num
    rw [← Real.sqrt_sq h94]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hval : gammaFiveHalvesPoly ((7 + s) / 2) = 165 - 35 * ((7 + s) / 2) := by
    unfold gammaFiveHalvesPoly
    have hs3 : s ^ 3 = 5 * s := by
      calc s ^ 3 = s ^ 2 * s := by ring
        _ = 5 * s := by rw [hs2]
    have hs4 : s ^ 4 = 25 := by
      calc s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = 25 := by rw [hs2]; norm_num
    ring_nf
    rw [hs4, hs3, hs2]
    ring
  refine ⟨hval, ?_⟩
  rw [hval]
  linarith

/-- Exact rational Lukács sum-of-squares identity on `[1, ∞)` (`t = v - 1 ≥ 0`) showing
`P(v) - 25/8 > 0` for every `v ≥ 1`. -/
theorem gammaFiveHalvesPoly_lukacs_sos (v : ℝ) :
    let t := v - 1
    3 * (gammaFiveHalvesPoly v - 25 / 8) =
      (3 * t ^ 2 - (67 / 8) * t - 3433 / 384) ^ 2 +
        t * ((3 / 2) * t - 11 / 2) ^ 2 +
        (5 / 1536) * t + 103151 / 147456 := by
  dsimp only
  unfold gammaFiveHalvesPoly
  ring

/-- Global lower bound `25 / 8 < P(v)` for every real `v ≥ 1`. -/
theorem gammaFiveHalvesPoly_gt_25_div_8 {v : ℝ} (hv : 1 ≤ v) :
    25 / 8 < gammaFiveHalvesPoly v := by
  have hsos := gammaFiveHalvesPoly_lukacs_sos v
  dsimp only at hsos
  have ht : 0 ≤ v - 1 := sub_nonneg.mpr hv
  have hrhs : 0 < (3 * (v - 1) ^ 2 - (67 / 8) * (v - 1) - 3433 / 384) ^ 2 +
      (v - 1) * ((3 / 2) * (v - 1) - 11 / 2) ^ 2 +
      (5 / 1536) * (v - 1) + 103151 / 147456 := by
    positivity
  linarith

/-- **`C50` (`CERT-ATLAS-A4-GAMMA-5-2`, anchor `j:local:mom:oldgap`, redundant Sturm check):**
`3 v^4 - 28 v^3 + 66 v^2 - 11 > 0` for every `v ∈ [1, 6]`. -/
theorem certAtlasA4Gamma52_pos {v : ℝ} (hv : v ∈ Set.Icc (1 : ℝ) 6) :
    0 < gammaFiveHalvesPoly v :=
  lt_trans (by norm_num : (0 : ℝ) < 25 / 8) (gammaFiveHalvesPoly_gt_25_div_8 hv.1)

/-- Monotonicity of `K_{R,r}(v)` across `1 ≤ r ≤ R ≤ 6` for `v ∈ [r, R]`:
since `(R - x) x (x - r) ≤ (6 - x) x (x - 1)` on `[r, v]` and `(6 - x) x (x - 1) ≥ 0`
on `[1, r]`, `K_{R,r}(v) ≤ K_{6,1}(v)`. -/
theorem negGapPrimitive_le_six_one {R r v : ℝ}
    (hr1 : 1 ≤ r) (hR6 : R ≤ 6) (hv : v ∈ Set.Icc r R) :
    negGapPrimitive R r v ≤ negGapPrimitive 6 1 v := by
  have hf_int : ∀ a b R' r' : ℝ,
      IntervalIntegrable (fun x : ℝ => (R' - x) * x * (x - r')) volume a b :=
    fun a b R' r' =>
      (show Continuous (fun x : ℝ => (R' - x) * x * (x - r')) by fun_prop).intervalIntegrable a b
  have hRr : negGapPrimitive R r v = ∫ x in r..v, (R - x) * x * (x - r) := by
    rw [certAtlasA4GammaInt, ← negGapPrimitive_eq_grouped]
  have h61 : negGapPrimitive 6 1 v = ∫ x in (1 : ℝ)..v, (6 - x) * x * (x - 1) := by
    rw [certAtlasA4GammaInt, ← negGapPrimitive_eq_grouped]
  rw [hRr, h61, ← intervalIntegral.integral_add_adjacent_intervals (hf_int 1 r 6 1) (hf_int r v 6 1)]
  have hleft : 0 ≤ ∫ x in (1 : ℝ)..r, (6 - x) * x * (x - 1) := by
    apply intervalIntegral.integral_nonneg hr1
    intro x hx
    have h6x : 0 ≤ 6 - x := by linarith [hx.2, hv.1, hv.2, hR6]
    have hx0 : 0 ≤ x := by linarith [hx.1]
    have hx1 : 0 ≤ x - 1 := sub_nonneg.mpr hx.1
    exact mul_nonneg (mul_nonneg h6x hx0) hx1
  have hright : (∫ x in r..v, (R - x) * x * (x - r)) ≤
      ∫ x in r..v, (6 - x) * x * (x - 1) := by
    apply intervalIntegral.integral_mono_on hv.1 (hf_int r v R r) (hf_int r v 6 1)
    intro x hx
    have hRx : 0 ≤ R - x := by linarith [hx.2, hv.2]
    have h6R : R - x ≤ 6 - x := by linarith [hR6]
    have hx0 : 0 ≤ x := by linarith [hr1, hx.1]
    have hxr : 0 ≤ x - r := sub_nonneg.mpr hx.1
    have hxr1 : x - r ≤ x - 1 := by linarith [hr1]
    calc (R - x) * x * (x - r)
        ≤ (6 - x) * x * (x - r) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h6R hx0) hxr
      _ ≤ (6 - x) * x * (x - 1) :=
          mul_le_mul_of_nonneg_left hxr1 (mul_nonneg (hRx.trans h6R) hx0)
  linarith

/-- Universal bound `max(K_{R,r}(v) / v^2, 0) ≤ 5 / 2` across `1 ≤ r ≤ R ≤ 6` and
`v ∈ [r, R]` (`sections/acquisition.tex`, lines 415–422). -/
theorem max_negGapPrimitive_div_sq_le_five_halves {R r v : ℝ}
    (hr1 : 1 ≤ r) (hR6 : R ≤ 6) (hv : v ∈ Set.Icc r R) :
    max (negGapPrimitive R r v / v ^ 2) 0 ≤ 5 / 2 := by
  apply max_le _ (by norm_num)
  have hv1 : 1 ≤ v := hr1.trans hv.1
  have hv2_pos : 0 < v ^ 2 := by positivity
  rw [div_le_iff₀ hv2_pos]
  have hle := negGapPrimitive_le_six_one hr1 hR6 hv
  have hpoly := certAtlasA4Gamma52_pos (v := v) ⟨hv1, hv.2.trans hR6⟩
  rw [← gammaFiveHalvesPoly_eq_negGapPrimitive] at hpoly
  linarith

/-! ## `C51`–`C56`: Central-gap polynomials `P_1`, `P_2`, `G` and derivatives -/

/-- Central-gap polynomial `P_1(A, B) = B^3 / 3 + A * B^2 / 2 - A^3 / 6`
(`sections/acquisition.tex`, line 425). -/
def centralGapP1 (A B : ℝ) : ℝ :=
  B ^ 3 / 3 + A * B ^ 2 / 2 - A ^ 3 / 6

/-- Central-gap polynomial `P_2(A, B) = B^4 / 4 + A * B^3 / 3 - A^4 / 12`
(`sections/acquisition.tex`, line 425). -/
def centralGapP2 (A B : ℝ) : ℝ :=
  B ^ 4 / 4 + A * B ^ 3 / 3 - A ^ 4 / 12

/-- Combined central-gap polynomial `G(A, B; r) = r * P_1(A, B) - P_2(A, B)`
(`sections/acquisition.tex`, line 426). -/
def centralGapG (A B r : ℝ) : ℝ :=
  r * centralGapP1 A B - centralGapP2 A B

/-- Exact identification of `P_1(A, B)` with the gap integral `∫_{-A}^B (t + A) t dt`. -/
theorem integral_centralGapP1 (A B : ℝ) :
    (∫ t in (-A)..B, (t - (-A)) * t) = centralGapP1 A B := by
  rw [integral_sub_left_mul_self]
  unfold centralGapP1
  ring

/-- Exact identification of `P_2(A, B)` with `∫_{-A}^B (t + A) t |t| dt` when `0 ≤ A`, `0 ≤ B`. -/
theorem integral_centralGapP2 {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (∫ t in (-A)..B, (t - (-A)) * t * |t|) = centralGapP2 A B := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => (t - (-A)) * t * |t|) volume a b :=
    fun a b => (show Continuous (fun t : ℝ => (t - (-A)) * t * |t|) by fun_prop).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-A) 0) (hi 0 B)]
  rw [integral_gapKernel2_of_nonpos (by linarith) le_rfl, integral_sub_right_mul_sq]
  have hcongr : EqOn (fun t : ℝ => (t - (-A)) * t * |t|)
      (fun t : ℝ => t ^ 3 + A * t ^ 2) (Set.uIcc 0 B) := by
    intro t ht
    rw [Set.uIcc_of_le hB] at ht
    dsimp only
    rw [abs_of_nonneg ht.1]
    ring
  rw [intervalIntegral.integral_congr hcongr]
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ 4 / 4 + A * t ^ 3 / 3) (x ^ 3 + A * x ^ 2) x := by
    convert (((hasDerivAt_id' x).pow 4).div_const 4).add
        ((((hasDerivAt_id' x).pow 3).const_mul A).div_const 3) using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => t ^ 3 + A * t ^ 2) by fun_prop).intervalIntegrable 0 B)]
  unfold centralGapP2
  ring

/-- **`C51` (`CERT-ATLAS-A3-P1-DB`, anchor `j:local:entry201:central`):**
`∂_B P_1(A, B) = B * (A + B)`. -/
theorem certAtlasA3P1Db (A B : ℝ) :
    HasDerivAt (fun b : ℝ => centralGapP1 A b) (B * (A + B)) B := by
  unfold centralGapP1
  convert ((((hasDerivAt_id' B).pow 3).div_const 3).add
      ((((hasDerivAt_id' B).pow 2).const_mul A).div_const 2)).sub_const (A ^ 3 / 6) using 1
  ring

/-- `deriv` form of `C51`. -/
theorem deriv_centralGapP1_B (A B : ℝ) :
    deriv (fun b : ℝ => centralGapP1 A b) B = B * (A + B) :=
  (certAtlasA3P1Db A B).deriv

/-- **`C52` (`CERT-ATLAS-A3-P1-DA`, anchor `j:local:entry201:central`):**
`∂_A P_1(A, B) = (1 / 2) * (B^2 - A^2)`. -/
theorem certAtlasA3P1Da (A B : ℝ) :
    HasDerivAt (fun a : ℝ => centralGapP1 a B) ((1 / 2) * (B ^ 2 - A ^ 2)) A := by
  unfold centralGapP1
  convert (((hasDerivAt_const A (B ^ 3 / 3)).add
      (((hasDerivAt_id' A).mul_const (B ^ 2)).div_const 2)).sub
      (((hasDerivAt_id' A).pow 3).div_const 6)) using 1
  ring

/-- `deriv` form of `C52`. -/
theorem deriv_centralGapP1_A (A B : ℝ) :
    deriv (fun a : ℝ => centralGapP1 a B) A = (1 / 2) * (B ^ 2 - A ^ 2) :=
  (certAtlasA3P1Da A B).deriv

/-- Partial `B`-derivative `∂_B P_2(A, B) = B^2 * (A + B)`. -/
theorem hasDerivAt_centralGapP2_B (A B : ℝ) :
    HasDerivAt (fun b : ℝ => centralGapP2 A b) (B ^ 2 * (A + B)) B := by
  unfold centralGapP2
  convert ((((hasDerivAt_id' B).pow 4).div_const 4).add
      ((((hasDerivAt_id' B).pow 3).const_mul A).div_const 3)).sub_const (A ^ 4 / 12) using 1
  ring

/-- Partial `A`-derivative `∂_A P_2(A, B) = (B^3 - A^3) / 3`. -/
theorem hasDerivAt_centralGapP2_A (A B : ℝ) :
    HasDerivAt (fun a : ℝ => centralGapP2 a B) ((B ^ 3 - A ^ 3) / 3) A := by
  unfold centralGapP2
  convert (((hasDerivAt_const A (B ^ 4 / 4)).add
      (((hasDerivAt_id' A).mul_const (B ^ 3)).div_const 3)).sub
      (((hasDerivAt_id' A).pow 4).div_const 12)) using 1
  ring

/-- **`C53` (`CERT-ATLAS-A3-G-DB`, anchor `j:local:entry201:central`):**
`∂_B G(A, B; r) = B * (A + B) * (r - B)`. -/
theorem certAtlasA3GDb (A B r : ℝ) :
    HasDerivAt (fun b : ℝ => centralGapG A b r) (B * (A + B) * (r - B)) B := by
  unfold centralGapG
  convert ((certAtlasA3P1Db A B).const_mul r).sub (hasDerivAt_centralGapP2_B A B) using 1
  ring

/-- `deriv` form of `C53`. -/
theorem deriv_centralGapG_B (A B r : ℝ) :
    deriv (fun b : ℝ => centralGapG A b r) B = B * (A + B) * (r - B) :=
  (certAtlasA3GDb A B r).deriv

/-- **`C54` (`CERT-ATLAS-A3-G-AT-R`, anchor `j:local:entry201:central`):**
`G(A, r; r) = (1/12) r^4 + (1/6) r^3 A - (1/6) r A^3 + (1/12) A^4`. -/
theorem certAtlasA3GAtR (A r : ℝ) :
    centralGapG A r r =
      (1 / 12) * r ^ 4 + (1 / 6) * r ^ 3 * A - (1 / 6) * r * A ^ 3 + (1 / 12) * A ^ 4 := by
  unfold centralGapG centralGapP1 centralGapP2
  ring

/-- **`C55` (`CERT-ATLAS-A3-G-AT-R-DA`, anchor `j:local:entry201:central`):**
`∂_A (G(A, r; r)) = (1/6) * (r - A)^2 * (r + 2 A)`. -/
theorem certAtlasA3GAtRDa (A r : ℝ) :
    HasDerivAt (fun a : ℝ => centralGapG a r r)
      ((1 / 6) * (r - A) ^ 2 * (r + 2 * A)) A := by
  have heq : (fun a : ℝ => centralGapG a r r) =
      fun a : ℝ => (1 / 12) * r ^ 4 + (1 / 6) * r ^ 3 * a -
        (1 / 6) * r * a ^ 3 + (1 / 12) * a ^ 4 := by
    funext a
    exact certAtlasA3GAtR a r
  rw [heq]
  convert ((((hasDerivAt_const A ((1 / 12) * r ^ 4)).add
      ((hasDerivAt_id' A).const_mul ((1 / 6) * r ^ 3))).sub
      (((hasDerivAt_id' A).pow 3).const_mul ((1 / 6) * r))).add
      (((hasDerivAt_id' A).pow 4).const_mul (1 / 12))) using 1
  ring

/-- `deriv` form of `C55`. -/
theorem deriv_centralGapG_at_r_A (A r : ℝ) :
    deriv (fun a : ℝ => centralGapG a r r) A =
      (1 / 6) * (r - A) ^ 2 * (r + 2 * A) :=
  (certAtlasA3GAtRDa A r).deriv

/-- First `r`-derivative of `r ↦ G(A, r; r)`: `(1/3) r^3 + (1/2) r^2 A - (1/6) A^3`. -/
theorem hasDerivAt_centralGapG_at_r (A r : ℝ) :
    HasDerivAt (fun x : ℝ => centralGapG A x x)
      ((1 / 3) * r ^ 3 + (1 / 2) * r ^ 2 * A - (1 / 6) * A ^ 3) r := by
  have heq : (fun x : ℝ => centralGapG A x x) =
      fun x : ℝ => (1 / 12) * x ^ 4 + (1 / 6) * x ^ 3 * A -
        (1 / 6) * x * A ^ 3 + (1 / 12) * A ^ 4 := by
    funext x
    exact certAtlasA3GAtR A x
  rw [heq]
  convert ((((((hasDerivAt_id' r).pow 4).const_mul (1 / 12)).add
      ((((hasDerivAt_id' r).pow 3).const_mul (1 / 6)).mul_const A)).sub
      (((hasDerivAt_id' r).const_mul (1 / 6)).mul_const (A ^ 3))).add_const
      ((1 / 12) * A ^ 4)) using 1
  ring

/-- **`C56` (`CERT-ATLAS-A3-G-AT-R-DR2`, anchor `j:local:entry201:central`):**
`∂_r^2 (G(A, r; r)) = r^2 + r * A` (stated via `HasDerivAt` of `deriv`). -/
theorem certAtlasA3GAtRDr2 (A r : ℝ) :
    HasDerivAt (deriv (fun x : ℝ => centralGapG A x x)) (r ^ 2 + r * A) r := by
  have h1 : deriv (fun x : ℝ => centralGapG A x x) =
      fun x : ℝ => (1 / 3) * x ^ 3 + (1 / 2) * x ^ 2 * A - (1 / 6) * A ^ 3 := by
    funext x
    exact (hasDerivAt_centralGapG_at_r A x).deriv
  rw [h1]
  convert (((((hasDerivAt_id' r).pow 3).const_mul (1 / 3)).add
      ((((hasDerivAt_id' r).pow 2).const_mul (1 / 2)).mul_const A)).sub_const
      ((1 / 6) * A ^ 3)) using 1
  ring

/-- Iterated `deriv^[2]` form of `C56`. -/
theorem deriv2_centralGapG_at_r (A r : ℝ) :
    (deriv^[2] (fun x : ℝ => centralGapG A x x)) r = r ^ 2 + r * A := by
  simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using
    (certAtlasA3GAtRDr2 A r).deriv

/-! ## Rectangle extrema of `P_1`, `P_2`, and `G` (`sections/acquisition.tex`, lines 431–438) -/

/-- `P_1(A, B)` is nondecreasing in `B ≥ 0` when `0 ≤ A`. -/
theorem centralGapP1_mono_B {A B₁ B₂ : ℝ} (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    centralGapP1 A B₁ ≤ centralGapP1 A B₂ := by
  have hid : centralGapP1 A B₂ - centralGapP1 A B₁ =
      (B₂ - B₁) * ((B₂ ^ 2 + B₂ * B₁ + B₁ ^ 2) / 3 + A * (B₂ + B₁) / 2) := by
    unfold centralGapP1
    ring
  have hB₂ : 0 ≤ B₂ := hB₁.trans hB
  have hsub : 0 ≤ B₂ - B₁ := sub_nonneg.mpr hB
  have hfac : 0 ≤ (B₂ ^ 2 + B₂ * B₁ + B₁ ^ 2) / 3 + A * (B₂ + B₁) / 2 := by positivity
  nlinarith

/-- `P_2(A, B)` is nondecreasing in `B ≥ 0` when `0 ≤ A`. -/
theorem centralGapP2_mono_B {A B₁ B₂ : ℝ} (hA : 0 ≤ A) (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    centralGapP2 A B₁ ≤ centralGapP2 A B₂ := by
  have hid : centralGapP2 A B₂ - centralGapP2 A B₁ =
      (B₂ - B₁) * ((B₂ + B₁) * (B₂ ^ 2 + B₁ ^ 2) / 4 +
        A * (B₂ ^ 2 + B₂ * B₁ + B₁ ^ 2) / 3) := by
    unfold centralGapP2
    ring
  have hB₂ : 0 ≤ B₂ := hB₁.trans hB
  have hsub : 0 ≤ B₂ - B₁ := sub_nonneg.mpr hB
  have hfac : 0 ≤ (B₂ + B₁) * (B₂ ^ 2 + B₁ ^ 2) / 4 +
      A * (B₂ ^ 2 + B₂ * B₁ + B₁ ^ 2) / 3 := by positivity
  nlinarith

/-- On `[A_l, A_u] × [B_l, B_u]` (`0 ≤ A_l`, `0 ≤ B_l`), `P_1` attains its minimum at `B_l`
and one of the `A`-endpoints (`sections/acquisition.tex`, line 432). -/
theorem centralGapP1_ge_rect_min {A_l A_u B_l B_u A B : ℝ}
    (hAl : 0 ≤ A_l) (hBl : 0 ≤ B_l)
    (hA : A ∈ Set.Icc A_l A_u) (hB : B ∈ Set.Icc B_l B_u) :
    min (centralGapP1 A_l B_l) (centralGapP1 A_u B_l) ≤ centralGapP1 A B := by
  have hA0 : 0 ≤ A := hAl.trans hA.1
  have hstepB : centralGapP1 A B_l ≤ centralGapP1 A B :=
    centralGapP1_mono_B hA0 hBl hB.1
  by_cases hEq : A_l = A_u
  · have hAEq : A = A_l := le_antisymm (hA.2.trans_eq hEq.symm) hA.1
    rw [← hEq, min_self]
    simpa only [hAEq] using hstepB
  · have hlt : A_l < A_u := lt_of_le_of_ne (hA.1.trans hA.2) hEq
    set t : ℝ := (A - A_l) / (A_u - A_l)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hA.1) (sub_pos.mpr hlt).le
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hA.2 A_l)
      linarith
    have hA_conv : A = (1 - t) * A_l + t * A_u := by
      dsimp [t]
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have hconc : (1 - t) * centralGapP1 A_l B_l + t * centralGapP1 A_u B_l ≤
        centralGapP1 A B_l := by
      have hid : centralGapP1 ((1 - t) * A_l + t * A_u) B_l -
          ((1 - t) * centralGapP1 A_l B_l + t * centralGapP1 A_u B_l) =
          t * (1 - t) * (A_u - A_l) ^ 2 *
            (((1 - t) * A_l + t * A_u + A_l + A_u) / 6) := by
        unfold centralGapP1
        ring
      rw [hA_conv]
      have hAu0 : 0 ≤ A_u := hAl.trans hlt.le
      have hrhs : 0 ≤ t * (1 - t) * (A_u - A_l) ^ 2 *
          (((1 - t) * A_l + t * A_u + A_l + A_u) / 6) := by positivity
      linarith
    have hmin : min (centralGapP1 A_l B_l) (centralGapP1 A_u B_l) ≤
        (1 - t) * centralGapP1 A_l B_l + t * centralGapP1 A_u B_l := by
      have hm1 := min_le_left (centralGapP1 A_l B_l) (centralGapP1 A_u B_l)
      have hm2 := min_le_right (centralGapP1 A_l B_l) (centralGapP1 A_u B_l)
      nlinarith
    exact (hmin.trans hconc).trans hstepB

/-- On `[A_l, A_u] × [B_l, B_u]` (`0 ≤ A_l`, `0 ≤ B_l`), `P_2` attains its minimum at `B_l`
and one of the `A`-endpoints (`sections/acquisition.tex`, line 432). -/
theorem centralGapP2_ge_rect_min {A_l A_u B_l B_u A B : ℝ}
    (hAl : 0 ≤ A_l) (hBl : 0 ≤ B_l)
    (hA : A ∈ Set.Icc A_l A_u) (hB : B ∈ Set.Icc B_l B_u) :
    min (centralGapP2 A_l B_l) (centralGapP2 A_u B_l) ≤ centralGapP2 A B := by
  have hA0 : 0 ≤ A := hAl.trans hA.1
  have hstepB : centralGapP2 A B_l ≤ centralGapP2 A B :=
    centralGapP2_mono_B hA0 hBl hB.1
  by_cases hEq : A_l = A_u
  · have hAEq : A = A_l := le_antisymm (hA.2.trans_eq hEq.symm) hA.1
    rw [← hEq, min_self]
    simpa only [hAEq] using hstepB
  · have hlt : A_l < A_u := lt_of_le_of_ne (hA.1.trans hA.2) hEq
    set t : ℝ := (A - A_l) / (A_u - A_l)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hA.1) (sub_pos.mpr hlt).le
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hA.2 A_l)
      linarith
    have hA_conv : A = (1 - t) * A_l + t * A_u := by
      dsimp [t]
      field_simp [(sub_pos.mpr hlt).ne']
      ring
    have hconc : (1 - t) * centralGapP2 A_l B_l + t * centralGapP2 A_u B_l ≤
        centralGapP2 A B_l := by
      have hconv4 : ConvexOn ℝ (Set.Ici 0) (fun x : ℝ => x ^ 4) :=
        convexOn_pow 4
      have hAu0 : 0 ≤ A_u := hAl.trans hlt.le
      have hpow := hconv4.2 hAl hAu0 ht1 ht0 (by ring)
      simp only [smul_eq_mul] at hpow
      have hlin : (1 - t) * centralGapP2 A_l B_l + t * centralGapP2 A_u B_l -
          centralGapP2 ((1 - t) * A_l + t * A_u) B_l =
          (((1 - t) * A_l + t * A_u) ^ 4 - ((1 - t) * A_l ^ 4 + t * A_u ^ 4)) / 12 := by
        unfold centralGapP2
        ring
      rw [hA_conv]
      linarith
    have hmin : min (centralGapP2 A_l B_l) (centralGapP2 A_u B_l) ≤
        (1 - t) * centralGapP2 A_l B_l + t * centralGapP2 A_u B_l := by
      have hm1 := min_le_left (centralGapP2 A_l B_l) (centralGapP2 A_u B_l)
      have hm2 := min_le_right (centralGapP2 A_l B_l) (centralGapP2 A_u B_l)
      nlinarith
    exact (hmin.trans hconc).trans hstepB

/-- Global upper bound `P_1(A, B) ≤ P_1(B, B) = (2/3) B^3` for `0 ≤ A`, `0 ≤ B`. -/
theorem centralGapP1_le_diag {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    centralGapP1 A B ≤ centralGapP1 B B := by
  have hid : centralGapP1 B B - centralGapP1 A B =
      (B - A) ^ 2 * (2 * B + A) / 6 := by
    unfold centralGapP1
    ring
  have hnn : 0 ≤ (B - A) ^ 2 * (2 * B + A) / 6 := by positivity
  linarith

/-- On `[A_l, A_u] × [B_l, B_u]` (`0 ≤ A_l`, `0 ≤ B_l`), `P_1` attains its maximum at `B_u`
and `A` clipped to `B_u` (`sections/acquisition.tex`, lines 432–433). -/
theorem centralGapP1_le_clipped_max {A_l A_u B_l B_u A B : ℝ}
    (hAl : 0 ≤ A_l) (hBl : 0 ≤ B_l)
    (hA : A ∈ Set.Icc A_l A_u) (hB : B ∈ Set.Icc B_l B_u) :
    centralGapP1 A B ≤ centralGapP1 (min (max B_u A_l) A_u) B_u := by
  have hA0 : 0 ≤ A := hAl.trans hA.1
  have hB0 : 0 ≤ B := hBl.trans hB.1
  have hBu0 : 0 ≤ B_u := hB0.trans hB.2
  have hAlu : A_l ≤ A_u := hA.1.trans hA.2
  have hstepB : centralGapP1 A B ≤ centralGapP1 A B_u :=
    centralGapP1_mono_B hA0 hB0 hB.2
  by_cases h1 : B_u < A_l
  · have hclip : min (max B_u A_l) A_u = A_l := by
      rw [max_eq_right h1.le, min_eq_left hAlu]
    rw [hclip]
    have hid : centralGapP1 A_l B_u - centralGapP1 A B_u =
        (A - A_l) * ((A ^ 2 + A * A_l + A_l ^ 2) - 3 * B_u ^ 2) / 6 := by
      unfold centralGapP1
      ring
    have hsq : 3 * B_u ^ 2 ≤ A ^ 2 + A * A_l + A_l ^ 2 := by nlinarith [h1, hA.1, hBu0]
    have hnn : 0 ≤ (A - A_l) * ((A ^ 2 + A * A_l + A_l ^ 2) - 3 * B_u ^ 2) / 6 :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hA.1) (sub_nonneg.mpr hsq)) (by norm_num)
    linarith
  · have h1' : A_l ≤ B_u := not_lt.mp h1
    by_cases h2 : A_u < B_u
    · have hclip : min (max B_u A_l) A_u = A_u := by
        rw [max_eq_left h1', min_eq_right h2.le]
      rw [hclip]
      have hid : centralGapP1 A_u B_u - centralGapP1 A B_u =
          (A_u - A) * (3 * B_u ^ 2 - (A_u ^ 2 + A_u * A + A ^ 2)) / 6 := by
        unfold centralGapP1
        ring
      have hsq : A_u ^ 2 + A_u * A + A ^ 2 ≤ 3 * B_u ^ 2 := by nlinarith [h2, hA.2, hA0]
      have hnn : 0 ≤ (A_u - A) * (3 * B_u ^ 2 - (A_u ^ 2 + A_u * A + A ^ 2)) / 6 :=
        div_nonneg (mul_nonneg (sub_nonneg.mpr hA.2) (sub_nonneg.mpr hsq)) (by norm_num)
      linarith
    · have h2' : B_u ≤ A_u := not_lt.mp h2
      have hclip : min (max B_u A_l) A_u = B_u := by
        rw [max_eq_left h1', min_eq_left h2']
      rw [hclip]
      exact hstepB.trans (centralGapP1_le_diag hA0 hBu0)

/-- Exact sum-of-nonnegative-terms factorization of `12 * (G(A, r; r) - G(A, B; r))`. -/
theorem centralGapG_sub_at_r_factor (A B r : ℝ) :
    12 * (centralGapG A r r - centralGapG A B r) =
      (r - B) ^ 2 * ((r + B) ^ 2 + 2 * B ^ 2 + 2 * A * (r + 2 * B)) := by
  unfold centralGapG centralGapP1 centralGapP2
  ring

/-- For `0 ≤ A`, `0 ≤ B`, `0 ≤ r`, `G(A, B; r) ≤ G(A, r; r)`. -/
theorem centralGapG_le_diag {A B r : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 ≤ r) :
    centralGapG A B r ≤ centralGapG A r r := by
  have hfac := centralGapG_sub_at_r_factor A B r
  have hnn : 0 ≤ (r - B) ^ 2 * ((r + B) ^ 2 + 2 * B ^ 2 + 2 * A * (r + 2 * B)) := by
    positivity
  linarith

/-- For `0 ≤ A ≤ A_u`, `0 ≤ B`, `0 ≤ r`, `G(A, B; r) ≤ G(A_u, r; r)`
(`sections/acquisition.tex`, line 435, via `C55`). -/
theorem centralGapG_le_at_r {A A_u B r : ℝ}
    (hA0 : 0 ≤ A) (hAu : A ≤ A_u) (hB0 : 0 ≤ B) (hr0 : 0 ≤ r) :
    centralGapG A B r ≤ centralGapG A_u r r := by
  refine (centralGapG_le_diag hA0 hB0 hr0).trans ?_
  have hftc : centralGapG A_u r r - centralGapG A r r =
      ∫ a in A..A_u, (1 / 6) * (r - a) ^ 2 * (r + 2 * a) := by
    symm
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun a _ => certAtlasA3GAtRDa a r)
      ((show Continuous (fun a : ℝ => (1 / 6) * (r - a) ^ 2 * (r + 2 * a)) by fun_prop).intervalIntegrable A A_u)
  have hnn : 0 ≤ ∫ a in A..A_u, (1 / 6) * (r - a) ^ 2 * (r + 2 * a) := by
    apply intervalIntegral.integral_nonneg hAu
    intro a ha
    have ha0 : 0 ≤ a := hA0.trans ha.1
    have hr2a : 0 ≤ r + 2 * a := by linarith
    positivity
  linarith

/-- Convexity of `r ↦ G(A_u, r; r)` on `[0, ∞)` when `0 ≤ A_u`
(`sections/acquisition.tex`, line 435; `C54` and `C56`). -/
theorem convexOn_centralGapG_at_r {A_u : ℝ} (hAu : 0 ≤ A_u) :
    ConvexOn ℝ (Set.Ici 0) (fun r : ℝ => centralGapG A_u r r) := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  have h4 := (convexOn_pow 4).2 hx hy ha hb hab
  have h3 := (convexOn_pow 3).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h4 h3 ⊢
  rw [certAtlasA3GAtR A_u (a * x + b * y), certAtlasA3GAtR A_u x, certAtlasA3GAtR A_u y]
  have h3' : A_u * (a * x + b * y) ^ 3 ≤ A_u * (a * x ^ 3 + b * y ^ 3) :=
    mul_le_mul_of_nonneg_left h3 hAu
  have hconst : (1 / 12) * A_u ^ 4 = (a + b) * ((1 / 12) * A_u ^ 4) := by
    rw [hab, one_mul]
  linarith

/-! ## Degree-`(4, 4)` tensor Bernstein coefficients and Lemma `j:local:entry201:central` -/

/-- Degree-`4` univariate Bernstein coefficients of `(L + (U - L) * t)^k` for `k = 0..4`. -/
def monomialBernstein4 (k : ℕ) (L U : ℝ) (i : Fin 5) : ℝ :=
  match k, i.val with
  | 0, _ => 1
  | 1, 0 => L
  | 1, 1 => (3 * L + U) / 4
  | 1, 2 => (L + U) / 2
  | 1, 3 => (L + 3 * U) / 4
  | 1, _ => U
  | 2, 0 => L ^ 2
  | 2, 1 => (L ^ 2 + L * U) / 2
  | 2, 2 => (L ^ 2 + 4 * L * U + U ^ 2) / 6
  | 2, 3 => (L * U + U ^ 2) / 2
  | 2, _ => U ^ 2
  | 3, 0 => L ^ 3
  | 3, 1 => (L ^ 3 + 3 * L ^ 2 * U) / 4
  | 3, 2 => (L ^ 2 * U + L * U ^ 2) / 2
  | 3, 3 => (3 * L * U ^ 2 + U ^ 3) / 4
  | 3, _ => U ^ 3
  | 4, 0 => L ^ 4
  | 4, 1 => L ^ 3 * U
  | 4, 2 => L ^ 2 * U ^ 2
  | 4, 3 => L * U ^ 3
  | 4, _ => U ^ 4
  | _, _ => 0

/-- Exact degree-`4` Bernstein expansion of `1`. -/
theorem bernsteinExpansion_monomial4_zero (L U t : ℝ) :
    bernsteinExpansion 4 (monomialBernstein4 0 L U) t = 1 := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  simp [bernsteinExpansion, Fin.sum_univ_five, monomialBernstein4, bernsteinBasis, hc42]
  ring

/-- Exact degree-`4` Bernstein expansion of `L + (U - L) * t`. -/
theorem bernsteinExpansion_monomial4_one (L U t : ℝ) :
    bernsteinExpansion 4 (monomialBernstein4 1 L U) t = L + (U - L) * t := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  simp [bernsteinExpansion, Fin.sum_univ_five, monomialBernstein4, bernsteinBasis, hc42]
  ring

/-- Exact degree-`4` Bernstein expansion of `(L + (U - L) * t)^2`. -/
theorem bernsteinExpansion_monomial4_two (L U t : ℝ) :
    bernsteinExpansion 4 (monomialBernstein4 2 L U) t = (L + (U - L) * t) ^ 2 := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  simp [bernsteinExpansion, Fin.sum_univ_five, monomialBernstein4, bernsteinBasis, hc42]
  ring

/-- Exact degree-`4` Bernstein expansion of `(L + (U - L) * t)^3`. -/
theorem bernsteinExpansion_monomial4_three (L U t : ℝ) :
    bernsteinExpansion 4 (monomialBernstein4 3 L U) t = (L + (U - L) * t) ^ 3 := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  simp [bernsteinExpansion, Fin.sum_univ_five, monomialBernstein4, bernsteinBasis, hc42]
  ring

/-- Exact degree-`4` Bernstein expansion of `(L + (U - L) * t)^4`. -/
theorem bernsteinExpansion_monomial4_four (L U t : ℝ) :
    bernsteinExpansion 4 (monomialBernstein4 4 L U) t = (L + (U - L) * t) ^ 4 := by
  have hc42 : Nat.choose 4 2 = 6 := by decide
  simp [bernsteinExpansion, Fin.sum_univ_five, monomialBernstein4, bernsteinBasis, hc42]
  ring

/-- Separable product rule for `bernsteinExpansion2D`. -/
theorem bernsteinExpansion2D_mul (d₁ d₂ : ℕ)
    (f : Fin (d₁ + 1) → ℝ) (g : Fin (d₂ + 1) → ℝ) (x y : ℝ) :
    bernsteinExpansion2D d₁ d₂ (fun i j => f i * g j) x y =
      bernsteinExpansion d₁ f x * bernsteinExpansion d₂ g y := by
  unfold bernsteinExpansion2D bernsteinExpansion bernsteinBasis2D
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact degree-`(4, 4)` tensor Bernstein coefficients of
`P_1(A_l + (A_u - A_l) x, B_l + (B_u - B_l) y)` on `[0, 1]^2`. -/
def p1BernsteinCoeffs (A_l A_u B_l B_u : ℝ) (i j : Fin 5) : ℝ :=
  (1 / 3) * (monomialBernstein4 0 A_l A_u i * monomialBernstein4 3 B_l B_u j) +
    (1 / 2) * (monomialBernstein4 1 A_l A_u i * monomialBernstein4 2 B_l B_u j) -
    (1 / 6) * (monomialBernstein4 3 A_l A_u i * monomialBernstein4 0 B_l B_u j)

/-- Exact degree-`(4, 4)` tensor Bernstein coefficients of
`P_2(A_l + (A_u - A_l) x, B_l + (B_u - B_l) y)` on `[0, 1]^2`. -/
def p2BernsteinCoeffs (A_l A_u B_l B_u : ℝ) (i j : Fin 5) : ℝ :=
  (1 / 4) * (monomialBernstein4 0 A_l A_u i * monomialBernstein4 4 B_l B_u j) +
    (1 / 3) * (monomialBernstein4 1 A_l A_u i * monomialBernstein4 3 B_l B_u j) -
    (1 / 12) * (monomialBernstein4 4 A_l A_u i * monomialBernstein4 0 B_l B_u j)

/-- Exact degree-`(4, 4)` tensor Bernstein coefficients `b_{ij}(ρ)` of
`G(A_l + (A_u - A_l) x, B_l + (B_u - B_l) y; ρ)` on `[0, 1]^2`
(`Lemma j:local:entry201:central`, `sections/acquisition.tex`, lines 445–447). -/
def centralBernsteinCoeffs (A_l A_u B_l B_u ρ : ℝ) (i j : Fin 5) : ℝ :=
  ρ * p1BernsteinCoeffs A_l A_u B_l B_u i j - p2BernsteinCoeffs A_l A_u B_l B_u i j

/-- Exact bivariate Bernstein identity for `P_1` on `[A_l, A_u] × [B_l, B_u]`. -/
theorem centralGapP1_eq_bernsteinExpansion2D (A_l A_u B_l B_u x y : ℝ) :
    centralGapP1 (A_l + (A_u - A_l) * x) (B_l + (B_u - B_l) * y) =
      bernsteinExpansion2D 4 4 (p1BernsteinCoeffs A_l A_u B_l B_u) x y := by
  have hlin : bernsteinExpansion2D 4 4 (p1BernsteinCoeffs A_l A_u B_l B_u) x y =
      (1 / 3) * bernsteinExpansion2D 4 4
          (fun i j => monomialBernstein4 0 A_l A_u i * monomialBernstein4 3 B_l B_u j) x y +
        (1 / 2) * bernsteinExpansion2D 4 4
          (fun i j => monomialBernstein4 1 A_l A_u i * monomialBernstein4 2 B_l B_u j) x y -
        (1 / 6) * bernsteinExpansion2D 4 4
          (fun i j => monomialBernstein4 3 A_l A_u i * monomialBernstein4 0 B_l B_u j) x y := by
    unfold bernsteinExpansion2D p1BernsteinCoeffs
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hlin, bernsteinExpansion2D_mul, bernsteinExpansion2D_mul, bernsteinExpansion2D_mul,
    bernsteinExpansion_monomial4_zero, bernsteinExpansion_monomial4_one,
    bernsteinExpansion_monomial4_two, bernsteinExpansion_monomial4_three,
    bernsteinExpansion_monomial4_three, bernsteinExpansion_monomial4_zero]
  unfold centralGapP1
  ring

/-- Exact bivariate Bernstein identity for `P_2` on `[A_l, A_u] × [B_l, B_u]`. -/
theorem centralGapP2_eq_bernsteinExpansion2D (A_l A_u B_l B_u x y : ℝ) :
    centralGapP2 (A_l + (A_u - A_l) * x) (B_l + (B_u - B_l) * y) =
      bernsteinExpansion2D 4 4 (p2BernsteinCoeffs A_l A_u B_l B_u) x y := by
  have hlin : bernsteinExpansion2D 4 4 (p2BernsteinCoeffs A_l A_u B_l B_u) x y =
      (1 / 4) * bernsteinExpansion2D 4 4
          (fun i j => monomialBernstein4 0 A_l A_u i * monomialBernstein4 4 B_l B_u j) x y +
        (1 / 3) * bernsteinExpansion2D 4 4
          (fun i j => monomialBernstein4 1 A_l A_u i * monomialBernstein4 3 B_l B_u j) x y -
        (1 / 12) * bernsteinExpansion2D 4 4
          (fun i j => monomialBernstein4 4 A_l A_u i * monomialBernstein4 0 B_l B_u j) x y := by
    unfold bernsteinExpansion2D p2BernsteinCoeffs
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hlin, bernsteinExpansion2D_mul, bernsteinExpansion2D_mul, bernsteinExpansion2D_mul,
    bernsteinExpansion_monomial4_zero, bernsteinExpansion_monomial4_one,
    bernsteinExpansion_monomial4_three, bernsteinExpansion_monomial4_four,
    bernsteinExpansion_monomial4_four, bernsteinExpansion_monomial4_zero]
  unfold centralGapP2
  ring

/-- Exact degree-`(4, 4)` tensor Bernstein expansion of
`G(A_l + (A_u - A_l) x, B_l + (B_u - B_l) y; ρ)` on `[0, 1]^2`
(`Lemma j:local:entry201:central`). -/
theorem centralGapG_eq_bernsteinExpansion2D (A_l A_u B_l B_u ρ x y : ℝ) :
    centralGapG (A_l + (A_u - A_l) * x) (B_l + (B_u - B_l) * y) ρ =
      bernsteinExpansion2D 4 4 (centralBernsteinCoeffs A_l A_u B_l B_u ρ) x y := by
  unfold centralGapG
  rw [centralGapP1_eq_bernsteinExpansion2D, centralGapP2_eq_bernsteinExpansion2D]
  unfold bernsteinExpansion2D centralBernsteinCoeffs
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Cell-wide central-rectangle convex envelope
`𝒢(ρ) = max_{0 ≤ i, j ≤ 4} max(m_l b_{ij}(ρ), m_u b_{ij}(ρ))`
(`Lemma j:local:entry201:central`, `sections/acquisition.tex`, line 447). -/
def centralEnvelopeG (A_l A_u B_l B_u m_l m_u ρ : ℝ) : ℝ :=
  (Finset.univ : Finset (Fin 5 × Fin 5)).sup' Finset.univ_nonempty fun ij =>
    max (m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)
      (m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)

/-- Helper: every point `x ∈ [a, b]` (including degenerate `a = b`) has a coordinate `t ∈ [0, 1]`
such that `x = a + (b - a) * t`. -/
private theorem exists_unit_coord_of_mem_Icc {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ t ∈ Set.Icc (0 : ℝ) 1, x = a + (b - a) * t := by
  by_cases hEq : a = b
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hxa : x = a := le_antisymm (hx.2.trans_eq hEq.symm) hx.1
    simp [hxa]
  · have hab : a < b := lt_of_le_of_ne (hx.1.trans hx.2) hEq
    exact ⟨(x - a) / (b - a), affineUnitCoord_mem_Icc hab hx,
      (affineFromUnit_coord hab).symm⟩

/-- **Algebraic core of Lemma `j:local:entry201:central` (`Complete central rectangle`):**
for `A ∈ [A_l, A_u]`, `B ∈ [B_l, B_u]`, and `m ∈ [m_l, m_u]` (allowing degenerate
zero-width intervals), `m * G(A, B; ρ) ≤ 𝒢(ρ)`. -/
theorem centralGapG_mul_le_centralEnvelopeG {A_l A_u B_l B_u m_l m_u A B m : ℝ}
    (hA : A ∈ Set.Icc A_l A_u) (hB : B ∈ Set.Icc B_l B_u) (hm : m ∈ Set.Icc m_l m_u)
    (ρ : ℝ) :
    m * centralGapG A B ρ ≤ centralEnvelopeG A_l A_u B_l B_u m_l m_u ρ := by
  obtain ⟨x, hx, rfl⟩ := exists_unit_coord_of_mem_Icc hA
  obtain ⟨y, hy, rfl⟩ := exists_unit_coord_of_mem_Icc hB
  rw [centralGapG_eq_bernsteinExpansion2D]
  set E : ℝ := centralEnvelopeG A_l A_u B_l B_u m_l m_u ρ
  have hterm : ∀ (i j : Fin 5),
      m * centralBernsteinCoeffs A_l A_u B_l B_u ρ i j ≤ E := by
    intro i j
    set bij := centralBernsteinCoeffs A_l A_u B_l B_u ρ i j
    have hsign : m * bij ≤ max (m_l * bij) (m_u * bij) := by
      by_cases hb : 0 ≤ bij
      · exact (mul_le_mul_of_nonneg_right hm.2 hb).trans (le_max_right _ _)
      · exact (mul_le_mul_of_nonpos_right hm.1 (not_le.mp hb).le).trans (le_max_left _ _)
    exact hsign.trans (Finset.le_sup'
      (fun ij : Fin 5 × Fin 5 => max (m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)
        (m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2))
      (Finset.mem_univ (i, j)))
  have hexp : m * bernsteinExpansion2D 4 4 (centralBernsteinCoeffs A_l A_u B_l B_u ρ) x y =
      ∑ i : Fin 5, ∑ j : Fin 5,
        (m * centralBernsteinCoeffs A_l A_u B_l B_u ρ i j) * bernsteinBasis2D 4 4 i j x y := by
    unfold bernsteinExpansion2D
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hexp]
  calc
    (∑ i : Fin 5, ∑ j : Fin 5,
        (m * centralBernsteinCoeffs A_l A_u B_l B_u ρ i j) * bernsteinBasis2D 4 4 i j x y) ≤
      ∑ i : Fin 5, ∑ j : Fin 5, E * bernsteinBasis2D 4 4 i j x y := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (hterm i j) (bernsteinBasis2D_nonneg 4 4 i j hx hy)
    _ = E := by
        simp_rw [← Finset.mul_sum, sum_bernsteinBasis2D, mul_one]

/-- Helper: every affine function `x ↦ c * x + d` is `ConvexOn ℝ Set.univ`. -/
private theorem convexOn_univ_affine (c d : ℝ) :
    ConvexOn ℝ Set.univ (fun x : ℝ => c * x + d) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul]
  have hid : c * (a * x + b * y) + d = a * (c * x + d) + b * (c * y + d) := by
    calc c * (a * x + b * y) + d
        = c * (a * x + b * y) + (a + b) * d := by rw [hab, one_mul]
      _ = a * (c * x + d) + b * (c * y + d) := by ring
  exact hid.le

/-- **Convexity part of Lemma `j:local:entry201:central`:**
for any parameters `A_l, A_u, B_l, B_u, m_l, m_u`, `ρ ↦ 𝒢(ρ)` is convex on all of `ℝ`
as a nonempty finite maximum of affine functions of `ρ`. -/
theorem convexOn_centralEnvelopeG (A_l A_u B_l B_u m_l m_u : ℝ) :
    ConvexOn ℝ Set.univ (fun ρ : ℝ => centralEnvelopeG A_l A_u B_l B_u m_l m_u ρ) := by
  have hpair : ∀ ij : Fin 5 × Fin 5,
      ConvexOn ℝ Set.univ (fun ρ : ℝ =>
        max (m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)
          (m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)) := by
    intro ij
    have h1 : ConvexOn ℝ Set.univ
        (fun ρ : ℝ => m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2) := by
      have heq : (fun ρ : ℝ => m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2) =
          fun ρ : ℝ => (m_l * p1BernsteinCoeffs A_l A_u B_l B_u ij.1 ij.2) * ρ +
            (-(m_l * p2BernsteinCoeffs A_l A_u B_l B_u ij.1 ij.2)) := by
        funext ρ
        unfold centralBernsteinCoeffs
        ring
      rw [heq]
      exact convexOn_univ_affine _ _
    have h2 : ConvexOn ℝ Set.univ
        (fun ρ : ℝ => m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2) := by
      have heq : (fun ρ : ℝ => m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2) =
          fun ρ : ℝ => (m_u * p1BernsteinCoeffs A_l A_u B_l B_u ij.1 ij.2) * ρ +
            (-(m_u * p2BernsteinCoeffs A_l A_u B_l B_u ij.1 ij.2)) := by
        funext ρ
        unfold centralBernsteinCoeffs
        ring
      rw [heq]
      exact convexOn_univ_affine _ _
    exact h1.sup h2
  have hind : ∀ (s : Finset (Fin 5 × Fin 5)) (hs : s.Nonempty),
      ConvexOn ℝ Set.univ (fun ρ : ℝ =>
        s.sup' hs fun ij =>
          max (m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)
            (m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)) := by
    intro s hs
    induction hs using Finset.Nonempty.cons_induction with
    | singleton a =>
      simpa only [Finset.sup'_singleton] using hpair a
    | cons a s hnotmem hne ih =>
      have heq : (fun ρ : ℝ => (Finset.cons a s hnotmem).sup' (Finset.cons_nonempty hnotmem)
          fun ij => max (m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)
            (m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)) =
          fun ρ : ℝ => max
            (max (m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ a.1 a.2)
              (m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ a.1 a.2))
            (s.sup' hne fun ij =>
              max (m_l * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)
                (m_u * centralBernsteinCoeffs A_l A_u B_l B_u ρ ij.1 ij.2)) := by
        funext ρ
        exact Finset.sup'_cons hne _
      rw [heq]
      exact (hpair a).sup ih
  exact hind Finset.univ Finset.univ_nonempty

end BerryEsseen
