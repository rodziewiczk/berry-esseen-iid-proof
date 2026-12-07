module

public import BerryEsseen.Analysis.ClosedHalfLineMajorant
public import BerryEsseen.Analysis.GaussianTailBounds
public import BerryEsseen.Analysis.PrawitzSmoothing
public import BerryEsseen.Analysis.TaylorRemainderBounds
public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Four-Summand Compensated Quadrature Kernel and `$C^2$` Threshold-Join Enclosures

Formalizes the analytic components of the four-summand midpoint quadrature reserve `Q_H`
and threshold-join reserve `E_H` in Section `j:finite:n4physical`
(`main.tex`, lines 2620–2689), together with Lemma `j:cert:bernstein`(iii) (`main.tex`, line 910):

1. **Smooth partial-fraction kernel `prawitzScaledS` (`S(t) = t R(t)`, lines 2634–2648):**
   - `prawitzScaledS t = 1 / π - (2 / π) * (A(t) + M(t) * G(t))` with `A(t) = t^2 / (1 + t)`,
     `M(t) = t^2 (1 - t)`, and `G(t) = ∑'_{n : ℕ} 1 / ((n + 2)^2 - t^2)`.
   - Exact identification `t * prawitzCotReal t = prawitzScaledS t` for all `t ∈ (0, 1)`, proved
     from `cosecant_sq_series` (`ClosedHalfLineMajorant`) and `cotSurplus_bounds_on_Ioc_one`.
   - Quantitative telescoping bounds on `[0, 1]`:
     `(|A'|, |A''|, |M|, |M'|, |M''|) ≤ (3/4, 2, 1/6, 1, 4)` and
     `(G, |G'|, |G''|) ≤ (3/4, 10/27, 106/135)`, yielding
     `0 ≤ S(t) ≤ 1 / 3`, `S(t) ≤ (1 - t) / 2`, `|S'(t)| < 2`, and `|S''(t)| < 5`.
   - Subinterval second-derivative kernel majorants (`main.tex`, lines 2682–2684):
     `t^2 * ‖prawitzKernelK2 t‖ ≤ min (t^2 (1 - t) + t / 3) (t^2 (1 - t) + t (1 - t) / 2)`
     on `(0, 1)`.
2. **Deterministic compensated integrand `n4CompensatedElem` (`f_d(t)`, lines 2637–2664):**
   - `f_d(t) = (1 - t) cos(6 t d) + S(t) (6 d sinc(6 t d))`.
   - Via `sinc u = ∫_0^1 cos(s u) ds` and Fubini on `[a, b] × [0, 1]`, proves the sharp
     single-panel midpoint quadrature error bound:
     `|(∫ t in a..b, f_d(t)) - (b - a) f_d((a + b) / 2)| ≤ (b - a)^3 * (42 |d| + 108 d^2 + 24 |d|^3) / 24`.
   - Proves the arithmetic majorant `(42 √5 + 108 * 5 + 24 √(5 * 54)) / 12 < 687 / 8`
     (`main.tex`, lines 2632, 2662).
3. **`$C^2$` chord enclosure (`Lemma j:cert:bernstein(iii)`, line 910) and `|Φ''| < 1 / 4`
   (line 2674):**
   - `c2_le_linear_interp_add` and `c2_le_max_endpoints_add`.
   - `abs_gaussianDensityD1_lt_quarter : |gaussianDensityD1 x| < 1 / 4` for all `x : ℝ`,
     and `(4 / 5 : ℝ) < gaussianCDF (25 / 16)` (`main.tex`, line 2731).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology Real

namespace BerryEsseen

/-! ## 1. Partial-Fraction Components `A(t)`, `M(t)`, `G(t)` and `S(t) = t R(t)` -/

/-- Rational pole term `A(t) = t^2 / (1 + t)` (`main.tex`, line 2641). -/
def prawitzPoleA (t : ℝ) : ℝ := t ^ 2 / (1 + t)

/-- Cubic factor `M(t) = t^2 (1 - t)` (`main.tex`, line 2641). -/
def prawitzCubicM (t : ℝ) : ℝ := t ^ 2 * (1 - t)

/-- Tail partial-fraction series `G(t) = ∑_{m ≥ 2} 1 / (m^2 - t^2)` (`main.tex`, line 2641). -/
def prawitzTailG (t : ℝ) : ℝ :=
  ∑' n : ℕ, 1 / (((n : ℝ) + 2) ^ 2 - t ^ 2)

/-- First derivative series `G'(t) = ∑_{m ≥ 2} 2 t / (m^2 - t^2)^2`. -/
def prawitzTailG1 (t : ℝ) : ℝ :=
  ∑' n : ℕ, 2 * t / (((n : ℝ) + 2) ^ 2 - t ^ 2) ^ 2

/-- Second derivative series `G''(t) = ∑_{m ≥ 2} 2 (m^2 + 3 t^2) / (m^2 - t^2)^3`. -/
def prawitzTailG2 (t : ℝ) : ℝ :=
  ∑' n : ℕ, 2 * (((n : ℝ) + 2) ^ 2 + 3 * t ^ 2) / (((n : ℝ) + 2) ^ 2 - t ^ 2) ^ 3

/-- Smooth compensated cotangent factor `S(t) = 1 / π - (2 / π) (A(t) + M(t) G(t))`
extending `t * prawitzCotReal t` smoothly to `[0, 1]` (`main.tex`, line 2640). -/
def prawitzScaledS (t : ℝ) : ℝ :=
  1 / Real.pi - (2 / Real.pi) * (prawitzPoleA t + prawitzCubicM t * prawitzTailG t)

/-- First derivative `S'(t)` on `(-3/2, 3/2)`. -/
def prawitzScaledS1 (t : ℝ) : ℝ :=
  -(2 / Real.pi) *
    ((1 - 1 / (1 + t) ^ 2) + (2 * t - 3 * t ^ 2) * prawitzTailG t +
      prawitzCubicM t * prawitzTailG1 t)

/-- Second derivative `S''(t)` on `(-3/2, 3/2)`. -/
def prawitzScaledS2 (t : ℝ) : ℝ :=
  -(2 / Real.pi) *
    (2 / (1 + t) ^ 3 + (2 - 6 * t) * prawitzTailG t +
      2 * (2 * t - 3 * t ^ 2) * prawitzTailG1 t + prawitzCubicM t * prawitzTailG2 t)

private theorem hasSum_inv_nat_add_one_mul_add_two :
    HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k => by positivity)]
  have htel : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
        1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
      push_cast; field_simp [h1.ne', h2.ne']; ring
  simp_rw [htel]
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hinv

private theorem tsum_inv_nat_add_one_mul_add_two :
    (∑' k : ℕ, 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) = 1 :=
  hasSum_inv_nat_add_one_mul_add_two.tsum_eq

private theorem summable_inv_nat_add_one_mul_add_two :
    Summable (fun k : ℕ => 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
  hasSum_inv_nat_add_one_mul_add_two.summable

private theorem summable_inv_nat_add_two_sq :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    summable_inv_nat_add_one_mul_add_two
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_left zero_le_one h1 h2

private theorem summable_inv_nat_add_one_mul_add_three :
    Summable (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) := by
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    summable_inv_nat_add_one_mul_add_two
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : (0 : ℝ) < ((n : ℝ) + 1) * ((n : ℝ) + 2) := by positivity
  have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 3) := by nlinarith
  exact div_le_div_of_nonneg_left zero_le_one h1 h2

private theorem tsum_inv_nat_add_one_mul_add_three :
    (∑' n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) = 3 / 4 := by
  have hhas : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) (3 / 4) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
    have htel : ∀ N : ℕ,
        (∑ n ∈ Finset.range N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3))) =
          (1 / 2 : ℝ) * (1 + 1 / 2 - 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2)) := by
      intro N
      induction N with
      | zero => norm_num
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have h1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
        have h2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
        have h3 : (0 : ℝ) < (N : ℝ) + 3 := by positivity
        push_cast
        field_simp [h1.ne', h2.ne', h3.ne']
        ring
    simp_rw [htel]
    have h1 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N : ℝ) + 2)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hlim := (((tendsto_const_nhds (x := (1 + 1 / 2 : ℝ))).sub h1).sub h2).const_mul
      (1 / 2 : ℝ)
    convert hlim using 2
    norm_num
  exact hhas.tsum_eq

private theorem den_Ioo_three_halves_ge (n : ℕ) {t : ℝ} (ht : t ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    (7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 - t ^ 2 := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht2 : t ^ 2 ≤ 9 / 4 := by nlinarith [ht.1, ht.2]
  have hn2 : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  nlinarith

private theorem hasDerivAt_prawitzTailG_on {t : ℝ} (ht : t ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    HasDerivAt prawitzTailG (prawitzTailG1 t) t := by
  let g (n : ℕ) (y : ℝ) : ℝ := 1 / (((n : ℝ) + 2) ^ 2 - y ^ 2)
  let g' (n : ℕ) (y : ℝ) : ℝ := 2 * y / (((n : ℝ) + 2) ^ 2 - y ^ 2) ^ 2
  let u (n : ℕ) : ℝ := (768 / 49 : ℝ) * (1 / ((n : ℝ) + 2) ^ 2)
  have hu : Summable u := summable_inv_nat_add_two_sq.mul_left _
  have hg0 : Summable (fun n => g n 0) := by
    simpa [g] using summable_inv_nat_add_two_sq
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n y hy => by
      have hden_pos : 0 < ((n : ℝ) + 2) ^ 2 - y ^ 2 :=
        lt_of_lt_of_le (by positivity) (den_Ioo_three_halves_ge n hy)
      have hsub : HasDerivAt (fun z : ℝ => ((n : ℝ) + 2) ^ 2 - z ^ 2) (-(2 * y)) y := by
        convert (hasDerivAt_pow 2 y).const_sub (((n : ℝ) + 2) ^ 2) using 1
        simp
      convert (hasDerivAt_const y (1 : ℝ)).div hsub hden_pos.ne' using 1
      dsimp [g']; ring)
    (fun n y hy => by
      dsimp [g', u]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hden_ge := den_Ioo_three_halves_ge n hy
      have hm_pos : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
      have hden_pos : 0 < ((n : ℝ) + 2) ^ 2 - y ^ 2 :=
        lt_of_lt_of_le (by positivity) hden_ge
      have hy_abs : |y| ≤ 3 / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2.le⟩
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (sq_pos_of_pos hden_pos)]
      have hsq_ge : ((7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2) ^ 2 ≤ (((n : ℝ) + 2) ^ 2 - y ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_ge 2
      have hnum_le : 2 * |y| ≤ 3 * ((n : ℝ) + 2) ^ 2 := by nlinarith
      calc
        2 * |y| / (((n : ℝ) + 2) ^ 2 - y ^ 2) ^ 2
          ≤ (3 * ((n : ℝ) + 2) ^ 2) / (((7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2) ^ 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hsq_ge
        _ = 768 / 49 * (1 / ((n : ℝ) + 2) ^ 2) := by field_simp [hm_pos.ne']; ring)
    (by norm_num : (0 : ℝ) ∈ Ioo (-3 / 2) (3 / 2)) hg0 ht

private theorem hasDerivAt_prawitzTailG1_on {t : ℝ} (ht : t ∈ Ioo (-3 / 2 : ℝ) (3 / 2)) :
    HasDerivAt prawitzTailG1 (prawitzTailG2 t) t := by
  let g (n : ℕ) (y : ℝ) : ℝ := 2 * y / (((n : ℝ) + 2) ^ 2 - y ^ 2) ^ 2
  let g' (n : ℕ) (y : ℝ) : ℝ :=
    2 * (((n : ℝ) + 2) ^ 2 + 3 * y ^ 2) / (((n : ℝ) + 2) ^ 2 - y ^ 2) ^ 3
  let u (n : ℕ) : ℝ := (22528 / 343 : ℝ) * (1 / ((n : ℝ) + 2) ^ 2)
  have hu : Summable u := summable_inv_nat_add_two_sq.mul_left _
  have hg0 : Summable (fun n => g n 0) := by simp [g]
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g') hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n y hy => by
      have hden_pos : 0 < ((n : ℝ) + 2) ^ 2 - y ^ 2 :=
        lt_of_lt_of_le (by positivity) (den_Ioo_three_halves_ge n hy)
      have hnum : HasDerivAt (fun z : ℝ => 2 * z) 2 y := by
        simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      have hsub : HasDerivAt (fun z : ℝ => ((n : ℝ) + 2) ^ 2 - z ^ 2) (-(2 * y)) y := by
        convert (hasDerivAt_pow 2 y).const_sub (((n : ℝ) + 2) ^ 2) using 1
        simp
      have hsq : HasDerivAt (fun z : ℝ => (((n : ℝ) + 2) ^ 2 - z ^ 2) ^ 2)
          (2 * (((n : ℝ) + 2) ^ 2 - y ^ 2) * (-(2 * y))) y := by
        convert hsub.pow 2 using 1
        simp
      convert hnum.div hsq (sq_pos_of_pos hden_pos).ne' using 1
      dsimp [g']
      field_simp [hden_pos.ne']
      ring)
    (fun n y hy => by
      dsimp [g', u]
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hden_ge := den_Ioo_three_halves_ge n hy
      have hm_pos : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
      have hden_pos : 0 < ((n : ℝ) + 2) ^ 2 - y ^ 2 :=
        lt_of_lt_of_le (by positivity) hden_ge
      have hy2 : y ^ 2 ≤ (9 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2 := by
        have : y ^ 2 ≤ 9 / 4 := by nlinarith [hy.1, hy.2]
        have : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
        nlinarith
      have hnum_le : 2 * (((n : ℝ) + 2) ^ 2 + 3 * y ^ 2) ≤
          (11 / 2 : ℝ) * (((n : ℝ) + 2) ^ 2) ^ 2 := by
        have : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
        nlinarith
      have hcube_ge : ((7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2) ^ 3 ≤ (((n : ℝ) + 2) ^ 2 - y ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hden_ge 3
      rw [abs_div, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      calc
        2 * (((n : ℝ) + 2) ^ 2 + 3 * y ^ 2) / (((n : ℝ) + 2) ^ 2 - y ^ 2) ^ 3
          ≤ ((11 / 2 : ℝ) * (((n : ℝ) + 2) ^ 2) ^ 2) /
              (((7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2) ^ 3) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hcube_ge
        _ = 22528 / 343 * (1 / ((n : ℝ) + 2) ^ 2) := by field_simp [hm_pos.ne']; ring)
    (by norm_num : (0 : ℝ) ∈ Ioo (-3 / 2) (3 / 2)) hg0 ht

/-- Quantitative bounds on `G(t)`, `G'(t)`, and `G''(t)` for `t ∈ [0, 1]`
(`main.tex`, line 2645). -/
theorem prawitzTailG_bounds_on_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ prawitzTailG t ∧ prawitzTailG t ≤ 3 / 4 ∧
      0 ≤ prawitzTailG1 t ∧ prawitzTailG1 t ≤ 10 / 27 ∧
      0 ≤ prawitzTailG2 t ∧ prawitzTailG2 t ≤ 106 / 135 := by
  rcases ht with ⟨ht0, ht1⟩
  have ht_open : t ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
  have ht2 : t ^ 2 ≤ 1 := by nlinarith
  have hden_pos_n : ∀ n : ℕ, 0 < ((n : ℝ) + 2) ^ 2 - t ^ 2 := fun n =>
    lt_of_lt_of_le (by positivity) (den_Ioo_three_halves_ge n ht_open)
  have hsumm0 : Summable (fun n : ℕ => 1 / (((n : ℝ) + 2) ^ 2 - t ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) summable_inv_nat_add_one_mul_add_three
    · have := hden_pos_n n; positivity
    · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h1 : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by positivity
      have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 2) ^ 2 - t ^ 2 := by nlinarith
      exact div_le_div_of_nonneg_left zero_le_one h1 h2
  have hG_nn : 0 ≤ prawitzTailG t :=
    tsum_nonneg fun n => by have := hden_pos_n n; positivity
  have hG_le : prawitzTailG t ≤ 3 / 4 := by
    unfold prawitzTailG
    calc
      (∑' n : ℕ, 1 / (((n : ℝ) + 2) ^ 2 - t ^ 2))
        ≤ ∑' n : ℕ, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) :=
          Summable.tsum_le_tsum (fun n => by
            have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            have h1 : 0 < ((n : ℝ) + 1) * ((n : ℝ) + 3) := by positivity
            have h2 : ((n : ℝ) + 1) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 2) ^ 2 - t ^ 2 := by nlinarith
            exact div_le_div_of_nonneg_left zero_le_one h1 h2)
            hsumm0 summable_inv_nat_add_one_mul_add_three
      _ = 3 / 4 := tsum_inv_nat_add_one_mul_add_three
  have hsumm1 : Summable (fun n : ℕ => 2 * t / (((n : ℝ) + 2) ^ 2 - t ^ 2) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (summable_inv_nat_add_two_sq.mul_left (768 / 49 : ℝ))
    · have := hden_pos_n n; positivity
    · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hden_ge := den_Ioo_three_halves_ge n ht_open
      have hm_pos : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
      have hsq_ge : ((7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2) ^ 2 ≤ (((n : ℝ) + 2) ^ 2 - t ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hden_ge 2
      have hnum_le : 2 * t ≤ 3 * ((n : ℝ) + 2) ^ 2 := by nlinarith
      calc
        2 * t / (((n : ℝ) + 2) ^ 2 - t ^ 2) ^ 2
          ≤ (3 * ((n : ℝ) + 2) ^ 2) / (((7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2) ^ 2) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hsq_ge
        _ = 768 / 49 * (1 / ((n : ℝ) + 2) ^ 2) := by field_simp [hm_pos.ne']; ring
  have hG1_nn : 0 ≤ prawitzTailG1 t :=
    tsum_nonneg fun n => by have := hden_pos_n n; positivity
  have hG1_le : prawitzTailG1 t ≤ 10 / 27 := by
    unfold prawitzTailG1
    rw [Summable.tsum_eq_zero_add hsumm1]
    have h0_le : 2 * t / (((0 : ℕ) + 2 : ℝ) ^ 2 - t ^ 2) ^ 2 ≤ 2 / 9 := by
      have hden : (3 : ℝ) ≤ ((0 : ℕ) + 2 : ℝ) ^ 2 - t ^ 2 := by norm_num; linarith
      have hsq : (9 : ℝ) ≤ (((0 : ℕ) + 2 : ℝ) ^ 2 - t ^ 2) ^ 2 := by nlinarith
      exact div_le_div₀ (by norm_num) (by linarith) (by norm_num) hsq
    have htail_le :
        (∑' k : ℕ, 2 * t / ((((k + 1 : ℕ) : ℝ) + 2) ^ 2 - t ^ 2) ^ 2) ≤ 1 / 9 := by
      calc
        (∑' k : ℕ, 2 * t / ((((k + 1 : ℕ) : ℝ) + 2) ^ 2 - t ^ 2) ^ 2)
          ≤ ∑' k : ℕ, (1 / 9 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
            refine Summable.tsum_le_tsum (fun k => ?_)
              (hsumm1.comp_injective Nat.succ_injective)
              (summable_inv_nat_add_one_mul_add_two.mul_left (1 / 9 : ℝ))
            push_cast
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have h18 : 18 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
                (((k : ℝ) + 1 + 2) ^ 2 - t ^ 2) ^ 2 := by
              have hbase : ((k : ℝ) + 2) * ((k : ℝ) + 4) ≤ ((k : ℝ) + 1 + 2) ^ 2 - t ^ 2 := by
                nlinarith
              have hsq : (((k : ℝ) + 2) * ((k : ℝ) + 4)) ^ 2 ≤
                  (((k : ℝ) + 1 + 2) ^ 2 - t ^ 2) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hbase 2
              have hpoly : 18 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
                  (((k : ℝ) + 2) * ((k : ℝ) + 4)) ^ 2 := by
                nlinarith [sq_nonneg ((k : ℝ) ^ 2)]
              exact hpoly.trans hsq
            have hk_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
            calc
              2 * t / (((k : ℝ) + 1 + 2) ^ 2 - t ^ 2) ^ 2
                ≤ 2 / (18 * (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
                  div_le_div₀ (by norm_num) (by linarith) (by positivity) h18
              _ = (1 / 9 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
                  field_simp [hk_pos.ne']; ring
        _ = (1 / 9 : ℝ) * 1 := by rw [tsum_mul_left, tsum_inv_nat_add_one_mul_add_two]
        _ = 1 / 9 := by ring
    linarith
  have hsumm2 : Summable
      (fun n : ℕ => 2 * (((n : ℝ) + 2) ^ 2 + 3 * t ^ 2) / (((n : ℝ) + 2) ^ 2 - t ^ 2) ^ 3) := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (summable_inv_nat_add_two_sq.mul_left (22528 / 343 : ℝ))
    · have := hden_pos_n n; positivity
    · have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hden_ge := den_Ioo_three_halves_ge n ht_open
      have hm_pos : 0 < ((n : ℝ) + 2) ^ 2 := by positivity
      have hnum_le : 2 * (((n : ℝ) + 2) ^ 2 + 3 * t ^ 2) ≤
          (11 / 2 : ℝ) * (((n : ℝ) + 2) ^ 2) ^ 2 := by
        have : (4 : ℝ) ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
        nlinarith
      have hcube_ge : ((7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2) ^ 3 ≤ (((n : ℝ) + 2) ^ 2 - t ^ 2) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hden_ge 3
      calc
        2 * (((n : ℝ) + 2) ^ 2 + 3 * t ^ 2) / (((n : ℝ) + 2) ^ 2 - t ^ 2) ^ 3
          ≤ ((11 / 2 : ℝ) * (((n : ℝ) + 2) ^ 2) ^ 2) /
              (((7 / 16 : ℝ) * ((n : ℝ) + 2) ^ 2) ^ 3) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hcube_ge
        _ = 22528 / 343 * (1 / ((n : ℝ) + 2) ^ 2) := by field_simp [hm_pos.ne']; ring
  have hG2_nn : 0 ≤ prawitzTailG2 t :=
    tsum_nonneg fun n => by have := hden_pos_n n; positivity
  have hG2_le : prawitzTailG2 t ≤ 106 / 135 := by
    unfold prawitzTailG2
    rw [Summable.tsum_eq_zero_add hsumm2]
    have h0_le :
        2 * (((0 : ℕ) + 2 : ℝ) ^ 2 + 3 * t ^ 2) / (((0 : ℕ) + 2 : ℝ) ^ 2 - t ^ 2) ^ 3 ≤
          14 / 27 := by
      have hden : (3 : ℝ) ≤ ((0 : ℕ) + 2 : ℝ) ^ 2 - t ^ 2 := by norm_num; linarith
      have hcube : (27 : ℝ) ≤ (((0 : ℕ) + 2 : ℝ) ^ 2 - t ^ 2) ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hden 3)
      have hnum : 2 * (((0 : ℕ) + 2 : ℝ) ^ 2 + 3 * t ^ 2) ≤ 14 := by norm_num; linarith
      exact div_le_div₀ (by norm_num) hnum (by norm_num) hcube
    have htail_le :
        (∑' k : ℕ,
          2 * ((((k + 1 : ℕ) : ℝ) + 2) ^ 2 + 3 * t ^ 2) /
            ((((k + 1 : ℕ) : ℝ) + 2) ^ 2 - t ^ 2) ^ 3) ≤ 2 / 15 := by
      calc
        (∑' k : ℕ,
          2 * ((((k + 1 : ℕ) : ℝ) + 2) ^ 2 + 3 * t ^ 2) /
            ((((k + 1 : ℕ) : ℝ) + 2) ^ 2 - t ^ 2) ^ 3)
          ≤ ∑' k : ℕ, (2 / 15 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
            refine Summable.tsum_le_tsum (fun k => ?_)
              (hsumm2.comp_injective Nat.succ_injective)
              (summable_inv_nat_add_one_mul_add_two.mul_left (2 / 15 : ℝ))
            push_cast
            let m : ℝ := (k : ℝ) + 3
            have hm_eq : (k : ℝ) + 1 + 2 = m := by dsimp [m]; ring
            rw [hm_eq]
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            have hbase : m ^ 2 - 1 ≤ m ^ 2 - t ^ 2 := by linarith
            have hcube : (m ^ 2 - 1) ^ 3 ≤ (m ^ 2 - t ^ 2) ^ 3 :=
              pow_le_pow_left₀ (by dsimp [m]; nlinarith) hbase 3
            have hnum : 2 * (m ^ 2 + 3 * t ^ 2) ≤ 2 * (m ^ 2 + 3) := by linarith
            have hpoly : 15 * (m ^ 2 + 3) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤ (m ^ 2 - 1) ^ 3 := by
              dsimp [m]
              have hid : (((k : ℝ) + 3) ^ 2 - 1) ^ 3 -
                  15 * (((k : ℝ) + 3) ^ 2 + 3) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) =
                  (k : ℝ) ^ 6 + 18 * (k : ℝ) ^ 5 + 117 * (k : ℝ) ^ 4 + 369 * (k : ℝ) ^ 3 +
                    576 * (k : ℝ) ^ 2 + 432 * (k : ℝ) + 152 := by ring
              have hp : 0 ≤ (k : ℝ) ^ 6 + 18 * (k : ℝ) ^ 5 + 117 * (k : ℝ) ^ 4 +
                  369 * (k : ℝ) ^ 3 + 576 * (k : ℝ) ^ 2 + 432 * (k : ℝ) + 152 := by positivity
              linarith
            have hpos1 : 0 < 15 * (m ^ 2 + 3) * (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
              dsimp [m]; positivity
            have hpos2 : 0 < m ^ 2 + 3 := by dsimp [m]; positivity
            calc
              2 * (m ^ 2 + 3 * t ^ 2) / (m ^ 2 - t ^ 2) ^ 3
                ≤ 2 * (m ^ 2 + 3) / (15 * (m ^ 2 + 3) * (((k : ℝ) + 1) * ((k : ℝ) + 2))) :=
                  div_le_div₀ (by positivity) hnum hpos1 (hpoly.trans hcube)
              _ = (2 / 15 : ℝ) * (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
                  field_simp [hpos2.ne']
        _ = (2 / 15 : ℝ) * 1 := by rw [tsum_mul_left, tsum_inv_nat_add_one_mul_add_two]
        _ = 2 / 15 := by ring
    linarith
  exact ⟨hG_nn, hG_le, hG1_nn, hG1_le, hG2_nn, hG2_le⟩

/-- Derivatives and uniform bounds of `S(t) = prawitzScaledS t` on `[0, 1]`
(`main.tex`, lines 2648, 2684):
`HasDerivAt S S'`, `HasDerivAt S' S''`, `0 ≤ S(t) ≤ 1 / 3`, `S(t) ≤ (1 - t) / 2`,
`|S'(t)| < 2`, and `|S''(t)| < 5`. -/
theorem prawitzScaledS_deriv_and_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt prawitzScaledS (prawitzScaledS1 t) t ∧
      HasDerivAt prawitzScaledS1 (prawitzScaledS2 t) t ∧
      0 ≤ prawitzScaledS t ∧
      prawitzScaledS t ≤ 1 / 3 ∧
      prawitzScaledS t ≤ (1 - t) / 2 ∧
      |prawitzScaledS1 t| < 2 ∧
      |prawitzScaledS2 t| < 5 := by
  rcases ht with ⟨ht0, ht1⟩
  have ht_open : t ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith, by linarith⟩
  have h1t_pos : 0 < 1 + t := by linarith
  obtain ⟨hG0, hG_le, hG1_0, hG1_le, hG2_0, hG2_le⟩ := prawitzTailG_bounds_on_Icc ⟨ht0, ht1⟩
  have hdA : HasDerivAt prawitzPoleA (1 - 1 / (1 + t) ^ 2) t := by
    unfold prawitzPoleA
    have hnum : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    convert hnum.div hden h1t_pos.ne' using 1
    field_simp [h1t_pos.ne']
    ring
  have hdA1 : HasDerivAt (fun x : ℝ => 1 - 1 / (1 + x) ^ 2) (2 / (1 + t) ^ 3) t := by
    have hden : HasDerivAt (fun x : ℝ => (1 + x) ^ 2) (2 * (1 + t)) t := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add (1 : ℝ)
      convert h1.pow 2 using 1
      simp
    have hinv := (hasDerivAt_const t (1 : ℝ)).div hden (sq_pos_of_pos h1t_pos).ne'
    convert (hasDerivAt_const t (1 : ℝ)).sub hinv using 1
    field_simp [h1t_pos.ne']
    ring
  have hdM : HasDerivAt prawitzCubicM (2 * t - 3 * t ^ 2) t := by
    have heq : prawitzCubicM = fun x : ℝ => x ^ 2 - x ^ 3 := by
      funext x; unfold prawitzCubicM; ring
    rw [heq]
    convert (hasDerivAt_pow 2 t).sub (hasDerivAt_pow 3 t) using 1
    simp
  have hdM1 : HasDerivAt (fun x : ℝ => 2 * x - 3 * x ^ 2) (2 - 6 * t) t := by
    have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (6 * t) t := by
      convert (hasDerivAt_pow 2 t).const_mul (3 : ℝ) using 1
      simp; ring
    exact h1.sub h2
  have hdG := hasDerivAt_prawitzTailG_on ht_open
  have hdG1 := hasDerivAt_prawitzTailG1_on ht_open
  have hdS : HasDerivAt prawitzScaledS (prawitzScaledS1 t) t := by
    unfold prawitzScaledS prawitzScaledS1
    exact ((hasDerivAt_const t (1 / Real.pi)).fun_sub
      ((hdA.fun_add (hdM.mul hdG)).const_mul (2 / Real.pi))).congr_deriv (by ring)
  have hdS1 : HasDerivAt prawitzScaledS1 (prawitzScaledS2 t) t := by
    unfold prawitzScaledS1 prawitzScaledS2
    exact (((hdA1.fun_add (hdM1.mul hdG)).fun_add (hdM.mul hdG1)).const_mul
      (-(2 / Real.pi))).congr_deriv (by ring)
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_pos : 0 < Real.pi := by positivity
  have hfacS : Real.pi * prawitzScaledS t =
      (1 - t) * ((1 + 2 * t) / (1 + t) - 2 * t ^ 2 * prawitzTailG t) := by
    unfold prawitzScaledS prawitzPoleA prawitzCubicM
    field_simp [hpi_pos.ne', h1t_pos.ne']
    ring
  have hS_nn : 0 ≤ prawitzScaledS t := by
    have hinner : 0 ≤ (1 + 2 * t) / (1 + t) - 2 * t ^ 2 * prawitzTailG t := by
      have hGt2 : 2 * t ^ 2 * prawitzTailG t ≤ (3 / 2 : ℝ) * t ^ 2 := by
        nlinarith [sq_nonneg t]
      have hrat : (3 / 2 : ℝ) * t ^ 2 ≤ (1 + 2 * t) / (1 + t) := by
        rw [le_div_iff₀ h1t_pos]
        have hid : 1 + 2 * t - (3 / 2 : ℝ) * t ^ 2 * (1 + t) =
            (1 - t) * (1 + 3 * t + (3 / 2 : ℝ) * t ^ 2) := by ring
        nlinarith [sq_nonneg t]
      linarith
    have hprod : 0 ≤ Real.pi * prawitzScaledS t := by
      rw [hfacS]
      exact mul_nonneg (by linarith) hinner
    exact nonneg_of_mul_nonneg_right hprod hpi_pos
  have hS_le_third : prawitzScaledS t ≤ 1 / 3 := by
    unfold prawitzScaledS prawitzPoleA prawitzCubicM
    have hAMG : 0 ≤ t ^ 2 / (1 + t) + t ^ 2 * (1 - t) * prawitzTailG t :=
      add_nonneg (div_nonneg (sq_nonneg t) h1t_pos.le)
        (mul_nonneg (mul_nonneg (sq_nonneg t) (by linarith)) hG0)
    have hsub : 1 / Real.pi - 2 / Real.pi * (t ^ 2 / (1 + t) + t ^ 2 * (1 - t) * prawitzTailG t) ≤
        1 / Real.pi := by
      have : 0 ≤ 2 / Real.pi * (t ^ 2 / (1 + t) + t ^ 2 * (1 - t) * prawitzTailG t) :=
        mul_nonneg (by positivity) hAMG
      linarith
    have hinv3 : 1 / Real.pi ≤ 1 / 3 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) hpi_gt3.le
    exact hsub.trans hinv3
  have hS_le_half : prawitzScaledS t ≤ (1 - t) / 2 := by
    have hinner_le : (1 + 2 * t) / (1 + t) - 2 * t ^ 2 * prawitzTailG t ≤ 3 / 2 := by
      have h1 : (1 + 2 * t) / (1 + t) ≤ 3 / 2 := by
        rw [div_le_iff₀ h1t_pos]; linarith
      have h2 : 0 ≤ 2 * t ^ 2 * prawitzTailG t := by positivity
      linarith
    have hmul_le : Real.pi * prawitzScaledS t ≤ (3 / 2 : ℝ) * (1 - t) := by
      rw [hfacS]
      have hm := mul_le_mul_of_nonneg_left hinner_le (by linarith : 0 ≤ 1 - t)
      linarith
    have h3pi : (3 / 2 : ℝ) * (1 - t) ≤ Real.pi * ((1 - t) / 2) := by
      nlinarith
    exact le_of_mul_le_mul_left (hmul_le.trans h3pi) hpi_pos
  have hA1_abs : |1 - 1 / (1 + t) ^ 2| ≤ 3 / 4 := by
    have hlo : 0 ≤ 1 - 1 / (1 + t) ^ 2 := by
      have : (1 : ℝ) ≤ (1 + t) ^ 2 := by nlinarith
      exact sub_nonneg.mpr (div_le_one_of_le₀ this (by positivity))
    have hhi : 1 - 1 / (1 + t) ^ 2 ≤ 3 / 4 := by
      have : (1 + t) ^ 2 ≤ 4 := by nlinarith
      have hdiv : (1 / 4 : ℝ) ≤ 1 / (1 + t) ^ 2 :=
        div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos h1t_pos) this
      linarith
    exact abs_le.mpr ⟨by linarith, hhi⟩
  have hM_le : 0 ≤ prawitzCubicM t ∧ prawitzCubicM t ≤ 1 / 6 := by
    unfold prawitzCubicM
    refine ⟨mul_nonneg (sq_nonneg t) (by linarith), ?_⟩
    have hid : (4 / 27 : ℝ) - t ^ 2 * (1 - t) = (t - 2 / 3) ^ 2 * (t + 1 / 3) := by ring
    nlinarith [sq_nonneg (t - 2 / 3)]
  have hM1_abs : |2 * t - 3 * t ^ 2| ≤ 1 := by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have : 2 * t - 3 * t ^ 2 + 1 = (1 - t) * (3 * t + 1) := by ring
      nlinarith
    · have : 1 - (2 * t - 3 * t ^ 2) = (1 - t) ^ 2 + 2 * t ^ 2 := by ring
      nlinarith [sq_nonneg (1 - t), sq_nonneg t]
  have hM2_abs : |2 - 6 * t| ≤ 4 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hS1_lt : |prawitzScaledS1 t| < 2 := by
    unfold prawitzScaledS1
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    have htri : |(1 - 1 / (1 + t) ^ 2) + (2 * t - 3 * t ^ 2) * prawitzTailG t +
        prawitzCubicM t * prawitzTailG1 t| ≤ 253 / 162 := by
      have hb1 : |(2 * t - 3 * t ^ 2) * prawitzTailG t| ≤ 3 / 4 := by
        rw [abs_mul, abs_of_nonneg hG0]
        nlinarith [mul_le_mul hM1_abs hG_le hG0 zero_le_one]
      have hb2 : |prawitzCubicM t * prawitzTailG1 t| ≤ (1 / 6) * (10 / 27) := by
        rw [abs_mul, abs_of_nonneg hM_le.1, abs_of_nonneg hG1_0]
        exact mul_le_mul hM_le.2 hG1_le hG1_0 (by norm_num)
      have h1 := abs_add_le ((1 - 1 / (1 + t) ^ 2) + (2 * t - 3 * t ^ 2) * prawitzTailG t)
        (prawitzCubicM t * prawitzTailG1 t)
      have h2 := abs_add_le (1 - 1 / (1 + t) ^ 2) ((2 * t - 3 * t ^ 2) * prawitzTailG t)
      linarith
    have h2pi : 2 / Real.pi < 2 / 3 :=
      div_lt_div_of_pos_left two_pos (by norm_num) hpi_gt3
    calc
      2 / Real.pi * |_ + _ + _|
        ≤ (2 / 3 : ℝ) * (253 / 162) :=
          mul_le_mul h2pi.le htri (abs_nonneg _) (by norm_num)
      _ < 2 := by norm_num
  have hS2_lt : |prawitzScaledS2 t| < 5 := by
    unfold prawitzScaledS2
    rw [abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 2 / Real.pi)]
    have hA2_abs : |2 / (1 + t) ^ 3| ≤ 2 := by
      rw [abs_of_pos (by positivity)]
      have : (1 : ℝ) ≤ (1 + t) ^ 3 :=
        le_trans (by norm_num) (pow_le_pow_left₀ zero_le_one (by linarith) 3)
      exact div_le_of_le_mul₀ (by positivity) (by norm_num) (by linarith)
    have htri : |2 / (1 + t) ^ 3 + (2 - 6 * t) * prawitzTailG t +
        2 * (2 * t - 3 * t ^ 2) * prawitzTailG1 t + prawitzCubicM t * prawitzTailG2 t| ≤
          2378 / 405 := by
      have hb1 : |(2 - 6 * t) * prawitzTailG t| ≤ 4 * (3 / 4) := by
        rw [abs_mul, abs_of_nonneg hG0]
        exact mul_le_mul hM2_abs hG_le hG0 (by norm_num)
      have hb2 : |2 * (2 * t - 3 * t ^ 2) * prawitzTailG1 t| ≤ 2 * (10 / 27) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hG1_0]
        have := mul_le_mul hM1_abs hG1_le hG1_0 zero_le_one
        linarith
      have hb3 : |prawitzCubicM t * prawitzTailG2 t| ≤ (1 / 6) * (106 / 135) := by
        rw [abs_mul, abs_of_nonneg hM_le.1, abs_of_nonneg hG2_0]
        exact mul_le_mul hM_le.2 hG2_le hG2_0 (by norm_num)
      have h1 := abs_add_le
        (2 / (1 + t) ^ 3 + (2 - 6 * t) * prawitzTailG t + 2 * (2 * t - 3 * t ^ 2) * prawitzTailG1 t)
        (prawitzCubicM t * prawitzTailG2 t)
      have h2 := abs_add_le
        (2 / (1 + t) ^ 3 + (2 - 6 * t) * prawitzTailG t)
        (2 * (2 * t - 3 * t ^ 2) * prawitzTailG1 t)
      have h3 := abs_add_le (2 / (1 + t) ^ 3) ((2 - 6 * t) * prawitzTailG t)
      linarith
    have h2pi : 2 / Real.pi < 2 / 3 :=
      div_lt_div_of_pos_left two_pos (by norm_num) hpi_gt3
    calc
      2 / Real.pi * |_ + _ + _ + _|
        ≤ (2 / 3 : ℝ) * (2378 / 405) :=
          mul_le_mul h2pi.le htri (abs_nonneg _) (by norm_num)
      _ < 5 := by norm_num
  exact ⟨hdS, hdS1, hS_nn, hS_le_third, hS_le_half, hS1_lt, hS2_lt⟩

/-- **Exact partial-fraction identity `t * prawitzCotReal t = prawitzScaledS t` on `(0, 1)`**
(`main.tex`, lines 2634, 2640). -/
theorem mul_prawitzCotReal_eq_prawitzScaledS {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t * prawitzCotReal t = prawitzScaledS t := by
  rcases ht with ⟨ht0, ht1⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  let H : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) + 2 * x * prawitzTailG x
  let C : ℝ → ℝ := fun x => 1 / x - Real.pi * (Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
  have hd_diff : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun y => C y - H y) 0 x := by
    intro x hx
    have hx_open : x ∈ Ioo (-3 / 2 : ℝ) (3 / 2) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_ne_int : ∀ k : ℤ, x ≠ (k : ℝ) := by
      intro k hk
      rcases le_or_gt k 0 with hk0 | hk0
      · have : (k : ℝ) ≤ 0 := Int.cast_nonpos.mpr hk0
        linarith [hx.1]
      · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
        linarith [hx.2]
    have hsin_pos : 0 < Real.sin (Real.pi * x) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi_pos hx.1)
        (by nlinarith [hx.2, hpi_pos])
    have hdC : HasDerivAt C (Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 - 1 / x ^ 2) x := by
      have hd1 : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / x ^ 2)) x := by
        simpa [one_div] using hasDerivAt_inv hx.1.ne'
      have hlin : HasDerivAt (fun y : ℝ => Real.pi * y) Real.pi x := by
        simpa using (hasDerivAt_id x).const_mul Real.pi
      have hdcos : HasDerivAt (fun y : ℝ => Real.cos (Real.pi * y))
          (-Real.sin (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_cos (Real.pi * x)).comp x hlin
      have hdsin : HasDerivAt (fun y : ℝ => Real.sin (Real.pi * y))
          (Real.cos (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
      have hdcot := (hdcos.div hdsin hsin_pos.ne').const_mul Real.pi
      refine (hd1.fun_sub hdcot).congr_deriv ?_
      have hnum_cs : -Real.sin (Real.pi * x) * Real.pi * Real.sin (Real.pi * x) -
          Real.cos (Real.pi * x) * (Real.cos (Real.pi * x) * Real.pi) = -Real.pi := by
        linear_combination -Real.pi * Real.sin_sq_add_cos_sq (Real.pi * x)
      rw [hnum_cs]
      ring
    have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hdH1 : HasDerivAt (fun y : ℝ => 2 * y / (1 - y ^ 2))
        (1 / (x - 1) ^ 2 + 1 / (x + 1) ^ 2) x := by
      have hn : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hdn : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
        convert (hasDerivAt_pow 2 x).const_sub (1 : ℝ) using 1
        simp
      refine (hn.div hdn h1x2.ne').congr_deriv ?_
      have hm1 : x - 1 ≠ 0 := by linarith [hx.2]
      have hp1 : x + 1 ≠ 0 := by linarith [hx.1]
      field_simp [h1x2.ne', hm1, hp1]
      ring
    have hdG := hasDerivAt_prawitzTailG_on hx_open
    have hd2x : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    have hdH : HasDerivAt H
        ((1 / (x - 1) ^ 2 + 1 / (x + 1) ^ 2) + (2 * prawitzTailG x + 2 * x * prawitzTailG1 x)) x :=
      hdH1.fun_add (hd2x.mul hdG)
    have hsum_eq :
        (1 / (x - 1) ^ 2 + 1 / (x + 1) ^ 2) + (2 * prawitzTailG x + 2 * x * prawitzTailG1 x) =
          Real.pi ^ 2 / Real.sin (Real.pi * x) ^ 2 - 1 / x ^ 2 := by
      have hcsc := cosecant_sq_series hx_ne_int
      have hsumm_csc : Summable
          (fun n : ℕ => 1 / (x - ((n : ℝ) + 1)) ^ 2 + 1 / (x + ((n : ℝ) + 1)) ^ 2) := by
        rw [← summable_nat_add_iff 1]
        refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
          (summable_inv_nat_add_two_sq.mul_left 5)
        push_cast
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        have h1 : (1 / 2 : ℝ) * ((k : ℝ) + 2) ≤ (k : ℝ) + 1 + 1 - x := by linarith [hx.2]
        have h2 : ((k : ℝ) + 2) ≤ x + ((k : ℝ) + 1 + 1) := by linarith [hx.1]
        have hsq1 : ((1 / 2 : ℝ) * ((k : ℝ) + 2)) ^ 2 ≤ (x - ((k : ℝ) + 1 + 1)) ^ 2 := by
          have : (x - ((k : ℝ) + 1 + 1)) ^ 2 = ((k : ℝ) + 1 + 1 - x) ^ 2 := by ring
          rw [this]
          exact pow_le_pow_left₀ (by positivity) h1 2
        have hsq2 : ((k : ℝ) + 2) ^ 2 ≤ (x + ((k : ℝ) + 1 + 1)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        have hm_pos : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
        have hd1 : 1 / (x - ((k : ℝ) + 1 + 1)) ^ 2 ≤ 4 / ((k : ℝ) + 2) ^ 2 := by
          calc
            1 / (x - ((k : ℝ) + 1 + 1)) ^ 2
              ≤ 1 / (((1 / 2 : ℝ) * ((k : ℝ) + 2)) ^ 2) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) hsq1
            _ = 4 / ((k : ℝ) + 2) ^ 2 := by field_simp [hm_pos.ne']; ring
        have hd2 : 1 / (x + ((k : ℝ) + 1 + 1)) ^ 2 ≤ 1 / ((k : ℝ) + 2) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) hsq2
        calc
          1 / (x - ((k : ℝ) + 1 + 1)) ^ 2 + 1 / (x + ((k : ℝ) + 1 + 1)) ^ 2
            ≤ 4 / ((k : ℝ) + 2) ^ 2 + 1 / ((k : ℝ) + 2) ^ 2 := add_le_add hd1 hd2
          _ = 5 * (1 / ((k : ℝ) + 2) ^ 2) := by ring
      rw [Summable.tsum_eq_zero_add hsumm_csc] at hcsc
      simp only [Nat.cast_zero, zero_add] at hcsc
      have hsummG : Summable (fun k : ℕ => 1 / (((k : ℝ) + 2) ^ 2 - x ^ 2)) := by
        refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
          (summable_inv_nat_add_two_sq.mul_left (16 / 7 : ℝ))
        · have : 0 < ((k : ℝ) + 2) ^ 2 - x ^ 2 :=
            lt_of_lt_of_le (by positivity) (den_Ioo_three_halves_ge k hx_open)
          positivity
        · have hge := den_Ioo_three_halves_ge k hx_open
          have hm_pos : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
          calc
            1 / (((k : ℝ) + 2) ^ 2 - x ^ 2)
              ≤ 1 / ((7 / 16 : ℝ) * ((k : ℝ) + 2) ^ 2) :=
                div_le_div_of_nonneg_left zero_le_one (by positivity) hge
            _ = 16 / 7 * (1 / ((k : ℝ) + 2) ^ 2) := by field_simp [hm_pos.ne']
      have hsummG1 : Summable (fun k : ℕ => 2 * x / (((k : ℝ) + 2) ^ 2 - x ^ 2) ^ 2) := by
        refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
          (summable_inv_nat_add_two_sq.mul_left (768 / 49 : ℝ))
        · have hpos : 0 < ((k : ℝ) + 2) ^ 2 - x ^ 2 :=
            lt_of_lt_of_le (by positivity) (den_Ioo_three_halves_ge k hx_open)
          have hx0 : 0 ≤ x := hx.1.le
          positivity
        · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
          have hden_ge := den_Ioo_three_halves_ge k hx_open
          have hm_pos : 0 < ((k : ℝ) + 2) ^ 2 := by positivity
          have hsq_ge : ((7 / 16 : ℝ) * ((k : ℝ) + 2) ^ 2) ^ 2 ≤ (((k : ℝ) + 2) ^ 2 - x ^ 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hden_ge 2
          have hnum_le : 2 * x ≤ 3 * ((k : ℝ) + 2) ^ 2 := by nlinarith [hx.2]
          calc
            2 * x / (((k : ℝ) + 2) ^ 2 - x ^ 2) ^ 2
              ≤ (3 * ((k : ℝ) + 2) ^ 2) / (((7 / 16 : ℝ) * ((k : ℝ) + 2) ^ 2) ^ 2) :=
                div_le_div₀ (by positivity) hnum_le (by positivity) hsq_ge
            _ = 768 / 49 * (1 / ((k : ℝ) + 2) ^ 2) := by field_simp [hm_pos.ne']; ring
      have htail_eq :
          2 * prawitzTailG x + 2 * x * prawitzTailG1 x =
            ∑' k : ℕ, (1 / (x - (((k + 1 : ℕ) : ℝ) + 1)) ^ 2 +
              1 / (x + (((k + 1 : ℕ) : ℝ) + 1)) ^ 2) := by
        unfold prawitzTailG prawitzTailG1
        rw [← tsum_mul_left, ← tsum_mul_left,
          ← Summable.tsum_add (hsummG.mul_left 2) (hsummG1.mul_left (2 * x))]
        refine tsum_congr fun k => ?_
        push_cast
        have hm_eq : (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
        rw [hm_eq]
        have hm1 : x - ((k : ℝ) + 2) ≠ 0 := by linarith [hx.2]
        have hp1 : x + ((k : ℝ) + 2) ≠ 0 := by linarith [hx.1]
        have hdiff_ne : ((k : ℝ) + 2) ^ 2 - x ^ 2 ≠ 0 := by
          have : ((k : ℝ) + 2) ^ 2 - x ^ 2 = -((x - ((k : ℝ) + 2)) * (x + ((k : ℝ) + 2))) := by
            ring
          rw [this]
          exact neg_ne_zero.mpr (mul_ne_zero hm1 hp1)
        field_simp [hm1, hp1, hdiff_ne]
        ring
      linarith
    exact (hdC.fun_sub hdH).congr_deriv (by linarith)
  have hconst : ∀ ε ∈ Ioo (0 : ℝ) t, C ε - H ε = C t - H t := by
    intro ε hε
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := ε) (b := t) (f := fun y => C y - H y) (f' := fun _ => (0 : ℝ))
      (fun y hy => by
        rw [uIcc_of_le hε.2.le] at hy
        exact hd_diff y ⟨lt_of_lt_of_le hε.1 hy.1, lt_of_le_of_lt hy.2 ht1⟩)
      (continuous_const.intervalIntegrable ε t)
    simp at hftc
    linarith
  have hlimC : Tendsto C (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    refine ⟨min (1 / Real.pi) (δ / (Real.pi ^ 2 + 1)),
      lt_min (by positivity) (by positivity), fun x hx_pos hx_dist => ?_⟩
    have hx0 : 0 < x := hx_pos
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0] at hx_dist
    have hx_pi : Real.pi * x ≤ 1 := by
      have := hx_dist.le.trans (min_le_left _ _)
      rwa [le_div_iff₀' hpi_pos] at this
    have hcot := cotSurplus_bounds_on_Ioc_one ⟨mul_pos hpi_pos hx0, hx_pi⟩
    have hCx : C x = Real.pi * (1 / (Real.pi * x) - Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) := by
      dsimp [C]
      field_simp [hpi_pos.ne', hx0.ne']
    rw [Real.dist_eq, sub_zero, hCx, abs_mul, abs_of_pos hpi_pos, abs_of_nonneg hcot.1]
    have hle : Real.pi * (1 / (Real.pi * x) - Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) ≤
        Real.pi ^ 2 * x := by nlinarith [hcot.2.2]
    have hlt : x < δ / (Real.pi ^ 2 + 1) := hx_dist.trans_le (min_le_right _ _)
    have hden_pos : 0 < Real.pi ^ 2 + 1 := by positivity
    calc
      Real.pi * (1 / (Real.pi * x) - Real.cos (Real.pi * x) / Real.sin (Real.pi * x))
        ≤ Real.pi ^ 2 * x := hle
      _ ≤ (Real.pi ^ 2 + 1) * x := by nlinarith
      _ < (Real.pi ^ 2 + 1) * (δ / (Real.pi ^ 2 + 1)) := mul_lt_mul_of_pos_left hlt hden_pos
      _ = δ := mul_div_cancel₀ δ hden_pos.ne'
  have hlimH : Tendsto H (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    have hcontH : ContinuousAt H 0 := by
      dsimp [H]
      have hcG : ContinuousAt prawitzTailG 0 :=
        (hasDerivAt_prawitzTailG_on (by norm_num : (0 : ℝ) ∈ Ioo (-3 / 2) (3 / 2))).continuousAt
      have hc1 : ContinuousAt (fun x : ℝ => 2 * x / (1 - x ^ 2)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      exact hc1.add ((continuousAt_const.mul continuousAt_id).mul hcG)
    have hH0 : H 0 = 0 := by simp [H]
    exact (hcontH.tendsto.mono_left nhdsWithin_le_nhds).trans_eq (by rw [hH0])
  have hlim_zero : Tendsto (fun ε => C ε - H ε) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    simpa using hlimC.sub hlimH
  have hlim_const : Tendsto (fun ε => C ε - H ε) (nhdsWithin 0 (Ioi 0)) (nhds (C t - H t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT ht0] with ε hε
    exact (hconst ε hε).symm
  have hCH_eq : C t = H t := sub_eq_zero.mp (tendsto_nhds_unique hlim_const hlim_zero)
  unfold prawitzCotReal prawitzScaledS prawitzPoleA prawitzCubicM
  have hcot_eq : Real.cos (Real.pi * t) / Real.sin (Real.pi * t) =
      (1 / t - H t) / Real.pi := by
    dsimp [C] at hCH_eq
    exact (eq_div_iff hpi_pos.ne').mpr (by linarith)
  rw [hcot_eq]
  dsimp [H]
  have h1t_pos : 0 < 1 + t := by linarith
  have h1t2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [hpi_pos.ne', ht0.ne', h1t_pos.ne', h1t2]
  ring

/-- Subinterval second-derivative kernel majorants (`main.tex`, lines 2682–2684):
for every `t ∈ (0, 1)`,
`t^2 * ‖prawitzKernelK2 t‖ ≤ min (t^2 * (1 - t) + t / 3) (t^2 * (1 - t) + t * (1 - t) / 2)`. -/
theorem sq_mul_norm_prawitzKernelK2_le_min {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    t ^ 2 * ‖prawitzKernelK2 t‖ ≤
      min (t ^ 2 * (1 - t) + t / 3) (t ^ 2 * (1 - t) + t * (1 - t) / 2) := by
  rcases ht with ⟨ht0, ht1⟩
  obtain ⟨_, _, hS0, hS_third, hS_half, _, _⟩ := prawitzScaledS_deriv_and_bounds ⟨ht0.le, ht1.le⟩
  have heq : ((t ^ 2 : ℝ) : ℂ) * prawitzKernelK2 t =
      ((t ^ 2 * (1 - t) : ℝ) : ℂ) + Complex.I * ((t * prawitzScaledS t : ℝ) : ℂ) := by
    unfold prawitzKernelK2 prawitzKernelK
    rw [← mul_prawitzCotReal_eq_prawitzScaledS ⟨ht0, ht1⟩]
    push_cast
    ring
  have hnorm : t ^ 2 * ‖prawitzKernelK2 t‖ ≤ t ^ 2 * (1 - t) + t * prawitzScaledS t := by
    have h1 : t ^ 2 * ‖prawitzKernelK2 t‖ = ‖((t ^ 2 : ℝ) : ℂ) * prawitzKernelK2 t‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]
    rw [h1, heq]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg t) (by linarith)),
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg ht0.le hS0)]
  exact le_min
    (hnorm.trans (by nlinarith))
    (hnorm.trans (by nlinarith))

/-! ## 2. Deterministic Compensated Integrand `f_d(t)` and Panel Midpoint Quadrature -/

/-- Elementary scalar compensated integrand
`f_d(t) = (1 - t) cos(6 t d) + S(t) (6 d sinc(6 t d))` (`main.tex`, line 2637). -/
def n4CompensatedElem (d t : ℝ) : ℝ :=
  (1 - t) * Real.cos (6 * t * d) + prawitzScaledS t * (6 * d * Real.sinc (6 * t * d))

private theorem sinc_eq_integral_cos (u : ℝ) :
    Real.sinc u = ∫ s in (0 : ℝ)..1, Real.cos (s * u) := by
  by_cases hu : u = 0
  · subst hu; simp
  · rw [Real.sinc_of_ne_zero hu]
    have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => Real.sin (r * u) / u) (Real.cos (s * u)) s := by
      intro s
      have hlin : HasDerivAt (fun r : ℝ => r * u) u s := by
        simpa using (hasDerivAt_id s).mul_const u
      have hsin : HasDerivAt (fun r : ℝ => Real.sin (r * u)) (Real.cos (s * u) * u) s := by
        simpa [Function.comp_def] using HasDerivAt.comp s (Real.hasDerivAt_sin (s * u)) hlin
      exact (hsin.div_const u).congr_deriv (by field_simp [hu])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      ((show Continuous (fun s : ℝ => Real.cos (s * u)) by fun_prop).intervalIntegrable 0 1)]
    simp

private theorem abs_intervalIntegral_sub_midpoint_le (F F₁ F₂ : ℝ → ℝ) {a b M₂ : ℝ}
    (hab : a ≤ b) (hM0 : 0 ≤ M₂)
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (F₁ t) t)
    (hF₁ : ∀ t ∈ Icc a b, HasDerivAt F₁ (F₂ t) t)
    (hF₂ : ∀ t ∈ Icc a b, |F₂ t| ≤ M₂) :
    |(∫ t in a..b, F t) - (b - a) * F ((a + b) / 2)| ≤ (b - a) ^ 3 * M₂ / 24 := by
  have hmax : max 0 M₂ = M₂ := max_eq_right hM0
  have hhi := intervalIntegral_le_midpoint_add_second_deriv_max hab hF hF₁
    (fun t ht => (le_abs_self _).trans (hF₂ t ht))
  have hlo := intervalIntegral_le_midpoint_add_second_deriv_max
    (F := fun t => -F t) (F₁ := fun t => -F₁ t) (F₂ := fun t => -F₂ t) hab
    (fun t ht => (hF t ht).neg) (fun t ht => (hF₁ t ht).neg)
    (fun t ht => (neg_le_abs _).trans (hF₂ t ht))
  rw [intervalIntegral.integral_neg] at hlo
  rw [hmax] at hhi hlo
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith

/-- **Single-panel midpoint quadrature bound for `n4CompensatedElem d` (`main.tex`, line 2650):**
for every `[a, b] ⊆ [0, 1]` (`a ≤ b`) and every `d : ℝ`,
`|(∫ t in a..b, f_d(t)) - (b - a) * f_d((a + b) / 2)| ≤ (b - a)^3 * (42 |d| + 108 d^2 + 24 |d|^3) / 24`. -/
theorem abs_intervalIntegral_n4CompensatedElem_sub_midpoint_le {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) (d : ℝ) :
    |(∫ t in a..b, n4CompensatedElem d t) - (b - a) * n4CompensatedElem d ((a + b) / 2)| ≤
      (b - a) ^ 3 * (42 * |d| + 108 * d ^ 2 + 24 * |d| ^ 3) / 24 := by
  let g : ℝ → ℝ → ℝ := fun s t =>
    (1 - t) * Real.cos (6 * t * d) + prawitzScaledS t * (6 * d * Real.cos (6 * s * t * d))
  have hfg : ∀ t : ℝ, n4CompensatedElem d t = ∫ s in (0 : ℝ)..1, g s t := by
    intro t
    unfold n4CompensatedElem
    rw [sinc_eq_integral_cos (6 * t * d)]
    have hc : Continuous (fun s : ℝ => Real.cos (s * (6 * t * d))) := by fun_prop
    have heq : (fun s : ℝ => g s t) = fun s : ℝ =>
        (1 - t) * Real.cos (6 * t * d) +
          (prawitzScaledS t * (6 * d)) * Real.cos (s * (6 * t * d)) := by
      funext s; dsimp [g]
      have : 6 * s * t * d = s * (6 * t * d) := by ring
      rw [this]; ring
    rw [heq, intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
      ((hc.const_mul _).intervalIntegrable 0 1),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
    simp [mul_assoc]
  have hS_cont : ContinuousOn prawitzScaledS (Icc 0 1) :=
    fun t ht => (prawitzScaledS_deriv_and_bounds ht).1.continuousAt.continuousWithinAt
  let M : ℝ → ℝ := fun s => 42 * |d| + (36 + 144 * s) * d ^ 2 + 72 * s ^ 2 * |d| ^ 3
  have hpanel_s : ∀ s ∈ Icc (0 : ℝ) 1,
      |(∫ t in a..b, g s t) - (b - a) * g s ((a + b) / 2)| ≤ (b - a) ^ 3 * M s / 24 := by
    intro s hs
    rcases hs with ⟨hs0, hs1⟩
    let g₁ : ℝ → ℝ := fun t =>
      (-Real.cos (6 * t * d) - 6 * d * (1 - t) * Real.sin (6 * t * d)) +
        (prawitzScaledS1 t * (6 * d * Real.cos (6 * s * t * d)) -
          prawitzScaledS t * (36 * s * d ^ 2 * Real.sin (6 * s * t * d)))
    let g₂ : ℝ → ℝ := fun t =>
      (12 * d * Real.sin (6 * t * d) - 36 * d ^ 2 * (1 - t) * Real.cos (6 * t * d)) +
        (prawitzScaledS2 t * (6 * d * Real.cos (6 * s * t * d)) -
          2 * prawitzScaledS1 t * (36 * s * d ^ 2 * Real.sin (6 * s * t * d)) -
          prawitzScaledS t * (216 * s ^ 2 * d ^ 3 * Real.cos (6 * s * t * d)))
    have hM0 : 0 ≤ M s := by dsimp [M]; positivity
    refine abs_intervalIntegral_sub_midpoint_le (g s) g₁ g₂ hab hM0
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
    · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
      obtain ⟨hdS, _, _, _, _, _, _⟩ := prawitzScaledS_deriv_and_bounds ht01
      have h1 : HasDerivAt (fun r : ℝ => 1 - r) (-1) t := (hasDerivAt_id t).const_sub 1
      have hc1 : HasDerivAt (fun r : ℝ => Real.cos (6 * r * d)) (-Real.sin (6 * t * d) * (6 * d)) t := by
        have hl : HasDerivAt (fun r : ℝ => 6 * r * d) (6 * d) t :=
          (((hasDerivAt_id t).const_mul 6).mul_const d).congr_deriv (by ring)
        simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_cos (6 * t * d)) hl
      have hc2 : HasDerivAt (fun r : ℝ => 6 * d * Real.cos (6 * s * r * d))
          (-(36 * s * d ^ 2 * Real.sin (6 * s * t * d))) t := by
        have hl : HasDerivAt (fun r : ℝ => 6 * s * r * d) (6 * s * d) t :=
          (((hasDerivAt_id t).const_mul (6 * s)).mul_const d).congr_deriv (by ring)
        have hcos : HasDerivAt (fun r : ℝ => Real.cos (6 * s * r * d))
            (-Real.sin (6 * s * t * d) * (6 * s * d)) t := by
          simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_cos (6 * s * t * d)) hl
        exact (hcos.const_mul (6 * d)).congr_deriv (by ring)
      exact ((h1.mul hc1).fun_add (hdS.mul hc2)).congr_deriv (by dsimp [g₁]; ring)
    · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
      obtain ⟨hdS, hdS1, _, _, _, _, _⟩ := prawitzScaledS_deriv_and_bounds ht01
      have hc1 : HasDerivAt (fun r : ℝ => -Real.cos (6 * r * d)) (Real.sin (6 * t * d) * (6 * d)) t := by
        have hl : HasDerivAt (fun r : ℝ => 6 * r * d) (6 * d) t :=
          (((hasDerivAt_id t).const_mul 6).mul_const d).congr_deriv (by ring)
        have hcos : HasDerivAt (fun r : ℝ => Real.cos (6 * r * d))
            (-Real.sin (6 * t * d) * (6 * d)) t := by
          simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_cos (6 * t * d)) hl
        exact hcos.neg.congr_deriv (by ring)
      have hs1_d : HasDerivAt (fun r : ℝ => (6 * d * (1 - r)) * Real.sin (6 * r * d))
          (-6 * d * Real.sin (6 * t * d) + 36 * d ^ 2 * (1 - t) * Real.cos (6 * t * d)) t := by
        have hl1 : HasDerivAt (fun r : ℝ => 6 * d * (1 - r)) (-6 * d) t :=
          (((hasDerivAt_id t).const_sub 1).const_mul (6 * d)).congr_deriv (by ring)
        have hl2 : HasDerivAt (fun r : ℝ => 6 * r * d) (6 * d) t :=
          (((hasDerivAt_id t).const_mul 6).mul_const d).congr_deriv (by ring)
        have hsin : HasDerivAt (fun r : ℝ => Real.sin (6 * r * d))
            (Real.cos (6 * t * d) * (6 * d)) t := by
          simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_sin (6 * t * d)) hl2
        exact (hl1.mul hsin).congr_deriv (by ring)
      have hc2 : HasDerivAt (fun r : ℝ => 6 * d * Real.cos (6 * s * r * d))
          (-(36 * s * d ^ 2 * Real.sin (6 * s * t * d))) t := by
        have hl : HasDerivAt (fun r : ℝ => 6 * s * r * d) (6 * s * d) t :=
          (((hasDerivAt_id t).const_mul (6 * s)).mul_const d).congr_deriv (by ring)
        have hcos : HasDerivAt (fun r : ℝ => Real.cos (6 * s * r * d))
            (-Real.sin (6 * s * t * d) * (6 * s * d)) t := by
          simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_cos (6 * s * t * d)) hl
        exact (hcos.const_mul (6 * d)).congr_deriv (by ring)
      have hs2_d : HasDerivAt (fun r : ℝ => 36 * s * d ^ 2 * Real.sin (6 * s * r * d))
          (216 * s ^ 2 * d ^ 3 * Real.cos (6 * s * t * d)) t := by
        have hl : HasDerivAt (fun r : ℝ => 6 * s * r * d) (6 * s * d) t :=
          (((hasDerivAt_id t).const_mul (6 * s)).mul_const d).congr_deriv (by ring)
        have hsin : HasDerivAt (fun r : ℝ => Real.sin (6 * s * r * d))
            (Real.cos (6 * s * t * d) * (6 * s * d)) t := by
          simpa [Function.comp_def] using HasDerivAt.comp t (Real.hasDerivAt_sin (6 * s * t * d)) hl
        exact (hsin.const_mul (36 * s * d ^ 2)).congr_deriv (by ring)
      exact ((hc1.fun_sub hs1_d).fun_add ((hdS1.mul hc2).fun_sub (hdS.mul hs2_d))).congr_deriv
        (by dsimp [g₂]; ring)
    · have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans ht.1, ht.2.trans hb1⟩
      obtain ⟨_, _, hS0, hS_third, _, hS1_lt, hS2_lt⟩ := prawitzScaledS_deriv_and_bounds ht01
      dsimp [g₂, M]
      have hb1_t : |12 * d * Real.sin (6 * t * d)| ≤ 12 * |d| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
        have := Real.abs_sin_le_one (6 * t * d)
        nlinarith [abs_nonneg d]
      have hb2_t : |36 * d ^ 2 * (1 - t) * Real.cos (6 * t * d)| ≤ 36 * d ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 36 * d ^ 2),
          abs_of_nonneg (by linarith [ht01.2] : 0 ≤ 1 - t)]
        have hc := Real.abs_cos_le_one (6 * t * d)
        have h1t : (1 - t) * |Real.cos (6 * t * d)| ≤ 1 := by
          nlinarith [ht01.1, ht01.2, abs_nonneg (Real.cos (6 * t * d))]
        nlinarith [sq_nonneg d]
      have hb3_t : |prawitzScaledS2 t * (6 * d * Real.cos (6 * s * t * d))| ≤ 30 * |d| := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have hc := Real.abs_cos_le_one (6 * s * t * d)
        have hm1 : 6 * |d| * |Real.cos (6 * s * t * d)| ≤ 6 * |d| := by
          nlinarith [abs_nonneg d]
        have hm2 := mul_le_mul hS2_lt.le hm1 (by positivity) (by norm_num)
        linarith
      have hb4_t : |2 * prawitzScaledS1 t * (36 * s * d ^ 2 * Real.sin (6 * s * t * d))| ≤
          144 * s * d ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 36 * s * d ^ 2)]
        have hs_sin := Real.abs_sin_le_one (6 * s * t * d)
        have hm1 : 36 * s * d ^ 2 * |Real.sin (6 * s * t * d)| ≤ 36 * s * d ^ 2 := by
          have := mul_le_mul_of_nonneg_left hs_sin (by positivity : 0 ≤ 36 * s * d ^ 2)
          linarith
        have hm2 := mul_le_mul (by linarith [hS1_lt] : 2 * |prawitzScaledS1 t| ≤ 4) hm1
          (by positivity) (by norm_num)
        linarith
      have hb5_t : |prawitzScaledS t * (216 * s ^ 2 * d ^ 3 * Real.cos (6 * s * t * d))| ≤
          72 * s ^ 2 * |d| ^ 3 := by
        rw [abs_mul, abs_of_nonneg hS0, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 216 * s ^ 2), abs_pow]
        have hc := Real.abs_cos_le_one (6 * s * t * d)
        have hm1 : 216 * s ^ 2 * |d| ^ 3 * |Real.cos (6 * s * t * d)| ≤ 216 * s ^ 2 * |d| ^ 3 := by
          have := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 216 * s ^ 2 * |d| ^ 3)
          linarith
        have hm2 := mul_le_mul hS_third hm1 (by positivity) (by norm_num)
        linarith
      have ht12 := abs_sub (12 * d * Real.sin (6 * t * d))
        (36 * d ^ 2 * (1 - t) * Real.cos (6 * t * d))
      have ht34 := abs_sub (prawitzScaledS2 t * (6 * d * Real.cos (6 * s * t * d)))
        (2 * prawitzScaledS1 t * (36 * s * d ^ 2 * Real.sin (6 * s * t * d)))
      have ht345 := abs_sub
        (prawitzScaledS2 t * (6 * d * Real.cos (6 * s * t * d)) -
          2 * prawitzScaledS1 t * (36 * s * d ^ 2 * Real.sin (6 * s * t * d)))
        (prawitzScaledS t * (216 * s ^ 2 * d ^ 3 * Real.cos (6 * s * t * d)))
      have htot := abs_add_le
        (12 * d * Real.sin (6 * t * d) - 36 * d ^ 2 * (1 - t) * Real.cos (6 * t * d))
        (prawitzScaledS2 t * (6 * d * Real.cos (6 * s * t * d)) -
          2 * prawitzScaledS1 t * (36 * s * d ^ 2 * Real.sin (6 * s * t * d)) -
          prawitzScaledS t * (216 * s ^ 2 * d ^ 3 * Real.cos (6 * s * t * d)))
      linarith
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ => g p.2 p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) := by
    dsimp [g]
    have hS_c : ContinuousOn (fun p : ℝ × ℝ => prawitzScaledS p.1) (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
      hS_cont.comp continuousOn_fst (fun p hp => ⟨ha0.trans hp.1.1, hp.1.2.trans hb1⟩)
    exact ((continuousOn_const.sub continuousOn_fst).mul
      (Real.continuous_cos.comp_continuousOn
        ((continuousOn_const.mul continuousOn_fst).mul continuousOn_const))).add
      (hS_c.mul (continuousOn_const.mul
        (Real.continuous_cos.comp_continuousOn
          (((continuousOn_const.mul continuousOn_snd).mul continuousOn_fst).mul continuousOn_const))))
  have hprod_int : Integrable (fun p : ℝ × ℝ => g p.2 p.1)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict]
    exact (hg_cont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hswap :
      (∫ t in a..b, n4CompensatedElem d t) =
        ∫ s in (0 : ℝ)..1, (∫ t in a..b, g s t) := by
    simp_rw [hfg, intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_of_le (zero_le_one' ℝ)]
    exact MeasureTheory.integral_integral_swap hprod_int
  have hg_mid_cont : Continuous (fun s : ℝ => (b - a) * g s ((a + b) / 2)) := by
    dsimp [g]; fun_prop
  have hgt_int : IntervalIntegrable (fun s : ℝ => ∫ t in a..b, g s t) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)]
    simp_rw [intervalIntegral.integral_of_le hab]
    exact hprod_int.integral_prod_right
  rw [hswap, hfg ((a + b) / 2), ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hgt_int (hg_mid_cont.intervalIntegrable 0 1),
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le
    (g := fun s : ℝ => (b - a) ^ 3 * M s / 24) (by norm_num : (0 : ℝ) ≤ 1) ?_
    ((show Continuous (fun s : ℝ => (b - a) ^ 3 * M s / 24) by
      dsimp [M]; fun_prop).intervalIntegrable 0 1)).trans ?_
  · refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Real.norm_eq_abs]
    exact hpanel_s s ⟨hs.1.le, hs.2⟩
  · have hdM_int : ∀ s : ℝ, HasDerivAt
        (fun r : ℝ => (b - a) ^ 3 / 24 *
          (42 * |d| * r + (36 * r + 72 * r ^ 2) * d ^ 2 + 24 * r ^ 3 * |d| ^ 3))
        ((b - a) ^ 3 * M s / 24) s := by
      intro s
      have p1 : HasDerivAt (fun r : ℝ => 42 * |d| * r) (42 * |d|) s :=
        ((hasDerivAt_id s).const_mul (42 * |d|)).congr_deriv (by ring)
      have p2 : HasDerivAt (fun r : ℝ => (36 * r + 72 * r ^ 2) * d ^ 2)
          ((36 + 144 * s) * d ^ 2) s := by
        have q1 : HasDerivAt (fun r : ℝ => 36 * r) 36 s := by
          simpa using (hasDerivAt_id s).const_mul 36
        have q2 : HasDerivAt (fun r : ℝ => 72 * r ^ 2) (144 * s) s :=
          ((hasDerivAt_pow 2 s).const_mul 72).congr_deriv (by ring)
        exact ((q1.fun_add q2).mul_const (d ^ 2)).congr_deriv (by ring)
      have p3 : HasDerivAt (fun r : ℝ => 24 * r ^ 3 * |d| ^ 3) (72 * s ^ 2 * |d| ^ 3) s :=
        (((hasDerivAt_pow 3 s).const_mul 24).mul_const (|d| ^ 3)).congr_deriv (by ring)
      exact (((p1.fun_add p2).fun_add p3).const_mul ((b - a) ^ 3 / 24)).congr_deriv
        (by dsimp [M]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hdM_int s)
      ((show Continuous (fun s : ℝ => (b - a) ^ 3 * M s / 24) by
        dsimp [M]; fun_prop).intervalIntegrable 0 1)]
    exact le_of_eq (by ring)

/-- Universal arithmetic majorant `(42 √5 + 108 * 5 + 24 √(5 * 54)) / 12 < 687 / 8`
(`main.tex`, lines 2632, 2662). -/
theorem n4QuadratureUniversal_lt :
    (42 * Real.sqrt 5 + 108 * 5 + 24 * Real.sqrt (5 * 54)) / 12 < (687 / 8 : ℝ) := by
  have hs5 : Real.sqrt 5 < 9 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs270 : Real.sqrt (5 * 54) < 33 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

/-! ## 3. `$C^2$` Chord Bounds (`Lemma j:cert:bernstein(iii)`) and `|Φ''| < 1 / 4` -/

/-- **Lemma `j:cert:bernstein`(iii), linear-interpolant form (`main.tex`, lines 910–922):**
if `f` has derivatives `f₁`, `f₂` on `[a, b]` (`a < b`) with `|f₂| ≤ M`, then for all `x ∈ [a, b]`,
`f x ≤ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b + M * (x - a) * (b - x) / 2`. -/
theorem c2_le_linear_interp_add {f f₁ f₂ : ℝ → ℝ} {a b M : ℝ}
    (hab : a < b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (f₂ t) t)
    (hM : ∀ t ∈ Icc a b, |f₂ t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x ≤ ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b +
      M * (x - a) * (b - x) / 2 := by
  rcases hx with ⟨hax, hxb⟩
  have hleft := abs_first_order_remainder_right_le hax
    (fun t ht => hf t ⟨ht.1, ht.2.trans hxb⟩)
    (fun t ht => hf₁ t ⟨ht.1, ht.2.trans hxb⟩)
    (fun t ht => hM t ⟨ht.1, ht.2.trans hxb⟩)
  have hright := abs_first_order_remainder_le hxb
    (fun t ht => hf t ⟨hax.trans ht.1, ht.2⟩)
    (fun t ht => hf₁ t ⟨hax.trans ht.1, ht.2⟩)
    (fun t ht => hM t ⟨hax.trans ht.1, ht.2⟩)
  have hl1 : f x - f a - (x - a) * f₁ x ≤ M * (x - a) ^ 2 / 2 := (abs_le.mp hleft).2
  have hr1 : f x - f b + (b - x) * f₁ x ≤ M * (b - x) ^ 2 / 2 := by
    have := (abs_le.mp hright).1
    linarith
  have hcomb :
      (b - a) * f x ≤ (b - x) * f a + (x - a) * f b +
        M * (b - a) * (x - a) * (b - x) / 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hl1 (by linarith : 0 ≤ b - x)
    have hm2 := mul_le_mul_of_nonneg_left hr1 (by linarith : 0 ≤ x - a)
    nlinarith
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  rw [← le_div_iff₀' hba_pos] at hcomb
  refine hcomb.trans_eq ?_
  field_simp [hba_pos.ne']

/-- **Lemma `j:cert:bernstein`(iii), max-endpoint form (`main.tex`, line 911):**
if `a ≤ b` and `|f''| ≤ M` (`0 ≤ M`) on `[a, b]`, then for all `x ∈ [a, b]`,
`f x ≤ max (f a) (f b) + M * (b - a)^2 / 8`. -/
theorem c2_le_max_endpoints_add {f f₁ f₂ : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM0 : 0 ≤ M)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (f₂ t) t)
    (hM : ∀ t ∈ Icc a b, |f₂ t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    f x ≤ max (f a) (f b) + M * (b - a) ^ 2 / 8 := by
  by_cases hlt : a < b
  · refine (c2_le_linear_interp_add hlt hf hf₁ hM hx).trans ?_
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hw1 : 0 ≤ (b - x) / (b - a) := div_nonneg (by linarith [hx.2]) hba.le
    have hw2 : 0 ≤ (x - a) / (b - a) := div_nonneg (by linarith [hx.1]) hba.le
    have hw_sum : (b - x) / (b - a) + (x - a) / (b - a) = 1 := by
      field_simp [hba.ne']; ring
    have hlin_le : ((b - x) / (b - a)) * f a + ((x - a) / (b - a)) * f b ≤ max (f a) (f b) := by
      have m1 := mul_le_mul_of_nonneg_left (le_max_left (f a) (f b)) hw1
      have m2 := mul_le_mul_of_nonneg_left (le_max_right (f a) (f b)) hw2
      have m3 : ((b - x) / (b - a) + (x - a) / (b - a)) * max (f a) (f b) = max (f a) (f b) := by
        rw [hw_sum, one_mul]
      linarith
    have hquad_le : (x - a) * (b - x) ≤ (b - a) ^ 2 / 4 := by
      nlinarith [sq_nonneg (2 * x - a - b)]
    have hm_quad := mul_le_mul_of_nonneg_left hquad_le hM0
    linarith
  · have hab_eq : a = b := le_antisymm hab (not_lt.mp hlt)
    have hxa : x = a := le_antisymm (hx.2.trans hab_eq.symm.le) hx.1
    rw [hxa, ← hab_eq, sub_self]
    norm_num

/-- Uniform second-derivative bound `|Φ''(x)| = |gaussianDensityD1 x| < 1 / 4` (`main.tex`,
line 2674). -/
theorem abs_gaussianDensityD1_lt_quarter (x : ℝ) :
    |gaussianDensityD1 x| < 1 / 4 := by
  have hexp_ge : x ^ 2 * Real.exp (-(x ^ 2)) ≤ 1 / Real.exp 1 := by
    rw [le_div_iff₀ (Real.exp_pos 1)]
    have h1 := Real.add_one_le_exp (x ^ 2 - 1)
    have h2 : x ^ 2 ≤ Real.exp (x ^ 2 - 1) := by linarith
    have hm := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (1 - x ^ 2)).le
    have hlhs : x ^ 2 * Real.exp (-(x ^ 2)) * Real.exp 1 = x ^ 2 * Real.exp (1 - x ^ 2) := by
      rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    have hrhs : Real.exp (x ^ 2 - 1) * Real.exp (1 - x ^ 2) = 1 := by
      rw [← Real.exp_add, show x ^ 2 - 1 + (1 - x ^ 2) = 0 by ring, Real.exp_zero]
    rw [hlhs]
    exact hm.trans_eq hrhs
  have he1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg zero_le_one 4)
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have hpi : (3.14 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hd1_sq : gaussianDensityD1 x ^ 2 =
      x ^ 2 * Real.exp (-(x ^ 2)) / (2 * Real.pi) := by
    unfold gaussianDensityD1
    rw [gaussianPDFReal_std_eq x, gaussianPDFReal_zero_eq]
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hexp2 : Real.exp (-(x ^ 2 / 2)) ^ 2 = Real.exp (-(x ^ 2)) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have h2pi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [h2pi_ne]
    rw [hsq, hexp2]
    ring
  have hsq_lt : |gaussianDensityD1 x| ^ 2 < (1 / 4 : ℝ) ^ 2 := by
    rw [sq_abs, hd1_sq]
    have hinv_e : 1 / Real.exp 1 ≤ 3 / 8 :=
      (div_le_div_of_nonneg_left zero_le_one (by norm_num) he1).trans_eq (by norm_num)
    have hnum_le : x ^ 2 * Real.exp (-(x ^ 2)) ≤ 3 / 8 := hexp_ge.trans hinv_e
    calc
      x ^ 2 * Real.exp (-(x ^ 2)) / (2 * Real.pi)
        ≤ (3 / 8 : ℝ) / (2 * Real.pi) := div_le_div_of_nonneg_right hnum_le (by positivity)
      _ < (3 / 8 : ℝ) / (2 * 3.14) :=
          div_lt_div_of_pos_left (by norm_num) (by norm_num) (by linarith)
      _ < (1 / 4 : ℝ) ^ 2 := by norm_num
  nlinarith [abs_nonneg (gaussianDensityD1 x)]

/-- Explicit upper-tail Gaussian bound `(4 / 5 : ℝ) < gaussianCDF (25 / 16)`
(`main.tex`, line 2731). -/
theorem four_fifths_lt_gaussianCDF_25_16 :
    (4 / 5 : ℝ) < gaussianCDF (25 / 16 : ℝ) := by
  have hle := gaussianCDFRatLower_le 2 (25 / 16 : ℚ)
  have hlt : (4 / 5 : ℝ) < (gaussianCDFRatLower 2 (25 / 16 : ℚ) : ℝ) := by
    norm_num [gaussianCDFRatLower, gaussHalfIntRat, phi0RatLo, Finset.sum_range_succ,
      Nat.factorial]
  exact hlt.trans_le (by norm_num at hle ⊢; exact hle)

end BerryEsseen
