module

public import BerryEsseen.Probability.CountCellCertificate
public import BerryEsseen.Probability.FiveToNineLocalization
public import BerryEsseen.Analysis.GaussianDensityDerivatives
public import BerryEsseen.Analysis.TaylorRemainderBounds

/-!
# Analytical & Probabilistic Count Bounds for `n = 5..9` (`j:finite:numerical539`)

This module establishes the foundational analytical and probabilistic enclosures used by the
whole-cell 4D trapezoid + Lagrangian count certificate for `n = 5, 6, 7, 8, 9`:

1. **Zero-calculus polynomial and interval enclosures:**
   - Exact extrema of `v(p) = p (1 - p)` (`pq_mem_Icc_of_mem_Icc`),
     `v (1 - 2 v)` (`v_one_sub_two_v_mem_Icc`), and `p (1 - p) (1 - 2 p)` (`pq_one_sub_two_p_mem_Icc`).
   - Signed interval quotient enclosure (`div_mem_Icc_of_num_den_Icc`).
   - Exact sum-of-squares secant lower bound for `bernoulliDefectSq` (`bernoulliDefectSq_ge_min_sub`).
   - Convex quadratic minimization on `[s_l, s_u]` (`convex_quad_ge_on_Icc`), zero-calculus Taylor
     upper bound and convexity for `X ↦ X ^ (3 / 2 : ℝ)` (`rpow_three_halves_taylor_le`,
     `rpow_three_halves_le_convex_comb`), and 4-corner 2D rectangle LP duality (`rect2d_dual_le`,
     `rect2d_farkas_false`).

2. **Binomial PMF/CDF calculus and Bernoulli–Gaussian base bounds:**
   - Mode-aware binomial PMF upper bound (`binomial_term_le_mode_or_endpoints`), exact binomial CDF
     derivative (`hasDerivAt_signBinomCDF`), antitonicity, and second-derivative bound `n (n - 1)`.
   - Monotone, `h_m`-Taylor (`base_const_clean`), and 1st-order MVT + linear-`(s₀, s₁)`
     (`bernoulli_Bk_minus_Phi_s_affine`) bounds on `B_k(p) - Φ((k + u_l - n p) / (√n h))`.

3. **Quasiconcave cubic indicator majorant and `2`-of-`k` outgoing witness:**
   - Calculus-free polynomial factorization proving `(if d ≤ y then 1 else 0) ≤ (y - r)^2 (A - B y)`
     on `(-∞, R]` for `r < d < R` (`quasiconcaveCubic_ge_indicator`), yielding
     `prob_le_quasiconcave_cubic`, `prob_commonNoiseSum_le_quasiconcave_cubic`, and
     `prob_commonNoiseSum_gt_ge_one_sub_upper`.
   - Global $C^1$ antitone concave `2`-of-`3` witness `concaveF2` and `2`-of-`k` outgoing probability
     bound (`prob_commonNoiseSum_gt_ge_two_copies`), plus incoming Cantelli tangent and cubic-secant
     Chernoff product bounds.

4. **Product 4D trapezoid `Fin 4 × Fin 4` convex hull, concave `r_conc`, Lagrangian wrapper,
   and threshold outer-ray / integer+phase decomposition:**
   - Outward sign-noise range bounds (`signNoise_outward_bounds_of_ae_abs_le`),
   - 16-vertex product convex combination (`signNoise_moments_mem_trapezoid4D`) with exact
     componentwise-convex fourth-moment cross-term bound,
   - Concave `thirdAbsoluteMoment` lower bound (`rho_ge_r_conc_and_concave`),
   - `whole_cell_lagrangian_count_lt` wrapping `whole_cell_count_certificate` with `-λ₁ H_ρ - λ₂ H_def`,
   - Complete real-line threshold coverage (`outer_ray_neg_score_lt`, `outer_ray_pos_score_lt`,
     `threshold_rays_or_count_phase`, and `count_phase_shift_modes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal

namespace BerryEsseen

/-! ## 1. Zero-Calculus Polynomial, Quotient, and `X^{3/2}` Enclosures -/

/-- Exact interval enclosure `[v_l, v_u]` of `p * (1 - p)` on `p ∈ [p_l, p_u]`. -/
theorem pq_mem_Icc_of_mem_Icc {p_l p_u p : ℝ} (hp : p ∈ Icc p_l p_u) :
    p * (1 - p) ∈
      Icc (min (p_l * (1 - p_l)) (p_u * (1 - p_u)))
        (if p_l ≤ 1 / 2 ∧ 1 / 2 ≤ p_u then 1 / 4
         else max (p_l * (1 - p_l)) (p_u * (1 - p_u))) := by
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le (hp.1.trans hp.2) with h_eq | h_lt
    · have hp_eq : p = p_l := by linarith [hp.1, hp.2]
      rw [hp_eq, ← h_eq]
      exact min_le_left _ _
    · have hw : 0 < p_u - p_l := sub_pos.mpr h_lt
      set t : ℝ := (p - p_l) / (p_u - p_l)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) hw.le
      have ht1 : 0 ≤ 1 - t := by
        have : 1 - t = (p_u - p) / (p_u - p_l) := by dsimp [t]; field_simp [hw.ne']; ring
        rw [this]
        exact div_nonneg (sub_nonneg.mpr hp.2) hw.le
      have hid :
          p * (1 - p) - ((1 - t) * (p_l * (1 - p_l)) + t * (p_u * (1 - p_u))) =
            (p - p_l) * (p_u - p) := by
        dsimp [t]; field_simp [hw.ne']; ring
      have hnn : 0 ≤ (p - p_l) * (p_u - p) :=
        mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)
      set m := min (p_l * (1 - p_l)) (p_u * (1 - p_u))
      have hm1 : (1 - t) * m ≤ (1 - t) * (p_l * (1 - p_l)) :=
        mul_le_mul_of_nonneg_left (min_le_left _ _) ht1
      have hm2 : t * m ≤ t * (p_u * (1 - p_u)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
      linarith
  · split_ifs with hmid
    · nlinarith [sq_nonneg (p - 1 / 2)]
    · by_cases hpu : p_u ≤ 1 / 2
      · refine le_trans ?_ (le_max_right _ _)
        have : p_u * (1 - p_u) - p * (1 - p) = (p_u - p) * (1 - p - p_u) := by ring
        nlinarith [hp.2]
      · have hpl : 1 / 2 ≤ p_l := by
          by_contra hnot
          exact hmid ⟨le_of_not_ge hnot, le_of_not_ge hpu⟩
        refine le_trans ?_ (le_max_left _ _)
        have : p_l * (1 - p_l) - p * (1 - p) = (p - p_l) * (p + p_l - 1) := by ring
        nlinarith [hp.1]

/-- Exact monotonicity of `v ↦ v * (1 - 2 * v)` on `[0, 1 / 4]`: for `v ∈ [v_l, v_u]` with
`0 ≤ v_l` and `v_u ≤ 1 / 4`, its exact extrema on `[v_l, v_u]` are at `v_l` and `v_u`. -/
theorem v_one_sub_two_v_mem_Icc {v_l v_u v : ℝ}
    (_hvl : 0 ≤ v_l) (hvu : v_u ≤ 1 / 4) (hv : v ∈ Icc v_l v_u) :
    v * (1 - 2 * v) ∈ Icc (v_l * (1 - 2 * v_l)) (v_u * (1 - 2 * v_u)) := by
  refine ⟨?_, ?_⟩
  · have hid : v * (1 - 2 * v) - v_l * (1 - 2 * v_l) = (v - v_l) * (1 - 2 * (v + v_l)) := by ring
    nlinarith [hv.1, hv.2]
  · have hid : v_u * (1 - 2 * v_u) - v * (1 - 2 * v) = (v_u - v) * (1 - 2 * (v + v_u)) := by ring
    nlinarith [hv.1, hv.2]

/-- Zero-calculus SOS + monotonicity enclosure of `g(p) = p * (1 - p) * (1 - 2 * p)` on
`[p_l, p_u] ⊆ [0, 1]`, checking critical points `(3 ± √3) / 6` (where `g = ∓ √3 / 18`). -/
theorem pq_one_sub_two_p_mem_Icc {p_l p_u p : ℝ}
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1) (hp : p ∈ Icc p_l p_u) :
    let g : ℝ → ℝ := fun x => x * (1 - x) * (1 - 2 * x)
    let s : ℝ := Real.sqrt 3
    let c₁ : ℝ := (3 - s) / 6
    let c₂ : ℝ := (3 + s) / 6
    let lo_cand := if p_l ≤ c₂ ∧ c₂ ≤ p_u then min (-s / 18) (min (g p_l) (g p_u))
                   else min (g p_l) (g p_u)
    let hi_cand := if p_l ≤ c₁ ∧ c₁ ≤ p_u then max (s / 18) (max (g p_l) (g p_u))
                   else max (g p_l) (g p_u)
    g p ∈ Icc lo_cand hi_cand := by
  dsimp only
  set g : ℝ → ℝ := fun x => x * (1 - x) * (1 - 2 * x)
  set s : ℝ := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs_lo : (1732 / 1000 : ℝ) < s := by
    rw [show (1732 / 1000 : ℝ) = Real.sqrt ((1732 / 1000 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs_hi : s < (1733 / 1000 : ℝ) := by
    rw [show (1733 / 1000 : ℝ) = Real.sqrt ((1733 / 1000 : ℝ) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set c₁ : ℝ := (3 - s) / 6
  set c₂ : ℝ := (3 + s) / 6
  have hp0 : 0 ≤ p := hpl0.trans hp.1
  have hp1 : p ≤ 1 := hp.2.trans hpu1
  -- Global SOS bounds `-s / 18 ≤ g p ≤ s / 18` for all `p ∈ [0, 1]`:
  have hglob_hi : g p ≤ s / 18 := by
    have hsos : s / 18 - g p = 2 * (p - c₁) ^ 2 * ((3 + 2 * s) / 6 - p) := by
      dsimp [g, c₁]
      linear_combination ((1 - 2 * p) / 12 - s / 54) * hs2
    have hpos : 0 ≤ (3 + 2 * s) / 6 - p := by linarith
    have hnn : 0 ≤ 2 * (p - c₁) ^ 2 * ((3 + 2 * s) / 6 - p) :=
      mul_nonneg (by positivity) hpos
    linarith
  have hglob_lo : -s / 18 ≤ g p := by
    have hsos : g p - (-s / 18) = 2 * (p - c₂) ^ 2 * (p - (3 - 2 * s) / 6) := by
      dsimp [g, c₂]
      linear_combination ((2 * p - 1) / 12 - s / 54) * hs2
    have hpos : 0 ≤ p - (3 - 2 * s) / 6 := by linarith
    have hnn : 0 ≤ 2 * (p - c₂) ^ 2 * (p - (3 - 2 * s) / 6) :=
      mul_nonneg (by positivity) hpos
    linarith
  -- Difference factorization:
  -- `g b - g a = (b - a) * (1 - 3 (a + b) + 2 (a^2 + a b + b^2))`
  -- where `1 - 3 (a + b) + 2 (a^2 + a b + b^2) = 6 * ((a + b)/2 - c₁) * ((a + b)/2 - c₂) + (b - a)^2 / 2`!
  have hdiff_id : ∀ a b : ℝ,
      g b - g a =
        (b - a) * (6 * ((a + b) / 2 - c₁) * ((a + b) / 2 - c₂) + (b - a) ^ 2 / 2) := by
    intro a b
    dsimp [g, c₁, c₂]
    linear_combination ((b - a) / 6) * hs2
  -- On `[c₁, c₂]`, `g b ≤ g a` when `c₁ ≤ a ≤ b ≤ c₂`:
  have hdec_mid : ∀ a b : ℝ, c₁ ≤ a → a ≤ b → b ≤ c₂ → g b ≤ g a := by
    intro a b ha hab hb
    have hid2 :
        g a - g b =
          (b - a) *
            (2 * (c₂ - b) * (b - c₁) + 2 * (c₂ - a) * (a - c₁) +
              2 * ((c₂ - b) * (a - c₁) + (c₂ - a) * (b - c₁)) / 2 +
              ((c₂ - a) * (b - c₁) + (c₂ - b) * (a - c₁)) * 0) := by
      dsimp [g, c₁, c₂]
      linear_combination (-(b - a) / 6) * hs2
    have hnn1 : 0 ≤ c₂ - b := sub_nonneg.mpr hb
    have hnn2 : 0 ≤ b - c₁ := sub_nonneg.mpr (ha.trans hab)
    have hnn3 : 0 ≤ c₂ - a := sub_nonneg.mpr (hab.trans hb)
    have hnn4 : 0 ≤ a - c₁ := sub_nonneg.mpr ha
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    have hbrack :
        0 ≤ 2 * (c₂ - b) * (b - c₁) + 2 * (c₂ - a) * (a - c₁) +
          2 * ((c₂ - b) * (a - c₁) + (c₂ - a) * (b - c₁)) / 2 +
          ((c₂ - a) * (b - c₁) + (c₂ - b) * (a - c₁)) * 0 := by positivity
    have hsub_nn : 0 ≤ g a - g b := by
      rw [hid2]
      exact mul_nonneg hba hbrack
    linarith
  have hinc_lo : ∀ a b : ℝ, a ≤ b → b ≤ c₁ → g a ≤ g b := by
    intro a b hab hb
    rw [← sub_nonneg, hdiff_id a b]
    have h1 : (a + b) / 2 - c₁ ≤ 0 := by linarith
    have h2 : (a + b) / 2 - c₂ ≤ 0 := by dsimp [c₁, c₂] at hb ⊢; linarith
    have hprod : 0 ≤ 6 * ((a + b) / 2 - c₁) * ((a + b) / 2 - c₂) := by nlinarith
    exact mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hprod (by positivity))
  have hinc_hi : ∀ a b : ℝ, c₂ ≤ a → a ≤ b → g a ≤ g b := by
    intro a b ha hab
    rw [← sub_nonneg, hdiff_id a b]
    have h1 : 0 ≤ (a + b) / 2 - c₁ := by dsimp [c₁, c₂] at ha ⊢; linarith
    have h2 : 0 ≤ (a + b) / 2 - c₂ := by linarith
    have hprod : 0 ≤ 6 * ((a + b) / 2 - c₁) * ((a + b) / 2 - c₂) := by positivity
    exact mul_nonneg (sub_nonneg.mpr hab) (add_nonneg hprod (by positivity))
  refine ⟨?_, ?_⟩
  · split_ifs with hc2
    · exact (min_le_left _ _).trans hglob_lo
    · by_cases hpu_c2 : p_u ≤ c₂
      · by_cases hp_c1 : p ≤ c₁
        · exact (min_le_left _ _).trans (hinc_lo p_l p hp.1 hp_c1)
        · exact (min_le_right _ _).trans (hdec_mid p p_u (le_of_not_ge hp_c1) hp.2 hpu_c2)
      · have hpl_c2 : c₂ ≤ p_l := by
          by_contra hnot
          exact hc2 ⟨le_of_not_ge hnot, le_of_not_ge hpu_c2⟩
        exact (min_le_left _ _).trans (hinc_hi p_l p hpl_c2 hp.1)
  · split_ifs with hc1
    · exact hglob_hi.trans (le_max_left _ _)
    · by_cases hpu_c1 : p_u ≤ c₁
      · exact (hinc_lo p p_u hp.2 hpu_c1).trans (le_max_right _ _)
      · have hpl_c1 : c₁ ≤ p_l := by
          by_contra hnot
          exact hc1 ⟨le_of_not_ge hnot, le_of_not_ge hpu_c1⟩
        by_cases hp_c2 : p ≤ c₂
        · exact (hdec_mid p_l p hpl_c1 hp.1 hp_c2).trans (le_max_left _ _)
        · exact (hinc_hi p p_u (le_of_not_ge hp_c2) hp.2).trans (le_max_right _ _)

/-- Exact signed interval quotient enclosure for `num ∈ [n_lo, n_hi]` and
`den ∈ [d_lo, d_hi]` with `0 < d_lo ≤ d_hi` (used in `beta_bounds`, `gl/gu`, `r_conc`). -/
theorem div_mem_Icc_of_num_den_Icc {n_lo n_hi d_lo d_hi num den : ℝ}
    (hd_pos : 0 < d_lo) (hn : num ∈ Icc n_lo n_hi) (hd : den ∈ Icc d_lo d_hi) :
    num / den ∈
      Icc (if 0 ≤ n_lo then n_lo / d_hi else n_lo / d_lo)
          (if 0 ≤ n_hi then n_hi / d_lo else n_hi / d_hi) := by
  have hden_pos : 0 < den := hd_pos.trans_le hd.1
  have hdhi_pos : 0 < d_hi := hden_pos.trans_le hd.2
  refine ⟨?_, ?_⟩
  · split_ifs with hn0
    · calc
        n_lo / d_hi ≤ n_lo / den := div_le_div_of_nonneg_left hn0 hden_pos hd.2
        _ ≤ num / den := div_le_div_of_nonneg_right hn.1 hden_pos.le
    · have hn_neg : n_lo < 0 := lt_of_not_ge hn0
      have h1 : n_lo / d_lo ≤ n_lo / den := by
        rw [div_le_div_iff₀ hd_pos hden_pos]
        nlinarith [hd.1]
      exact h1.trans (div_le_div_of_nonneg_right hn.1 hden_pos.le)
  · split_ifs with hn0
    · calc
        num / den ≤ n_hi / den := div_le_div_of_nonneg_right hn.2 hden_pos.le
        _ ≤ n_hi / d_lo := div_le_div_of_nonneg_left hn0 hd_pos hd.1
    · have hn_neg : n_hi < 0 := lt_of_not_ge hn0
      have h1 : n_hi / den ≤ n_hi / d_hi := by
        rw [div_le_div_iff₀ hden_pos hdhi_pos]
        nlinarith [hd.2]
      exact (div_le_div_of_nonneg_right hn.2 hden_pos.le).trans h1

/-- Zero-calculus SOS lower bound for `bernoulliDefectSq σ p` on `p ∈ [p_l, p_u]` (`3 ≤ σ`):
`(1 - t) B_σ(p_l) + t B_σ(p_u) - B_σ(p) ≤ (25 / 32) (p_u - p_l)^2`, hence
`min (B_σ(p_l)) (B_σ(p_u)) - (11 / 10) (p_u - p_l)^2 ≤ B_σ(p)`. -/
theorem bernoulliDefectSq_ge_min_sub {σ p_l p_u p : ℝ}
    (hσ : 3 ≤ σ) (hp : p ∈ Icc p_l p_u) :
    min (bernoulliDefectSq σ p_l) (bernoulliDefectSq σ p_u) -
        (25 / 32 : ℝ) * (p_u - p_l) ^ 2 ≤
      bernoulliDefectSq σ p := by
  rcases eq_or_lt_of_le (hp.1.trans hp.2) with h_eq | h_lt
  · have hp_eq : p = p_l := by linarith [hp.1, hp.2]
    rw [hp_eq, ← h_eq]
    simp
  · have hw : 0 < p_u - p_l := sub_pos.mpr h_lt
    set t : ℝ := (p - p_l) / (p_u - p_l)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hp.1) hw.le
    have ht1 : 0 ≤ 1 - t := by
      have : 1 - t = (p_u - p) / (p_u - p_l) := by dsimp [t]; field_simp [hw.ne']; ring
      rw [this]
      exact div_nonneg (sub_nonneg.mpr hp.2) hw.le
    have hp_comb : (1 - t) * p_l + t * p_u = p := by
      dsimp [t]; field_simp [hw.ne']; ring
    set S : ℝ := p_l + p_u + p
    -- Exact polynomial secant identity:
    have hsec :
        (1 - t) * bernoulliDefectSq σ p_l + t * bernoulliDefectSq σ p_u -
            bernoulliDefectSq σ ((1 - t) * p_l + t * p_u) =
          t * (1 - t) * (p_u - p_l) ^ 2 *
            (-(3 * σ + 3) + (4 * σ + 10) * S -
              (2 * σ + 6) *
                ((2 / 3 : ℝ) * S ^ 2 +
                  (1 / 6 : ℝ) * ((p_l - p_u) ^ 2 + (p_l - p) ^ 2 + (p_u - p) ^ 2))) := by
      rw [hp_comb]
      unfold bernoulliDefectSq
      dsimp [S, t]
      field_simp [hw.ne']
      ring
    rw [hp_comb] at hsec
    have hS_ub :
        -(3 * σ + 3) + (4 * σ + 10) * S - (2 * σ + 6) * ((2 / 3 : ℝ) * S ^ 2) ≤
          (25 / 8 : ℝ) := by
      have hsq :
          0 ≤ (4 * (2 * σ + 6) * S - 3 * (4 * σ + 10)) ^ 2 + 6 * (σ - 3) := by
        nlinarith [sq_nonneg (4 * (2 * σ + 6) * S - 3 * (4 * σ + 10))]
      have hid_q :
          (25 / 8 : ℝ) -
              (-(3 * σ + 3) + (4 * σ + 10) * S - (2 * σ + 6) * ((2 / 3 : ℝ) * S ^ 2)) =
            ((4 * (2 * σ + 6) * S - 3 * (4 * σ + 10)) ^ 2 + 6 * (σ - 3)) /
              (24 * (2 * σ + 6)) := by
        field_simp [(by linarith : (2 * σ + 6) ≠ 0)]
        ring
      have hnn_q :
          0 ≤ ((4 * (2 * σ + 6) * S - 3 * (4 * σ + 10)) ^ 2 + 6 * (σ - 3)) /
            (24 * (2 * σ + 6)) :=
        div_nonneg hsq (by linarith)
      linarith
    have hinner_le :
        -(3 * σ + 3) + (4 * σ + 10) * S -
            (2 * σ + 6) *
              ((2 / 3 : ℝ) * S ^ 2 +
                (1 / 6 : ℝ) * ((p_l - p_u) ^ 2 + (p_l - p) ^ 2 + (p_u - p) ^ 2)) ≤
          25 / 8 := by
      have hextra :
          0 ≤ (2 * σ + 6) *
            ((1 / 6 : ℝ) * ((p_l - p_u) ^ 2 + (p_l - p) ^ 2 + (p_u - p) ^ 2)) :=
        mul_nonneg (by linarith) (by positivity)
      linarith
    have htt : t * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg (t - 1 / 2)]
    have hsec_le :
        (1 - t) * bernoulliDefectSq σ p_l + t * bernoulliDefectSq σ p_u -
            bernoulliDefectSq σ p ≤
          (25 / 32 : ℝ) * (p_u - p_l) ^ 2 := by
      rw [hsec]
      have h1 :
          t * (1 - t) * (p_u - p_l) ^ 2 *
              (-(3 * σ + 3) + (4 * σ + 10) * S -
                (2 * σ + 6) *
                  ((2 / 3 : ℝ) * S ^ 2 +
                    (1 / 6 : ℝ) * ((p_l - p_u) ^ 2 + (p_l - p) ^ 2 + (p_u - p) ^ 2))) ≤
            t * (1 - t) * (p_u - p_l) ^ 2 * (25 / 8 : ℝ) :=
        mul_le_mul_of_nonneg_left hinner_le (mul_nonneg (mul_nonneg ht0 ht1) (sq_nonneg _))
      have h2 :
          t * (1 - t) * (p_u - p_l) ^ 2 * (25 / 8 : ℝ) ≤
            (1 / 4 : ℝ) * (p_u - p_l) ^ 2 * (25 / 8 : ℝ) := by
        nlinarith [sq_nonneg (p_u - p_l)]
      linarith
    set m := min (bernoulliDefectSq σ p_l) (bernoulliDefectSq σ p_u)
    have hm1 : (1 - t) * m ≤ (1 - t) * bernoulliDefectSq σ p_l :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) ht1
    have hm2 : t * m ≤ t * bernoulliDefectSq σ p_u :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) ht0
    linarith

/-- Branch-safe lower bound on a convex quadratic `A * s^2 + B * s` over `s ∈ [s_l, s_u]`
(`0 ≤ A`):
- if `0 ≤ 2 * A * s_l + B`, then `A * s_l^2 + B * s_l ≤ A * s^2 + B * s`;
- if `2 * A * s_u + B ≤ 0`, then `A * s_u^2 + B * s_u ≤ A * s^2 + B * s`;
- for any `0 < A` and ALL `s : ℝ`, `-B^2 / (4 * A) ≤ A * s^2 + B * s`. -/
theorem convex_quad_ge_on_Icc {A B s_l s_u s : ℝ} (hA : 0 ≤ A) (hs : s ∈ Icc s_l s_u) :
    (0 ≤ 2 * A * s_l + B → A * s_l ^ 2 + B * s_l ≤ A * s ^ 2 + B * s) ∧
      (2 * A * s_u + B ≤ 0 → A * s_u ^ 2 + B * s_u ≤ A * s ^ 2 + B * s) ∧
      (0 < A → -B ^ 2 / (4 * A) ≤ A * s ^ 2 + B * s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlo
    have hid : A * s ^ 2 + B * s - (A * s_l ^ 2 + B * s_l) =
        (s - s_l) * (A * (s - s_l) + (2 * A * s_l + B)) := by ring
    have hnn : 0 ≤ (s - s_l) * (A * (s - s_l) + (2 * A * s_l + B)) :=
      mul_nonneg (sub_nonneg.mpr hs.1)
        (add_nonneg (mul_nonneg hA (sub_nonneg.mpr hs.1)) hlo)
    linarith
  · intro hhi
    have hid : A * s ^ 2 + B * s - (A * s_u ^ 2 + B * s_u) =
        (s_u - s) * (A * (s_u - s) - (2 * A * s_u + B)) := by ring
    have hnn : 0 ≤ (s_u - s) * (A * (s_u - s) - (2 * A * s_u + B)) :=
      mul_nonneg (sub_nonneg.mpr hs.2)
        (add_nonneg (mul_nonneg hA (sub_nonneg.mpr hs.2)) (by linarith))
    linarith
  · intro hA_pos
    have hid : A * s ^ 2 + B * s - (-B ^ 2 / (4 * A)) =
        A * (s + B / (2 * A)) ^ 2 := by
      field_simp [hA_pos.ne']
      ring
    nlinarith [sq_nonneg (s + B / (2 * A))]

/-- Zero-calculus second-order Taylor upper bound for `X ^ (3 / 2 : ℝ)` (`0 < X_lo ≤ X`,
`X_lo ≤ X_m`, `|X - X_m| ≤ dX`):
`X ^ (3 / 2) ≤ X_m ^ (3 / 2) + (3 / 2) * √X_m * (X - X_m) + (3 / (8 * √X_lo)) * dX ^ 2`. -/
theorem rpow_three_halves_taylor_le {X_lo X_m X dX : ℝ}
    (hX_lo : 0 < X_lo) (hX : X_lo ≤ X) (hXm : X_lo ≤ X_m)
    (hdX : |X - X_m| ≤ dX) :
    X ^ (3 / 2 : ℝ) ≤
      X_m ^ (3 / 2 : ℝ) + (3 / 2 : ℝ) * Real.sqrt X_m * (X - X_m) +
        (3 / (8 * Real.sqrt X_lo)) * dX ^ 2 := by
  set l : ℝ := Real.sqrt X_lo
  set m : ℝ := Real.sqrt X_m
  set x : ℝ := Real.sqrt X
  have hl_pos : 0 < l := Real.sqrt_pos.mpr hX_lo
  have hlx : l ≤ x := Real.sqrt_le_sqrt hX
  have hlm : l ≤ m := Real.sqrt_le_sqrt hXm
  have hx2 : x ^ 2 = X := Real.sq_sqrt (hX_lo.le.trans hX)
  have hm2 : m ^ 2 = X_m := Real.sq_sqrt (hX_lo.le.trans hXm)
  have hx3 : X ^ (3 / 2 : ℝ) = x ^ 3 := by
    calc X ^ (3 / 2 : ℝ) = X * Real.sqrt X := rpow_three_halves_eq_mul_sqrt (hX_lo.le.trans hX)
      _ = X * x := rfl
      _ = x ^ 2 * x := by rw [← hx2]
      _ = x ^ 3 := by ring
  have hm3 : X_m ^ (3 / 2 : ℝ) = m ^ 3 := by
    calc X_m ^ (3 / 2 : ℝ) = X_m * Real.sqrt X_m := rpow_three_halves_eq_mul_sqrt (hX_lo.le.trans hXm)
      _ = X_m * m := rfl
      _ = m ^ 2 * m := by rw [← hm2]
      _ = m ^ 3 := by ring
  rw [hx3, hm3]
  have hid :
      m ^ 3 + (3 / 2 : ℝ) * m * (x ^ 2 - m ^ 2) +
          (3 / (8 * l)) * (x ^ 2 - m ^ 2) ^ 2 - x ^ 3 =
        (x - m) ^ 2 / (8 * l) *
          (l * (4 * (x - l) + 8 * (m - l)) + 3 * ((x - l) + (m - l)) ^ 2) := by
    field_simp [hl_pos.ne']
    ring
  have hnn :
      0 ≤ (x - m) ^ 2 / (8 * l) *
        (l * (4 * (x - l) + 8 * (m - l)) + 3 * ((x - l) + (m - l)) ^ 2) := by
    refine mul_nonneg (by positivity) ?_
    have hu : 0 ≤ x - l := sub_nonneg.mpr hlx
    have hv : 0 ≤ m - l := sub_nonneg.mpr hlm
    positivity
  have hdX_sq : (X - X_m) ^ 2 ≤ dX ^ 2 := by
    rw [← sq_abs (X - X_m)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdX 2
  have hstep1 : x ^ 3 ≤ m ^ 3 + (3 / 2 : ℝ) * m * (X - X_m) + (3 / (8 * l)) * (X - X_m) ^ 2 := by
    rw [← hx2, ← hm2]
    linarith
  have hstep2 : (3 / (8 * l)) * (X - X_m) ^ 2 ≤ (3 / (8 * l)) * dX ^ 2 :=
    mul_le_mul_of_nonneg_left hdX_sq (by positivity)
  linarith

/-- Zero-calculus Jensen inequality for `X ↦ X ^ (3 / 2 : ℝ)` on `[0, ∞)` over any finite
convex combination. -/
theorem rpow_three_halves_le_convex_comb {ι : Type*} (V : Finset ι)
    (w X : ι → ℝ) (hw_nn : ∀ v ∈ V, 0 ≤ w v) (hw_sum : (∑ v ∈ V, w v) = 1)
    (hX_nn : ∀ v ∈ V, 0 ≤ X v) :
    (∑ v ∈ V, w v * X v) ^ (3 / 2 : ℝ) ≤ ∑ v ∈ V, w v * (X v) ^ (3 / 2 : ℝ) := by
  set S : ℝ := ∑ v ∈ V, w v * X v
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v hv => mul_nonneg (hw_nn v hv) (hX_nn v hv)
  set m : ℝ := Real.sqrt S
  have hm_nn : 0 ≤ m := Real.sqrt_nonneg S
  have hm2 : m ^ 2 = S := Real.sq_sqrt hS_nn
  have hS3 : S ^ (3 / 2 : ℝ) = m ^ 3 := by
    calc S ^ (3 / 2 : ℝ) = S * Real.sqrt S := rpow_three_halves_eq_mul_sqrt hS_nn
      _ = S * m := rfl
      _ = m ^ 2 * m := by rw [← hm2]
      _ = m ^ 3 := by ring
  -- Pointwise tangent lower bound: `x^3 ≥ m^3 + (3/2) m (x^2 - m^2)` for all `x ≥ 0, m ≥ 0`!
  have hpt : ∀ v ∈ V,
      m ^ 3 + (3 / 2 : ℝ) * m * (X v - S) ≤ (X v) ^ (3 / 2 : ℝ) := by
    intro v hv
    set x : ℝ := Real.sqrt (X v)
    have hx_nn : 0 ≤ x := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = X v := Real.sq_sqrt (hX_nn v hv)
    have hx3 : (X v) ^ (3 / 2 : ℝ) = x ^ 3 := by
      calc (X v) ^ (3 / 2 : ℝ) = X v * Real.sqrt (X v) := rpow_three_halves_eq_mul_sqrt (hX_nn v hv)
        _ = X v * x := rfl
        _ = x ^ 2 * x := by rw [← hx2]
        _ = x ^ 3 := by ring
    rw [hx3, ← hx2, ← hm2]
    have hid : x ^ 3 - (m ^ 3 + (3 / 2 : ℝ) * m * (x ^ 2 - m ^ 2)) =
        (x - m) ^ 2 * (x + m / 2) := by ring
    have hnn : 0 ≤ (x - m) ^ 2 * (x + m / 2) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hsum_le := Finset.sum_le_sum fun v hv =>
    mul_le_mul_of_nonneg_left (hpt v hv) (hw_nn v hv)
  have hlhs :
      (∑ v ∈ V, w v * (m ^ 3 + (3 / 2 : ℝ) * m * (X v - S))) = m ^ 3 := by
    have : ∀ v, w v * (m ^ 3 + (3 / 2 : ℝ) * m * (X v - S)) =
        m ^ 3 * w v + (3 / 2 : ℝ) * m * (w v * X v) - (3 / 2 : ℝ) * m * S * w v :=
      fun v => by ring
    simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hw_sum]
    dsimp [S]
    ring
  rw [hS3, ← hlhs]
  exact hsum_le

/-- 4-corner 2D rectangle convexity bound: for any function `g : ℝ → ℝ → ℝ` that is convex in each
coordinate separately (in particular any sum of affine terms and `c * |a x + b y|` with `c ≥ 0`),
its value at `(x, y) ∈ [x_l, x_u] × [y_l, y_u]` is at most the maximum over the 4 corners. -/
theorem rect2d_biconvex_le {g : ℝ → ℝ → ℝ}
    (hx_conv : ∀ y t, 0 ≤ t → t ≤ 1 → ∀ x₁ x₂,
      g ((1 - t) * x₁ + t * x₂) y ≤ (1 - t) * g x₁ y + t * g x₂ y)
    (hy_conv : ∀ x s, 0 ≤ s → s ≤ 1 → ∀ y₁ y₂,
      g x ((1 - s) * y₁ + s * y₂) ≤ (1 - s) * g x y₁ + s * g x y₂)
    {x_l x_u y_l y_u x y M : ℝ}
    (hx : x ∈ Icc x_l x_u) (hy : y ∈ Icc y_l y_u)
    (h00 : g x_l y_l ≤ M) (h01 : g x_l y_u ≤ M)
    (h10 : g x_u y_l ≤ M) (h11 : g x_u y_u ≤ M) :
    g x y ≤ M := by
  have hx_seg : ∀ y₀, g x_l y₀ ≤ M → g x_u y₀ ≤ M → g x y₀ ≤ M := by
    intro y₀ h0 h1
    rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
    · have : x = x_l := by linarith [hx.1, hx.2]
      rwa [this]
    · set t : ℝ := (x - x_l) / (x_u - x_l)
      have hw : 0 < x_u - x_l := sub_pos.mpr hlt
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hw.le
      have ht1 : t ≤ 1 := (div_le_one hw).mpr (by linarith [hx.2])
      have hx_eq : (1 - t) * x_l + t * x_u = x := by dsimp [t]; field_simp [hw.ne']; ring
      have hc := hx_conv y₀ t ht0 ht1 x_l x_u
      rw [hx_eq] at hc
      have hm1 := mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr ht1)
      have hm2 := mul_le_mul_of_nonneg_left h1 ht0
      linarith
  have hy_l : g x y_l ≤ M := hx_seg y_l h00 h10
  have hy_u : g x y_u ≤ M := hx_seg y_u h01 h11
  rcases eq_or_lt_of_le (hy.1.trans hy.2) with heq | hlt
  · have : y = y_l := by linarith [hy.1, hy.2]
    rwa [this]
  · set s : ℝ := (y - y_l) / (y_u - y_l)
    have hw : 0 < y_u - y_l := sub_pos.mpr hlt
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hy.1) hw.le
    have hs1 : s ≤ 1 := (div_le_one hw).mpr (by linarith [hy.2])
    have hy_eq : (1 - s) * y_l + s * y_u = y := by dsimp [s]; field_simp [hw.ne']; ring
    have hc := hy_conv x s hs0 hs1 y_l y_u
    rw [hy_eq] at hc
    have hm1 := mul_le_mul_of_nonneg_left hy_l (sub_nonneg.mpr hs1)
    have hm2 := mul_le_mul_of_nonneg_left hy_u hs0
    linarith

/-- 4-corner LP dual upper bound on `c_x * x + c_y * y + c_abs * |x + sgn * y|` over
`(x, y) ∈ [x_l, x_u] × [y_l, y_u]` subject to two linear half-planes
`a₁ * x + b₁ * y ≤ rhs₁` and `a₂ * x + b₂ * y ≤ rhs₂` (replaces 2D polygon clipping with
exact LP strong duality!). -/
theorem rect2d_dual_le {x_l x_u y_l y_u x y : ℝ}
    (hx : x ∈ Icc x_l x_u) (hy : y ∈ Icc y_l y_u)
    {a₁ b₁ rhs₁ a₂ b₂ rhs₂ : ℝ}
    (h1 : a₁ * x + b₁ * y ≤ rhs₁) (h2 : a₂ * x + b₂ * y ≤ rhs₂)
    {c_x c_y c_abs sgn lam₁ lam₂ M : ℝ}
    (hc_abs : 0 ≤ c_abs) (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (h00 : c_x * x_l + c_y * y_l + c_abs * |x_l + sgn * y_l| -
      lam₁ * (a₁ * x_l + b₁ * y_l - rhs₁) - lam₂ * (a₂ * x_l + b₂ * y_l - rhs₂) ≤ M)
    (h01 : c_x * x_l + c_y * y_u + c_abs * |x_l + sgn * y_u| -
      lam₁ * (a₁ * x_l + b₁ * y_u - rhs₁) - lam₂ * (a₂ * x_l + b₂ * y_u - rhs₂) ≤ M)
    (h10 : c_x * x_u + c_y * y_l + c_abs * |x_u + sgn * y_l| -
      lam₁ * (a₁ * x_u + b₁ * y_l - rhs₁) - lam₂ * (a₂ * x_u + b₂ * y_l - rhs₂) ≤ M)
    (h11 : c_x * x_u + c_y * y_u + c_abs * |x_u + sgn * y_u| -
      lam₁ * (a₁ * x_u + b₁ * y_u - rhs₁) - lam₂ * (a₂ * x_u + b₂ * y_u - rhs₂) ≤ M) :
    c_x * x + c_y * y + c_abs * |x + sgn * y| ≤ M := by
  let g : ℝ → ℝ → ℝ := fun u v =>
    c_x * u + c_y * v + c_abs * |u + sgn * v| -
      lam₁ * (a₁ * u + b₁ * v - rhs₁) - lam₂ * (a₂ * u + b₂ * v - rhs₂)
  have hg_le : g x y ≤ M := by
    refine rect2d_biconvex_le ?_ ?_ hx hy h00 h01 h10 h11
    · intro v t ht0 ht1 u₁ u₂
      dsimp [g]
      have habs :
          |((1 - t) * u₁ + t * u₂) + sgn * v| ≤
            (1 - t) * |u₁ + sgn * v| + t * |u₂ + sgn * v| := by
        have hid : ((1 - t) * u₁ + t * u₂) + sgn * v =
            (1 - t) * (u₁ + sgn * v) + t * (u₂ + sgn * v) := by ring
        rw [hid]
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0])
      have hm := mul_le_mul_of_nonneg_left habs hc_abs
      linarith
    · intro u s hs0 hs1 v₁ v₂
      dsimp [g]
      have habs :
          |u + sgn * ((1 - s) * v₁ + s * v₂)| ≤
            (1 - s) * |u + sgn * v₁| + s * |u + sgn * v₂| := by
        have hid : u + sgn * ((1 - s) * v₁ + s * v₂) =
            (1 - s) * (u + sgn * v₁) + s * (u + sgn * v₂) := by ring
        rw [hid]
        exact (abs_add_le _ _).trans_eq (by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1), abs_of_nonneg hs0])
      have hm := mul_le_mul_of_nonneg_left habs hc_abs
      linarith
  dsimp [g] at hg_le
  have hp1 : lam₁ * (a₁ * x + b₁ * y - rhs₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam₁ (sub_nonpos.mpr h1)
  have hp2 : lam₂ * (a₂ * x + b₂ * y - rhs₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam₂ (sub_nonpos.mpr h2)
  linarith only [hg_le, hp1, hp2]

/-- 4-corner Farkas certificate proving emptiness of `[x_l, x_u] × [y_l, y_u]` intersected with
`a₁ * x + b₁ * y ≤ rhs₁` and `a₂ * x + b₂ * y ≤ rhs₂`. -/
theorem rect2d_farkas_false {x_l x_u y_l y_u x y : ℝ}
    (hx : x ∈ Icc x_l x_u) (hy : y ∈ Icc y_l y_u)
    {a₁ b₁ rhs₁ a₂ b₂ rhs₂ lam₁ lam₂ : ℝ}
    (h1 : a₁ * x + b₁ * y ≤ rhs₁) (h2 : a₂ * x + b₂ * y ≤ rhs₂)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (h00 : 0 < lam₁ * (a₁ * x_l + b₁ * y_l - rhs₁) + lam₂ * (a₂ * x_l + b₂ * y_l - rhs₂))
    (h01 : 0 < lam₁ * (a₁ * x_l + b₁ * y_u - rhs₁) + lam₂ * (a₂ * x_l + b₂ * y_u - rhs₂))
    (h10 : 0 < lam₁ * (a₁ * x_u + b₁ * y_l - rhs₁) + lam₂ * (a₂ * x_u + b₂ * y_l - rhs₂))
    (h11 : 0 < lam₁ * (a₁ * x_u + b₁ * y_u - rhs₁) + lam₂ * (a₂ * x_u + b₂ * y_u - rhs₂)) :
    False := by
  let F : ℝ → ℝ → ℝ := fun u v =>
    lam₁ * (a₁ * u + b₁ * v - rhs₁) + lam₂ * (a₂ * u + b₂ * v - rhs₂)
  have hseg_y : ∀ u : ℝ, 0 < F u y_l → 0 < F u y_u → 0 < F u y := by
    intro u hyl hyu
    rcases eq_or_lt_of_le (hy.1.trans hy.2) with heq | hlt
    · have : y = y_l := by linarith [hy.1, hy.2]
      rwa [this]
    · set β := (y - y_l) / (y_u - y_l)
      have hβ0 : 0 ≤ β := div_nonneg (sub_nonneg.mpr hy.1) (sub_pos.mpr hlt).le
      have hβ1 : 0 ≤ 1 - β := by
        have : 1 - β = (y_u - y) / (y_u - y_l) := by dsimp [β]; field_simp [(sub_pos.mpr hlt).ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hy.2) (sub_pos.mpr hlt).le
      have hy_eq : (1 - β) * y_l + β * y_u = y := by
        dsimp [β]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have haff : F u y = (1 - β) * F u y_l + β * F u y_u := by
        rw [← hy_eq]; dsimp [F]; ring
      rw [haff]
      rcases eq_or_lt_of_le hβ0 with h0 | hpos
      · rw [← h0]; simp [hyl]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hβ1 hyl.le) (mul_pos hpos hyu)
  have hx_l_pos : 0 < F x_l y := hseg_y x_l h00 h01
  have hx_u_pos : 0 < F x_u y := hseg_y x_u h10 h11
  have hxy_pos : 0 < F x y := by
    rcases eq_or_lt_of_le (hx.1.trans hx.2) with heq | hlt
    · have : x = x_l := by linarith [hx.1, hx.2]
      rwa [this]
    · set α := (x - x_l) / (x_u - x_l)
      have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hlt).le
      have hα1 : 0 ≤ 1 - α := by
        have : 1 - α = (x_u - x) / (x_u - x_l) := by dsimp [α]; field_simp [(sub_pos.mpr hlt).ne']; ring
        rw [this]; exact div_nonneg (sub_nonneg.mpr hx.2) (sub_pos.mpr hlt).le
      have hx_eq : (1 - α) * x_l + α * x_u = x := by
        dsimp [α]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have haff : F x y = (1 - α) * F x_l y + α * F x_u y := by
        rw [← hx_eq]; dsimp [F]; ring
      rw [haff]
      rcases eq_or_lt_of_le hα0 with h0 | hpos
      · rw [← h0]; simp [hx_l_pos]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hα1 hx_l_pos.le) (mul_pos hpos hx_u_pos)
  have hp1 : lam₁ * (a₁ * x + b₁ * y - rhs₁) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam₁ (sub_nonpos.mpr h1)
  have hp2 : lam₂ * (a₂ * x + b₂ * y - rhs₂) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hlam₂ (sub_nonpos.mpr h2)
  dsimp [F] at hxy_pos
  linarith only [hxy_pos, hp1, hp2]

/-! ## 2. Binomial PMF Upper Bound, Binomial CDF Calculus, and Base Bounds -/

/-- Mode-aware upper bound on `signBinomWeight n p j` over `p ∈ [p_l, p_u] ⊆ [0, 1]`. -/
theorem binomial_term_le_mode_or_endpoints {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    {p_l p_u p : ℝ} (hpl : 0 ≤ p_l) (hpu : p_u ≤ 1) (hp : p ∈ Icc p_l p_u) :
    signBinomWeight n p j ≤
      if p_l ≤ (j : ℝ) / (n : ℝ) ∧ (j : ℝ) / (n : ℝ) ≤ p_u then
        signBinomWeight n ((j : ℝ) / (n : ℝ)) j
      else
        max (signBinomWeight n p_l j) (signBinomWeight n p_u j) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun x => x ^ j * (1 - x) ^ (n - j)
  have hg_mono_lo : ∀ a b : ℝ, 0 ≤ a → a ≤ b → (n : ℝ) * b ≤ (j : ℝ) → g a ≤ g b := by
    intro a b ha hab hbj
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have hb0 : b = 0 := by
        have : (n : ℝ) * b ≤ 0 := by simpa using hbj
        exact le_antisymm (nonpos_of_mul_nonpos_right this hn_pos) (ha.trans hab)
      have ha0 : a = 0 := le_antisymm (hab.trans_eq hb0) ha
      rw [ha0, hb0]
    rcases eq_or_lt_of_le hj with rfl | hjn_lt
    · dsimp [g]; simp only [Nat.sub_self, pow_zero, mul_one]
      exact pow_le_pow_left₀ ha hab j
    · have hd_g : ∀ x : ℝ,
          HasDerivAt g (x ^ (j - 1) * (1 - x) ^ (n - j - 1) * ((j : ℝ) - (n : ℝ) * x)) x := by
        intro x
        have h1 : HasDerivAt (fun y : ℝ => y ^ j) ((j : ℝ) * x ^ (j - 1)) x := by
          simpa using hasDerivAt_pow j x
        have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (n - j))
            (-((n - j : ℕ) : ℝ) * (1 - x) ^ (n - j - 1)) x :=
          (((hasDerivAt_id x).const_sub 1).pow (n - j)).congr_deriv (by simp only [id_eq]; ring)
        refine (h1.mul h2).congr_deriv ?_
        have hj1 : j = (j - 1) + 1 := by omega
        have hnj1 : n - j = (n - j - 1) + 1 := by omega
        have hpow_j : x ^ j = x ^ (j - 1) * x := by conv_lhs => rw [hj1, pow_succ]
        have hpow_nj : (1 - x) ^ (n - j) = (1 - x) ^ (n - j - 1) * (1 - x) := by
          conv_lhs => rw [hnj1, pow_succ]
        rw [hpow_j, hpow_nj, Nat.cast_sub hj]
        ring
      have hm : MonotoneOn g (Icc a b) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
          (fun x _ => (hd_g x).continuousAt.continuousWithinAt)
          (fun x _ => (hd_g x).hasDerivWithinAt) fun x hx => ?_
        have hxi : x ∈ Icc a b := interior_subset hx
        have hx0 : 0 ≤ x := ha.trans hxi.1
        have hnx : (n : ℝ) * x ≤ (j : ℝ) :=
          (mul_le_mul_of_nonneg_left hxi.2 hn_pos.le).trans hbj
        have hx1 : x ≤ 1 := by
          have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
          exact (mul_le_iff_le_one_right hn_pos).mp (hnx.trans hjn)
        have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr hx1
        have hlin : 0 ≤ (j : ℝ) - (n : ℝ) * x := sub_nonneg.mpr hnx
        positivity
      exact hm ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hg_anti_hi : ∀ a b : ℝ, (j : ℝ) ≤ (n : ℝ) * a → a ≤ b → b ≤ 1 → g b ≤ g a := by
    intro a b haj hab hb1
    rcases eq_or_lt_of_le hj with hjn_eq | hjn_lt
    · subst hjn_eq
      have ha1 : a = 1 := by
        have ha_ge : 1 ≤ a := (le_mul_iff_one_le_right hn_pos).mp haj
        linarith
      have hb_eq : b = 1 := le_antisymm hb1 (ha1 ▸ hab)
      rw [ha1, hb_eq]
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · dsimp [g]; simp only [pow_zero, one_mul]
      exact pow_le_pow_left₀ (sub_nonneg.mpr hb1) (by linarith) n
    · have hd_g : ∀ x : ℝ,
          HasDerivAt g (x ^ (j - 1) * (1 - x) ^ (n - j - 1) * ((j : ℝ) - (n : ℝ) * x)) x := by
        intro x
        have h1 : HasDerivAt (fun y : ℝ => y ^ j) ((j : ℝ) * x ^ (j - 1)) x := by
          simpa using hasDerivAt_pow j x
        have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (n - j))
            (-((n - j : ℕ) : ℝ) * (1 - x) ^ (n - j - 1)) x :=
          (((hasDerivAt_id x).const_sub 1).pow (n - j)).congr_deriv (by simp only [id_eq]; ring)
        refine (h1.mul h2).congr_deriv ?_
        have hj1 : j = (j - 1) + 1 := by omega
        have hnj1 : n - j = (n - j - 1) + 1 := by omega
        have hpow_j : x ^ j = x ^ (j - 1) * x := by conv_lhs => rw [hj1, pow_succ]
        have hpow_nj : (1 - x) ^ (n - j) = (1 - x) ^ (n - j - 1) * (1 - x) := by
          conv_lhs => rw [hnj1, pow_succ]
        rw [hpow_j, hpow_nj, Nat.cast_sub hj]
        ring
      have ha_nn : 0 ≤ a := by
        have : 0 ≤ (n : ℝ) * a := (Nat.cast_nonneg j).trans haj
        exact nonneg_of_mul_nonneg_right this hn_pos
      have hant : AntitoneOn g (Icc a b) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
          (fun x _ => (hd_g x).continuousAt.continuousWithinAt)
          (fun x _ => (hd_g x).hasDerivWithinAt) fun x hx => ?_
        have hxi : x ∈ Icc a b := interior_subset hx
        have hx0 : 0 ≤ x := ha_nn.trans hxi.1
        have h1mx : 0 ≤ 1 - x := sub_nonneg.mpr (hxi.2.trans hb1)
        have hlin : (j : ℝ) - (n : ℝ) * x ≤ 0 := by
          have : (n : ℝ) * a ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_left hxi.1 hn_pos.le
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlin
      exact hant ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have hscale : ∀ x y : ℝ, g x ≤ g y → signBinomWeight n x j ≤ signBinomWeight n y j := by
    intro x y hxy
    unfold signBinomWeight
    simpa only [g, mul_assoc] using mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg _)
  split_ifs with hmode
  · set m : ℝ := (j : ℝ) / (n : ℝ)
    have hnm : (n : ℝ) * m = (j : ℝ) := mul_div_cancel₀ (j : ℝ) hn_pos.ne'
    have hm1 : m ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hj)
    rcases le_or_gt p m with hpm | hmp
    · exact hscale p m (hg_mono_lo p m (hpl.trans hp.1) hpm hnm.le)
    · exact hscale p m (hg_anti_hi m p hnm.symm.le hmp.le (hp.2.trans hpu))
  · by_cases hpu_m : p_u ≤ (j : ℝ) / (n : ℝ)
    · have hnpu : (n : ℝ) * p_u ≤ (j : ℝ) := (le_div_iff₀' hn_pos).mp hpu_m
      exact (hscale p p_u (hg_mono_lo p p_u (hpl.trans hp.1) hp.2 hnpu)).trans (le_max_right _ _)
    · have hpl_m : (j : ℝ) / (n : ℝ) ≤ p_l := by
        by_contra hnot
        exact hmode ⟨le_of_not_ge hnot, le_of_not_ge hpu_m⟩
      have hnpl : (j : ℝ) ≤ (n : ℝ) * p_l := (div_le_iff₀' hn_pos).mp hpl_m
      exact (hscale p p_l (hg_anti_hi p_l p hnpl hp.1 (hp.2.trans hpu))).trans (le_max_left _ _)

private theorem choose_Absorption_left {n k : ℕ} (hk : k < n) :
    ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hk)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 by omega)
  have hsub : n - (k + 1) = n - 1 - k := by omega
  have hn_succ : n = (n - 1) + 1 := by omega
  have hf1 : (n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((n - (k + 1)).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast h1
  have hf2 : ((n - 1).choose k : ℝ) * (k.factorial : ℝ) * (((n - 1 - k).factorial : ℝ)) =
      ((n - 1).factorial : ℝ) := by exact_mod_cast h2
  rw [hsub, Nat.factorial_succ k, Nat.cast_mul] at hf1
  conv_rhs at hf1 => rw [hn_succ, Nat.factorial_succ (n - 1), Nat.cast_mul, ← hf2]
  have hfac_ne : (k.factorial : ℝ) * ((n - 1 - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply mul_right_cancel₀ hfac_ne
  have hn_cast : (((n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_succ.symm
  rw [hn_cast] at hf1
  linarith

private theorem choose_Absorption_right {n k : ℕ} (hk : k + 1 < n) :
    ((n - (k + 1) : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
      (n : ℝ) * ((n - 1).choose (k + 1) : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n - 1 by omega)
  have hsub : n - (k + 1) = (n - 1 - (k + 1)) + 1 := by omega
  have hn_succ : n = (n - 1) + 1 := by omega
  have hf1 : (n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((n - (k + 1)).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast h1
  have hf2 : ((n - 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) *
      (((n - 1 - (k + 1)).factorial : ℝ)) = ((n - 1).factorial : ℝ) := by exact_mod_cast h2
  rw [hsub, Nat.factorial_succ (n - 1 - (k + 1)), Nat.cast_mul] at hf1
  conv_rhs at hf1 => rw [hn_succ, Nat.factorial_succ (n - 1), Nat.cast_mul, ← hf2]
  have hfac_ne : ((k + 1).factorial : ℝ) * ((n - 1 - (k + 1)).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply mul_right_cancel₀ hfac_ne
  have hn_cast : (((n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_succ.symm
  have hsub_cast : (((n - 1 - (k + 1)) + 1 : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hsub.symm
  rw [hn_cast, hsub_cast] at hf1
  linarith

/-- Exact binomial sum identity: for `n ≤ k` and every `p : ℝ`,
`∑ j ∈ Finset.range (k + 1), signBinomWeight n p j = 1`. -/
theorem signBinomCDF_eq_one_of_le {n k : ℕ} (hnk : n ≤ k) (p : ℝ) :
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) = 1 := by
  have htrunc :
      (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) =
        ∑ j ∈ Finset.range (n + 1), signBinomWeight n p j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnk)) fun j _ hj_not => ?_
    have hgt : n < j := by simp at hj_not; omega
    unfold signBinomWeight
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [htrunc]
  have hpow := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold signBinomWeight
  ring

/-- Exact telescoping derivative of the binomial CDF for `k < n`:
`d/dp [∑_{j=0}^k b_{n, j}(p)] = -n * b_{n - 1, k}(p)`. -/
theorem hasDerivAt_signBinomCDF {n k : ℕ} (hk : k < n) (p : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), signBinomWeight n x j)
      (-(n : ℝ) * signBinomWeight (n - 1) p k) p := by
  induction k with
  | zero =>
    have hfn :
        (fun x : ℝ => ∑ j ∈ Finset.range (0 + 1), signBinomWeight n x j) =
          fun x : ℝ => (1 - x) ^ n := by
      funext x
      simp [Finset.range_one, signBinomWeight]
    rw [hfn]
    have hd := (((hasDerivAt_id p).const_sub 1).pow n)
    refine hd.congr_deriv ?_
    unfold signBinomWeight
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, id_eq]
    ring
  | succ k ih =>
    have hk_lt : k < n := by omega
    have hfn :
        (fun x : ℝ => ∑ j ∈ Finset.range (k + 1 + 1), signBinomWeight n x j) =
          fun x : ℝ => (∑ j ∈ Finset.range (k + 1), signBinomWeight n x j) +
            signBinomWeight n x (k + 1) := by
      funext x; exact Finset.sum_range_succ _ (k + 1)
    rw [hfn]
    have hd_term :
        HasDerivAt (fun x : ℝ => signBinomWeight n x (k + 1))
          ((n : ℝ) * signBinomWeight (n - 1) p k -
            (n : ℝ) * signBinomWeight (n - 1) p (k + 1)) p := by
      unfold signBinomWeight
      have h1 : HasDerivAt (fun x : ℝ => (n.choose (k + 1) : ℝ) * x ^ (k + 1))
          ((n.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * p ^ k)) p :=
        ((hasDerivAt_pow (k + 1) p).const_mul _).congr_deriv (by simp)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (n - (k + 1)))
          (-((n - (k + 1) : ℕ) : ℝ) * (1 - p) ^ (n - (k + 1) - 1)) p :=
        (((hasDerivAt_id p).const_sub 1).pow (n - (k + 1))).congr_deriv
          (by simp only [id_eq]; ring)
      refine (h1.mul h2).congr_deriv ?_
      have habs1 := choose_Absorption_left hk_lt
      have habs2 := choose_Absorption_right hk
      have hsub1 : n - (k + 1) = n - 1 - k := by omega
      have hsub2 : n - 1 - k - 1 = n - 1 - (k + 1) := by omega
      rw [hsub1] at habs2 ⊢
      rw [hsub2]
      linear_combination
        (p ^ k * (1 - p) ^ (n - 1 - k)) * habs1 -
          (p ^ (k + 1) * (1 - p) ^ (n - 1 - (k + 1))) * habs2
    exact ((ih hk_lt).add hd_term).congr_deriv (by ring)

/-- Antitonicity of `p ↦ ∑_{j=0}^k signBinomWeight n p j` on `[0, 1]`. -/
theorem signBinomCDF_antitoneOn (n k : ℕ) :
    AntitoneOn (fun p : ℝ => ∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) (Icc 0 1) := by
  rcases le_or_gt n k with hnk | hkn
  · intro a _ b _ _
    simp [signBinomCDF_eq_one_of_le hnk]
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun x _ => (hasDerivAt_signBinomCDF hkn x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_signBinomCDF hkn x).hasDerivWithinAt) fun x hx => ?_
    have hxi : x ∈ Icc 0 1 := interior_subset hx
    have hbw := signBinomWeight_nonneg (n := n - 1) hxi.1 hxi.2 k
    nlinarith

/-- Second-derivative existence and uniform `n * (n - 1)` bound on `[0, 1]` for the binomial CDF
(`k < n`). -/
theorem exists_deriv2_signBinomCDF_le {n k : ℕ} (hk : k < n) :
    ∃ g₂ : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt (fun p : ℝ => -(n : ℝ) * signBinomWeight (n - 1) p k) (g₂ x) x) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |g₂ x| ≤ (n : ℝ) * ((n : ℝ) - 1)) := by
  rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hn2
  · have hk0 : k = 0 := by omega
    subst hk0
    refine ⟨fun _ => 0, fun x => ?_, fun _ _ => by simp⟩
    have hfn : (fun p : ℝ => -((1 : ℕ) : ℝ) * signBinomWeight 0 p 0) = fun _ => -1 := by
      funext p; simp [signBinomWeight]
    rw [hfn]
    exact hasDerivAt_const x (-1)
  · set m : ℕ := n - 1
    have hm_pos : 1 ≤ m := by omega
    have hkm : k ≤ m := by omega
    have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
      have : n = m + 1 := by omega
      rw [this]; push_cast; ring
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · refine ⟨fun x => (n : ℝ) * (m : ℝ) * (1 - x) ^ (m - 1), fun x => ?_, fun x hx => ?_⟩
      · have hfn : (fun p : ℝ => -(n : ℝ) * signBinomWeight m p 0) =
            fun p => -(n : ℝ) * (1 - p) ^ m := by
          funext p; unfold signBinomWeight; simp
        rw [hfn]
        exact ((((hasDerivAt_id x).const_sub 1).pow m).const_mul (-(n : ℝ))).congr_deriv
          (by simp only [id_eq]; ring)
      · rw [hm_cast, abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith [hm_cast]))]
        have hp1 : |(1 - x) ^ (m - 1)| ≤ 1 := by
          rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hx.2) _)]
          exact pow_le_one₀ (sub_nonneg.mpr hx.2) (by linarith [hx.1])
        nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ (n : ℝ) - 1 by linarith [hm_cast])]
    rcases eq_or_lt_of_le hkm with rfl | hkm_lt
    · refine ⟨fun x => -(n : ℝ) * (m : ℝ) * x ^ (m - 1), fun x => ?_, fun x hx => ?_⟩
      · have hfn : (fun p : ℝ => -(n : ℝ) * signBinomWeight m p m) =
            fun p => -(n : ℝ) * p ^ m := by
          funext p; unfold signBinomWeight; simp
        rw [hfn]
        exact ((hasDerivAt_pow m x).const_mul (-(n : ℝ))).congr_deriv (by ring)
      · dsimp only
        rw [hm_cast, show -(n : ℝ) * ((n : ℝ) - 1) * x ^ (m - 1) =
            -((n : ℝ) * ((n : ℝ) - 1) * x ^ (m - 1)) by ring,
          abs_neg, abs_mul,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith [hm_cast])),
          abs_of_nonneg (pow_nonneg hx.1 _)]
        have hp1 : x ^ (m - 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
        nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ (n : ℝ) - 1 by linarith [hm_cast])]
    · refine ⟨fun x => -(n : ℝ) * (m : ℝ) *
          (signBinomWeight (m - 1) x (k - 1) - signBinomWeight (m - 1) x k),
        fun x => ?_, fun x hx => ?_⟩
      · unfold signBinomWeight
        have h1 : HasDerivAt (fun p : ℝ => -(n : ℝ) * (m.choose k : ℝ) * p ^ k)
            (-(n : ℝ) * (m.choose k : ℝ) * ((k : ℝ) * x ^ (k - 1))) x :=
          ((hasDerivAt_pow k x).const_mul _).congr_deriv (by ring)
        have h2 : HasDerivAt (fun p : ℝ => (1 - p) ^ (m - k))
            (-((m - k : ℕ) : ℝ) * (1 - x) ^ (m - k - 1)) x :=
          (((hasDerivAt_id x).const_sub 1).pow (m - k)).congr_deriv (by simp only [id_eq]; ring)
        have hf_eq :
            (fun p : ℝ => -(n : ℝ) * ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k))) =
              fun p => (-(n : ℝ) * (m.choose k : ℝ) * p ^ k) * (1 - p) ^ (m - k) := by
          funext p; ring
        rw [hf_eq]
        refine (h1.mul h2).congr_deriv ?_
        dsimp only
        have hk_succ : k = (k - 1) + 1 := by omega
        have habs1 : (k : ℝ) * (m.choose k : ℝ) = (m : ℝ) * ((m - 1).choose (k - 1) : ℝ) := by
          have := choose_Absorption_left (n := m) (k := k - 1) (by omega)
          simpa only [← hk_succ] using this
        have habs2 : ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) =
            (m : ℝ) * ((m - 1).choose k : ℝ) := by
          have := choose_Absorption_right (n := m) (k := k - 1) (by omega)
          simpa only [← hk_succ] using this
        have hsub1 : m - k = m - 1 - (k - 1) := by omega
        have hsub2 : m - 1 - (k - 1) - 1 = m - 1 - k := by omega
        rw [hsub1] at habs2 ⊢
        rw [hsub2]
        linear_combination
          (-(n : ℝ) * x ^ (k - 1) * (1 - x) ^ (m - 1 - (k - 1))) * habs1 +
            ((n : ℝ) * x ^ k * (1 - x) ^ (m - 1 - k)) * habs2
      · dsimp only
        set b₁ := signBinomWeight (m - 1) x (k - 1)
        set b₂ := signBinomWeight (m - 1) x k
        have hb₁_nn : 0 ≤ b₁ := signBinomWeight_nonneg hx.1 hx.2 (k - 1)
        have hb₂_nn : 0 ≤ b₂ := signBinomWeight_nonneg hx.1 hx.2 k
        have hsum1 := signBinomCDF_eq_one_of_le (le_rfl : m - 1 ≤ m - 1) x
        have hb₁_le1 : b₁ ≤ 1 := by
          rw [← hsum1]
          exact Finset.single_le_sum (f := fun j => signBinomWeight (m - 1) x j)
            (fun j _ => signBinomWeight_nonneg hx.1 hx.2 j)
            (Finset.mem_range.mpr (by omega))
        have hb₂_le1 : b₂ ≤ 1 := by
          rw [← hsum1]
          exact Finset.single_le_sum (f := fun j => signBinomWeight (m - 1) x j)
            (fun j _ => signBinomWeight_nonneg hx.1 hx.2 j)
            (Finset.mem_range.mpr (by omega))
        have hdiff_abs : |b₁ - b₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        change |-(n : ℝ) * (m : ℝ) * (b₁ - b₂)| ≤ (n : ℝ) * ((n : ℝ) - 1)
        rw [hm_cast, show -(n : ℝ) * ((n : ℝ) - 1) * (b₁ - b₂) =
            -((n : ℝ) * ((n : ℝ) - 1) * (b₁ - b₂)) by ring,
          abs_neg, abs_mul,
          abs_of_nonneg (mul_nonneg (Nat.cast_nonneg n) (by linarith [hm_cast]))]
        nlinarith [mul_nonneg (Nat.cast_nonneg n) (show 0 ≤ (n : ℝ) - 1 by linarith [hm_cast])]

/-- Uniform bound `|gaussianDensityD1 x| ≤ gaussianPDFReal 0 1 1` (`= 1 / √(2 π e)`). -/
theorem abs_gaussianDensityD1_le_pdf_one (x : ℝ) :
    |gaussianDensityD1 x| ≤ gaussianPDFReal 0 1 1 := by
  unfold gaussianDensityD1
  rw [gaussianPDFReal_std_eq x, gaussianPDFReal_std_eq 1, abs_mul, abs_neg, abs_mul,
    abs_of_nonneg (gaussianPDFReal_nonneg 0 1 0), abs_of_pos (Real.exp_pos _),
    ← mul_assoc, mul_comm |x|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (gaussianPDFReal_nonneg 0 1 0)
  -- `|x| * exp(-x^2 / 2) ≤ exp(-1 / 2)` from `|x| ≤ 1 + (x^2 - 1) / 2 ≤ exp((x^2 - 1) / 2)`.
  have h1 : |x| ≤ 1 + (x ^ 2 - 1) / 2 := by
    have : 0 ≤ (|x| - 1) ^ 2 := sq_nonneg (|x| - 1)
    nlinarith [sq_abs x]
  have h2 : 1 + (x ^ 2 - 1) / 2 ≤ Real.exp ((x ^ 2 - 1) / 2) := by
    linarith [Real.add_one_le_exp ((x ^ 2 - 1) / 2)]
  have hm := mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_nonneg (-x ^ 2 / 2))
  have hexp : Real.exp ((x ^ 2 - 1) / 2) * Real.exp (-x ^ 2 / 2) = Real.exp (-1 ^ 2 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  rwa [hexp] at hm

/-- Lipschitz bound `|gaussianCDF a - gaussianCDF b| ≤ gaussianPDFReal 0 1 0 * |a - b|`. -/
theorem abs_gaussianCDF_sub_le (a b : ℝ) :
    |gaussianCDF a - gaussianCDF b| ≤ gaussianPDFReal 0 1 0 * |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := univ) (f := gaussianCDF) (f' := gaussianPDFReal 0 1)
    (fun x _ => (hasDerivAt_gaussianCDF x).hasDerivWithinAt)
    (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x)]
      exact (gaussianPDFReal_bounds_of_abs_le (le_refl |x|)).2)
    convex_univ (mem_univ b) (mem_univ a)
  simpa only [Real.norm_eq_abs] using h

/-- Direct monotone base bound on `B_k(p) - Φ((k + u - n p) / (√n h))` over `p ∈ [p_l, p_u]`,
`h ∈ [h_l, h_u]`, and `u_l ≤ u`. -/
theorem bernoulli_gaussian_monotone_le {n k : ℕ} (hn : 0 < n)
    {p_l p_u h_l h_u u_l u p h : ℝ}
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1) (hp : p ∈ Icc p_l p_u)
    (hhl : 0 < h_l) (hh : h ∈ Icc h_l h_u) (hu : u_l ≤ u) :
    let num_lo := (k : ℝ) + u_l - (n : ℝ) * p_u
    let den := Real.sqrt (n : ℝ) * (if num_lo < 0 then h_l else h_u)
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
        gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h)) ≤
      (∑ j ∈ Finset.range (k + 1), signBinomWeight n p_l j) - gaussianCDF (num_lo / den) := by
  dsimp only
  have hn_sqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hh_pos : 0 < h := hhl.trans_le hh.1
  have hB :
      (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) ≤
        ∑ j ∈ Finset.range (k + 1), signBinomWeight n p_l j :=
    signBinomCDF_antitoneOn n k ⟨hpl0, hp.1.trans (hp.2.trans hpu1)⟩
      ⟨hpl0.trans hp.1, hp.2.trans hpu1⟩ hp.1
  set num_lo : ℝ := (k : ℝ) + u_l - (n : ℝ) * p_u
  have hnum : num_lo ≤ (k : ℝ) + u - (n : ℝ) * p := by
    dsimp [num_lo]
    have : (n : ℝ) * p ≤ (n : ℝ) * p_u := mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg n)
    linarith
  have harg :
      num_lo / (Real.sqrt (n : ℝ) * (if num_lo < 0 then h_l else h_u)) ≤
        ((k : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h) := by
    have hstep1 : num_lo / (Real.sqrt (n : ℝ) * h) ≤
        ((k : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    refine le_trans ?_ hstep1
    split_ifs with hneg
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : Real.sqrt (n : ℝ) * h_l ≤ Real.sqrt (n : ℝ) * h :=
        mul_le_mul_of_nonneg_left hh.1 hn_sqrt.le
      nlinarith
    · have hnn : 0 ≤ num_lo := not_lt.mp hneg
      exact div_le_div_of_nonneg_left hnn (by positivity)
        (mul_le_mul_of_nonneg_left hh.2 hn_sqrt.le)
  have hPhi := gaussianCDF_mono harg
  linarith

/-- Second-order `p`-midpoint + `h_m` Lipschitz base bound (`base_const_clean`, `k < n`). -/
theorem bernoulli_gaussian_hm_taylor_le {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {p_l p_u h_l h_u u_l u p h φ₀_hi φ₁_hi : ℝ}
    (hpl0 : 0 ≤ p_l) (hpu1 : p_u ≤ 1) (hp : p ∈ Icc p_l p_u)
    (hhl : 0 < h_l) (hh : h ∈ Icc h_l h_u) (hu : u_l ≤ u)
    (hφ₀ : gaussianPDFReal 0 1 0 ≤ φ₀_hi)
    (hφ₁ : gaussianPDFReal 0 1 1 ≤ φ₁_hi) :
    let p_m := (p_l + p_u) / 2
    let e_p := (p_u - p_l) / 2
    let h_m := (h_l + h_u) / 2
    let e_h := (h_u - h_l) / 2
    let num_m := (k : ℝ) + u_l - (n : ℝ) * p_m
    let x_m := num_m / (Real.sqrt (n : ℝ) * h_m)
    let g_m := (∑ j ∈ Finset.range (k + 1), signBinomWeight n p_m j) - gaussianCDF x_m
    let gp_m := -(n : ℝ) * signBinomWeight (n - 1) p_m k +
      (Real.sqrt (n : ℝ) / h_m) * gaussianPDFReal 0 1 x_m
    let g2_max := (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) / h_m ^ 2) * φ₁_hi
    let h_pen := φ₀_hi * (|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m)
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
        gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h)) ≤
      g_m + |gp_m| * e_p + (1 / 2 : ℝ) * g2_max * e_p ^ 2 + h_pen := by
  dsimp only
  set p_m : ℝ := (p_l + p_u) / 2
  set e_p : ℝ := (p_u - p_l) / 2
  set h_m : ℝ := (h_l + h_u) / 2
  set e_h : ℝ := (h_u - h_l) / 2
  have hep_nn : 0 ≤ e_p := by dsimp [e_p]; linarith [hp.1, hp.2]
  have heh_nn : 0 ≤ e_h := by dsimp [e_h]; linarith [hh.1, hh.2]
  have hdp : |p - p_m| ≤ e_p := abs_le.mpr ⟨by dsimp [p_m, e_p]; linarith [hp.1],
    by dsimp [p_m, e_p]; linarith [hp.2]⟩
  have hdh : |h - h_m| ≤ e_h := abs_le.mpr ⟨by dsimp [h_m, e_h]; linarith [hh.1],
    by dsimp [h_m, e_h]; linarith [hh.2]⟩
  have hh_pos : 0 < h := hhl.trans_le hh.1
  have hhm_pos : 0 < h_m := by dsimp [h_m]; linarith [hhl, hh.1, hh.2]
  have hn_sqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  -- First replace `u` by `u_l ≤ u`:
  have hPhi_u :
      gaussianCDF (((k : ℝ) + u_l - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h)) ≤
        gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * h)) :=
    gaussianCDF_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))
  -- Split `Φ(z / (√n h_m)) - Φ(z / (√n h))`:
  set z : ℝ := (k : ℝ) + u_l - (n : ℝ) * p
  set num_m : ℝ := (k : ℝ) + u_l - (n : ℝ) * p_m
  have hz_abs : |z| ≤ |num_m| + (n : ℝ) * e_p := by
    have : z = num_m - (n : ℝ) * (p - p_m) := by dsimp [z, num_m]; ring
    rw [this]
    have hsub : |num_m - (n : ℝ) * (p - p_m)| ≤ |num_m| + (n : ℝ) * |p - p_m| := by
      calc |num_m - (n : ℝ) * (p - p_m)|
        _ ≤ |num_m - 0| + |0 - (n : ℝ) * (p - p_m)| := abs_sub_le _ 0 _
        _ = |num_m| + |(n : ℝ) * (p - p_m)| := by simp
        _ = |num_m| + (n : ℝ) * |p - p_m| := by
            rw [abs_mul, show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    have hm := mul_le_mul_of_nonneg_left hdp (Nat.cast_nonneg n)
    linarith only [hsub, hm]
  have hh_diff :
      gaussianCDF (z / (Real.sqrt (n : ℝ) * h_m)) -
          gaussianCDF (z / (Real.sqrt (n : ℝ) * h)) ≤
        φ₀_hi * (|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m) := by
    have habs_cdf := abs_gaussianCDF_sub_le
      (z / (Real.sqrt (n : ℝ) * h_m)) (z / (Real.sqrt (n : ℝ) * h))
    have hq_eq :
        z / (Real.sqrt (n : ℝ) * h_m) - z / (Real.sqrt (n : ℝ) * h) =
          z * (h - h_m) / (Real.sqrt (n : ℝ) * h * h_m) := by
      field_simp [hn_sqrt.ne', hh_pos.ne', hhm_pos.ne']
    rw [hq_eq, abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt (n : ℝ) * h * h_m)]
      at habs_cdf
    have hden_le : Real.sqrt (n : ℝ) * h_l * h_m ≤ Real.sqrt (n : ℝ) * h * h_m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh.1 hn_sqrt.le) hhm_pos.le
    have hq_le :
        |z| * |h - h_m| / (Real.sqrt (n : ℝ) * h * h_m) ≤
          (|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m) := by
      calc
        |z| * |h - h_m| / (Real.sqrt (n : ℝ) * h * h_m)
          ≤ (|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h * h_m) :=
            div_le_div_of_nonneg_right
              (mul_le_mul hz_abs hdh (abs_nonneg _) (by positivity)) (by positivity)
        _ ≤ (|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
    have hφ0_nn : 0 ≤ gaussianPDFReal 0 1 0 := gaussianPDFReal_nonneg 0 1 0
    have h1 := (le_abs_self _).trans habs_cdf
    have h2 : gaussianPDFReal 0 1 0 * (|z| * |h - h_m| / (Real.sqrt (n : ℝ) * h * h_m)) ≤
        φ₀_hi * ((|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m)) :=
      mul_le_mul hφ₀ hq_le (by positivity) (hφ0_nn.trans hφ₀)
    linarith [show φ₀_hi * ((|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m)) =
      φ₀_hi * (|num_m| + (n : ℝ) * e_p) * e_h / (Real.sqrt (n : ℝ) * h_l * h_m) by ring]
  -- Second-order Taylor bound on `g(x) = B_k(x) - Φ(((k + u_l - n x)) / (√n h_m))` on `[p_l, p_u]`:
  obtain ⟨g₂_B, hd2_B, hb2_B⟩ := exists_deriv2_signBinomCDF_le hk
  let x_fn : ℝ → ℝ := fun x => ((k : ℝ) + u_l - (n : ℝ) * x) / (Real.sqrt (n : ℝ) * h_m)
  let g_fn : ℝ → ℝ := fun x =>
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n x j) - gaussianCDF (x_fn x)
  let g₁_fn : ℝ → ℝ := fun x =>
    -(n : ℝ) * signBinomWeight (n - 1) x k +
      (Real.sqrt (n : ℝ) / h_m) * gaussianPDFReal 0 1 (x_fn x)
  let g₂_fn : ℝ → ℝ := fun x =>
    g₂_B x - ((n : ℝ) / h_m ^ 2) * gaussianDensityD1 (x_fn x)
  have hdx : ∀ x : ℝ, HasDerivAt x_fn (-(Real.sqrt (n : ℝ) / h_m)) x := fun x => by
    dsimp [x_fn]
    have hlin : HasDerivAt (fun y : ℝ => (k : ℝ) + u_l - (n : ℝ) * y) (-(n : ℝ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).const_sub ((k : ℝ) + u_l)
    refine (hlin.div_const (Real.sqrt (n : ℝ) * h_m)).congr_deriv ?_
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    field_simp [hn_sqrt.ne', hhm_pos.ne']
    linarith
  have hdg : ∀ x : ℝ, HasDerivAt g_fn (g₁_fn x) x := fun x => by
    refine ((hasDerivAt_signBinomCDF hk x).sub
      ((hasDerivAt_gaussianCDF (x_fn x)).comp x (hdx x))).congr_deriv ?_
    dsimp [g₁_fn]; ring
  have hdg1 : ∀ x : ℝ, HasDerivAt g₁_fn (g₂_fn x) x := fun x => by
    have hpdf := ((hasDerivAt_gaussianPDFReal_std (x_fn x)).comp x (hdx x)).const_mul
      (Real.sqrt (n : ℝ) / h_m)
    refine ((hd2_B x).add hpdf).congr_deriv ?_
    dsimp [g₂_fn]
    have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    field_simp [hhm_pos.ne']
    rw [hsq]; ring
  set M₂ : ℝ := (n : ℝ) * ((n : ℝ) - 1) + ((n : ℝ) / h_m ^ 2) * φ₁_hi
  have hM₂ : ∀ x ∈ Icc p_l p_u, |g₂_fn x| ≤ M₂ := by
    intro x hx
    have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨hpl0.trans hx.1, hx.2.trans hpu1⟩
    have hn_hm_nn : 0 ≤ (n : ℝ) / h_m ^ 2 := div_nonneg (Nat.cast_nonneg n) (sq_nonneg h_m)
    dsimp [g₂_fn, M₂]
    calc
      |g₂_B x - (n : ℝ) / h_m ^ 2 * gaussianDensityD1 (x_fn x)|
        ≤ |g₂_B x| + |(n : ℝ) / h_m ^ 2 * gaussianDensityD1 (x_fn x)| :=
            (abs_sub_le _ 0 _).trans_eq (by simp)
      _ = |g₂_B x| + (n : ℝ) / h_m ^ 2 * |gaussianDensityD1 (x_fn x)| := by
          rw [abs_mul, abs_of_nonneg hn_hm_nn]
      _ ≤ (n : ℝ) * ((n : ℝ) - 1) + (n : ℝ) / h_m ^ 2 * φ₁_hi :=
          add_le_add (hb2_B x hx01)
            (mul_le_mul_of_nonneg_left
              ((abs_gaussianDensityD1_le_pdf_one _).trans hφ₁) hn_hm_nn)
  have hpm_mem : p_m ∈ Icc p_l p_u :=
    ⟨by dsimp [p_m]; linarith [hp.1, hp.2], by dsimp [p_m]; linarith [hp.1, hp.2]⟩
  have htaylor : g_fn p ≤ g_fn p_m + |g₁_fn p_m| * e_p + (1 / 2 : ℝ) * M₂ * e_p ^ 2 := by
    have hrem : |g_fn p - g_fn p_m - (p - p_m) * g₁_fn p_m| ≤ M₂ * (p - p_m) ^ 2 / 2 := by
      rcases le_or_gt p_m p with hle | hgt
      · exact abs_first_order_remainder_le hle
          (fun t _ => hdg t) (fun t _ => hdg1 t)
          (fun t ht => hM₂ t ⟨hpm_mem.1.trans ht.1, ht.2.trans hp.2⟩)
      · have hr := abs_first_order_remainder_right_le hgt.le
          (fun t _ => hdg t) (fun t _ => hdg1 t)
          (fun t ht => hM₂ t ⟨hp.1.trans ht.1, ht.2.trans hpm_mem.2⟩)
        have hrew : g_fn p_m - g_fn p - (p_m - p) * g₁_fn p_m =
            -(g_fn p - g_fn p_m - (p - p_m) * g₁_fn p_m) := by ring
        rw [hrew, abs_neg, show (p_m - p) ^ 2 = (p - p_m) ^ 2 by ring] at hr
        exact hr
    have hlin : (p - p_m) * g₁_fn p_m ≤ |g₁_fn p_m| * e_p := by
      calc
        (p - p_m) * g₁_fn p_m ≤ |(p - p_m) * g₁_fn p_m| := le_abs_self _
        _ = |g₁_fn p_m| * |p - p_m| := by rw [abs_mul, mul_comm]
        _ ≤ |g₁_fn p_m| * e_p := mul_le_mul_of_nonneg_left hdp (abs_nonneg _)
    have hsq_ep : (p - p_m) ^ 2 ≤ e_p ^ 2 := by
      rw [← sq_abs (p - p_m)]
      exact pow_le_pow_left₀ (abs_nonneg _) hdp 2
    have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ p_m hpm_mem)
    have hquad : M₂ * (p - p_m) ^ 2 / 2 ≤ (1 / 2 : ℝ) * M₂ * e_p ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq_ep hM₂_nn
      linarith
    linarith [(le_abs_self _).trans hrem]
  dsimp [g_fn, x_fn, g₁_fn, z] at htaylor ⊢
  linarith [hPhi_u, hh_diff, htaylor]

/-- First-order MVT + linear-`(s₀, s₁)` base bound (`bernoulli_Bk_minus_Phi_s_affine`) requiring
ZERO second derivatives of `v(p)^{-1/2}`:
bounds `B_k(p) - Φ(((k + u - n p)) / (√n √(v + q s₀ + p s₁)))` by `c₀ + c_{s₀} s₀ + c_{s₁} s₁`. -/
theorem bernoulli_gaussian_mvt_s_affine_le {n k : ℕ} (hn : 0 < n)
    {p_l p_u v_l u_l u p s₀ s₁ φ₀_hi gp_hi : ℝ}
    (hpl0 : 0 < p_l) (hpu1 : p_u < 1) (hp : p ∈ Icc p_l p_u)
    (hvl_pos : 0 < v_l)
    (hvl : ∀ x ∈ Icc p_l p_u, v_l ≤ x * (1 - x))
    (hu : u_l ≤ u) (hs₀ : 0 ≤ s₀) (hs₁ : 0 ≤ s₁)
    (hφ₀ : gaussianPDFReal 0 1 0 ≤ φ₀_hi)
    (hgp_nn : 0 ≤ gp_hi)
    (hgp : ∀ x ∈ Icc p_l p_u,
      let v_x := x * (1 - x)
      let z_x := ((min k n : ℕ) : ℝ) + u_l - (n : ℝ) * x
      let x_arg := z_x / (Real.sqrt (n : ℝ) * Real.sqrt v_x)
      let dx := (-(n : ℝ) / Real.sqrt v_x + z_x * ((x - 1 / 2) / (v_x * Real.sqrt v_x))) /
        Real.sqrt (n : ℝ)
      |(if k < n then -(n : ℝ) * signBinomWeight (n - 1) x k else 0) -
        gaussianPDFReal 0 1 x_arg * dx| ≤ gp_hi) :
    let q_u := 1 - p_l
    let p_m := (p_l + p_u) / 2
    let e_p := (p_u - p_l) / 2
    let v_m := p_m * (1 - p_m)
    let k_eff : ℕ := min k n
    let z_m := (k_eff : ℝ) + u_l - (n : ℝ) * p_m
    let abs_z_hi := |z_m| + (n : ℝ) * e_p
    let s_coeff := φ₀_hi * (abs_z_hi / Real.sqrt (n : ℝ)) / (2 * (v_l * Real.sqrt v_l))
    let g_m := (∑ j ∈ Finset.range (k_eff + 1), signBinomWeight n p_m j) -
      gaussianCDF (z_m / (Real.sqrt (n : ℝ) * Real.sqrt v_m))
    (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
        gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) /
          (Real.sqrt (n : ℝ) * Real.sqrt (p * (1 - p) + (1 - p) * s₀ + p * s₁))) ≤
      (g_m + gp_hi * e_p) + (q_u * s_coeff) * s₀ + (p_u * s_coeff) * s₁ := by
  dsimp only
  set k_eff : ℕ := min k n
  have hk_le_k : (k_eff : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (min_le_left k n)
  have hB_eq : ∀ x : ℝ,
      (∑ j ∈ Finset.range (k + 1), signBinomWeight n x j) =
        ∑ j ∈ Finset.range (k_eff + 1), signBinomWeight n x j := by
    intro x
    rcases le_or_gt k n with hkn | hnk
    · simp [k_eff, min_eq_left hkn]
    · simp [k_eff, min_eq_right hnk.le, signBinomCDF_eq_one_of_le hnk.le x,
        signBinomCDF_eq_one_of_le le_rfl x]
  rw [hB_eq p]
  have hn_sqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  set v_p : ℝ := p * (1 - p)
  have hvp_ge : v_l ≤ v_p := hvl p hp
  have hvp_pos : 0 < v_p := hvl_pos.trans_le hvp_ge
  set s : ℝ := (1 - p) * s₀ + p * s₁
  have hs_nn : 0 ≤ s :=
    add_nonneg (mul_nonneg (by linarith [hp.2, hpu1]) hs₀)
      (mul_nonneg (hpl0.le.trans hp.1) hs₁)
  have hvs_pos : 0 < v_p + s := by positivity
  -- Monotonicity `(k_eff + u_l) ≤ (k + u)`:
  have hPhi_ku :
      gaussianCDF (((k_eff : ℝ) + u_l - (n : ℝ) * p) /
          (Real.sqrt (n : ℝ) * Real.sqrt (v_p + s))) ≤
        gaussianCDF (((k : ℝ) + u - (n : ℝ) * p) /
          (Real.sqrt (n : ℝ) * Real.sqrt (v_p + s))) :=
    gaussianCDF_mono (div_le_div_of_nonneg_right (by linarith) (by positivity))
  -- Variance perturbation via conjugate rationalization `1/√v - 1/√(v+s) ≤ s / (2 v_l √v_l)`:
  set p_m : ℝ := (p_l + p_u) / 2
  set e_p : ℝ := (p_u - p_l) / 2
  set z_p : ℝ := (k_eff : ℝ) + u_l - (n : ℝ) * p
  set z_m : ℝ := (k_eff : ℝ) + u_l - (n : ℝ) * p_m
  have hdp : |p - p_m| ≤ e_p := abs_le.mpr ⟨by dsimp [p_m, e_p]; linarith [hp.1],
    by dsimp [p_m, e_p]; linarith [hp.2]⟩
  have hz_abs : |z_p| ≤ |z_m| + (n : ℝ) * e_p := by
    have : z_p = z_m - (n : ℝ) * (p - p_m) := by dsimp [z_p, z_m]; ring
    rw [this]
    have hsub : |z_m - (n : ℝ) * (p - p_m)| ≤ |z_m| + (n : ℝ) * |p - p_m| := by
      calc |z_m - (n : ℝ) * (p - p_m)|
        _ ≤ |z_m - 0| + |0 - (n : ℝ) * (p - p_m)| := abs_sub_le _ 0 _
        _ = |z_m| + |(n : ℝ) * (p - p_m)| := by simp
        _ = |z_m| + (n : ℝ) * |p - p_m| := by
            rw [abs_mul, show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
    have hm := mul_le_mul_of_nonneg_left hdp (Nat.cast_nonneg n)
    linarith only [hsub, hm]
  have hs_diff :
      gaussianCDF (z_p / (Real.sqrt (n : ℝ) * Real.sqrt v_p)) -
          gaussianCDF (z_p / (Real.sqrt (n : ℝ) * Real.sqrt (v_p + s))) ≤
        (φ₀_hi * ((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) /
            (2 * (v_l * Real.sqrt v_l))) * ((1 - p_l) * s₀ + p_u * s₁) := by
    have habs_cdf := abs_gaussianCDF_sub_le
      (z_p / (Real.sqrt (n : ℝ) * Real.sqrt v_p))
      (z_p / (Real.sqrt (n : ℝ) * Real.sqrt (v_p + s)))
    have hinv_diff :
        1 / Real.sqrt v_p - 1 / Real.sqrt (v_p + s) =
          s / (Real.sqrt v_p * Real.sqrt (v_p + s) * (Real.sqrt v_p + Real.sqrt (v_p + s))) := by
      have hsv_ne : Real.sqrt v_p ≠ 0 := (Real.sqrt_pos.mpr hvp_pos).ne'
      have hsvs_ne : Real.sqrt (v_p + s) ≠ 0 := (Real.sqrt_pos.mpr hvs_pos).ne'
      have hsum_ne : Real.sqrt v_p + Real.sqrt (v_p + s) ≠ 0 := by positivity
      field_simp [hsv_ne, hsvs_ne, hsum_ne]
      nlinarith [Real.sq_sqrt hvp_pos.le, Real.sq_sqrt hvs_pos.le]
    have hinv_nn : 0 ≤ 1 / Real.sqrt v_p - 1 / Real.sqrt (v_p + s) := by
      rw [hinv_diff]; positivity
    have hinv_le :
        1 / Real.sqrt v_p - 1 / Real.sqrt (v_p + s) ≤ s / (2 * (v_l * Real.sqrt v_l)) := by
      rw [hinv_diff]
      refine div_le_div_of_nonneg_left hs_nn (by positivity) ?_
      have h1 : Real.sqrt v_l ≤ Real.sqrt v_p := Real.sqrt_le_sqrt hvp_ge
      have h2 : Real.sqrt v_l ≤ Real.sqrt (v_p + s) := Real.sqrt_le_sqrt (by linarith)
      have hsum_ge : 2 * Real.sqrt v_l ≤ Real.sqrt v_p + Real.sqrt (v_p + s) := by linarith
      have hprod_ge : v_l ≤ Real.sqrt v_p * Real.sqrt (v_p + s) := by
        calc
          v_l = Real.sqrt v_l * Real.sqrt v_l := (Real.mul_self_sqrt hvl_pos.le).symm
          _ ≤ Real.sqrt v_p * Real.sqrt (v_p + s) :=
              mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      calc
        2 * (v_l * Real.sqrt v_l) = v_l * (2 * Real.sqrt v_l) := by ring
        _ ≤ (Real.sqrt v_p * Real.sqrt (v_p + s)) * (Real.sqrt v_p + Real.sqrt (v_p + s)) :=
            mul_le_mul hprod_ge hsum_ge (by positivity) (by positivity)
    have harg_diff :
        |z_p / (Real.sqrt (n : ℝ) * Real.sqrt v_p) -
            z_p / (Real.sqrt (n : ℝ) * Real.sqrt (v_p + s))| ≤
          ((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) *
            (s / (2 * (v_l * Real.sqrt v_l))) := by
      have hid :
          z_p / (Real.sqrt (n : ℝ) * Real.sqrt v_p) -
              z_p / (Real.sqrt (n : ℝ) * Real.sqrt (v_p + s)) =
            (z_p / Real.sqrt (n : ℝ)) * (1 / Real.sqrt v_p - 1 / Real.sqrt (v_p + s)) := by
        ring
      rw [hid, abs_mul, abs_div, abs_of_pos hn_sqrt, abs_of_nonneg hinv_nn]
      exact mul_le_mul (div_le_div_of_nonneg_right hz_abs hn_sqrt.le) hinv_le hinv_nn
        (div_nonneg ((abs_nonneg _).trans hz_abs) hn_sqrt.le)
    have hs_ub : s ≤ (1 - p_l) * s₀ + p_u * s₁ :=
      add_le_add (mul_le_mul_of_nonneg_right (by linarith [hp.1]) hs₀)
        (mul_le_mul_of_nonneg_right hp.2 hs₁)
    have hφ0_nn : 0 ≤ gaussianPDFReal 0 1 0 := gaussianPDFReal_nonneg 0 1 0
    have h1 := (le_abs_self _).trans habs_cdf
    have h2 :
        gaussianPDFReal 0 1 0 *
            |z_p / (Real.sqrt (n : ℝ) * Real.sqrt v_p) -
              z_p / (Real.sqrt (n : ℝ) * Real.sqrt (v_p + s))| ≤
          φ₀_hi * (((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) *
            (s / (2 * (v_l * Real.sqrt v_l)))) :=
      mul_le_mul hφ₀ harg_diff (abs_nonneg _) (hφ0_nn.trans hφ₀)
    have h3 :
        φ₀_hi * (((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) *
            (s / (2 * (v_l * Real.sqrt v_l)))) ≤
          (φ₀_hi * ((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) /
              (2 * (v_l * Real.sqrt v_l))) * ((1 - p_l) * s₀ + p_u * s₁) := by
      have hcoef_nn :
          0 ≤ φ₀_hi * ((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) /
            (2 * (v_l * Real.sqrt v_l)) := by
        have : 0 ≤ φ₀_hi := hφ0_nn.trans hφ₀
        have : 0 ≤ e_p := (abs_nonneg _).trans hdp
        positivity
      have hm := mul_le_mul_of_nonneg_left hs_ub hcoef_nn
      linarith [show φ₀_hi * (((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) *
          (s / (2 * (v_l * Real.sqrt v_l)))) =
        (φ₀_hi * ((|z_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) /
          (2 * (v_l * Real.sqrt v_l))) * s by ring]
    linarith
  -- First-order MVT on `g₀(x) = B_{k_eff}(x) - Φ(((k_eff + u_l - n x)) / (√n √(x (1 - x))))`:
  let g₀ : ℝ → ℝ := fun x =>
    (∑ j ∈ Finset.range (k_eff + 1), signBinomWeight n x j) -
      gaussianCDF ((((k_eff : ℝ) + u_l - (n : ℝ) * x)) /
        (Real.sqrt (n : ℝ) * Real.sqrt (x * (1 - x))))
  let g₀' : ℝ → ℝ := fun x =>
    let v_x := x * (1 - x)
    let z_x := (k_eff : ℝ) + u_l - (n : ℝ) * x
    let x_arg := z_x / (Real.sqrt (n : ℝ) * Real.sqrt v_x)
    let dx := (-(n : ℝ) / Real.sqrt v_x + z_x * ((x - 1 / 2) / (v_x * Real.sqrt v_x))) /
      Real.sqrt (n : ℝ)
    (if k < n then -(n : ℝ) * signBinomWeight (n - 1) x k else 0) -
      gaussianPDFReal 0 1 x_arg * dx
  have hdg₀ : ∀ x ∈ Icc p_l p_u, HasDerivAt g₀ (g₀' x) x := by
    intro x hx
    have hvx_pos : 0 < x * (1 - x) := hvl_pos.trans_le (hvl x hx)
    have hd_B :
        HasDerivAt (fun y : ℝ => ∑ j ∈ Finset.range (k_eff + 1), signBinomWeight n y j)
          (if k < n then -(n : ℝ) * signBinomWeight (n - 1) x k else 0) x := by
      split_ifs with hkn
      · simpa only [k_eff, min_eq_left hkn.le] using hasDerivAt_signBinomCDF hkn x
      · have hnk : n ≤ k := not_lt.mp hkn
        have hconst :
            (fun y : ℝ => ∑ j ∈ Finset.range (k_eff + 1), signBinomWeight n y j) =
              fun _ => 1 := by
          funext y
          simpa [k_eff, min_eq_right hnk] using signBinomCDF_eq_one_of_le le_rfl y
        rw [hconst]
        exact hasDerivAt_const x 1
    have hd_vx : HasDerivAt (fun y : ℝ => y * (1 - y)) (1 - 2 * x) x := by
      have := (hasDerivAt_id x).mul ((hasDerivAt_id x).const_sub 1)
      exact this.congr_deriv (by simp only [id_eq]; ring)
    have hd_sqrt : HasDerivAt (fun y : ℝ => Real.sqrt (y * (1 - y)))
        ((1 - 2 * x) / (2 * Real.sqrt (x * (1 - x)))) x :=
      hd_vx.sqrt hvx_pos.ne'
    have hd_inv_sqrt : HasDerivAt (fun y : ℝ => (Real.sqrt (y * (1 - y)))⁻¹)
        ((x - 1 / 2) / ((x * (1 - x)) * Real.sqrt (x * (1 - x)))) x := by
      refine (hd_sqrt.inv (Real.sqrt_pos.mpr hvx_pos).ne').congr_deriv ?_
      set v := x * (1 - x)
      set sv := Real.sqrt v
      have hsv_ne : sv ≠ 0 := (Real.sqrt_pos.mpr hvx_pos).ne'
      have hv_ne : v ≠ 0 := hvx_pos.ne'
      have hsq : sv ^ 2 = v := Real.sq_sqrt hvx_pos.le
      change -((1 - 2 * x) / (2 * sv)) / sv ^ 2 = (x - 1 / 2) / (v * sv)
      rw [hsq]
      field_simp [hsv_ne, hv_ne]
      ring
    have hd_zx : HasDerivAt (fun y : ℝ => (k_eff : ℝ) + u_l - (n : ℝ) * y) (-(n : ℝ)) x := by
      simpa using ((hasDerivAt_id x).const_mul (n : ℝ)).const_sub ((k_eff : ℝ) + u_l)
    have hd_arg :
        HasDerivAt
          (fun y : ℝ => ((k_eff : ℝ) + u_l - (n : ℝ) * y) /
            (Real.sqrt (n : ℝ) * Real.sqrt (y * (1 - y))))
          ((-(n : ℝ) / Real.sqrt (x * (1 - x)) +
              ((k_eff : ℝ) + u_l - (n : ℝ) * x) *
                ((x - 1 / 2) / ((x * (1 - x)) * Real.sqrt (x * (1 - x))))) /
            Real.sqrt (n : ℝ)) x := by
      have hrew :
          (fun y : ℝ => ((k_eff : ℝ) + u_l - (n : ℝ) * y) /
              (Real.sqrt (n : ℝ) * Real.sqrt (y * (1 - y)))) =
            fun y => (((k_eff : ℝ) + u_l - (n : ℝ) * y) *
              (Real.sqrt (y * (1 - y)))⁻¹) / Real.sqrt (n : ℝ) := by
        funext y; ring
      rw [hrew]
      exact ((hd_zx.mul hd_inv_sqrt).div_const (Real.sqrt (n : ℝ))).congr_deriv (by ring)
    exact hd_B.sub ((hasDerivAt_gaussianCDF _).comp x hd_arg)
  have hpm_mem : p_m ∈ Icc p_l p_u :=
    ⟨by dsimp [p_m]; linarith [hp.1, hp.2], by dsimp [p_m]; linarith [hp.1, hp.2]⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc p_l p_u) (f := g₀) (f' := g₀')
    (fun x hx => (hdg₀ x hx).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs, g₀'] using hgp x hx)
    (convex_Icc p_l p_u) hpm_mem hp
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  have hg₀_le : g₀ p ≤ g₀ p_m + gp_hi * e_p := by
    have h1 := (le_abs_self _).trans hmvt
    have h2 := mul_le_mul_of_nonneg_left hdp hgp_nn
    linarith
  dsimp [g₀, z_p, z_m, v_p, s] at hg₀_le hPhi_ku hs_diff ⊢
  rw [← add_assoc] at hPhi_ku hs_diff
  have hs_exp :
      (φ₀_hi * ((|(k_eff : ℝ) + u_l - (n : ℝ) * p_m| + (n : ℝ) * e_p) / Real.sqrt (n : ℝ)) /
          (2 * (v_l * Real.sqrt v_l))) * ((1 - p_l) * s₀ + p_u * s₁) =
        ((1 - p_l) * (φ₀_hi * ((|(k_eff : ℝ) + u_l - (n : ℝ) * p_m| + (n : ℝ) * e_p) /
            Real.sqrt (n : ℝ)) / (2 * (v_l * Real.sqrt v_l)))) * s₀ +
          (p_u * (φ₀_hi * ((|(k_eff : ℝ) + u_l - (n : ℝ) * p_m| + (n : ℝ) * e_p) /
            Real.sqrt (n : ℝ)) / (2 * (v_l * Real.sqrt v_l)))) * s₁ := by ring
  linarith only [hPhi_ku, hs_diff, hg₀_le, hs_exp]

/-! ## 3. Quasiconcave Cubic Majorant, `concaveF2`, and `2`-of-`k` Outgoing Witness -/

/-- **Calculus-free quasiconcave cubic indicator majorant:**
for `r < d < R`, `inv_d = 1 / (d - r)^2`, `inv_R = 1 / (R - r)^2`,
`B = (inv_d - inv_R) / (R - d)`, and `A = inv_d + B * d`:
`0 < B`, `0 < A - B * R`, and for every `y ≤ R`,
`(if d ≤ y then (1 : ℝ) else 0) ≤ (y - r) ^ 2 * (A - B * y)`. -/
theorem quasiconcaveCubic_ge_indicator {r d R : ℝ} (hrd : r < d) (hdR : d < R) :
    let inv_d := 1 / (d - r) ^ 2
    let inv_R := 1 / (R - r) ^ 2
    let B := (inv_d - inv_R) / (R - d)
    let A := inv_d + B * d
    0 < B ∧ 0 < A - B * R ∧
      ∀ {y : ℝ}, y ≤ R → (if d ≤ y then (1 : ℝ) else 0) ≤ (y - r) ^ 2 * (A - B * y) := by
  dsimp only
  have hdr_pos : 0 < d - r := sub_pos.mpr hrd
  have hRr_pos : 0 < R - r := sub_pos.mpr (hrd.trans hdR)
  have hRd_pos : 0 < R - d := sub_pos.mpr hdR
  set inv_d : ℝ := 1 / (d - r) ^ 2
  set inv_R : ℝ := 1 / (R - r) ^ 2
  set B : ℝ := (inv_d - inv_R) / (R - d)
  set A : ℝ := inv_d + B * d
  have hB_pos : 0 < B := by
    have hdiff : inv_d - inv_R = ((R - d) * ((d - r) + (R - r))) / ((d - r) ^ 2 * (R - r) ^ 2) := by
      dsimp [inv_d, inv_R]
      field_simp [hdr_pos.ne', hRr_pos.ne']
      ring
    dsimp [B]
    rw [hdiff]
    positivity
  have hAB_R : A - B * R = inv_R := by
    dsimp [A, B]
    field_simp [hRd_pos.ne']
    ring
  have hinvR_pos : 0 < inv_R := by dsimp [inv_R]; positivity
  refine ⟨hB_pos, by linarith, fun {y} hyR => ?_⟩
  split_ifs with hdy
  · have hfac :
        (y - r) ^ 2 * (A - B * y) - 1 =
          (y - d) * (R - y) * (B * (y - r) + 1 / ((d - r) * (R - r))) := by
      dsimp [A, B, inv_d, inv_R]
      field_simp [hdr_pos.ne', hRr_pos.ne', hRd_pos.ne']
      ring
    have hyr_pos : 0 < y - r := by linarith
    have hnn : 0 ≤ (y - d) * (R - y) * (B * (y - r) + 1 / ((d - r) * (R - r))) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hdy) (sub_nonneg.mpr hyR)) (by positivity)
    linarith
  · have hAB_y : 0 ≤ A - B * y := by
      have : A - B * y = (A - B * R) + B * (R - y) := by ring
      rw [this, hAB_R]
      exact add_nonneg hinvR_pos.le (mul_nonneg hB_pos.le (sub_nonneg.mpr hyR))
    exact mul_nonneg (sq_nonneg _) hAB_y

/-- **Quasiconcave cubic closed-tail probability upper bound:**
for any measurable centered `X : Ω → ℝ` on a probability space with `-R ≤ X` a.e., integrable
powers up to `3`, and `r < d < R`,
`P(X ≤ -d) ≤ B * E[X^3] + (A + 2 * B * r) * E[X^2] + A * r^2`. -/
theorem prob_le_quasiconcave_cubic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X)
    (hX1 : Integrable X μ) (hX2 : Integrable (fun ω => X ω ^ 2) μ)
    (hX3 : Integrable (fun ω => X ω ^ 3) μ)
    (hmean : (∫ ω, X ω ∂μ) = 0)
    {r d R : ℝ} (hrd : r < d) (hdR : d < R) (hbdd : ∀ᵐ ω ∂μ, -R ≤ X ω) :
    let inv_d := 1 / (d - r) ^ 2
    let inv_R := 1 / (R - r) ^ 2
    let B := (inv_d - inv_R) / (R - d)
    let A := inv_d + B * d
    μ.real {ω | X ω ≤ -d} ≤
      B * (∫ ω, X ω ^ 3 ∂μ) + (A + 2 * B * r) * (∫ ω, X ω ^ 2 ∂μ) + A * r ^ 2 := by
  dsimp only
  set inv_d : ℝ := 1 / (d - r) ^ 2
  set inv_R : ℝ := 1 / (R - r) ^ 2
  set B : ℝ := (inv_d - inv_R) / (R - d)
  set A : ℝ := inv_d + B * d
  obtain ⟨_, _, hpt_ind⟩ := quasiconcaveCubic_ge_indicator hrd hdR
  let E : Set Ω := {ω | X ω ≤ -d}
  have hE_meas : MeasurableSet E := measurableSet_le hX measurable_const
  have hae_le : ∀ᵐ ω ∂μ,
      E.indicator (fun _ => (1 : ℝ)) ω ≤
        B * X ω ^ 3 + (A + 2 * B * r) * X ω ^ 2 +
          (2 * A * r + B * r ^ 2) * X ω + A * r ^ 2 := by
    filter_upwards [hbdd] with ω hω
    have hyR : -X ω ≤ R := by linarith
    have h1 := hpt_ind hyR
    have hpoly :
        (-X ω - r) ^ 2 * (A - B * (-X ω)) =
          B * X ω ^ 3 + (A + 2 * B * r) * X ω ^ 2 +
            (2 * A * r + B * r ^ 2) * X ω + A * r ^ 2 := by ring
    rw [hpoly] at h1
    by_cases hmem : ω ∈ E
    · have hdY : d ≤ -X ω := by simp only [E, mem_ofPred_eq] at hmem; linarith
      rw [indicator_of_mem hmem]
      simpa [hdY] using h1
    · have hndY : ¬ d ≤ -X ω := by simp only [E, mem_ofPred_eq] at hmem; linarith
      rw [indicator_of_notMem hmem]
      simpa [hndY] using h1
  have hrhs_int : Integrable
      (fun ω => B * X ω ^ 3 + (A + 2 * B * r) * X ω ^ 2 +
        (2 * A * r + B * r ^ 2) * X ω + A * r ^ 2) μ := by
    exact (((hX3.const_mul B).add (hX2.const_mul (A + 2 * B * r))).add
      (hX1.const_mul (2 * A * r + B * r ^ 2))).add (integrable_const (A * r ^ 2))
  have hm := integral_mono_ae ((integrable_const (1 : ℝ)).indicator hE_meas) hrhs_int hae_le
  rw [integral_indicator hE_meas, integral_const, Measure.real, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one] at hm
  have hrhs_eq :
      (∫ ω, (B * X ω ^ 3 + (A + 2 * B * r) * X ω ^ 2 +
          (2 * A * r + B * r ^ 2) * X ω + A * r ^ 2) ∂μ) =
        B * (∫ ω, X ω ^ 3 ∂μ) + (A + 2 * B * r) * (∫ ω, X ω ^ 2 ∂μ) + A * r ^ 2 := by
    have h12 : Integrable (fun ω => B * X ω ^ 3 + (A + 2 * B * r) * X ω ^ 2) μ :=
      (hX3.const_mul B).add (hX2.const_mul (A + 2 * B * r))
    have h123 : Integrable
        (fun ω => B * X ω ^ 3 + (A + 2 * B * r) * X ω ^ 2 + (2 * A * r + B * r ^ 2) * X ω) μ :=
      h12.add (hX1.const_mul _)
    have ha1 := integral_add h123 (integrable_const (A * r ^ 2))
    have ha2 := integral_add h12 (hX1.const_mul (2 * A * r + B * r ^ 2))
    have ha3 := integral_add (hX3.const_mul B) (hX2.const_mul (A + 2 * B * r))
    rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul, integral_const_mul,
      hmean, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  rwa [hrhs_eq] at hm

/-- Incoming `commonNoiseSum` specialization of `prob_le_quasiconcave_cubic`:
under centered `ν₀, ν₁` with `-O₀ ≤ U₀ ≤ a₀` and `-a₁ ≤ U₁ ≤ O₁` a.e. (`0 ≤ O₀, a₀, a₁, O₁`),
`j ≤ n`, `R_j = (n - j) * O₀ + j * a₁`, and `r < d < R_j`,
`P(W_j ≤ -d) ≤ B * ((n - j) μ₀ + j μ₁) + (A + 2 B r) * ((n - j) s₀ + j s₁) + A r^2`. -/
theorem prob_commonNoiseSum_le_quasiconcave_cubic
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0) (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    {O₀ a₀ a₁ O₁ : ℝ} (hO₀ : 0 ≤ O₀) (_ha₀ : 0 ≤ a₀) (_ha₁ : 0 ≤ a₁) (_hO₁ : 0 ≤ O₁)
    (hBdd₀ : ∀ᵐ x ∂ν₀, -O₀ ≤ x ∧ x ≤ a₀)
    (hBdd₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x ∧ x ≤ O₁)
    {n j : ℕ} (hj : j ≤ n) {r d : ℝ}
    (hrd : r < d) (hdR : d < (n - j : ℕ) * O₀ + (j : ℝ) * a₁) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    let R_j := (n - j : ℕ) * O₀ + (j : ℝ) * a₁
    let inv_d := 1 / (d - r) ^ 2
    let inv_R := 1 / (R_j - r) ^ 2
    let B := (inv_d - inv_R) / (R_j - d)
    let A := inv_d + B * d
    let s₀ := ∫ x : ℝ, x ^ 2 ∂ν₀
    let s₁ := ∫ x : ℝ, x ^ 2 ∂ν₁
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂ν₀
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂ν₁
    μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
      B * ((n - j : ℕ) * μ₀ + (j : ℝ) * μ₁) +
        (A + 2 * B * r) * ((n - j : ℕ) * s₀ + (j : ℝ) * s₁) + A * r ^ 2 := by
  dsimp only
  set A_max : ℝ := max (max O₀ a₀) (max a₁ O₁)
  have hO₀_le : O₀ ≤ A_max := (le_max_left O₀ a₀).trans (le_max_left _ _)
  have ha₀_le : a₀ ≤ A_max := (le_max_right O₀ a₀).trans (le_max_left _ _)
  have ha₁_le : a₁ ≤ A_max := (le_max_left a₁ O₁).trans (le_max_right _ _)
  have hO₁_le : O₁ ≤ A_max := (le_max_right a₁ O₁).trans (le_max_right _ _)
  have hA_max : 0 ≤ A_max := hO₀.trans hO₀_le
  have habs₀ : ∀ᵐ x ∂ν₀, |x| ≤ A_max := by
    filter_upwards [hBdd₀] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2.trans ha₀_le⟩
  have habs₁ : ∀ᵐ x ∂ν₁, |x| ≤ A_max := by
    filter_upwards [hBdd₁] with x hx
    exact abs_le.mpr ⟨by linarith [hx.1], hx.2.trans hO₁_le⟩
  obtain ⟨hp_int, hW_mean, hW_var, hW_cub, _⟩ :=
    commonNoiseSum_moments_up_to_four ν₀ ν₁ hA_max habs₀ habs₁ hMean₀ hMean₁ n j hj
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  let W : (Fin n → ℝ × ℝ) → ℝ := fun ω =>
    commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)
  have hWm : Measurable W :=
    measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) j
  have hW_lo : ∀ᵐ ω ∂μ, -((n - j : ℕ) * O₀ + (j : ℝ) * a₁) ≤ W ω := by
    have hall : ∀ i : Fin n, ∀ᵐ ω ∂μ,
        -(if i.val < j then a₁ else O₀) ≤ (if i.val < j then (ω i).2 else (ω i).1) := fun i => by
      split_ifs with hij
      · filter_upwards [Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i hBdd₁] with ω hω; exact hω.1
      · filter_upwards [Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i hBdd₀] with ω hω; exact hω.1
    have hae_fin : ∀ᵐ ω ∂μ, ∀ i : Fin n,
        -(if i.val < j then a₁ else O₀) ≤ (if i.val < j then (ω i).2 else (ω i).1) := by
      rw [ae_all_iff]; exact hall
    filter_upwards [hae_fin] with ω hω
    have hle := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ => hω i
    have hsum_c :
        (∑ i : Fin n, -(if i.val < j then a₁ else O₀)) =
          -((n - j : ℕ) * O₀ + (j : ℝ) * a₁) := by
      have hite : ∀ i : Fin n,
          -(if i.val < j then a₁ else O₀) = if i.val < j then -a₁ else -O₀ := fun i => by
        split_ifs <;> rfl
      simp_rw [hite]
      rw [Mixture.sum_count_values n j hj]
      ring
    rwa [hsum_c] at hle
  have hW1 : Integrable W μ := (hp_int 1).congr (Eventually.of_forall fun ω => pow_one (W ω))
  have hres := prob_le_quasiconcave_cubic hWm hW1 (hp_int 2) (hp_int 3) hW_mean hrd hdR hW_lo
  dsimp only at hres
  rwa [hW_var, hW_cub] at hres

/-- Outgoing complementarity wrapper: for any measurable `W` on a probability space, if `u ≤ u_hi`,
`d = -u_hi`, and `P(W ≤ -d) ≤ U`, then `1 - U ≤ P(u < W)`. -/
theorem prob_gt_ge_one_sub_of_le_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℝ} (hW : Measurable W)
    {u u_hi U : ℝ} (hu : u ≤ u_hi) (hU : μ.real {ω | W ω ≤ u_hi} ≤ U) :
    1 - U ≤ μ.real {ω | u < W ω} := by
  have hcl := closedProbability_eq_one_sub_strict (μ := μ) hW u_hi
  have hmono : μ.real {ω | u_hi < W ω} ≤ μ.real {ω | u < W ω} :=
    measureReal_mono fun ω hω => lt_of_le_of_lt hu hω
  linarith

/--Incoming Cantelli tangent upper bound (`V / (V + d^2) ≤ V_m / (V_m + d^2) + d^2 / (V_m + d^2)^2 * (V - V_m)`
for `0 ≤ V`, `0 ≤ V_m`, `0 < d`). -/
theorem cantelli_le_tangent {V V_m d : ℝ} (hV : 0 ≤ V) (hVm : 0 ≤ V_m) (hd : 0 < d) :
    V / (V + d ^ 2) ≤
      V_m / (V_m + d ^ 2) + d ^ 2 / (V_m + d ^ 2) ^ 2 * (V - V_m) := by
  have h1 : 0 < V + d ^ 2 := by positivity
  have h2 : 0 < V_m + d ^ 2 := by positivity
  have hdiff :
      V_m / (V_m + d ^ 2) + d ^ 2 / (V_m + d ^ 2) ^ 2 * (V - V_m) - V / (V + d ^ 2) =
        d ^ 2 * (V - V_m) ^ 2 / ((V_m + d ^ 2) ^ 2 * (V + d ^ 2)) := by
    field_simp [h1.ne', h2.ne']
    ring
  have hnn : 0 ≤ d ^ 2 * (V - V_m) ^ 2 / ((V_m + d ^ 2) ^ 2 * (V + d ^ 2)) := by positivity
  linarith

/-- Incoming cubic-secant Chernoff + weighted AM–GM product bound (`main.tex`, lines 2948–2954):
for centered `ν₀, ν₁` with `-O₀ ≤ U₀ ≤ a₀` and `-a₁ ≤ U₁ ≤ O₁` a.e. (`-a₀ < O₀`, `-O₁ < a₁`,
`0 ≤ a₀, O₀, a₁, O₁`), `0 < n`, `j ≤ n`, `0 ≤ t`, and positive pivots `0 < P₀`, `0 < P₁`:
`P(W_j ≤ -d) ≤ exp(-t d) * P₀^{n - j} * P₁^j * (((n - j)/n) * (max 0 (1 + c₂₀ s₀ - c₃₀ μ₀) / P₀) + (j/n) * (max 0 (1 + c₂₁ s₁ - c₃₁ μ₁) / P₁))^n`. -/
theorem prob_commonNoiseSum_le_chernoff_cubic_secant
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0) (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    {O₀ a₀ a₁ O₁ t d P₀ P₁ : ℝ}
    (hO₀ : 0 ≤ O₀) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hO₁ : 0 ≤ O₁)
    (hspan₀ : -a₀ < O₀) (hspan₁ : -O₁ < a₁)
    (ht : 0 ≤ t) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hBdd₀ : ∀ᵐ x ∂ν₀, -O₀ ≤ x ∧ x ≤ a₀)
    (hBdd₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x ∧ x ≤ O₁)
    {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    let c₂₀ := t ^ 2 * (O₀ * expQuadRemainder (t * (-a₀)) - (-a₀) * expQuadRemainder (t * O₀)) /
      (O₀ - (-a₀))
    let c₃₀ := t ^ 2 * (expQuadRemainder (t * O₀) - expQuadRemainder (t * (-a₀))) / (O₀ - (-a₀))
    let c₂₁ := t ^ 2 * (a₁ * expQuadRemainder (t * (-O₁)) - (-O₁) * expQuadRemainder (t * a₁)) /
      (a₁ - (-O₁))
    let c₃₁ := t ^ 2 * (expQuadRemainder (t * a₁) - expQuadRemainder (t * (-O₁))) / (a₁ - (-O₁))
    let s₀ := ∫ x : ℝ, x ^ 2 ∂ν₀
    let s₁ := ∫ x : ℝ, x ^ 2 ∂ν₁
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂ν₀
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂ν₁
    let Q₀ := max 0 (1 + c₂₀ * s₀ - c₃₀ * μ₀)
    let Q₁ := max 0 (1 + c₂₁ * s₁ - c₃₁ * μ₁)
    μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
      Real.exp (-t * d) * P₀ ^ (n - j) * P₁ ^ j *
        (((n - j : ℕ) : ℝ) / (n : ℝ) * (Q₀ / P₀) + (j : ℝ) / (n : ℝ) * (Q₁ / P₁)) ^ n := by
  dsimp only
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  obtain ⟨hp0, _, _, _, _, _, _⟩ :=
    centered_bounded_moments measurable_id hMean₀ hO₀ ha₀ hBdd₀
  obtain ⟨hp1, _, _, _, _, _, _⟩ :=
    centered_bounded_moments measurable_id hMean₁ ha₁ hO₁ hBdd₁
  dsimp only [id_eq] at hp0 hp1
  set c₂₀ := t ^ 2 * (O₀ * expQuadRemainder (t * (-a₀)) - (-a₀) * expQuadRemainder (t * O₀)) /
    (O₀ - (-a₀))
  set c₃₀ := t ^ 2 * (expQuadRemainder (t * O₀) - expQuadRemainder (t * (-a₀))) / (O₀ - (-a₀))
  set c₂₁ := t ^ 2 * (a₁ * expQuadRemainder (t * (-O₁)) - (-O₁) * expQuadRemainder (t * a₁)) /
    (a₁ - (-O₁))
  set c₃₁ := t ^ 2 * (expQuadRemainder (t * a₁) - expQuadRemainder (t * (-O₁))) / (a₁ - (-O₁))
  -- Single-factor cubic-secant MGF bounds on `-U₀ ∈ [-a₀, O₀]` and `-U₁ ∈ [-O₁, a₁]`:
  have hmgf0 :
      Integrable (fun x : ℝ => Real.exp (t * (-x))) ν₀ ∧
        (∫ x : ℝ, Real.exp (t * (-x)) ∂ν₀) ≤
          max 0 (1 + c₂₀ * (∫ x : ℝ, x ^ 2 ∂ν₀) - c₃₀ * (∫ x : ℝ, x ^ 3 ∂ν₀)) := by
    have hsec := (exp_le_cubic_secant hspan₀ t).2.2.2
    have hint_e : Integrable (fun x : ℝ => Real.exp (t * (-x))) ν₀ := by
      refine (integrable_const (Real.exp (t * O₀))).mono' (by fun_prop) ?_
      filter_upwards [hBdd₀] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.1]) ht)
    refine ⟨hint_e, le_trans ?_ (le_max_right 0 _)⟩
    have hae : ∀ᵐ x ∂ν₀,
        Real.exp (t * (-x)) ≤ 1 - t * x + c₂₀ * x ^ 2 - c₃₀ * x ^ 3 := by
      filter_upwards [hBdd₀] with x hx
      have hm := hsec (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      dsimp [c₂₀, c₃₀]
      linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 3 = -(x ^ 3) by ring]
    have h1 : Integrable (fun x : ℝ => x) ν₀ :=
      (hp0 1).congr (Eventually.of_forall fun x => pow_one x)
    have hrhs_int : Integrable (fun x : ℝ => 1 - t * x + c₂₀ * x ^ 2 - c₃₀ * x ^ 3) ν₀ :=
      (((integrable_const 1).sub (h1.const_mul t)).add ((hp0 2).const_mul c₂₀)).sub
        ((hp0 3).const_mul c₃₀)
    have hm := integral_mono_ae hint_e hrhs_int hae
    have ha_eq :
        (∫ x : ℝ, (1 - t * x + c₂₀ * x ^ 2 - c₃₀ * x ^ 3) ∂ν₀) =
          1 + c₂₀ * (∫ x : ℝ, x ^ 2 ∂ν₀) - c₃₀ * (∫ x : ℝ, x ^ 3 ∂ν₀) := by
      have hsub1 := integral_sub
        (((integrable_const (1 : ℝ)).sub (h1.const_mul t)).add ((hp0 2).const_mul c₂₀))
        ((hp0 3).const_mul c₃₀)
      have hadd1 := integral_add ((integrable_const (1 : ℝ)).sub (h1.const_mul t))
        ((hp0 2).const_mul c₂₀)
      have hsub2 := integral_sub (integrable_const (1 : ℝ)) (h1.const_mul t)
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub1 hadd1 hsub2
      rw [hsub1, hadd1, hsub2, integral_const_mul, integral_const_mul, integral_const_mul,
        hMean₀, mul_zero, sub_zero, integral_const, probReal_univ, one_smul]
    rwa [ha_eq] at hm
  have hmgf1 :
      Integrable (fun x : ℝ => Real.exp (t * (-x))) ν₁ ∧
        (∫ x : ℝ, Real.exp (t * (-x)) ∂ν₁) ≤
          max 0 (1 + c₂₁ * (∫ x : ℝ, x ^ 2 ∂ν₁) - c₃₁ * (∫ x : ℝ, x ^ 3 ∂ν₁)) := by
    have hsec := (exp_le_cubic_secant hspan₁ t).2.2.2
    have hint_e : Integrable (fun x : ℝ => Real.exp (t * (-x))) ν₁ := by
      refine (integrable_const (Real.exp (t * a₁))).mono' (by fun_prop) ?_
      filter_upwards [hBdd₁] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hx.1]) ht)
    refine ⟨hint_e, le_trans ?_ (le_max_right 0 _)⟩
    have hae : ∀ᵐ x ∂ν₁,
        Real.exp (t * (-x)) ≤ 1 - t * x + c₂₁ * x ^ 2 - c₃₁ * x ^ 3 := by
      filter_upwards [hBdd₁] with x hx
      have hm := hsec (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      dsimp [c₂₁, c₃₁]
      linarith [show (-x) ^ 2 = x ^ 2 by ring, show (-x) ^ 3 = -(x ^ 3) by ring]
    have h1 : Integrable (fun x : ℝ => x) ν₁ :=
      (hp1 1).congr (Eventually.of_forall fun x => pow_one x)
    have hrhs_int : Integrable (fun x : ℝ => 1 - t * x + c₂₁ * x ^ 2 - c₃₁ * x ^ 3) ν₁ :=
      (((integrable_const 1).sub (h1.const_mul t)).add ((hp1 2).const_mul c₂₁)).sub
        ((hp1 3).const_mul c₃₁)
    have hm := integral_mono_ae hint_e hrhs_int hae
    have ha_eq :
        (∫ x : ℝ, (1 - t * x + c₂₁ * x ^ 2 - c₃₁ * x ^ 3) ∂ν₁) =
          1 + c₂₁ * (∫ x : ℝ, x ^ 2 ∂ν₁) - c₃₁ * (∫ x : ℝ, x ^ 3 ∂ν₁) := by
      have hsub1 := integral_sub
        (((integrable_const (1 : ℝ)).sub (h1.const_mul t)).add ((hp1 2).const_mul c₂₁))
        ((hp1 3).const_mul c₃₁)
      have hadd1 := integral_add ((integrable_const (1 : ℝ)).sub (h1.const_mul t))
        ((hp1 2).const_mul c₂₁)
      have hsub2 := integral_sub (integrable_const (1 : ℝ)) (h1.const_mul t)
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub1 hadd1 hsub2
      rw [hsub1, hadd1, hsub2, integral_const_mul, integral_const_mul, integral_const_mul,
        hMean₁, mul_zero, sub_zero, integral_const, probReal_univ, one_smul]
    rwa [ha_eq] at hm
  -- Independent coordinate product & Markov step:
  let U : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω =>
    if i.val < j then (ω i).2 else (ω i).1
  have hUm : ∀ i, Measurable (U i) := fun i => by
    dsimp [U]; split
    · exact measurable_snd.comp (measurable_pi_apply i)
    · exact measurable_fst.comp (measurable_pi_apply i)
  have hUind : iIndepFun U μ :=
    independent_selectedNoise (Mixture.pairedNoiseLaw_independent ν₀ ν₁ n) j
  let F : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω => Real.exp (t * (-U i ω))
  have hFm : ∀ i, Measurable (F i) := fun i => by dsimp [F]; have := hUm i; fun_prop
  have hFind : iIndepFun F μ :=
    hUind.comp (fun _ x => Real.exp (t * (-x))) (fun _ => by fun_prop)
  set C_max : ℝ := max (Real.exp (t * O₀)) (Real.exp (t * a₁))
  have hFbdd : ∀ i, ∀ᵐ ω ∂μ, |F i ω| ≤ C_max := fun i => by
    dsimp [F, U, C_max]; split
    · filter_upwards [Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i hBdd₁] with ω hω
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hω.1]) ht)).trans
        (le_max_right _ _)
    · filter_upwards [Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i hBdd₀] with ω hω
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hω.1]) ht)).trans
        (le_max_left _ _)
  have hprod_fact : ∀ s : Finset (Fin n),
      (∀ᵐ ω ∂μ, |∏ i ∈ s, F i ω| ≤ C_max ^ s.card) ∧
        Integrable (fun ω => ∏ i ∈ s, F i ω) μ ∧
        (∫ ω, (∏ i ∈ s, F i ω) ∂μ) = ∏ i ∈ s, ∫ ω, F i ω ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => refine ⟨by simp, integrable_const 1, by simp [probReal_univ]⟩
    | @insert i s hi ih =>
      obtain ⟨hsb, _, hs_eq⟩ := ih
      have hb_ins : ∀ᵐ ω ∂μ, |∏ k ∈ insert i s, F k ω| ≤ C_max ^ (insert i s).card := by
        filter_upwards [hFbdd i, hsb] with ω hωi hωs
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', abs_mul]
        exact mul_le_mul hωi hωs (abs_nonneg _) (le_max_of_le_left (Real.exp_pos _).le)
      have hint_ins : Integrable (fun ω => ∏ k ∈ insert i s, F k ω) μ := by
        refine (integrable_const (C_max ^ (insert i s).card)).mono'
          ((insert i s).measurable_prod fun k _ => hFm k).aestronglyMeasurable ?_
        filter_upwards [hb_ins] with ω hω; rwa [Real.norm_eq_abs]
      refine ⟨hb_ins, hint_ins, ?_⟩
      simp_rw [Finset.prod_insert hi]
      have hind_is : IndepFun (F i) (fun ω => ∏ k ∈ s, F k ω) μ := by
        have hdis : Disjoint ({i} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr hi
        have hind_f := hFind.indepFun_finset ({i} : Finset (Fin n)) s hdis hFm
        have hf1 : F i = (fun g : ({i} : Finset (Fin n)) → ℝ => g ⟨i, Finset.mem_singleton_self i⟩) ∘
            (fun ω (k : ({i} : Finset (Fin n))) => F k.val ω) := rfl
        have hf2 : (fun ω => ∏ k ∈ s, F k ω) =
            (fun g : s → ℝ => ∏ k : s, g k) ∘ (fun ω (k : s) => F k.val ω) := by
          funext ω; dsimp only [Function.comp_def]; rw [Finset.univ_eq_attach]
          exact (Finset.prod_attach s fun k => F k ω).symm
        rw [hf1, hf2]
        exact hind_f.comp (measurable_pi_apply _)
          (Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k)
      have hmul := hind_is.integral_fun_comp_mul_comp (hFm i).aemeasurable
        (s.measurable_prod fun k _ => hFm k).aemeasurable
        measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
      dsimp only [id_eq] at hmul
      rw [hmul, hs_eq]
  obtain ⟨_, hprod_int, hprod_eq⟩ := hprod_fact Finset.univ
  let E : Set (Fin n → ℝ × ℝ) :=
    {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d}
  have hE_meas : MeasurableSet E :=
    measurableSet_le
      (measurable_commonNoiseSum
        (fun i => measurable_fst.comp (measurable_pi_apply i))
        (fun i => measurable_snd.comp (measurable_pi_apply i)) j)
      measurable_const
  have hmarkov : ∀ ω, E.indicator (fun _ => (1 : ℝ)) ω ≤ Real.exp (-t * d) * ∏ i : Fin n, F i ω := by
    intro ω
    have hexp_W : Real.exp (-t * commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)) =
        ∏ i : Fin n, F i ω := by
      rw [← Real.exp_sum]; congr 1; unfold commonNoiseSum; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by dsimp [F, U]; ring
    rw [← hexp_W, ← Real.exp_add]
    by_cases hmem : ω ∈ E
    · rw [indicator_of_mem hmem]
      have hle : d + commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ 0 := by
        simp only [E, mem_ofPred_eq] at hmem; linarith
      exact Real.one_le_exp (by have := mul_nonpos_of_nonneg_of_nonpos ht hle; linarith)
    · rw [indicator_of_notMem hmem]; exact (Real.exp_pos _).le
  have hm := integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
    (hprod_int.const_mul _) hmarkov
  rw [integral_indicator hE_meas, integral_const, Measure.real, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one, integral_const_mul, hprod_eq] at hm
  change μ.real E ≤ Real.exp (-t * d) * ∏ i : Fin n, ∫ ω, F i ω ∂μ at hm
  set Q₀ := max 0 (1 + c₂₀ * (∫ x : ℝ, x ^ 2 ∂ν₀) - c₃₀ * (∫ x : ℝ, x ^ 3 ∂ν₀))
  set Q₁ := max 0 (1 + c₂₁ * (∫ x : ℝ, x ^ 2 ∂ν₁) - c₃₁ * (∫ x : ℝ, x ^ 3 ∂ν₁))
  have hFi_le : ∀ i : Fin n, (∫ ω, F i ω ∂μ) ≤ if i.val < j then Q₁ else Q₀ := fun i => by
    dsimp [F, U]; split_ifs
    · have hp_m := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => Real.exp (t * (-x))) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi; exact hi.symm.trans_le hmgf1.2
    · have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => Real.exp (t * (-x))) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi; exact hi.symm.trans_le hmgf0.2
  have hprod_le : (∏ i : Fin n, ∫ ω, F i ω ∂μ) ≤ Q₀ ^ (n - j) * Q₁ ^ j := by
    have hp_le :
        (∏ i : Fin n, ∫ ω, F i ω ∂μ) ≤ ∏ i : Fin n, (if i.val < j then Q₁ else Q₀) := by
      suffices ∀ s : Finset (Fin n),
          (∏ i ∈ s, ∫ ω, F i ω ∂μ) ≤ ∏ i ∈ s, (if i.val < j then Q₁ else Q₀) from
        this Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.prod_insert hi]
        have h0 : 0 ≤ ∫ ω, F i ω ∂μ := integral_nonneg fun _ => (Real.exp_pos _).le
        have hs0 : 0 ≤ ∏ k ∈ s, ∫ ω, F k ω ∂μ :=
          Finset.prod_nonneg fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le
        exact mul_le_mul (hFi_le i) ih hs0 (h0.trans (hFi_le i))
    refine hp_le.trans_eq ?_
    rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => if i < j then Q₁ else Q₀) n]
    have hn_eq : n = j + (n - j) := by omega
    rw [hn_eq, Finset.prod_range_add]
    have hfirst : (∏ i ∈ Finset.range j, if i < j then Q₁ else Q₀) = Q₁ ^ j := by
      calc (∏ i ∈ Finset.range j, if i < j then Q₁ else Q₀)
        _ = ∏ _i ∈ Finset.range j, Q₁ :=
            Finset.prod_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]
        _ = Q₁ ^ j := by rw [Finset.prod_const, Finset.card_range]
    have hlast : (∏ i ∈ Finset.range (n - j), if j + i < j then Q₁ else Q₀) = Q₀ ^ (n - j) := by
      calc (∏ i ∈ Finset.range (n - j), if j + i < j then Q₁ else Q₀)
        _ = ∏ _i ∈ Finset.range (n - j), Q₀ :=
            Finset.prod_congr rfl fun i _ => by simp [show ¬ (j + i < j) by omega]
        _ = Q₀ ^ (n - j) := by rw [Finset.prod_const, Finset.card_range]
    rw [hfirst, hlast, show j + (n - j) - j = n - j by omega, mul_comm]
  have hQ₀_nn : 0 ≤ Q₀ := le_max_left 0 _
  have hQ₁_nn : 0 ≤ Q₁ := le_max_left 0 _
  have hamgm := weighted_pow_amgm_pivots hQ₀_nn hQ₁_nn hP₀ hP₁ hn hj
  calc
    μ.real E ≤ Real.exp (-t * d) * (Q₀ ^ (n - j) * Q₁ ^ j) :=
      hm.trans (mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le)
    _ ≤ Real.exp (-t * d) *
          (P₀ ^ (n - j) * P₁ ^ j *
            (((n - j : ℕ) : ℝ) / (n : ℝ) * (Q₀ / P₀) + (j : ℝ) / (n : ℝ) * (Q₁ / P₁)) ^ n) :=
      mul_le_mul_of_nonneg_left hamgm (Real.exp_pos _).le
    _ = _ := by ring

/-- Global $C^1$ antitone concave `2`-of-`3` witness function:
`concaveF2 q = 1 - 3 (max 0 q)^2 + 2 (max 0 q)^3` for `max 0 q ≤ 1 / 2`, and
`5 / 4 - (3 / 2) * max 0 q` for `max 0 q > 1 / 2`. -/
def concaveF2 (q : ℝ) : ℝ :=
  let t := max 0 q
  if t ≤ 1 / 2 then 1 - 3 * t ^ 2 + 2 * t ^ 3 else 5 / 4 - (3 / 2 : ℝ) * t

/-- Antitonicity, concavity on `ℝ`, and lower bound on `1 - 3 q^2 + 2 q^3` for `concaveF2`
(proved with zero calculus via the exact supporting-tangent envelope `L_s(t)` for `s ∈ [0, 1/2]`). -/
theorem concaveF2_properties :
    Antitone concaveF2 ∧
      (∀ {x y α : ℝ}, 0 ≤ α → α ≤ 1 →
        (1 - α) * concaveF2 x + α * concaveF2 y ≤ concaveF2 ((1 - α) * x + α * y)) ∧
      (∀ {q_true q_bound : ℝ}, q_true ∈ Icc (0 : ℝ) 1 → q_true ≤ q_bound →
        concaveF2 q_bound ≤ 1 - 3 * q_true ^ 2 + 2 * q_true ^ 3) := by
  let f₀ : ℝ → ℝ := fun t =>
    if t ≤ 1 / 2 then 1 - 3 * t ^ 2 + 2 * t ^ 3 else 5 / 4 - (3 / 2 : ℝ) * t
  let L : ℝ → ℝ → ℝ := fun s t =>
    (1 - 3 * s ^ 2 + 2 * s ^ 3) - 6 * s * (1 - s) * (t - s)
  have hL_ge : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) (1 / 2) → 0 ≤ t → f₀ t ≤ L s t := by
    intro s t hs ht
    dsimp [f₀, L]
    split_ifs with ht_half
    · have hid :
          ((1 - 3 * s ^ 2 + 2 * s ^ 3) - 6 * s * (1 - s) * (t - s)) -
              (1 - 3 * t ^ 2 + 2 * t ^ 3) =
            (t - s) ^ 2 * (3 - 2 * t - 4 * s) := by ring
      have hpos : 0 ≤ 3 - 2 * t - 4 * s := by linarith [hs.2]
      nlinarith [sq_nonneg (t - s)]
    · have hid :
          ((1 - 3 * s ^ 2 + 2 * s ^ 3) - 6 * s * (1 - s) * (t - s)) -
              (5 / 4 - (3 / 2 : ℝ) * t) =
            (1 - 2 * s) ^ 2 * ((1 - 2 * s) / 2 + (3 / 2 : ℝ) * (t - 1 / 2)) := by ring
      have h1 : 0 ≤ 1 - 2 * s := by linarith [hs.2]
      have h2 : 0 ≤ t - 1 / 2 := by linarith
      have hnn : 0 ≤ (1 - 2 * s) ^ 2 * ((1 - 2 * s) / 2 + (3 / 2 : ℝ) * (t - 1 / 2)) :=
        mul_nonneg (sq_nonneg _) (by positivity)
      linarith
  have hL_att : ∀ {t : ℝ}, 0 ≤ t → L (min (1 / 2) t) t = f₀ t := by
    intro t ht
    dsimp [f₀, L]
    split_ifs with ht_half
    · rw [min_eq_right ht_half]; ring
    · rw [min_eq_left (le_of_not_ge ht_half)]; ring
  have hL_anti : ∀ {s a b : ℝ}, s ∈ Icc (0 : ℝ) (1 / 2) → a ≤ b → L s b ≤ L s a := by
    intro s a b hs hab
    dsimp [L]
    have hsl : 0 ≤ 6 * s * (1 - s) := mul_nonneg (mul_nonneg (by norm_num) hs.1) (by linarith [hs.2])
    nlinarith
  have hf₀_anti' : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → f₀ b ≤ f₀ a := by
    intro a b ha hab
    have hs_mem : min (1 / 2 : ℝ) a ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨le_min (by norm_num) ha, min_le_left _ _⟩
    calc
      f₀ b ≤ L (min (1 / 2) a) b := hL_ge hs_mem (ha.trans hab)
      _ ≤ L (min (1 / 2) a) a := hL_anti hs_mem hab
      _ = f₀ a := hL_att ha
  have hanti : Antitone concaveF2 := by
    intro x y hxy
    exact hf₀_anti' (le_max_left 0 x) (max_le_max le_rfl hxy)
  have hconc : ∀ {x y α : ℝ}, 0 ≤ α → α ≤ 1 →
      (1 - α) * concaveF2 x + α * concaveF2 y ≤ concaveF2 ((1 - α) * x + α * y) := by
    intro x y α hα0 hα1
    set t₁ := max 0 x
    set t₂ := max 0 y
    set t := max 0 ((1 - α) * x + α * y)
    have ht_le : t ≤ (1 - α) * t₁ + α * t₂ := by
      have h0 : 0 ≤ (1 - α) * t₁ + α * t₂ :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hα1) (le_max_left 0 x))
          (mul_nonneg hα0 (le_max_left 0 y))
      have hxy_le : (1 - α) * x + α * y ≤ (1 - α) * t₁ + α * t₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 x) (sub_nonneg.mpr hα1))
          (mul_le_mul_of_nonneg_left (le_max_right 0 y) hα0)
      exact max_le h0 hxy_le
    set s := min (1 / 2 : ℝ) t
    have hs_mem : s ∈ Icc (0 : ℝ) (1 / 2) :=
      ⟨le_min (by norm_num) (le_max_left 0 _), min_le_left _ _⟩
    have hlin :
        L s ((1 - α) * t₁ + α * t₂) = (1 - α) * L s t₁ + α * L s t₂ := by
      dsimp [L]; ring
    calc
      (1 - α) * concaveF2 x + α * concaveF2 y
        = (1 - α) * f₀ t₁ + α * f₀ t₂ := rfl
      _ ≤ (1 - α) * L s t₁ + α * L s t₂ :=
          add_le_add (mul_le_mul_of_nonneg_left (hL_ge hs_mem (le_max_left 0 x)) (sub_nonneg.mpr hα1))
            (mul_le_mul_of_nonneg_left (hL_ge hs_mem (le_max_left 0 y)) hα0)
      _ = L s ((1 - α) * t₁ + α * t₂) := hlin.symm
      _ ≤ L s t := hL_anti hs_mem ht_le
      _ = f₀ t := hL_att (le_max_left 0 _)
      _ = concaveF2 ((1 - α) * x + α * y) := rfl
  refine ⟨hanti, hconc, ?_⟩
  intro q_true q_bound hqt hqle
  have h1 : concaveF2 q_bound ≤ concaveF2 q_true := hanti hqle
  refine h1.trans ?_
  unfold concaveF2
  dsimp only
  rw [max_eq_right hqt.1]
  split_ifs with hhalf
  · exact le_rfl
  · have hdiff :
        (1 - 3 * q_true ^ 2 + 2 * q_true ^ 3) - (5 / 4 - (3 / 2 : ℝ) * q_true) =
          (2 * q_true - 1) ^ 3 / 4 := by ring
    have hpos : 0 ≤ 2 * q_true - 1 := by linarith
    have hnn : 0 ≤ (2 * q_true - 1) ^ 3 / 4 := by positivity
    linarith

/-- **`2`-of-`k` outgoing witness lower bound (`k = 2` affine tangent and `k ≥ 3` `concaveF2`):**
under `pairedNoiseLaw ν₀ ν₁ n`, if `ν₀` is centered with `U₀ ≤ a₀` a.e. (`0 ≤ a₀`) and
`E[U₀^2] ≤ w₀` (`0 ≤ w₀`), `ν₁` is centered with `-a₁ ≤ U₁` a.e. (`0 ≤ a₁`), `2 ≤ k ≤ n`,
`0 < B`, `u ≤ u_hi`, `b = (u_hi + B + (k - 2) * a₁) / 2`, and `ν₁.real (Iic b) ≤ q_bound`:
- for `k = 2` and any `q₀ ≤ 1`:
  `((1 - q₀)^2 - 2 * (1 - q₀) * (q_bound - q₀)) * max (B^2 / ((n - 2) w₀ + B^2)) (B / (B + (n - 2) a₀)) ≤ P(W_2 > u)`;
- for `3 ≤ k`:
  `concaveF2 q_bound * max (B^2 / ((n - k) w₀ + B^2)) (B / (B + (n - k) a₀)) ≤ P(W_k > u)`. -/
theorem prob_commonNoiseSum_gt_ge_two_copies
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hInt₀_sq : Integrable (fun x : ℝ => x ^ 2) ν₀)
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0)
    {a₀ a₁ w₀ q_bound u u_hi B : ℝ}
    (ha₀ : 0 ≤ a₀) (_ha₁ : 0 ≤ a₁) (hw₀ : 0 ≤ w₀)
    (hvar₀ : (∫ x : ℝ, x ^ 2 ∂ν₀) ≤ w₀)
    (hBound₀ : ∀ᵐ x ∂ν₀, x ≤ a₀) (hBound₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x)
    {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n) (hB : 0 < B) (hu : u ≤ u_hi)
    (hq : ν₁.real (Iic ((u_hi + B + ((k : ℝ) - 2) * a₁) / 2)) ≤ q_bound) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    let pu₀ := max (B ^ 2 / ((n - k : ℕ) * w₀ + B ^ 2)) (B / (B + (n - k : ℕ) * a₀))
    (k = 2 → ∀ {q₀ : ℝ}, q₀ ≤ 1 →
      ((1 - q₀) ^ 2 - 2 * (1 - q₀) * (q_bound - q₀)) * pu₀ ≤
        μ.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)}) ∧
      (3 ≤ k →
        concaveF2 q_bound * pu₀ ≤
          μ.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)}) := by
  dsimp only
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  set b : ℝ := (u_hi + B + ((k : ℝ) - 2) * a₁) / 2
  set pu₀ : ℝ := max (B ^ 2 / ((n - k : ℕ) * w₀ + B ^ 2)) (B / (B + (n - k : ℕ) * a₀))
  have hpu₀_nn : 0 ≤ pu₀ := le_max_of_le_left (by positivity)
  let S_hi : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  let S_lo : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ i.val < k
  have hdisj : Disjoint S_hi S_lo := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S_hi ∪ S_lo = Finset.univ := by
    ext i; simp only [S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hcard_hi : S_hi.card = k := by
    have he : S_hi.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range k := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range, S_hi]
      exact ⟨fun ⟨i, hi, hval⟩ => hval ▸ hi, fun hm => ⟨⟨m, lt_of_lt_of_le hm hkn⟩, hm, rfl⟩⟩
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, he, Finset.card_range]
  have hcard_lo : S_lo.card = n - k := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_hi] at hc; omega
  let S₁ : (Fin n → ℝ × ℝ) → ℝ := fun ω => ∑ i ∈ S_hi, (ω i).2
  let S₀ : (Fin n → ℝ × ℝ) → ℝ := fun ω => ∑ i ∈ S_lo, (ω i).1
  have hW_eq : ∀ ω, commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) = S₁ ω + S₀ ω := by
    intro ω; unfold commonNoiseSum; rw [← hunion, Finset.sum_union hdisj]; congr 1
    · exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
    · exact Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2]
  have hind_pair := Mixture.pairedNoiseLaw_independent ν₀ ν₁ n
  let X_sel : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω =>
    if i.val < k then (ω i).2 else (ω i).1
  have hX_meas : ∀ i, Measurable (X_sel i) := fun i => by
    dsimp [X_sel]; split
    · exact measurable_snd.comp (measurable_pi_apply i)
    · exact measurable_fst.comp (measurable_pi_apply i)
  have hU_ind : iIndepFun X_sel μ := independent_selectedNoise hind_pair k
  have hind_S1_S0 : IndepFun S₁ S₀ μ := by
    have hind_sets := hU_ind.indepFun_finset S_hi S_lo hdisj hX_meas
    have h1_comp : S₁ = (fun f : S_hi → ℝ => ∑ i : S_hi, f i) ∘
        (fun ω (i : S_hi) => X_sel i.val ω) := by
      funext ω; dsimp only [S₁, Function.comp_def]
      rw [Finset.univ_eq_attach, ← Finset.sum_attach S_hi]
      exact Finset.sum_congr rfl fun c _ => by simp [X_sel, (Finset.mem_filter.mp c.2).2]
    have h0_comp : S₀ = (fun f : S_lo → ℝ => ∑ i : S_lo, f i) ∘
        (fun ω (i : S_lo) => X_sel i.val ω) := by
      funext ω; dsimp only [S₀, Function.comp_def]
      rw [Finset.univ_eq_attach, ← Finset.sum_attach S_lo]
      exact Finset.sum_congr rfl fun c _ => by simp [X_sel, (Finset.mem_filter.mp c.2).2]
    rw [h1_comp, h0_comp]
    exact hind_sets.comp
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
  -- `S₀` bound `pu₀ ≤ μ.real {ω | -B ≤ S₀ ω}`:
  have hS0_meas : Measurable S₀ :=
    S_lo.measurable_sum fun i _ => measurable_fst.comp (measurable_pi_apply i)
  have hInt₀_1 : Integrable (fun x : ℝ => x) ν₀ := integrable_id_of_integrable_sq hInt₀_sq
  have hS0_1 : Integrable S₀ μ :=
    integrable_finsetSum S_lo fun i _ => Mixture.integrable_pairedNoiseLaw_fst ν₀ ν₁ n i hInt₀_1
  have hS0_lp : MemLp S₀ 2 μ := by
    refine memLp_finsetSum S_lo fun i _ =>
      (memLp_two_iff_integrable_sq
        (measurable_fst.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr
        ((Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₀_sq)
  have hS0_mean : (∫ ω, S₀ ω ∂μ) = 0 := by
    dsimp [S₀]
    rw [integral_finsetSum S_lo fun i _ => Mixture.integrable_pairedNoiseLaw_fst ν₀ ν₁ n i hInt₀_1]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
    have hi := integral_map (f := fun x : ℝ => x) hp_m.aemeasurable (by fun_prop)
    rw [hp_m.map_eq] at hi; exact hi.symm.trans hMean₀
  have hS0_var : (∫ ω, S₀ ω ^ 2 ∂μ) ≤ (n - k : ℕ) * w₀ := by
    have hind_fst : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ × ℝ) => (ω i).1) μ :=
      hind_pair.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
    have hlp_i : ∀ i ∈ S_lo, MemLp (fun ω : Fin n → ℝ × ℝ => (ω i).1) 2 μ := fun i _ =>
      (memLp_two_iff_integrable_sq
        (measurable_fst.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr
        ((Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₀_sq)
    have hv := IndepFun.variance_sum (s := S_lo) hlp_i (fun i _ j _ hij => hind_fst.indepFun hij)
    have hfun : (∑ i ∈ S_lo, fun ω : Fin n → ℝ × ℝ => (ω i).1) = S₀ := by
      funext ω; simp [S₀, Finset.sum_apply]
    rw [hfun, variance_eq_integral hS0_meas.aemeasurable, hS0_mean] at hv
    simp only [sub_zero] at hv; rw [hv]
    have hterm : ∀ i ∈ S_lo, variance (fun ω : Fin n → ℝ × ℝ => (ω i).1) μ ≤ w₀ := fun i _ => by
      have hm_fst_i : Measurable (fun ω : Fin n → ℝ × ℝ => (ω i).1) :=
        measurable_fst.comp (measurable_pi_apply i)
      have hm_i : (∫ ω, (ω i).1 ∂μ) = 0 := by
        have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
        have hi := integral_map (f := fun x : ℝ => x) hp_m.aemeasurable (by fun_prop)
        rw [hp_m.map_eq] at hi; exact hi.symm.trans hMean₀
      rw [variance_eq_integral hm_fst_i.aemeasurable, hm_i]; simp only [sub_zero]
      have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x ^ 2) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi; exact hi.symm.trans_le hvar₀
    have hsum_le := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, hcard_lo, nsmul_eq_mul] at hsum_le
  have hS0_bdd : ∀ᵐ ω ∂μ, S₀ ω ≤ (n - k : ℕ) * a₀ := by
    have hae_all : ∀ᵐ ω ∂μ, ∀ i : Fin n, (ω i).1 ≤ a₀ := by
      rw [ae_all_iff]; exact fun i => Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i hBound₀
    filter_upwards [hae_all] with ω hω
    have hle := Finset.sum_le_sum fun i (_ : i ∈ S_lo) => hω i
    rwa [Finset.sum_const, hcard_lo, nsmul_eq_mul] at hle
  have hS0_prob : pu₀ ≤ μ.real {ω | -B ≤ S₀ ω} :=
    prob_ge_neg_ge_max_cantelli_markov hS0_meas hS0_1 hS0_lp.integrable_sq hS0_mean
      (by positivity) hS0_var (by positivity) hS0_bdd hB
  -- Combine any `S₁` lower bound `c_S1 ≤ μ.real {ω | u_hi + B < S₁ ω}` into `c_S1 * pu₀ ≤ P(W_k > u)`:
  have hcomb : ∀ {c_S1 : ℝ}, c_S1 ≤ μ.real {ω | u_hi + B < S₁ ω} →
      c_S1 * pu₀ ≤ μ.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
    intro c_S1 hc1
    rcases le_or_gt c_S1 0 with hle0 | hpos
    · exact (mul_nonpos_of_nonpos_of_nonneg hle0 hpu₀_nn).trans measureReal_nonneg
    · have hind_ev :
          μ ({ω | u_hi + B < S₁ ω} ∩ {ω | -B ≤ S₀ ω}) =
            μ {ω | u_hi + B < S₁ ω} * μ {ω | -B ≤ S₀ ω} :=
        hind_S1_S0.measure_inter_preimage_eq_mul (Ioi (u_hi + B)) (Ici (-B))
          measurableSet_Ioi measurableSet_Ici
      have hind_real :
          μ.real ({ω | u_hi + B < S₁ ω} ∩ {ω | -B ≤ S₀ ω}) =
            μ.real {ω | u_hi + B < S₁ ω} * μ.real {ω | -B ≤ S₀ ω} := by
        rw [measureReal_def, measureReal_def, measureReal_def, hind_ev, ENNReal.toReal_mul]
      have hsub_W :
          ({ω | u_hi + B < S₁ ω} ∩ {ω | -B ≤ S₀ ω}) ⊆
            {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
        rintro ω ⟨h1, h0⟩
        simp only [mem_ofPred_eq] at h1 h0 ⊢
        rw [hW_eq ω]; linarith
      calc
        c_S1 * pu₀ ≤ μ.real {ω | u_hi + B < S₁ ω} * μ.real {ω | -B ≤ S₀ ω} :=
          mul_le_mul hc1 hS0_prob hpu₀_nn measureReal_nonneg
        _ = μ.real ({ω | u_hi + B < S₁ ω} ∩ {ω | -B ≤ S₀ ω}) := hind_real.symm
        _ ≤ μ.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} :=
          measureReal_mono hsub_W
  -- Marginal probabilities of `{b < (ω i).2}` and `{(ω i).2 ≤ b}`:
  set q_true : ℝ := ν₁.real (Iic b)
  have hq_nn : 0 ≤ q_true := measureReal_nonneg
  have hq_le1 : q_true ≤ 1 := measureReal_le_one
  have hind_snd : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ × ℝ) => (ω i).2) μ :=
    hind_pair.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
  have hprob_le : ∀ i : Fin n, μ.real {ω | (ω i).2 ≤ b} = q_true := fun i => by
    have hp_m := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
    have hm_snd : Measurable (fun ω : Fin n → ℝ × ℝ => (ω i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    have hpre : {ω : Fin n → ℝ × ℝ | (ω i).2 ≤ b} = (fun ω => (ω i).2) ⁻¹' Iic b := rfl
    rw [hpre, ← map_measureReal_apply hm_snd measurableSet_Iic, hp_m.map_eq]
  have hprob_gt : ∀ i : Fin n, μ.real {ω | b < (ω i).2} = 1 - q_true := fun i => by
    have hm_snd : Measurable (fun ω : Fin n → ℝ × ℝ => (ω i).2) :=
      measurable_snd.comp (measurable_pi_apply i)
    have hc : ({ω : Fin n → ℝ × ℝ | (ω i).2 ≤ b})ᶜ = {ω | b < (ω i).2} := by ext ω; simp [not_le]
    rw [← hc, measureReal_compl (measurableSet_le hm_snd measurable_const), probReal_univ,
      hprob_le i]
  have hae_ge_neg : ∀ᵐ ω ∂μ, ∀ i : Fin n, -a₁ ≤ (ω i).2 := by
    rw [ae_all_iff]; exact fun i => Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i hBound₁
  -- Whenever two distinct indices `j₁ ≠ j₂` in `S_hi` satisfy `b < (ω j₁).2` and `b < (ω j₂).2`,
  -- and `-a₁ ≤ (ω i).2` for all `i`, we have `u_hi + B < S₁ ω`!
  have hsum_two : ∀ {ω : Fin n → ℝ × ℝ} (j₁ j₂ : Fin n),
      j₁ ∈ S_hi → j₂ ∈ S_hi → j₁ ≠ j₂ →
      (∀ i : Fin n, -a₁ ≤ (ω i).2) →
      b < (ω j₁).2 → b < (ω j₂).2 → u_hi + B < S₁ ω := by
    intro ω j₁ j₂ hj₁ hj₂ hne hall hgt1 hgt2
    have hj₂_er : j₂ ∈ S_hi.erase j₁ := Finset.mem_erase.mpr ⟨hne.symm, hj₂⟩
    have hsplit : S₁ ω = (ω j₁).2 + ((ω j₂).2 + ∑ i ∈ (S_hi.erase j₁).erase j₂, (ω i).2) := by
      dsimp [S₁]
      rw [← Finset.add_sum_erase _ _ hj₁, ← Finset.add_sum_erase _ _ hj₂_er]
    have hcard_er : ((S_hi.erase j₁).erase j₂).card = k - 2 := by
      rw [Finset.card_erase_of_mem hj₂_er, Finset.card_erase_of_mem hj₁, hcard_hi]
      omega
    have hrest_ge : -(((k - 2 : ℕ) : ℝ) * a₁) ≤ ∑ i ∈ (S_hi.erase j₁).erase j₂, (ω i).2 := by
      have hle := Finset.sum_le_sum fun i (_ : i ∈ (S_hi.erase j₁).erase j₂) => hall i
      rw [Finset.sum_const, hcard_er, nsmul_eq_mul] at hle
      linarith
    have hk2_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by simpa using Nat.cast_sub hk2
    rw [hk2_cast] at hrest_ge
    rw [hsplit]
    dsimp [b] at hgt1 hgt2
    linarith
  refine ⟨?_, ?_⟩
  · -- `k = 2`:
    intro hk_eq2 q₀ hq₀
    refine hcomb ?_
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi₀_hi : i₀ ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₀]; omega⟩
    have hi₁_hi : i₁ ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₁]; omega⟩
    have hne01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    let T₂ : Finset (Fin n) := {i₀, i₁}
    let E₂ : Set (Fin n → ℝ × ℝ) := ⋂ i ∈ T₂, {ω | b < (ω i).2}
    have hprod2 : μ E₂ = ∏ i ∈ T₂, μ {ω | b < (ω i).2} :=
      hind_snd.measure_inter_preimage_eq_mul T₂ (fun _ _ => measurableSet_Ioi)
    have hE2_prob : μ.real E₂ = (1 - q_true) ^ 2 := by
      rw [measureReal_def, hprod2, ENNReal.toReal_prod]
      change (∏ i ∈ T₂, μ.real {ω | b < (ω i).2}) = (1 - q_true) ^ 2
      rw [Finset.prod_pair hne01, hprob_gt i₀, hprob_gt i₁, sq]
    have hsub_ae : E₂ ≤ᵐ[μ] {ω | u_hi + B < S₁ ω} := by
      filter_upwards [hae_ge_neg] with ω hall hmem
      have h0 : b < (ω i₀).2 := Set.mem_iInter₂.mp hmem i₀ (by simp [T₂])
      have h1 : b < (ω i₁).2 := Set.mem_iInter₂.mp hmem i₁ (by simp [T₂])
      exact hsum_two i₀ i₁ hi₀_hi hi₁_hi hne01 hall h0 h1
    have hmono : μ.real E₂ ≤ μ.real {ω | u_hi + B < S₁ ω} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    have htan :
        (1 - q₀) ^ 2 - 2 * (1 - q₀) * (q_bound - q₀) ≤ (1 - q_true) ^ 2 := by
      have hid :
          (1 - q_true) ^ 2 - ((1 - q₀) ^ 2 - 2 * (1 - q₀) * (q_bound - q₀)) =
            (q_true - q₀) ^ 2 + 2 * (1 - q₀) * (q_bound - q_true) := by ring
      have hnn : 0 ≤ (q_true - q₀) ^ 2 + 2 * (1 - q₀) * (q_bound - q_true) :=
        add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sub_nonneg.mpr hq))
      linarith
    linarith
  · -- `3 ≤ k`:
    intro hk3
    refine hcomb ?_
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    let i₂ : Fin n := ⟨2, by omega⟩
    have hi₀_hi : i₀ ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₀]; omega⟩
    have hi₁_hi : i₁ ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₁]; omega⟩
    have hi₂_hi : i₂ ∈ S_hi := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [i₂]; omega⟩
    have h01 : i₀ ≠ i₁ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    have h02 : i₀ ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₀, i₂] at this; omega
    have h12 : i₁ ≠ i₂ := by intro h; have := congrArg Fin.val h; dsimp [i₁, i₂] at this; omega
    let T₃ : Finset (Fin n) := {i₀, i₁, i₂}
    have h0_not : i₀ ∉ ({i₁, i₂} : Finset (Fin n)) := by simp [h01, h02]
    let mkEv : Bool → Bool → Bool → Set (Fin n → ℝ × ℝ) := fun m0 m1 m2 =>
      let fn : Fin n → Set ℝ := fun i =>
        if i = i₀ then (if m0 then Ioi b else Iic b)
        else if i = i₁ then (if m1 then Ioi b else Iic b)
        else (if m2 then Ioi b else Iic b)
      ⋂ i ∈ T₃, (fun ω : Fin n → ℝ × ℝ => (ω i).2) ⁻¹' (fn i)
    have hmk_meas : ∀ m0 m1 m2, MeasurableSet (mkEv m0 m1 m2) := fun m0 m1 m2 =>
      T₃.measurableSet_biInter fun i _ => by
        refine MeasurableSet.preimage ?_ (measurable_snd.comp (measurable_pi_apply i))
        dsimp only
        split_ifs <;> first | exact measurableSet_Ioi | exact measurableSet_Iic
    have hmk_prob : ∀ m0 m1 m2,
        μ.real (mkEv m0 m1 m2) =
          (if m0 then 1 - q_true else q_true) *
            (if m1 then 1 - q_true else q_true) *
            (if m2 then 1 - q_true else q_true) := by
      intro m0 m1 m2
      let fn : Fin n → Set ℝ := fun i =>
        if i = i₀ then (if m0 then Ioi b else Iic b)
        else if i = i₁ then (if m1 then Ioi b else Iic b)
        else (if m2 then Ioi b else Iic b)
      have hfn_m : ∀ i ∈ T₃, MeasurableSet (fn i) := fun i _ => by
        dsimp [fn]; split_ifs <;> first | exact measurableSet_Ioi | exact measurableSet_Iic
      have hprod := hind_snd.measure_inter_preimage_eq_mul T₃ hfn_m
      change μ.real (⋂ i ∈ T₃, (fun ω : Fin n → ℝ × ℝ => (ω i).2) ⁻¹' (fn i)) = _
      rw [measureReal_def, hprod, ENNReal.toReal_prod]
      change (∏ i ∈ T₃, μ.real ((fun ω : Fin n → ℝ × ℝ => (ω i).2) ⁻¹' (fn i))) = _
      dsimp [T₃]
      rw [Finset.prod_insert h0_not, Finset.prod_pair h12]
      have hev0 : μ.real ((fun ω : Fin n → ℝ × ℝ => (ω i₀).2) ⁻¹' (fn i₀)) =
          if m0 then 1 - q_true else q_true := by
        simp only [fn, ↓reduceIte]
        cases m0 <;> [exact hprob_le i₀; exact hprob_gt i₀]
      have hev1 : μ.real ((fun ω : Fin n → ℝ × ℝ => (ω i₁).2) ⁻¹' (fn i₁)) =
          if m1 then 1 - q_true else q_true := by
        simp only [fn, h01.symm, ↓reduceIte]
        cases m1 <;> [exact hprob_le i₁; exact hprob_gt i₁]
      have hev2 : μ.real ((fun ω : Fin n → ℝ × ℝ => (ω i₂).2) ⁻¹' (fn i₂)) =
          if m2 then 1 - q_true else q_true := by
        simp only [fn, h02.symm, h12.symm, ↓reduceIte]
        cases m2 <;> [exact hprob_le i₂; exact hprob_gt i₂]
      rw [hev0, hev1, hev2, mul_assoc]
    have hdisj_mk : ∀ {a0 a1 a2 b0 b1 b2}, (a0, a1, a2) ≠ (b0, b1, b2) →
        Disjoint (mkEv a0 a1 a2) (mkEv b0 b1 b2) := by
      intro a0 a1 a2 b0 b1 b2 hne
      rw [Set.disjoint_left]
      intro ω hA hB
      have hA0 := Set.mem_iInter₂.mp hA i₀ (by simp [T₃])
      have hB0 := Set.mem_iInter₂.mp hB i₀ (by simp [T₃])
      have hA1 := Set.mem_iInter₂.mp hA i₁ (by simp [T₃])
      have hB1 := Set.mem_iInter₂.mp hB i₁ (by simp [T₃])
      have hA2 := Set.mem_iInter₂.mp hA i₂ (by simp [T₃])
      have hB2 := Set.mem_iInter₂.mp hB i₂ (by simp [T₃])
      simp only [mem_preimage, ↓reduceIte, h01.symm, h02.symm, h12.symm] at hA0 hB0 hA1 hB1 hA2 hB2
      by_cases he0 : a0 = b0
      · subst he0
        by_cases he1 : a1 = b1
        · subst he1
          have he2 : a2 ≠ b2 := fun h => hne (by rw [h])
          cases a2 <;> cases b2 <;> simp at he2 hA2 hB2 <;> linarith
        · cases a1 <;> cases b1 <;> simp at he1 hA1 hB1 <;> linarith
      · cases a0 <;> cases b0 <;> simp at he0 hA0 hB0 <;> linarith
    let E111 := mkEv true true true
    let E110 := mkEv true true false
    let E101 := mkEv true false true
    let E011 := mkEv false true true
    let U₃ := (E111 ∪ E110) ∪ (E101 ∪ E011)
    have hμ_prob : IsProbabilityMeasure μ := by dsimp [μ, Mixture.pairedNoiseLaw]; infer_instance
    have hU3_prob : μ.real U₃ = 1 - 3 * q_true ^ 2 + 2 * q_true ^ 3 := by
      have hd1 : Disjoint E111 E110 := hdisj_mk (by decide)
      have hd2 : Disjoint E101 E011 := hdisj_mk (by decide)
      have hd12 : Disjoint (E111 ∪ E110) (E101 ∪ E011) :=
        (hdisj_mk (by decide)).union_left (hdisj_mk (by decide)) |>.union_right
          ((hdisj_mk (by decide)).union_left (hdisj_mk (by decide)))
      dsimp [U₃]
      rw [measureReal_union hd12 ((hmk_meas _ _ _).union (hmk_meas _ _ _)),
          measureReal_union hd1 (hmk_meas _ _ _),
          measureReal_union hd2 (hmk_meas _ _ _)]
      dsimp [E111, E110, E101, E011]
      rw [hmk_prob, hmk_prob, hmk_prob, hmk_prob]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    have hsub_ae : U₃ ≤ᵐ[μ] {ω | u_hi + B < S₁ ω} := by
      filter_upwards [hae_ge_neg] with ω hall hmem
      rcases hmem with (h111 | h110) | (h101 | h011)
      · have h0 := Set.mem_iInter₂.mp h111 i₀ (by simp [T₃])
        have h1 := Set.mem_iInter₂.mp h111 i₁ (by simp [T₃])
        simp only [mem_preimage, ↓reduceIte, h01.symm, mem_Ioi] at h0 h1
        exact hsum_two i₀ i₁ hi₀_hi hi₁_hi h01 hall h0 h1
      · have h0 := Set.mem_iInter₂.mp h110 i₀ (by simp [T₃])
        have h1 := Set.mem_iInter₂.mp h110 i₁ (by simp [T₃])
        simp only [mem_preimage, ↓reduceIte, h01.symm, mem_Ioi] at h0 h1
        exact hsum_two i₀ i₁ hi₀_hi hi₁_hi h01 hall h0 h1
      · have h0 := Set.mem_iInter₂.mp h101 i₀ (by simp [T₃])
        have h2 := Set.mem_iInter₂.mp h101 i₂ (by simp [T₃])
        simp only [mem_preimage, ↓reduceIte, h02.symm, h12.symm, mem_Ioi] at h0 h2
        exact hsum_two i₀ i₂ hi₀_hi hi₂_hi h02 hall h0 h2
      · have h1 := Set.mem_iInter₂.mp h011 i₁ (by simp [T₃])
        have h2 := Set.mem_iInter₂.mp h011 i₂ (by simp [T₃])
        simp only [mem_preimage, ↓reduceIte, h01.symm, h02.symm, h12.symm, mem_Ioi] at h1 h2
        exact hsum_two i₁ i₂ hi₁_hi hi₂_hi h12 hall h1 h2
    have hmono : μ.real U₃ ≤ μ.real {ω | u_hi + B < S₁ ω} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    have hf2_le := concaveF2_properties.2.2 ⟨hq_nn, hq_le1⟩ hq
    linarith

/-! ## 4. Product 4D Trapezoid `Fin 4 × Fin 4`, Concave `r_conc`, Lagrangian Wrapper, and Outer Rays -/

/-- Outward sign-noise range bounds induced by `|X| ≤ R` a.e. under `P`:
with `O₀ = max 0 (h * R - p)` and `O₁ = max 0 (h * R - q)`, `-O₀ ≤ U₀` a.e. under
`negativeSignNoise P` and `U₁ ≤ O₁` a.e. under `positiveSignNoise P`. -/
theorem signNoise_outward_bounds_of_ae_abs_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let h := signScaleH P
    let O₀ := max 0 (h * R - p)
    let O₁ := max 0 (h * R - q)
    0 ≤ O₀ ∧ 0 ≤ O₁ ∧
      (∀ᵐ u ∂Mixture.negativeSignNoise P, -O₀ ≤ u) ∧
      (∀ᵐ u ∂Mixture.positiveSignNoise P, u ≤ O₁) := by
  dsimp only
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set h : ℝ := signScaleH P
  set d : ℝ := Mixture.signGap P
  have hd_pos : 0 < d := Mixture.signGap_pos hP
  have hh_pos : 0 < h := signScaleH_pos hP
  have hc_eq : Mixture.signCenter P = -d * p := Mixture.signCenter_eq_neg_gap_mul_prob hP
  obtain ⟨hp_ne, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  have hae_comp : ∀ (S : Set ℝ) {Q : ℝ → Prop}, P S ≠ 0 →
      (∀ᵐ x ∂(P : Measure ℝ).restrict S, Q x) →
      ∀ᵐ x ∂(Mixture.partitionComponent P S : Measure ℝ), Q x := by
    intro S Q hne hrest
    rw [ae_iff] at hrest ⊢
    have hsmul := congrArg (fun μ : Measure ℝ => μ {x | ¬ Q x})
      (Mixture.mass_smul_partitionComponent P S)
    simp only [Measure.smul_apply] at hsmul
    rw [hrest] at hsmul
    exact (smul_eq_zero.mp hsmul).resolve_left hne
  refine ⟨le_max_left 0 _, le_max_left 0 _, ?_, ?_⟩
  · unfold Mixture.negativeSignNoise Mixture.partitionNoise
    rw [ae_map_iff (by fun_prop) measurableSet_Ici]
    filter_upwards [hae_comp (Ioi 0)ᶜ hq_ne (ae_restrict_of_ae hsupp)] with x hx
    have hx_lo : -R ≤ x := (abs_le.mp hx).1
    rw [hc_eq]
    have hdiv : (x - -d * p) / d = h * x + p := by
      dsimp [h, d]; unfold signScaleH
      field_simp [(Mixture.signGap_pos hP).ne']; ring
    rw [hdiv]
    have h1 : -(h * R - p) ≤ h * x + p := by
      have := mul_le_mul_of_nonneg_left hx_lo hh_pos.le
      linarith
    have h2 : -max 0 (h * R - p) ≤ -(h * R - p) := neg_le_neg (le_max_right 0 _)
    exact h2.trans h1
  · unfold Mixture.positiveSignNoise Mixture.partitionNoise
    rw [ae_map_iff (by fun_prop) measurableSet_Iic]
    filter_upwards [hae_comp (Ioi 0) hp_ne (ae_restrict_of_ae hsupp)] with x hx
    have hx_hi : x ≤ R := (abs_le.mp hx).2
    rw [hc_eq]
    have hdiv : (x - (-d * p + d)) / d = h * x - q := by
      dsimp [h, d, q]; unfold signScaleH
      field_simp [(Mixture.signGap_pos hP).ne']; ring
    rw [hdiv]
    have h1 : h * x - q ≤ h * R - q := by
      have := mul_le_mul_of_nonneg_left hx_hi hh_pos.le
      linarith
    exact h1.trans (le_max_right 0 _)

/-- 2D affine-trapezoid 4-vertex convex combination (`Fin 4`), requiring ONLY `L s ≤ μ ≤ U s` at
the actual `s ∈ [s_l, s_u]` (`L s = m_L * s + b_L`, `U s = m_U * s + b_U`):
returns weights `w : Fin 4 → ℝ` (`0 ≤ w i`, `∑ i, w i = 1`) on the 4 corners
`0 ↦ (s_l, L s_l)`, `1 ↦ (s_l, U s_l)`, `2 ↦ (s_u, L s_u)`, `3 ↦ (s_u, U s_u)`
that also satisfy Jensen on `s^2`: `s^2 ≤ ∑ i, w i * (s_vert i)^2`. -/
def trap2DVertS (s_l s_u : ℝ) (i : Fin 4) : ℝ :=
  if i.val = 0 then s_l
  else if i.val = 1 then s_l
  else if i.val = 2 then s_u
  else s_u

def trap2DVertM (s_l s_u m_L b_L m_U b_U : ℝ) (i : Fin 4) : ℝ :=
  if i.val = 0 then m_L * s_l + b_L
  else if i.val = 1 then m_U * s_l + b_U
  else if i.val = 2 then m_L * s_u + b_L
  else m_U * s_u + b_U

theorem trap2D_exists_convex_comb {s_l s_u m_L b_L m_U b_U s μ : ℝ}
    (hs : s ∈ Icc s_l s_u)
    (hL : m_L * s + b_L ≤ μ) (hU : μ ≤ m_U * s + b_U) :
    ∃ w : Fin 4 → ℝ,
      (∀ i, 0 ≤ w i) ∧
      (∑ i : Fin 4, w i) = 1 ∧
      s = (∑ i : Fin 4, w i * trap2DVertS s_l s_u i) ∧
      μ = (∑ i : Fin 4, w i * trap2DVertM s_l s_u m_L b_L m_U b_U i) ∧
      s ^ 2 ≤ ∑ i : Fin 4, w i * (trap2DVertS s_l s_u i) ^ 2 := by
  set α : ℝ := if s_l < s_u then (s - s_l) / (s_u - s_l) else 0
  have hα0 : 0 ≤ α := by
    dsimp [α]; split_ifs with hlt
    · exact div_nonneg (sub_nonneg.mpr hs.1) (sub_pos.mpr hlt).le
    · exact le_rfl
  have hα1 : α ≤ 1 := by
    dsimp [α]; split_ifs with hlt
    · exact (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hs.2])
    · exact zero_le_one
  have hs_eq : (1 - α) * s_l + α * s_u = s := by
    dsimp [α]; split_ifs with hlt
    · field_simp [(sub_pos.mpr hlt).ne']; ring
    · have : s_l = s_u := le_antisymm (hs.1.trans hs.2) (not_lt.mp hlt)
      linarith [hs.1, hs.2]
  set Ls : ℝ := m_L * s + b_L
  set Us : ℝ := m_U * s + b_U
  set β : ℝ := if Ls < Us then (μ - Ls) / (Us - Ls) else 0
  have hβ0 : 0 ≤ β := by
    dsimp [β]; split_ifs with hlt
    · exact div_nonneg (sub_nonneg.mpr hL) (sub_pos.mpr hlt).le
    · exact le_rfl
  have hβ1 : β ≤ 1 := by
    dsimp [β]; split_ifs with hlt
    · exact (div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hU])
    · exact zero_le_one
  have hμ_eq : (1 - β) * Ls + β * Us = μ := by
    dsimp [β]; split_ifs with hlt
    · field_simp [(sub_pos.mpr hlt).ne']; ring
    · have : Ls = Us := le_antisymm (hL.trans hU) (not_lt.mp hlt)
      linarith [hL, hU]
  let w : Fin 4 → ℝ := fun i =>
    if i.val = 0 then (1 - α) * (1 - β)
    else if i.val = 1 then (1 - α) * β
    else if i.val = 2 then α * (1 - β)
    else α * β
  have hsum4 : ∀ f : Fin 4 → ℝ,
      (∑ i : Fin 4, f i) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ :=
    fun f => by rw [Fin.sum_univ_four]; rfl
  refine ⟨w, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> dsimp [w] <;>
      exact mul_nonneg (by linarith) (by linarith)
  · rw [hsum4]
    dsimp [w]
    ring
  · rw [hsum4]
    dsimp [w, trap2DVertS]
    linarith [hs_eq]
  · rw [hsum4]
    dsimp [w, trap2DVertM]
    rw [← hμ_eq]
    dsimp [Ls, Us]
    rw [← hs_eq]
    ring
  · rw [hsum4]
    dsimp [w, trap2DVertS]
    have hid :
        ((1 - α) * (1 - β) * s_l ^ 2 + (1 - α) * β * s_l ^ 2 +
            α * (1 - β) * s_u ^ 2 + α * β * s_u ^ 2) -
          ((1 - α) * s_l + α * s_u) ^ 2 =
        α * (1 - α) * (s_u - s_l) ^ 2 := by ring
    rw [← hs_eq]
    have hnn : 0 ≤ α * (1 - α) * (s_u - s_l) ^ 2 :=
      mul_nonneg (mul_nonneg hα0 (sub_nonneg.mpr hα1)) (sq_nonneg _)
    linarith only [hid, hnn]

private theorem centered_moment_tangent_bounds
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hMean : (∫ x : ℝ, x ∂ν) = 0)
    {L L_max U U_max sm : ℝ}
    (hL_nn : 0 ≤ L) (hL_le : L ≤ L_max)
    (hU_nn : 0 ≤ U) (hU_le : U ≤ U_max)
    (hBdd : ∀ᵐ x ∂ν, -L ≤ x ∧ x ≤ U) :
    let s := ∫ x : ℝ, x ^ 2 ∂ν
    let μ := ∫ x : ℝ, x ^ 3 ∂ν
    ((if 0 < L_max then 2 * sm / L_max - L_max else 0) * s +
        (if 0 < L_max then -(sm ^ 2 / L_max) else 0) ≤ μ) ∧
      (μ ≤ (if 0 < U_max then U_max - 2 * sm / U_max else 0) * s +
        (if 0 < U_max then sm ^ 2 / U_max else 0)) ∧
      ((∫ x : ℝ, x ^ 4 ∂ν) ≤ (U - L) * μ + L * U * s) := by
  dsimp only
  obtain ⟨hp, _, hL_z, hcub_lo, hU_z, hcub_hi, hq⟩ :=
    centered_bounded_moments measurable_id hMean hL_nn hU_nn hBdd
  dsimp only [id_eq] at hp hL_z hcub_lo hU_z hcub_hi hq
  set s := ∫ x : ℝ, x ^ 2 ∂ν
  set μ := ∫ x : ℝ, x ^ 3 ∂ν
  have hs_nn : 0 ≤ s := integral_nonneg fun _ => sq_nonneg _
  have hLm_nn : 0 ≤ L_max := hL_nn.trans hL_le
  have hUm_nn : 0 ≤ U_max := hU_nn.trans hU_le
  have hzero_m : s = 0 → μ = 0 := fun hs0 => by
    have hae0 : ∀ᵐ x ∂ν, x = 0 :=
      ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (hp 2)).mp hs0).mono
        fun _ hx => sq_eq_zero_iff.mp hx
    have h3 : (fun x : ℝ => x ^ 3) =ᵐ[ν] fun _ => 0 := hae0.mono fun _ hx => by simp [hx]
    dsimp [μ]; rw [integral_congr_ae h3, integral_zero]
  refine ⟨?_, ?_, hq⟩
  · split_ifs with hpos
    · have hpar : s ^ 2 / L_max - L_max * s ≤ μ := by
        rcases eq_or_lt_of_le hL_nn with h0 | hL_pos
        · have hs0 : s = 0 := hL_z h0.symm
          simp [hs0, hzero_m hs0]
        · calc s ^ 2 / L_max - L_max * s
            _ ≤ s ^ 2 / L - L * s := sub_le_sub
                (div_le_div_of_nonneg_left (sq_nonneg _) hL_pos hL_le)
                (mul_le_mul_of_nonneg_right hL_le hs_nn)
            _ ≤ μ := hcub_lo hL_pos
      have htan : (s ^ 2 / L_max - L_max * s) - ((2 * sm / L_max - L_max) * s + -(sm ^ 2 / L_max)) =
          (s - sm) ^ 2 / L_max := by field_simp [hpos.ne']; ring
      have hnn : 0 ≤ (s - sm) ^ 2 / L_max := by positivity
      linarith only [hpar, htan, hnn]
    · have h0 : L = 0 := le_antisymm (hL_le.trans_eq (le_antisymm (not_lt.mp hpos) hLm_nn)) hL_nn
      simp [hzero_m (hL_z h0)]
  · split_ifs with hpos
    · have hpar : μ ≤ U_max * s - s ^ 2 / U_max := by
        rcases eq_or_lt_of_le hU_nn with h0 | hU_pos
        · have hs0 : s = 0 := hU_z h0.symm
          simp [hs0, hzero_m hs0]
        · calc μ ≤ U * s - s ^ 2 / U := hcub_hi hU_pos
            _ ≤ U_max * s - s ^ 2 / U_max := sub_le_sub
                (mul_le_mul_of_nonneg_right hU_le hs_nn)
                (div_le_div_of_nonneg_left (sq_nonneg _) hU_pos hU_le)
      have htan : ((U_max - 2 * sm / U_max) * s + sm ^ 2 / U_max) - (U_max * s - s ^ 2 / U_max) =
          (s - sm) ^ 2 / U_max := by field_simp [hpos.ne']; ring
      have hnn : 0 ≤ (s - sm) ^ 2 / U_max := by positivity
      linarith only [hpar, htan, hnn]
    · have h0 : U = 0 := le_antisymm (hU_le.trans_eq (le_antisymm (not_lt.mp hpos) hUm_nn)) hU_nn
      simp [hzero_m (hU_z h0)]

/-- **Product 4D trapezoid enclosure (`Fin 4 × Fin 4`) and exact fourth-moment cross-term bound:**
for centered `ν₀` on `[-O₀, a₀]` (`0 ≤ O₀ ≤ O0u`, `0 ≤ a₀ ∈ [a0_min, a0_max]`) and centered `ν₁`
on `[-a₁, O₁]` (`0 ≤ a₁ ∈ [a1_min, a1_max]`, `0 ≤ O₁ ≤ O1u`) with `s₀ ∈ [s0l, s0u]`,
`s₁ ∈ [s1l, s1u]`, and any tangent midpoints `s0m, s1m : ℝ`, there exist nonnegative weights
`w : Fin 4 × Fin 4 → ℝ` summing to `1` such that:
1. `(s₀, s₁, μ₀, μ₁)` equals the `w`-convex combination of the 16 trapezoid vertices, AND
2. for every `k ≤ n`, `E[W_k^4] ≤ ∑ v, w v * m4_vert(k, v)` using the exact componentwise-convex
   cross-term `(n - k)(n - k - 1) s₀^2 + 2 (n - k) k s₀ s₁ + k (k - 1) s₁^2`! -/
theorem signNoise_moments_mem_trapezoid4D
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0) (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    {O₀ O0l O0u a₀ a0_min a0_max O₁ O1l O1u a₁ a1_min a1_max : ℝ}
    {s0l s0u s0m s1l s1u s1m : ℝ}
    (hO₀_nn : 0 ≤ O₀) (hO₀ : O₀ ∈ Icc O0l O0u)
    (ha₀_nn : 0 ≤ a₀) (ha₀ : a₀ ∈ Icc a0_min a0_max)
    (hO₁_nn : 0 ≤ O₁) (hO₁ : O₁ ∈ Icc O1l O1u)
    (ha₁_nn : 0 ≤ a₁) (ha₁ : a₁ ∈ Icc a1_min a1_max)
    (hBdd₀ : ∀ᵐ x ∂ν₀, -O₀ ≤ x ∧ x ≤ a₀)
    (hBdd₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x ∧ x ≤ O₁)
    (hs₀_mem : (∫ x : ℝ, x ^ 2 ∂ν₀) ∈ Icc s0l s0u)
    (hs₁_mem : (∫ x : ℝ, x ^ 2 ∂ν₁) ∈ Icc s1l s1u) :
    let m_L0 := if 0 < O0u then 2 * s0m / O0u - O0u else 0
    let b_L0 := if 0 < O0u then -(s0m ^ 2 / O0u) else 0
    let m_U0 := if 0 < a0_max then a0_max - 2 * s0m / a0_max else 0
    let b_U0 := if 0 < a0_max then s0m ^ 2 / a0_max else 0
    let m_L1 := if 0 < a1_max then -a1_max + 2 * s1m / a1_max else 0
    let b_L1 := if 0 < a1_max then -(s1m ^ 2 / a1_max) else 0
    let m_U1 := if 0 < O1u then O1u - 2 * s1m / O1u else 0
    let b_U1 := if 0 < O1u then s1m ^ 2 / O1u else 0
    let vS0 : Fin 4 × Fin 4 → ℝ := fun ij => trap2DVertS s0l s0u ij.1
    let vS1 : Fin 4 × Fin 4 → ℝ := fun ij => trap2DVertS s1l s1u ij.2
    let vM0 : Fin 4 × Fin 4 → ℝ := fun ij => trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0 ij.1
    let vM1 : Fin 4 × Fin 4 → ℝ := fun ij => trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1 ij.2
    ∃ w : Fin 4 × Fin 4 → ℝ,
      (∀ v, 0 ≤ w v) ∧
      (∑ v : Fin 4 × Fin 4, w v) = 1 ∧
      (∫ x : ℝ, x ^ 2 ∂ν₀) = (∑ v, w v * vS0 v) ∧
      (∫ x : ℝ, x ^ 2 ∂ν₁) = (∑ v, w v * vS1 v) ∧
      (∫ x : ℝ, x ^ 3 ∂ν₀) = (∑ v, w v * vM0 v) ∧
      (∫ x : ℝ, x ^ 3 ∂ν₁) = (∑ v, w v * vM1 v) ∧
      (∀ (n k : ℕ), k ≤ n →
        let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
        (∫ ω, commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) ^ 4 ∂μ) ≤
          ∑ v : Fin 4 × Fin 4, w v *
            ((n - k : ℕ) *
                max 0 (max ((a0_max - O0l) * vM0 v) ((a0_min - O0u) * vM0 v) +
                  O0u * a0_max * vS0 v) +
              (k : ℝ) *
                max 0 (max ((O1u - a1_min) * vM1 v) ((O1l - a1_max) * vM1 v) +
                  O1u * a1_max * vS1 v) +
              3 * (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * (vS0 v) ^ 2 +
                2 * ((n - k : ℕ) : ℝ) * (k : ℝ) * vS0 v * vS1 v +
                (k : ℝ) * ((k : ℝ) - 1) * (vS1 v) ^ 2))) := by
  dsimp only
  obtain ⟨hL0_le, hU0_ge, hq0⟩ :=
    centered_moment_tangent_bounds ν₀ hMean₀ hO₀_nn hO₀.2 ha₀_nn ha₀.2 (sm := s0m) hBdd₀
  obtain ⟨hL1_le', hU1_ge, hq1⟩ :=
    centered_moment_tangent_bounds ν₁ hMean₁ ha₁_nn ha₁.2 hO₁_nn hO₁.2 (sm := s1m) hBdd₁
  set m_L0 : ℝ := if 0 < O0u then 2 * s0m / O0u - O0u else 0
  set b_L0 : ℝ := if 0 < O0u then -(s0m ^ 2 / O0u) else 0
  set m_U0 : ℝ := if 0 < a0_max then a0_max - 2 * s0m / a0_max else 0
  set b_U0 : ℝ := if 0 < a0_max then s0m ^ 2 / a0_max else 0
  set m_L1 : ℝ := if 0 < a1_max then -a1_max + 2 * s1m / a1_max else 0
  set b_L1 : ℝ := if 0 < a1_max then -(s1m ^ 2 / a1_max) else 0
  set m_U1 : ℝ := if 0 < O1u then O1u - 2 * s1m / O1u else 0
  set b_U1 : ℝ := if 0 < O1u then s1m ^ 2 / O1u else 0
  set s₀ := ∫ x : ℝ, x ^ 2 ∂ν₀
  set s₁ := ∫ x : ℝ, x ^ 2 ∂ν₁
  set μ₀ := ∫ x : ℝ, x ^ 3 ∂ν₀
  set μ₁ := ∫ x : ℝ, x ^ 3 ∂ν₁
  have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun _ => sq_nonneg _
  have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun _ => sq_nonneg _
  have hO0u_nn : 0 ≤ O0u := hO₀_nn.trans hO₀.2
  have ha1u_nn : 0 ≤ a1_max := ha₁_nn.trans ha₁.2
  have hL1_le : m_L1 * s₁ + b_L1 ≤ μ₁ := by
    have hm_eq : m_L1 = if 0 < a1_max then 2 * s1m / a1_max - a1_max else 0 := by
      dsimp [m_L1]; split_ifs <;> ring
    rwa [hm_eq]
  obtain ⟨w₀, hw₀_nn, hw₀_sum, hs₀_eq, hμ₀_eq, hs₀_sq⟩ :=
    trap2D_exists_convex_comb hs₀_mem hL0_le hU0_ge
  obtain ⟨w₁, hw₁_nn, hw₁_sum, hs₁_eq, hμ₁_eq, hs₁_sq⟩ :=
    trap2D_exists_convex_comb hs₁_mem hL1_le hU1_ge
  let w : Fin 4 × Fin 4 → ℝ := fun ij => w₀ ij.1 * w₁ ij.2
  have hprod_sum : ∀ (f : Fin 4 → ℝ) (g : Fin 4 → ℝ),
      (∑ ij : Fin 4 × Fin 4, w ij * (f ij.1 * g ij.2)) =
        (∑ i : Fin 4, w₀ i * f i) * (∑ j : Fin 4, w₁ j * g j) := by
    intro f g
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by dsimp [w]; ring
  have hw_sum : (∑ v : Fin 4 × Fin 4, w v) = 1 := by
    have := hprod_sum (fun _ => 1) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hw₀_sum, hw₁_sum, mul_one]
  have hs0_prod : s₀ = ∑ v : Fin 4 × Fin 4, w v * trap2DVertS s0l s0u v.1 := by
    have := hprod_sum (trap2DVertS s0l s0u) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, ← hs₀_eq, hw₁_sum, mul_one]
  have hs1_prod : s₁ = ∑ v : Fin 4 × Fin 4, w v * trap2DVertS s1l s1u v.2 := by
    have := hprod_sum (fun _ => 1) (trap2DVertS s1l s1u)
    simp only [one_mul, mul_one] at this
    rw [this, ← hs₁_eq, hw₀_sum, one_mul]
  have hm0_prod : μ₀ = ∑ v : Fin 4 × Fin 4, w v * trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0 v.1 := by
    have := hprod_sum (trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, ← hμ₀_eq, hw₁_sum, mul_one]
  have hm1_prod : μ₁ = ∑ v : Fin 4 × Fin 4, w v * trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1 v.2 := by
    have := hprod_sum (fun _ => 1) (trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1)
    simp only [one_mul, mul_one] at this
    rw [this, ← hμ₁_eq, hw₀_sum, one_mul]
  refine ⟨w, fun ij => mul_nonneg (hw₀_nn ij.1) (hw₁_nn ij.2),
    hw_sum, hs0_prod, hs1_prod, hm0_prod, hm1_prod, ?_⟩
  intro n k hk
  set A_max : ℝ := max (max O₀ a₀) (max a₁ O₁)
  have hO₀_le : O₀ ≤ A_max := (le_max_left O₀ a₀).trans (le_max_left _ _)
  have ha₀_le : a₀ ≤ A_max := (le_max_right O₀ a₀).trans (le_max_left _ _)
  have ha₁_le : a₁ ≤ A_max := (le_max_left a₁ O₁).trans (le_max_right _ _)
  have hO₁_le : O₁ ≤ A_max := (le_max_right a₁ O₁).trans (le_max_right _ _)
  have hA_max : 0 ≤ A_max := hO₀_nn.trans hO₀_le
  have habs₀ : ∀ᵐ x ∂ν₀, |x| ≤ A_max := by
    filter_upwards [hBdd₀] with x hx
    exact abs_le.mpr ⟨(neg_le_neg hO₀_le).trans hx.1, hx.2.trans ha₀_le⟩
  have habs₁ : ∀ᵐ x ∂ν₁, |x| ≤ A_max := by
    filter_upwards [hBdd₁] with x hx
    exact abs_le.mpr ⟨(neg_le_neg ha₁_le).trans hx.1, hx.2.trans hO₁_le⟩
  obtain ⟨_, _, _, _, hW4⟩ :=
    commonNoiseSum_moments_up_to_four ν₀ ν₁ hA_max habs₀ habs₁ hMean₀ hMean₁ n k hk
  rw [hW4]
  have hm40_le :
      (∫ x : ℝ, x ^ 4 ∂ν₀) ≤
        max 0 (max ((a0_max - O0l) * μ₀) ((a0_min - O0u) * μ₀) + O0u * a0_max * s₀) := by
    refine le_trans hq0 (le_trans ?_ (le_max_right 0 _))
    have h1 : (a₀ - O₀) * μ₀ ≤ max ((a0_max - O0l) * μ₀) ((a0_min - O0u) * μ₀) := by
      rcases le_or_gt 0 μ₀ with hm_nn | hm_neg
      · exact (mul_le_mul_of_nonneg_right (by linarith only [ha₀.2, hO₀.1]) hm_nn).trans
          (le_max_left _ _)
      · exact (mul_le_mul_of_nonpos_right (by linarith only [ha₀.1, hO₀.2]) hm_neg.le).trans
          (le_max_right _ _)
    have h2 : O₀ * a₀ * s₀ ≤ O0u * a0_max * s₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hO₀.2 ha₀.2 ha₀_nn hO0u_nn) hs₀_nn
    exact add_le_add h1 h2
  have hm41_le :
      (∫ x : ℝ, x ^ 4 ∂ν₁) ≤
        max 0 (max ((O1u - a1_min) * μ₁) ((O1l - a1_max) * μ₁) + O1u * a1_max * s₁) := by
    refine le_trans hq1 (le_trans ?_ (le_max_right 0 _))
    have h1 : (O₁ - a₁) * μ₁ ≤ max ((O1u - a1_min) * μ₁) ((O1l - a1_max) * μ₁) := by
      rcases le_or_gt 0 μ₁ with hm_nn | hm_neg
      · exact (mul_le_mul_of_nonneg_right (by linarith only [hO₁.2, ha₁.1]) hm_nn).trans
          (le_max_left _ _)
      · exact (mul_le_mul_of_nonpos_right (by linarith only [hO₁.1, ha₁.2]) hm_neg.le).trans
          (le_max_right _ _)
    have h2 : a₁ * O₁ * s₁ ≤ O1u * a1_max * s₁ := by
      have : a₁ * O₁ ≤ O1u * a1_max := by
        calc a₁ * O₁ ≤ a1_max * O1u := mul_le_mul ha₁.2 hO₁.2 hO₁_nn ha1u_nn
          _ = O1u * a1_max := mul_comm _ _
      exact mul_le_mul_of_nonneg_right this hs₁_nn
    exact add_le_add h1 h2
  have hjensen_piece : ∀ (k_hi k_lo c : ℝ) (vS vM : Fin 4 × Fin 4 → ℝ) (s_val m_val : ℝ),
      s_val = (∑ v, w v * vS v) → m_val = (∑ v, w v * vM v) →
      max 0 (max (k_hi * m_val) (k_lo * m_val) + c * s_val) ≤
        ∑ v, w v * max 0 (max (k_hi * vM v) (k_lo * vM v) + c * vS v) := by
    intro k_hi k_lo c vS vM s_val m_val hs_v hm_v
    have hwv_nn : ∀ v : Fin 4 × Fin 4, 0 ≤ w v := fun ij => mul_nonneg (hw₀_nn ij.1) (hw₁_nn ij.2)
    refine max_le (Finset.sum_nonneg fun v _ => mul_nonneg (hwv_nn v) (le_max_left 0 _)) ?_
    have h_aff1 :
        k_hi * m_val + c * s_val ≤
          ∑ v, w v * max 0 (max (k_hi * vM v) (k_lo * vM v) + c * vS v) := by
      have hid : k_hi * m_val + c * s_val = ∑ v, w v * (k_hi * vM v + c * vS v) := by
        rw [hs_v, hm_v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hid]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hwv_nn v)
      exact (add_le_add (le_max_left _ _) (le_refl _)).trans (le_max_right 0 _)
    have h_aff2 :
        k_lo * m_val + c * s_val ≤
          ∑ v, w v * max 0 (max (k_hi * vM v) (k_lo * vM v) + c * vS v) := by
      have hid : k_lo * m_val + c * s_val = ∑ v, w v * (k_lo * vM v + c * vS v) := by
        rw [hs_v, hm_v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [hid]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hwv_nn v)
      exact (add_le_add (le_max_right _ _) (le_refl _)).trans (le_max_right 0 _)
    rcases le_total (k_hi * m_val) (k_lo * m_val) with hle | hle
    · rw [max_eq_right hle]; exact h_aff2
    · rw [max_eq_left hle]; exact h_aff1
  have hcross_id :
      ((n - k : ℕ) * s₀ + (k : ℝ) * s₁) ^ 2 - (n - k : ℕ) * s₀ ^ 2 - (k : ℝ) * s₁ ^ 2 =
        ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * s₀ ^ 2 +
          2 * ((n - k : ℕ) : ℝ) * (k : ℝ) * (s₀ * s₁) +
          (k : ℝ) * ((k : ℝ) - 1) * s₁ ^ 2 := by ring
  have hnk_nn : 0 ≤ ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos (n - k) with hz | hp
    · simp [hz]
    · have : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hp
      positivity
  have hk_nn : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · simp
    · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hp
      positivity
  have hs0_sq_prod :
      s₀ ^ 2 ≤ ∑ v : Fin 4 × Fin 4, w v * (trap2DVertS s0l s0u v.1) ^ 2 := by
    have := hprod_sum (fun i => (trap2DVertS s0l s0u i) ^ 2) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, hw₁_sum, mul_one]
    exact hs₀_sq
  have hs1_sq_prod :
      s₁ ^ 2 ≤ ∑ v : Fin 4 × Fin 4, w v * (trap2DVertS s1l s1u v.2) ^ 2 := by
    have := hprod_sum (fun _ => 1) (fun j => (trap2DVertS s1l s1u j) ^ 2)
    simp only [one_mul, mul_one] at this
    rw [this, hw₀_sum, one_mul]
    exact hs₁_sq
  have hs0s1_prod :
      s₀ * s₁ = ∑ v : Fin 4 × Fin 4, w v * (trap2DVertS s0l s0u v.1 * trap2DVertS s1l s1u v.2) := by
    rw [hprod_sum (trap2DVertS s0l s0u) (trap2DVertS s1l s1u), ← hs₀_eq, ← hs₁_eq]
  have hcross_le :
      ((n - k : ℕ) * s₀ + (k : ℝ) * s₁) ^ 2 - (n - k : ℕ) * s₀ ^ 2 - (k : ℝ) * s₁ ^ 2 ≤
        ∑ v : Fin 4 × Fin 4, w v *
          (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * (trap2DVertS s0l s0u v.1) ^ 2 +
            2 * ((n - k : ℕ) : ℝ) * (k : ℝ) * trap2DVertS s0l s0u v.1 * trap2DVertS s1l s1u v.2 +
            (k : ℝ) * ((k : ℝ) - 1) * (trap2DVertS s1l s1u v.2) ^ 2) := by
    rw [hcross_id, hs0s1_prod]
    have h1 := mul_le_mul_of_nonneg_left hs0_sq_prod hnk_nn
    have h2 := mul_le_mul_of_nonneg_left hs1_sq_prod hk_nn
    rw [Finset.mul_sum] at h1 h2
    have hrhs_split :
        (∑ v : Fin 4 × Fin 4, w v *
            (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * (trap2DVertS s0l s0u v.1) ^ 2 +
              2 * ((n - k : ℕ) : ℝ) * (k : ℝ) * trap2DVertS s0l s0u v.1 * trap2DVertS s1l s1u v.2 +
              (k : ℝ) * ((k : ℝ) - 1) * (trap2DVertS s1l s1u v.2) ^ 2)) =
          (∑ v : Fin 4 × Fin 4,
              ((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * (w v * (trap2DVertS s0l s0u v.1) ^ 2)) +
            2 * ((n - k : ℕ) : ℝ) * (k : ℝ) *
              (∑ v : Fin 4 × Fin 4, w v * (trap2DVertS s0l s0u v.1 * trap2DVertS s1l s1u v.2)) +
            (∑ v : Fin 4 × Fin 4,
              (k : ℝ) * ((k : ℝ) - 1) * (w v * (trap2DVertS s1l s1u v.2) ^ 2)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hrhs_split]
    exact add_le_add (add_le_add_left h1 _) h2
  have hj0 := hjensen_piece (a0_max - O0l) (a0_min - O0u) (O0u * a0_max)
    (fun ij => trap2DVertS s0l s0u ij.1) (fun ij => trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0 ij.1)
    s₀ μ₀ hs0_prod hm0_prod
  have hj1 := hjensen_piece (O1u - a1_min) (O1l - a1_max) (O1u * a1_max)
    (fun ij => trap2DVertS s1l s1u ij.2) (fun ij => trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1 ij.2)
    s₁ μ₁ hs1_prod hm1_prod
  have hm0_tot := mul_le_mul_of_nonneg_left (hm40_le.trans hj0) (Nat.cast_nonneg (n - k))
  have hm1_tot := mul_le_mul_of_nonneg_left (hm41_le.trans hj1) (Nat.cast_nonneg k)
  have hcr_tot := mul_le_mul_of_nonneg_left hcross_le (by norm_num : (0 : ℝ) ≤ 3)
  rw [Finset.mul_sum] at hm0_tot hm1_tot hcr_tot
  have hsum_all :
      (∑ v : Fin 4 × Fin 4, w v *
          ((n - k : ℕ) *
              max 0 (max ((a0_max - O0l) * trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0 v.1)
                ((a0_min - O0u) * trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0 v.1) +
                O0u * a0_max * trap2DVertS s0l s0u v.1) +
            (k : ℝ) *
              max 0 (max ((O1u - a1_min) * trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1 v.2)
                ((O1l - a1_max) * trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1 v.2) +
                O1u * a1_max * trap2DVertS s1l s1u v.2) +
            3 * (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * (trap2DVertS s0l s0u v.1) ^ 2 +
              2 * ((n - k : ℕ) : ℝ) * (k : ℝ) * trap2DVertS s0l s0u v.1 * trap2DVertS s1l s1u v.2 +
              (k : ℝ) * ((k : ℝ) - 1) * (trap2DVertS s1l s1u v.2) ^ 2))) =
        (∑ v, (n - k : ℕ) * (w v * max 0 (max ((a0_max - O0l) * trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0 v.1)
            ((a0_min - O0u) * trap2DVertM s0l s0u m_L0 b_L0 m_U0 b_U0 v.1) + O0u * a0_max * trap2DVertS s0l s0u v.1))) +
          (∑ v, (k : ℝ) * (w v * max 0 (max ((O1u - a1_min) * trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1 v.2)
            ((O1l - a1_max) * trap2DVertM s1l s1u m_L1 b_L1 m_U1 b_U1 v.2) + O1u * a1_max * trap2DVertS s1l s1u v.2))) +
          (∑ v, 3 * (w v * (((n - k : ℕ) : ℝ) * (((n - k : ℕ) : ℝ) - 1) * (trap2DVertS s0l s0u v.1) ^ 2 +
            2 * ((n - k : ℕ) : ℝ) * (k : ℝ) * trap2DVertS s0l s0u v.1 * trap2DVertS s1l s1u v.2 +
            (k : ℝ) * ((k : ℝ) - 1) * (trap2DVertS s1l s1u v.2) ^ 2))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hsum_all]
  exact add_le_add (add_le_add hm0_tot hm1_tot) hcr_tot

/-- **Concave `r_conc` lower bound on `thirdAbsoluteMoment P` and Jensen inequality:**
for `p ∈ [p_l, p_u]`, `v = p (1 - p) ∈ [v_l, v_u]` (`0 < v_l`, `v_u ≤ 1 / 4`),
`h ∈ [h_l, h_u]` (`0 < h_l`), and `0 ≤ r₀ ≤ (1 - 2 * v_u) / √v_u`, the function
`r_conc(s₀, s₁, μ₀, μ₁) := r₀ + min (N_rho / h_u^3) (N_rho / h_l^3)` is concave on `ℝ^4` and
satisfies `r_conc(s₀, s₁, μ₀, μ₁) ≤ thirdAbsoluteMoment P`. -/
theorem rho_ge_r_conc_and_concave {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {p_l p_u v_l v_u h_l h_u r₀ : ℝ}
    (hp : (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc p_l p_u)
    (hvl_pos : 0 < v_l) (hvu_q : v_u ≤ 1 / 4)
    (hv : (P (Ioi (0 : ℝ)) : ℝ) * (1 - (P (Ioi (0 : ℝ)) : ℝ)) ∈ Icc v_l v_u)
    (hhl : 0 < h_l) (hh : signScaleH P ∈ Icc h_l h_u)
    (hr₀_nn : 0 ≤ r₀) (hr₀_le : r₀ ≤ (1 - 2 * v_u) / Real.sqrt v_u) :
    let p_m := (p_l + p_u) / 2
    let q_m := 1 - p_m
    let e_p := (p_u - p_l) / 2
    let q_u := 1 - p_l
    let N_fn : ℝ → ℝ → ℝ → ℝ → ℝ := fun s₀ s₁ m₀ m₁ =>
      3 * v_l * (s₀ + s₁) - q_m * m₀ + p_m * m₁ - e_p * |m₀ + m₁| -
        (3 / 2 : ℝ) * r₀ * h_u * (q_u * s₀ + p_u * s₁)
    let r_fn : ℝ → ℝ → ℝ → ℝ → ℝ := fun s₀ s₁ m₀ m₁ =>
      let N := N_fn s₀ s₁ m₀ m₁
      r₀ + (if 0 ≤ N then N / h_u ^ 3 else N / h_l ^ 3)
    r_fn (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P)
        (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P)
        (∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P)
        (∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) ≤
      thirdAbsoluteMoment P ∧
      ∀ {ι : Type*} (V : Finset ι) (w vS0 vS1 vM0 vM1 : ι → ℝ),
        (∀ i ∈ V, 0 ≤ w i) → (∑ i ∈ V, w i) = 1 →
        (∑ i ∈ V, w i * r_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i)) ≤
          r_fn (∑ i ∈ V, w i * vS0 i) (∑ i ∈ V, w i * vS1 i)
            (∑ i ∈ V, w i * vM0 i) (∑ i ∈ V, w i * vM1 i) := by
  dsimp only
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set v : ℝ := p * q
  set h : ℝ := signScaleH P
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  have hh_pos : 0 < h := hhl.trans_le hh.1
  have hhu_pos : 0 < h_u := hh_pos.trans_le hh.2
  have hv_pos : 0 < v := hvl_pos.trans_le hv.1
  have hvu_pos : 0 < v_u := hv_pos.trans_le hv.2
  have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun _ => sq_nonneg _
  have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun _ => sq_nonneg _
  -- Rewrite `(if 0 ≤ N then N / h_u^3 else N / h_l^3) = min (N / h_u^3) (N / h_l^3)`:
  have hite_min : ∀ N : ℝ,
      (if 0 ≤ N then N / h_u ^ 3 else N / h_l ^ 3) = min (N / h_u ^ 3) (N / h_l ^ 3) := by
    intro N
    have hpow : h_l ^ 3 ≤ h_u ^ 3 := pow_le_pow_left₀ hhl.le (hh.1.trans hh.2) 3
    split_ifs with hN
    · exact (min_eq_left (div_le_div_of_nonneg_left hN (pow_pos hhl 3) hpow)).symm
    · have hN_neg : N < 0 := lt_of_not_ge hN
      have : N / h_l ^ 3 ≤ N / h_u ^ 3 := by
        rw [div_le_div_iff₀ (pow_pos hhl 3) (pow_pos hhu_pos 3)]
        nlinarith
      exact (min_eq_right this).symm
  refine ⟨?_, ?_⟩
  · -- 1. `v(1 - 2v) ≥ r₀ * v √v`:
    have hr0_v : r₀ * (v * Real.sqrt v) ≤ v * (1 - 2 * v) := by
      have h1m2vu : 0 < 1 - 2 * v_u := by linarith
      have h1m2v : 0 < 1 - 2 * v := by linarith [hv.2]
      have hsq_cmp : ((1 - 2 * v_u) / Real.sqrt v_u) ^ 2 ≤ ((1 - 2 * v) / Real.sqrt v) ^ 2 := by
        rw [div_pow, div_pow, Real.sq_sqrt hvu_pos.le, Real.sq_sqrt hv_pos.le,
          div_le_div_iff₀ hvu_pos hv_pos]
        have hid : (1 - 2 * v) ^ 2 * v_u - (1 - 2 * v_u) ^ 2 * v =
            (v_u - v) * (1 - 4 * v * v_u) := by ring
        have hvv : 4 * v * v_u ≤ 1 := by nlinarith [hv.2]
        nlinarith [hv.2]
      have hle_sqrt : (1 - 2 * v_u) / Real.sqrt v_u ≤ (1 - 2 * v) / Real.sqrt v := by
        have h1 : 0 ≤ (1 - 2 * v_u) / Real.sqrt v_u := by positivity
        have h2 : 0 ≤ (1 - 2 * v) / Real.sqrt v := by positivity
        nlinarith
      have hr0_v_div : r₀ ≤ (1 - 2 * v) / Real.sqrt v := hr₀_le.trans hle_sqrt
      have hm := mul_le_mul_of_nonneg_right hr0_v_div (mul_nonneg hv_pos.le (Real.sqrt_nonneg v))
      have hrhs : (1 - 2 * v) / Real.sqrt v * (v * Real.sqrt v) = v * (1 - 2 * v) := by
        field_simp [(Real.sqrt_pos.mpr hv_pos).ne']
      linarith
    -- 2. `h^3 - v √v ≤ (3/2) h (h^2 - v)`:
    have hh2_eq : h ^ 2 = v + (q * s₀ + p * s₁) := by
      have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
        exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
      have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
      dsimp [h, v]
      rw [signScaleH_sq_eq hP]
      unfold Mixture.signTotalVariance Mixture.signNoiseBudget
      rw [hqc]
    have hhv : Real.sqrt v ≤ h := by
      have : v ≤ h ^ 2 := by
        rw [hh2_eq]
        have hp_nn : 0 ≤ p := (P (Ioi (0 : ℝ))).coe_nonneg
        have hq_nn : 0 ≤ q := by
          have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
            exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
          dsimp [q, p]
          linarith [(P (Ioi (0 : ℝ))ᶜ).coe_nonneg]
        linarith [mul_nonneg hq_nn hs₀_nn, mul_nonneg hp_nn hs₁_nn]
      simpa only [Real.sqrt_sq hh_pos.le] using Real.sqrt_le_sqrt this
    have hh3_diff : h ^ 3 - v * Real.sqrt v ≤ (3 / 2 : ℝ) * h * (q * s₀ + p * s₁) := by
      set y := Real.sqrt v
      have hy2 : y ^ 2 = v := Real.sq_sqrt hv_pos.le
      have hid : (3 / 2 : ℝ) * h * (h ^ 2 - y ^ 2) - (h ^ 3 - y ^ 3) =
          (1 / 2 : ℝ) * (h - y) ^ 2 * (h + 2 * y) := by ring
      have hy3 : y ^ 3 = v * y := by rw [← hy2]; ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (h - y) ^ 2 * (h + 2 * y) :=
        mul_nonneg (by positivity) (by positivity [Real.sqrt_nonneg v])
      have hsub_eq : h ^ 2 - y ^ 2 = q * s₀ + p * s₁ := by rw [hy2, hh2_eq]; ring
      rw [hsub_eq, hy3] at hid
      linarith only [hid, hnn]
    have hr0_h3 :
        r₀ * (h ^ 3 - v * Real.sqrt v) ≤
          (3 / 2 : ℝ) * r₀ * h_u * ((1 - p_l) * s₀ + p_u * s₁) := by
      have h1 := mul_le_mul_of_nonneg_left hh3_diff hr₀_nn
      have hqs : q * s₀ + p * s₁ ≤ (1 - p_l) * s₀ + p_u * s₁ :=
        add_le_add (mul_le_mul_of_nonneg_right (by dsimp [q]; linarith [hp.1]) hs₀_nn)
          (mul_le_mul_of_nonneg_right hp.2 hs₁_nn)
      have hq_nn : 0 ≤ q := by
        have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
          exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
        dsimp [q, p]
        linarith [(P (Ioi (0 : ℝ))ᶜ).coe_nonneg]
      have hqs_nn : 0 ≤ q * s₀ + p * s₁ :=
        add_nonneg (mul_nonneg hq_nn hs₀_nn) (mul_nonneg (P (Ioi 0)).coe_nonneg hs₁_nn)
      have h2 : h * (q * s₀ + p * s₁) ≤ h_u * ((1 - p_l) * s₀ + p_u * s₁) :=
        mul_le_mul hh.2 hqs hqs_nn hhu_pos.le
      have h2r := mul_le_mul_of_nonneg_left h2 ((by norm_num : (0 : ℝ) ≤ 3 / 2))
      have h2rr := mul_le_mul_of_nonneg_left h2r hr₀_nn
      linarith [show r₀ * ((3 / 2 : ℝ) * (h * (q * s₀ + p * s₁))) =
          r₀ * ((3 / 2 : ℝ) * h * (q * s₀ + p * s₁)) by ring,
        show r₀ * ((3 / 2 : ℝ) * (h_u * ((1 - p_l) * s₀ + p_u * s₁))) =
          (3 / 2 : ℝ) * r₀ * h_u * ((1 - p_l) * s₀ + p_u * s₁) by ring]
    -- 3. Combine with `rho_mul_signScaleH_cube_eq`:
    have hrho := rho_mul_signScaleH_cube_eq hP
    dsimp only at hrho
    change thirdAbsoluteMoment P * h ^ 3 =
      v * (1 - 2 * v) + 3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁ at hrho
    set p_m := (p_l + p_u) / 2
    set e_p := (p_u - p_l) / 2
    have hdp : |p - p_m| ≤ e_p := abs_le.mpr ⟨by dsimp [p_m, e_p]; linarith [hp.1],
      by dsimp [p_m, e_p]; linarith [hp.2]⟩
    have hmu_lin : -(1 - p_m) * μ₀ + p_m * μ₁ - e_p * |μ₀ + μ₁| ≤ -q * μ₀ + p * μ₁ := by
      have hid : (-q * μ₀ + p * μ₁) - (-(1 - p_m) * μ₀ + p_m * μ₁) = (p - p_m) * (μ₀ + μ₁) := by
        dsimp [q]; ring
      have habs : -e_p * |μ₀ + μ₁| ≤ (p - p_m) * (μ₀ + μ₁) := by
        have h1 := neg_abs_le ((p - p_m) * (μ₀ + μ₁))
        rw [abs_mul] at h1
        have h2 := mul_le_mul_of_nonneg_right hdp (abs_nonneg (μ₀ + μ₁))
        linarith
      linarith
    have h3v : 3 * v_l * (s₀ + s₁) ≤ 3 * v * (s₀ + s₁) :=
      mul_le_mul_of_nonneg_right (by linarith [hv.1]) (add_nonneg hs₀_nn hs₁_nn)
    set N_pt := 3 * v_l * (s₀ + s₁) - (1 - p_m) * μ₀ + p_m * μ₁ - e_p * |μ₀ + μ₁| -
      (3 / 2 : ℝ) * r₀ * h_u * ((1 - p_l) * s₀ + p_u * s₁)
    have hN_le : N_pt ≤ (thirdAbsoluteMoment P - r₀) * h ^ 3 := by
      have hdecomp : (thirdAbsoluteMoment P - r₀) * h ^ 3 =
          (v * (1 - 2 * v) - r₀ * (v * Real.sqrt v)) + 3 * v * (s₀ + s₁) +
            (-q * μ₀ + p * μ₁) - r₀ * (h ^ 3 - v * Real.sqrt v) := by
        linear_combination hrho
      have hN_def : N_pt =
          3 * v_l * (s₀ + s₁) + (-(1 - p_m) * μ₀ + p_m * μ₁ - e_p * |μ₀ + μ₁|) -
            (3 / 2 : ℝ) * r₀ * h_u * ((1 - p_l) * s₀ + p_u * s₁) := by
        dsimp [N_pt]; ring
      linarith only [hdecomp, hN_def, hr0_v, h3v, hmu_lin, hr0_h3]
    have hdiv_le :
        (if 0 ≤ N_pt then N_pt / h_u ^ 3 else N_pt / h_l ^ 3) ≤ thirdAbsoluteMoment P - r₀ := by
      have hh3_mem : h ^ 3 ∈ Icc (h_l ^ 3) (h_u ^ 3) :=
        ⟨pow_le_pow_left₀ hhl.le hh.1 3, pow_le_pow_left₀ hh_pos.le hh.2 3⟩
      have hquot := (div_mem_Icc_of_num_den_Icc (n_lo := N_pt) (n_hi := N_pt) (num := N_pt)
        (pow_pos hhl 3) ⟨le_rfl, le_rfl⟩ hh3_mem).1
      exact hquot.trans ((div_le_iff₀ (pow_pos hh_pos 3)).mpr hN_le)
    linarith only [hdiv_le]
  · -- Concavity of `r_fn`:
    intro ι V w vS0 vS1 vM0 vM1 hw_nn hw_sum
    set p_m := (p_l + p_u) / 2
    set e_p := (p_u - p_l) / 2
    have hep_nn : 0 ≤ e_p := by dsimp [e_p]; linarith [hp.1, hp.2]
    let N_fn : ℝ → ℝ → ℝ → ℝ → ℝ := fun a b c d =>
      3 * v_l * (a + b) - (1 - p_m) * c + p_m * d - e_p * |c + d| -
        (3 / 2 : ℝ) * r₀ * h_u * ((1 - p_l) * a + p_u * b)
    have hN_conc :
        (∑ i ∈ V, w i * N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i)) ≤
          N_fn (∑ i ∈ V, w i * vS0 i) (∑ i ∈ V, w i * vS1 i)
            (∑ i ∈ V, w i * vM0 i) (∑ i ∈ V, w i * vM1 i) := by
      have habs :
          |(∑ i ∈ V, w i * vM0 i) + (∑ i ∈ V, w i * vM1 i)| ≤
            ∑ i ∈ V, w i * |vM0 i + vM1 i| := by
        have hcomb : (∑ i ∈ V, w i * vM0 i) + (∑ i ∈ V, w i * vM1 i) =
            ∑ i ∈ V, w i * (vM0 i + vM1 i) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [hcomb]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        refine Finset.sum_le_sum fun i hi => ?_
        rw [abs_mul, abs_of_nonneg (hw_nn i hi)]
      have hm_abs := mul_le_mul_of_nonneg_left habs hep_nn
      have hlin :
          (∑ i ∈ V, w i * N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i)) =
            (3 * v_l - (3 / 2 : ℝ) * r₀ * h_u * (1 - p_l)) * (∑ i ∈ V, w i * vS0 i) +
              (3 * v_l - (3 / 2 : ℝ) * r₀ * h_u * p_u) * (∑ i ∈ V, w i * vS1 i) +
              (-(1 - p_m)) * (∑ i ∈ V, w i * vM0 i) +
              p_m * (∑ i ∈ V, w i * vM1 i) +
              (-e_p) * (∑ i ∈ V, w i * |vM0 i + vM1 i|) := by
        calc (∑ i ∈ V, w i * N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i))
          _ = ∑ i ∈ V,
                (((3 * v_l - (3 / 2 : ℝ) * r₀ * h_u * (1 - p_l)) * (w i * vS0 i) +
                  (3 * v_l - (3 / 2 : ℝ) * r₀ * h_u * p_u) * (w i * vS1 i)) +
                 ((-(1 - p_m)) * (w i * vM0 i) + p_m * (w i * vM1 i)) +
                 (-e_p) * (w i * |vM0 i + vM1 i|)) :=
              Finset.sum_congr rfl fun i _ => by dsimp [N_fn]; ring
          _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
              ring
      have hN_bar_eq :
          N_fn (∑ i ∈ V, w i * vS0 i) (∑ i ∈ V, w i * vS1 i)
              (∑ i ∈ V, w i * vM0 i) (∑ i ∈ V, w i * vM1 i) =
            (3 * v_l - (3 / 2 : ℝ) * r₀ * h_u * (1 - p_l)) * (∑ i ∈ V, w i * vS0 i) +
              (3 * v_l - (3 / 2 : ℝ) * r₀ * h_u * p_u) * (∑ i ∈ V, w i * vS1 i) +
              (-(1 - p_m)) * (∑ i ∈ V, w i * vM0 i) +
              p_m * (∑ i ∈ V, w i * vM1 i) +
              (-e_p) * |(∑ i ∈ V, w i * vM0 i) + (∑ i ∈ V, w i * vM1 i)| := by
        dsimp [N_fn]; ring
      have hm_neg :
          (-e_p) * (∑ i ∈ V, w i * |vM0 i + vM1 i|) ≤
            (-e_p) * |(∑ i ∈ V, w i * vM0 i) + (∑ i ∈ V, w i * vM1 i)| := by
        linarith only [hm_abs]
      linarith only [hlin, hN_bar_eq, hm_neg]
    simp_rw [hite_min]
    set N_bar := N_fn (∑ i ∈ V, w i * vS0 i) (∑ i ∈ V, w i * vS1 i)
      (∑ i ∈ V, w i * vM0 i) (∑ i ∈ V, w i * vM1 i)
    have hb1 :
        (∑ i ∈ V, w i * (r₀ + min (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_u ^ 3)
          (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_l ^ 3))) ≤ r₀ + N_bar / h_u ^ 3 := by
      have hsplit : ∀ i,
          w i * (r₀ + N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_u ^ 3) =
            r₀ * w i + (w i * N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i)) / h_u ^ 3 := fun _ => by ring
      calc
        (∑ i ∈ V, w i * (r₀ + min (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_u ^ 3)
            (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_l ^ 3)))
          ≤ ∑ i ∈ V, w i * (r₀ + N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_u ^ 3) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (add_le_add_right (min_le_left _ _) r₀) (hw_nn i hi)
        _ = r₀ * (∑ i ∈ V, w i) +
              (∑ i ∈ V, w i * N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i)) / h_u ^ 3 := by
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        _ ≤ r₀ * 1 + N_bar / h_u ^ 3 := by
            rw [hw_sum]
            exact add_le_add_right (div_le_div_of_nonneg_right hN_conc (pow_pos hhu_pos 3).le) _
        _ = r₀ + N_bar / h_u ^ 3 := by ring
    have hb2 :
        (∑ i ∈ V, w i * (r₀ + min (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_u ^ 3)
          (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_l ^ 3))) ≤ r₀ + N_bar / h_l ^ 3 := by
      have hsplit : ∀ i,
          w i * (r₀ + N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_l ^ 3) =
            r₀ * w i + (w i * N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i)) / h_l ^ 3 := fun _ => by ring
      calc
        (∑ i ∈ V, w i * (r₀ + min (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_u ^ 3)
            (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_l ^ 3)))
          ≤ ∑ i ∈ V, w i * (r₀ + N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_l ^ 3) :=
            Finset.sum_le_sum fun i hi =>
              mul_le_mul_of_nonneg_left (add_le_add_right (min_le_right _ _) r₀) (hw_nn i hi)
        _ = r₀ * (∑ i ∈ V, w i) +
              (∑ i ∈ V, w i * N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i)) / h_l ^ 3 := by
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        _ ≤ r₀ * 1 + N_bar / h_l ^ 3 := by
            rw [hw_sum]
            exact add_le_add_right (div_le_div_of_nonneg_right hN_conc (pow_pos hhl 3).le) _
        _ = r₀ + N_bar / h_l ^ 3 := by ring
    calc
      (∑ i ∈ V, w i * (r₀ + min (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_u ^ 3)
          (N_fn (vS0 i) (vS1 i) (vM0 i) (vM1 i) / h_l ^ 3)))
        ≤ min (r₀ + N_bar / h_u ^ 3) (r₀ + N_bar / h_l ^ 3) := le_min hb1 hb2
      _ = r₀ + min (N_bar / h_u ^ 3) (N_bar / h_l ^ 3) := by
          rcases le_total (N_bar / h_u ^ 3) (N_bar / h_l ^ 3) with hle | hle
          · rw [min_eq_left hle, min_eq_left (by linarith)]
          · rw [min_eq_right hle, min_eq_right (by linarith)]

/-- **Lagrangian whole-cell count wrapper (`whole_cell_lagrangian_count_lt`):**
combines `whole_cell_count_certificate` with two convex Lagrangian penalty functions
`-H_rho`, `-H_def` (`0 ≤ λ₁`, `0 ≤ λ₂`, `H_rho_mu ≤ 0`, `H_def_mu ≤ 0`) and strict vertex bounds
`n_plus * max 0 (F_raw v - λ₁ * H_rho v - λ₂ * H_def v) / r v < target` to conclude
`√n / ρ * (rawSumCDF P n H - Φ(H / √n)) < target`. -/
theorem whole_cell_lagrangian_count_lt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {H u : ℝ}
    (hku : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {B_k b_k_lo L_k N n_plus target lam₁ lam₂ : ℝ} {b_hi A_inc : ℕ → ℝ}
    (hB_k : (∑ j ∈ Finset.range (k + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) ≤ B_k)
    (hbk_nn : 0 ≤ b_k_lo)
    (hbk_lo : b_k_lo ≤ signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) k)
    (hb_hi : ∀ j ∈ Finset.Ico (k + 1) (n + 1),
      signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j ≤ b_hi j)
    (hL_k : L_k ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)})
    (hA_inc : ∀ j ∈ Finset.Ico (k + 1) (n + 1),
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))} ≤ A_inc j)
    (hN : N ≤ gaussianCDF (((k : ℝ) + u - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
      (Real.sqrt (n : ℝ) * signScaleH P)))
    {ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (F_raw H_rho H_def r w : ι → ℝ) {F_raw_mu H_rho_mu H_def_mu r_mu : ℝ}
    (hctrl :
      B_k - b_k_lo * L_k + (∑ j ∈ Finset.Ico (k + 1) (n + 1), b_hi j * A_inc j) - N ≤ F_raw_mu)
    (hw_nn : ∀ v ∈ V, 0 ≤ w v) (hw_sum : (∑ v ∈ V, w v) = 1)
    (hF_conv : F_raw_mu ≤ ∑ v ∈ V, w v * F_raw v)
    (hH_rho_le0 : H_rho_mu ≤ 0) (hH_rho_conc : (∑ v ∈ V, w v * H_rho v) ≤ H_rho_mu)
    (hH_def_le0 : H_def_mu ≤ 0) (hH_def_conc : (∑ v ∈ V, w v * H_def v) ≤ H_def_mu)
    (hlam₁ : 0 ≤ lam₁) (hlam₂ : 0 ≤ lam₂)
    (hr_aff : r_mu = ∑ v ∈ V, w v * r v)
    (hr_pos : ∀ v ∈ V, 0 < r v)
    (hr_rho : r_mu ≤ thirdAbsoluteMoment P)
    (hn_plus : Real.sqrt (n : ℝ) ≤ n_plus)
    (hverts : ∀ v ∈ V,
      n_plus * (max 0 (F_raw v - lam₁ * H_rho v - lam₂ * H_def v) / r v) < target) :
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) <
      target := by
  let F_lag : ι → ℝ := fun v => F_raw v - lam₁ * H_rho v - lam₂ * H_def v
  set F_lag_mu : ℝ := F_raw_mu - lam₁ * H_rho_mu - lam₂ * H_def_mu
  have hctrl_lag :
      B_k - b_k_lo * L_k + (∑ j ∈ Finset.Ico (k + 1) (n + 1), b_hi j * A_inc j) - N ≤ F_lag_mu := by
    have hp1 : 0 ≤ -lam₁ * H_rho_mu := by nlinarith
    have hp2 : 0 ≤ -lam₂ * H_def_mu := by nlinarith
    dsimp [F_lag_mu]
    linarith
  have hF_lag_conv : F_lag_mu ≤ ∑ v ∈ V, w v * F_lag v := by
    have h1 := mul_le_mul_of_nonneg_left hH_rho_conc hlam₁
    have h2 := mul_le_mul_of_nonneg_left hH_def_conc hlam₂
    have hrhs :
        (∑ v ∈ V, w v * F_lag v) =
          (∑ v ∈ V, w v * F_raw v) - lam₁ * (∑ v ∈ V, w v * H_rho v) -
            lam₂ * (∑ v ∈ V, w v * H_def v) := by
      dsimp [F_lag]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [hrhs]
    dsimp [F_lag_mu]
    linarith
  have hcert := whole_cell_count_certificate hP hn hk hku hB_k hbk_nn hbk_lo hb_hi hL_k hA_inc hN
    V hV F_lag r w hctrl_lag hw_nn hw_sum hF_lag_conv hr_aff hr_pos hr_rho hn_plus
  refine hcert.trans_lt ?_
  have hn_plus_pos : 0 < n_plus := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).trans_le hn_plus
  have hsup_lt :
      (V.sup' hV fun v => max 0 (F_lag v) / r v) < target / n_plus := by
    rw [Finset.sup'_lt_iff]
    intro v hv
    rw [lt_div_iff₀' hn_plus_pos]
    exact hverts v hv
  exact (lt_div_iff₀' hn_plus_pos).mp hsup_lt

/-- Left outer threshold ray (`z = n p + h H ≤ -1 / 2`):
bounds `√n / ρ * (rawSumCDF P n H - Φ(H / √n))` via incoming Cantelli at `d_j = j + 1 / 2`. -/
theorem outer_ray_neg_score_lt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (_hn : 0 < n) {H r_lo n_plus target s0u s1u : ℝ} {b_hi : ℕ → ℝ}
    (hz : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H ≤ -(1 / 2 : ℝ))
    (hs₀ : (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ≤ s0u)
    (hs₁ : (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ s1u)
    (hb_hi : ∀ j ∈ Finset.range (n + 1),
      signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j ≤ b_hi j)
    (hr_pos : 0 < r_lo) (hr : r_lo ≤ thirdAbsoluteMoment P)
    (hn_plus : Real.sqrt (n : ℝ) ≤ n_plus)
    (hcap :
      n_plus / r_lo *
        (∑ j ∈ Finset.range (n + 1),
          b_hi j * (((n - j : ℕ) * s0u + (j : ℝ) * s1u) /
            (((n - j : ℕ) * s0u + (j : ℝ) * s1u) + ((j : ℝ) + 1 / 2) ^ 2))) <
      target) :
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) <
      target := by
  have hs0u_nn : 0 ≤ s0u := (integral_nonneg fun _ => sq_nonneg _).trans hs₀
  have hs1u_nn : 0 ≤ s1u := (integral_nonneg fun _ => sq_nonneg _).trans hs₁
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : (P (Ioi (0 : ℝ)) : ℝ) = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hraw :
      rawSumCDF P n H ≤
        ∑ j ∈ Finset.range (n + 1),
          b_hi j * (((n - j : ℕ) * s0u + (j : ℝ) * s1u) /
            (((n - j : ℕ) * s0u + (j : ℝ) * s1u) + ((j : ℝ) + 1 / 2) ^ 2)) := by
    rw [rawSumCDF_eq_signCount_sum hP n H]
    refine Finset.sum_le_sum fun j hj => ?_
    have hj_le : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hbw_nn := signBinomWeight_nonneg (n := n) hp_ioo.1.le hp_ioo.2.le j
    set V_hi := (n - j : ℕ) * s0u + (j : ℝ) * s1u
    have hV_nn : 0 ≤ V_hi := by dsimp [V_hi]; positivity
    have hvar :
        (n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) +
            (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ≤ V_hi :=
      add_le_add (mul_le_mul_of_nonneg_left hs₀ (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left hs₁ (Nat.cast_nonneg _))
    have hd_pos : 0 < (j : ℝ) + 1 / 2 := by positivity
    have hcant := prob_commonNoiseSum_le_cantelli
      (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P)
      (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_sq hP).2
      (Mixture.signNoises_centered hP).1 (Mixture.signNoises_centered hP).2
      hj_le hV_nn hvar hd_pos
    have hsub :
        (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
            {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
              ((n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H) - (j : ℝ)} ≤
          (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
            {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -((j : ℝ) + 1 / 2)} :=
      measureReal_mono fun ω hω => by simp only [mem_ofPred_eq] at hω ⊢; linarith
    exact mul_le_mul (hb_hi j hj) (hsub.trans hcant) measureReal_nonneg
      (hbw_nn.trans (hb_hi j hj))
  have hdiff_le :
      rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)) ≤
        ∑ j ∈ Finset.range (n + 1),
          b_hi j * (((n - j : ℕ) * s0u + (j : ℝ) * s1u) /
            (((n - j : ℕ) * s0u + (j : ℝ) * s1u) + ((j : ℝ) + 1 / 2) ^ 2)) :=
    (sub_le_self _ (gaussianCDF_nonneg _)).trans hraw
  have hsum_nn :
      0 ≤ ∑ j ∈ Finset.range (n + 1),
        b_hi j * (((n - j : ℕ) * s0u + (j : ℝ) * s1u) /
          (((n - j : ℕ) * s0u + (j : ℝ) * s1u) + ((j : ℝ) + 1 / 2) ^ 2)) :=
    (measureReal_nonneg).trans hraw
  have hfac_le : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P ≤ n_plus / r_lo := by
    calc
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P ≤ Real.sqrt (n : ℝ) / r_lo :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hr_pos hr
      _ ≤ n_plus / r_lo := div_le_div_of_nonneg_right hn_plus hr_pos.le
  calc
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)))
      ≤ Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
          (∑ j ∈ Finset.range (n + 1),
            b_hi j * (((n - j : ℕ) * s0u + (j : ℝ) * s1u) /
              (((n - j : ℕ) * s0u + (j : ℝ) * s1u) + ((j : ℝ) + 1 / 2) ^ 2))) :=
        mul_le_mul_of_nonneg_left hdiff_le
          (div_nonneg (Real.sqrt_nonneg _) hP.thirdAbsoluteMoment_pos.le)
    _ ≤ n_plus / r_lo *
          (∑ j ∈ Finset.range (n + 1),
            b_hi j * (((n - j : ℕ) * s0u + (j : ℝ) * s1u) /
              (((n - j : ℕ) * s0u + (j : ℝ) * s1u) + ((j : ℝ) + 1 / 2) ^ 2))) :=
        mul_le_mul_of_nonneg_right hfac_le hsum_nn
    _ < target := hcap

/-- Right outer threshold ray (`z = n p + h H ≥ n + 1 / 2`):
bounds `√n / ρ * (rawSumCDF P n H - Φ(H / √n))` via `rawSumCDF ≤ 1` and
`H / √n ≥ (n + 1 / 2 - n p_u) / (√n h_u)`. -/
theorem outer_ray_pos_score_lt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) {H p_u h_u r_lo n_plus target : ℝ}
    (hz : (n : ℝ) + 1 / 2 ≤ (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H)
    (hp_hi : (P (Ioi (0 : ℝ)) : ℝ) ≤ p_u) (hpu1 : p_u ≤ 1)
    (hh_hi : signScaleH P ≤ h_u)
    (hr_pos : 0 < r_lo) (hr : r_lo ≤ thirdAbsoluteMoment P)
    (hn_plus : Real.sqrt (n : ℝ) ≤ n_plus)
    (hcap :
      n_plus / r_lo *
        (1 - gaussianCDF (((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (n_plus * h_u))) <
      target) :
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) <
      target := by
  have hh_pos : 0 < signScaleH P := signScaleH_pos hP
  have hhu_pos : 0 < h_u := hh_pos.trans_le hh_hi
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hn_plus_pos : 0 < n_plus := hsqrt_pos.trans_le hn_plus
  have hnum_pos : 0 < (n : ℝ) + 1 / 2 - (n : ℝ) * p_u := by
    have : (n : ℝ) * p_u ≤ (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hpu1 (Nat.cast_nonneg n)
    linarith
  have hhH_ge : (n : ℝ) + 1 / 2 - (n : ℝ) * p_u ≤ signScaleH P * H := by
    have : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) ≤ (n : ℝ) * p_u :=
      mul_le_mul_of_nonneg_left hp_hi (Nat.cast_nonneg n)
    linarith
  have hH_ge : ((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / signScaleH P ≤ H :=
    (div_le_iff₀ hh_pos).mpr (by linarith)
  have harg_ge :
      ((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (n_plus * h_u) ≤ H / Real.sqrt (n : ℝ) := by
    calc
      ((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (n_plus * h_u)
        ≤ ((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (Real.sqrt (n : ℝ) * signScaleH P) :=
          div_le_div_of_nonneg_left hnum_pos.le (by positivity)
            (mul_le_mul hn_plus hh_hi hh_pos.le hn_plus_pos.le)
      _ = (((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / signScaleH P) / Real.sqrt (n : ℝ) := by ring
      _ ≤ H / Real.sqrt (n : ℝ) := div_le_div_of_nonneg_right hH_ge hsqrt_pos.le
  have hraw_le1 : rawSumCDF P n H ≤ 1 := by
    unfold rawSumCDF; exact measureReal_le_one
  have hPhi_ge := gaussianCDF_mono harg_ge
  have hdiff_le :
      rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)) ≤
        1 - gaussianCDF (((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (n_plus * h_u)) := by
    linarith
  have h1mPhi_nn :
      0 ≤ 1 - gaussianCDF (((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (n_plus * h_u)) := by
    unfold gaussianCDF closedCDF
    have : (ProbabilityTheory.gaussianReal 0 1).real
        (Iic (((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (n_plus * h_u))) ≤ 1 := measureReal_le_one
    linarith
  have hfac_le : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P ≤ n_plus / r_lo := by
    calc
      Real.sqrt (n : ℝ) / thirdAbsoluteMoment P ≤ Real.sqrt (n : ℝ) / r_lo :=
        div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hr_pos hr
      _ ≤ n_plus / r_lo := div_le_div_of_nonneg_right hn_plus hr_pos.le
  calc
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)))
      ≤ Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
          (1 - gaussianCDF (((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (n_plus * h_u))) :=
        mul_le_mul_of_nonneg_left hdiff_le
          (div_nonneg (Real.sqrt_nonneg _) hP.thirdAbsoluteMoment_pos.le)
    _ ≤ n_plus / r_lo *
          (1 - gaussianCDF (((n : ℝ) + 1 / 2 - (n : ℝ) * p_u) / (n_plus * h_u))) :=
        mul_le_mul_of_nonneg_right hfac_le h1mPhi_nn
    _ < target := hcap

/-- Exhaustive three-way split of `z = n p + h H` over all `H : ℝ`:
either `z ≤ -1 / 2`, or `n + 1 / 2 ≤ z`, or there exist `k ≤ n` and `u ∈ [-1 / 2, 1 / 2]` with
`z = k + u`. -/
theorem threshold_rays_or_count_phase (n : ℕ) (z : ℝ) :
    z ≤ -(1 / 2 : ℝ) ∨ ((n : ℝ) + 1 / 2 ≤ z) ∨
      (∃ k ≤ n, ∃ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), z = (k : ℝ) + u) := by
  rcases le_or_gt z (-(1 / 2 : ℝ)) with hlo | hgt_lo
  · exact Or.inl hlo
  rcases le_or_gt ((n : ℝ) + 1 / 2) z with hhi | hlt_hi
  · exact Or.inr (Or.inl hhi)
  · right; right
    have hz_lo : 0 < z + 1 / 2 := by linarith
    have hz_hi : z + 1 / 2 < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    set m : ℤ := ⌊z + 1 / 2⌋
    have hm_nn : 0 ≤ m := Int.floor_nonneg.mpr hz_lo.le
    have hm_lt : m < (n + 1 : ℤ) := by
      have hle : (m : ℝ) ≤ z + 1 / 2 := Int.floor_le (z + 1 / 2)
      have hlt_c : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by exact_mod_cast hle.trans_lt hz_hi
      exact Int.cast_lt.mp hlt_c
    let k : ℕ := m.toNat
    have hk_cast : (k : ℤ) = m := Int.toNat_of_nonneg hm_nn
    have hk_le : k ≤ n := by omega
    have hkm : (k : ℝ) = (m : ℝ) := by exact_mod_cast hk_cast
    have hfl_le : (k : ℝ) ≤ z + 1 / 2 := by rw [hkm]; exact Int.floor_le _
    have hlt_fl : z + 1 / 2 < (k : ℝ) + 1 := by rw [hkm]; exact Int.lt_floor_add_one _
    exact ⟨k, hk_le, z - (k : ℝ), ⟨by linarith, by linarith⟩, by ring⟩

/-- Three valid integer+phase centering modes `(k, u)`, `(k - 1, u + 1)`, and `(k + 1, u - 1)` for
`z = k + u` with `u ∈ [u_l, u_u]`. -/
theorem count_phase_shift_modes {n k : ℕ} (hk : k ≤ n) {z u u_l u_u : ℝ}
    (hku : z = (k : ℝ) + u) (hu : u ∈ Icc u_l u_u) :
    (k ≤ n ∧ u ∈ Icc u_l u_u ∧ z = (k : ℝ) + u) ∧
      (1 ≤ k → k - 1 ≤ n ∧ u + 1 ∈ Icc (u_l + 1) (u_u + 1) ∧ z = ((k - 1 : ℕ) : ℝ) + (u + 1)) ∧
      (k + 1 ≤ n → k + 1 ≤ n ∧ u - 1 ∈ Icc (u_l - 1) (u_u - 1) ∧
        z = ((k + 1 : ℕ) : ℝ) + (u - 1)) := by
  refine ⟨⟨hk, hu, hku⟩, ?_, ?_⟩
  · intro hk1
    refine ⟨by omega, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [Nat.cast_sub hk1]; push_cast; linarith
  · intro hk1
    refine ⟨hk1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    push_cast; linarith

end BerryEsseen

end

