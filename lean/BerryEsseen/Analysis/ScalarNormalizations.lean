module

public import BerryEsseen.Analysis.BinomialCentralAsymptotics
public import BerryEsseen.Analysis.CentralTailComparison
public import BerryEsseen.Analysis.FourSummandQuadrature
public import BerryEsseen.Certificates.FourierAndPearsonCerts
public import BerryEsseen.Probability.BernoulliReference
public import BerryEsseen.Probability.CoupledCountEndpointTest

/-!
# Scalar Normalizations for Finite and Uniform-Tail Count Comparisons (`Section j:appendix:scalars`)

This module formalizes **Appendix D / Section `j:appendix:scalars`**
(`main.tex`, lines 4145–4357, `sections/scalars.tex`):

1. **Finite scalar enclosures (`Subsection dc:normalization`, lines 4151–4198):**
   - `phase_increment_ge_coeff` (`eq. dc:phase-coeff`): normal phase-increment lower bounds
     for both `0 ≤ u` (`f₀ ≤ a_φ / √w_+`) and `u ≤ 0` (`φ_+ / √v_- ≤ f₀`).
   - `hasDerivAt_sqrt_mul_gaussianCDF_var`, `variance_increment_ge_neg_shift`,
     `variance_increment_ge_general`, and `normal_increment_ge_phase_add_variance`
     (`lines 4175–4184`): normal variance-increment derivative and lower bounds `v₀ λ`.
   - `Mixture.signCountMass_eq_bernoulliSumMass`, `bernoulliSumMass_monotoneOn_left`,
     `bernoulliSumMass_antitoneOn_right`, `bernoulliSumMass_enclosure_on_Icc`, and
     `bernoulliSumMass_ratio_mono` (`lines 4192–4198`): exact unimodality of `π_k(p)`,
     endpoint minimum, clipped-mode maximum `min h (max l (k / n))`, and monotone count ratios.
2. **Quantitative binary reserve on `[l, h] ⊂ (0, 1/2]` (`Subsubsection dc:binary`,
   lines 4200–4260):**
   - `sum_bernoulliSumMass_antitoneOn`, `hasDerivAt_bernoulliSumAtom`,
     `bernoulliSumAtom_strictAntiOn`, and `binary_discrepancy_endpoint_enclosures`
     (`eq. 4227` and `eq. 4230`).
   - `hasDerivAt_second_sum_bernoulliSumMass` (`eq. 4242`),
     `hasDerivAt_second_bernoulliSumAtom` (`eq. 4249–4250`), and
     `abs_secondDeriv_gaussianCDF_comp_bernoulliSumAtom_le` (`eq. 4252`, pairing directly
     with `c2_le_max_endpoints_add` for `eq. dc:chord`).
3. **Uniform-tail normalizations for `n ≥ N` (`Subsection dc:tail-normalization`,
   lines 4262–4356):**
   - `sqrt_mul_bernoulliSumMass_stirling_tilt` (`eq. dc:stirling`, lines 4295–4320):
     exact finite-index Robbins/KL Gaussian-tilt enclosure `√n π_k = (φ(0)/√v) exp(-δ^2/(2nv) + ζ)`
     with `|ζ| ≤ Z / n`.
   - `log_deriv_gaussianPhase_eq` (`eq. 4326`), `abs_log_deriv_gaussianPhase_le` (`|log f'| ≤ B/n`),
     and `deriv_gaussianPhase_mem_tail_slopes` (`1 - B/N ≤ f'(u) ≤ (1 - B/N)⁻¹`).
   - `sqrt_mul_bernoulliSumMass_ge_tail_m` (`b_k ≥ m`, `eq. 4328–4329`).
   - `bernoulliSumMass_le_tail_R0` (`π_j ≤ R₀ π_k` for all `k < j ≤ n`, `eq. 4330`).
   - `signCountVariance_mem_tail_band` and `centralTail_variance_band_19_rows`
     (`(1 - Δ/(Nl)) λ ≤ t ≤ (1 + Δ/(Nl)) λ`, `eq. 4331`, supplying `1067 / 398000` to
     `CentralTailComparison.lean`).
   - `tail_ratio_repair_le` (`eq. dc:tail-repair`, lines 4340–4356):
     `centralTailRepair P n k u ≤ κ λ / n` on actual `StandardizedLaw P`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal

namespace BerryEsseen

/-! ## 0. Identification of `Mixture.signCountCDF` with `bernoulliSumMass` -/

theorem Mixture.signCountCDF_eq_sum_bernoulliSumMass (P : ProbabilityMeasure ℝ) (n k : ℕ) :
    Mixture.signCountCDF P n k =
      ∑ j ∈ Finset.range (k + 1), bernoulliSumMass (P (Set.Ioi 0) : ℝ) n j := by
  unfold Mixture.signCountCDF
  exact Finset.sum_congr rfl fun j _ => Mixture.signCountMass_eq_bernoulliSumMass P n j

private theorem hasDerivAt_mul_one_sub (p : ℝ) :
    HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * p) p := by
  refine ((hasDerivAt_id p).mul ((hasDerivAt_id p).const_sub 1)).congr_deriv ?_
  dsimp only [id_eq]
  ring

/-! ## 1. Phase and variance scalar enclosures (`Subsection dc:normalization`) -/

/-- Elementary Gaussian density lower bound `φ(0) * (1 - x^2 / 2) ≤ φ(x)` (`main.tex`, line 4166). -/
theorem gaussianPDFReal_ge_one_sub_half_sq (x : ℝ) :
    gaussianPDFReal 0 1 0 * (1 - x ^ 2 / 2) ≤ gaussianPDFReal 0 1 x := by
  have hexp_eq : gaussianPDFReal 0 1 x = gaussianPDFReal 0 1 0 * Real.exp (-(x ^ 2 / 2)) := by
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div,
      Real.exp_zero, neg_div]
  rw [hexp_eq]
  apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_pos 0 1 0 (by norm_num)).le
  linarith [Real.add_one_le_exp (-(x ^ 2 / 2))]

/-- **Phase-increment lower bound (`eq. dc:phase-coeff`, `main.tex` lines 4164–4170):**
valid for both nonnegative phases `0 ≤ u` (`f₀ ≤ a_φ / √w_+`) and nonpositive phases
`u ≤ 0` (`φ_+ / √v_- ≤ f₀`). -/
theorem phase_increment_ge_coeff
    {n : ℕ} (hn : 0 < n)
    {δ u v_lo w w_hi M φ_lo φ_hi f₀ : ℝ}
    (hv_lo : 0 < v_lo) (hw_lo : v_lo ≤ w) (hw_hi : w ≤ w_hi)
    (hφ_lo_pos : 0 < φ_lo) (hφ_lo : φ_lo ≤ gaussianPDFReal 0 1 0)
    (hφ_hi : gaussianPDFReal 0 1 0 ≤ φ_hi)
    (ha_φ_nn : 0 ≤ φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)))
    (hM : ∀ t ∈ uIcc (0 : ℝ) u, |δ + t| ≤ M)
    (hf₀ : (0 ≤ u ∧ f₀ ≤ (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) / Real.sqrt w_hi) ∨
      (u ≤ 0 ∧ φ_hi / Real.sqrt v_lo ≤ f₀)) :
    f₀ * u ≤ Real.sqrt (n : ℝ) *
      (gaussianCDF ((δ + u) / Real.sqrt ((n : ℝ) * w)) -
        gaussianCDF (δ / Real.sqrt ((n : ℝ) * w))) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hw_pos : 0 < w := hv_lo.trans_le hw_lo
  have hw_hi_pos : 0 < w_hi := hw_pos.trans_le hw_hi
  have hnw_pos : 0 < (n : ℝ) * w := mul_pos hnR hw_pos
  have hsq_nw : 0 < Real.sqrt ((n : ℝ) * w) := Real.sqrt_pos.mpr hnw_pos
  let g : ℝ → ℝ := fun t =>
    Real.sqrt (n : ℝ) * gaussianCDF ((δ + t) / Real.sqrt ((n : ℝ) * w))
  have hg_deriv : ∀ t : ℝ,
      HasDerivAt g (gaussianPDFReal 0 1 ((δ + t) / Real.sqrt ((n : ℝ) * w)) / Real.sqrt w) t := by
    intro t
    have hd_arg : HasDerivAt (fun s : ℝ => (δ + s) / Real.sqrt ((n : ℝ) * w))
        (1 / Real.sqrt ((n : ℝ) * w)) t := by
      simpa using ((hasDerivAt_id t).const_add δ).div_const (Real.sqrt ((n : ℝ) * w))
    have hd_cdf := ((hasDerivAt_gaussianCDF _).comp t hd_arg).const_mul (Real.sqrt (n : ℝ))
    refine hd_cdf.congr_deriv ?_
    rw [Real.sqrt_mul hnR.le]
    field_simp [(Real.sqrt_pos.mpr hnR).ne', (Real.sqrt_pos.mpr hw_pos).ne']
  have hg_diff : Differentiable ℝ g := fun t => (hg_deriv t).differentiableAt
  rcases hf₀ with ⟨hu_nn, hf₀_le⟩ | ⟨hu_np, hf₀_ge⟩
  · have hslope : ∀ t ∈ Icc (0 : ℝ) u, f₀ ≤ deriv g t := by
      intro t ht
      rw [(hg_deriv t).deriv]
      have ht_u : t ∈ uIcc (0 : ℝ) u := by rwa [uIcc_of_le hu_nn]
      have habs : |δ + t| ≤ M := hM t ht_u
      have hM_nn : 0 ≤ M := (abs_nonneg _).trans habs
      have hsq_le : ((δ + t) / Real.sqrt ((n : ℝ) * w)) ^ 2 ≤ M ^ 2 / ((n : ℝ) * v_lo) := by
        rw [div_pow, Real.sq_sqrt hnw_pos.le]
        have h1 : (δ + t) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (δ + t)]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        calc
          (δ + t) ^ 2 / ((n : ℝ) * w) ≤ M ^ 2 / ((n : ℝ) * w) :=
            div_le_div_of_nonneg_right h1 hnw_pos.le
          _ ≤ M ^ 2 / ((n : ℝ) * v_lo) :=
            div_le_div_of_nonneg_left (sq_nonneg M) (mul_pos hnR hv_lo)
              (mul_le_mul_of_nonneg_left hw_lo hnR.le)
      have hbr_nn : 0 ≤ 1 - M ^ 2 / (2 * (n : ℝ) * v_lo) :=
        nonneg_of_mul_nonneg_right ha_φ_nn hφ_lo_pos
      have hbr_le : 1 - M ^ 2 / (2 * (n : ℝ) * v_lo) ≤
          1 - ((δ + t) / Real.sqrt ((n : ℝ) * w)) ^ 2 / 2 := by
        have hdiv : M ^ 2 / ((n : ℝ) * v_lo) / 2 = M ^ 2 / (2 * (n : ℝ) * v_lo) := by ring
        linarith
      have hpdf_ge :
          φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)) ≤
            gaussianPDFReal 0 1 ((δ + t) / Real.sqrt ((n : ℝ) * w)) := by
        calc
          φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)) ≤
              gaussianPDFReal 0 1 0 * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)) :=
            mul_le_mul_of_nonneg_right hφ_lo hbr_nn
          _ ≤ gaussianPDFReal 0 1 0 * (1 - ((δ + t) / Real.sqrt ((n : ℝ) * w)) ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hbr_le (gaussianPDFReal_pos 0 1 0 (by norm_num)).le
          _ ≤ gaussianPDFReal 0 1 ((δ + t) / Real.sqrt ((n : ℝ) * w)) :=
            gaussianPDFReal_ge_one_sub_half_sq _
      refine hf₀_le.trans ?_
      calc
        (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) / Real.sqrt w_hi ≤
            (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) / Real.sqrt w :=
          div_le_div_of_nonneg_left ha_φ_nn (Real.sqrt_pos.mpr hw_pos) (Real.sqrt_le_sqrt hw_hi)
        _ ≤ gaussianPDFReal 0 1 ((δ + t) / Real.sqrt ((n : ℝ) * w)) / Real.sqrt w :=
          div_le_div_of_nonneg_right hpdf_ge (Real.sqrt_nonneg w)
    have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc 0 u)
      hg_diff.continuous.continuousOn hg_diff.differentiableOn
      (fun t ht => hslope t (interior_subset ht)) 0 (left_mem_Icc.mpr hu_nn) u (right_mem_Icc.mpr hu_nn) hu_nn
    dsimp [g] at hmvt
    simpa [sub_zero, mul_sub] using hmvt
  · have hslope : ∀ t ∈ Icc u 0, deriv g t ≤ f₀ := by
      intro t _ht
      rw [(hg_deriv t).deriv]
      have hpdf_le : gaussianPDFReal 0 1 ((δ + t) / Real.sqrt ((n : ℝ) * w)) ≤ φ_hi :=
        (gaussianPDFReal_bounds_of_abs_le le_rfl).2.trans hφ_hi
      refine le_trans ?_ hf₀_ge
      calc
        gaussianPDFReal 0 1 ((δ + t) / Real.sqrt ((n : ℝ) * w)) / Real.sqrt w ≤
            φ_hi / Real.sqrt w :=
          div_le_div_of_nonneg_right hpdf_le (Real.sqrt_nonneg w)
        _ ≤ φ_hi / Real.sqrt v_lo :=
          div_le_div_of_nonneg_left
            ((gaussianPDFReal_pos 0 1 0 (by norm_num)).le.trans hφ_hi)
            (Real.sqrt_pos.mpr hv_lo) (Real.sqrt_le_sqrt hw_lo)
    have hmvt := Convex.image_sub_le_mul_sub_of_deriv_le (convex_Icc u 0)
      hg_diff.continuous.continuousOn hg_diff.differentiableOn
      (fun t ht => hslope t (interior_subset ht)) u (left_mem_Icc.mpr hu_np) 0 (right_mem_Icc.mpr hu_np) hu_np
    dsimp [g] at hmvt
    have hrew : Real.sqrt (n : ℝ) *
        (gaussianCDF ((δ + u) / Real.sqrt ((n : ℝ) * w)) -
          gaussianCDF (δ / Real.sqrt ((n : ℝ) * w))) =
        -(Real.sqrt (n : ℝ) * gaussianCDF ((δ + 0) / Real.sqrt ((n : ℝ) * w)) -
          Real.sqrt (n : ℝ) * gaussianCDF ((δ + u) / Real.sqrt ((n : ℝ) * w))) := by
      simp only [add_zero]
      ring
    rw [hrew]
    linarith

/-- Exact variance-scale derivative `d/dx [√n Φ(δ / √(n x))] = -δ φ(δ / √(n x)) / (2 x^(3/2))`
for `0 < n` and `0 < x` (`main.tex`, eq. 4177–4178). -/
theorem hasDerivAt_sqrt_mul_gaussianCDF_var
    {n : ℕ} (hn : 0 < n) (δ : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun r : ℝ => Real.sqrt (n : ℝ) * gaussianCDF (δ / Real.sqrt ((n : ℝ) * r)))
      (-δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * x)) / (2 * (x * Real.sqrt x))) x := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnx : 0 < (n : ℝ) * x := mul_pos hnR hx
  have hd_lin : HasDerivAt (fun r : ℝ => (n : ℝ) * r) (n : ℝ) x := by
    simpa using (hasDerivAt_id x).const_mul (n : ℝ)
  have hd_sq : HasDerivAt (fun r : ℝ => Real.sqrt ((n : ℝ) * r))
      ((n : ℝ) / (2 * Real.sqrt ((n : ℝ) * x))) x :=
    ((Real.hasDerivAt_sqrt hnx.ne').comp x hd_lin).congr_deriv (by ring)
  have hd_quot : HasDerivAt (fun r : ℝ => δ / Real.sqrt ((n : ℝ) * r))
      (-δ * ((n : ℝ) / (2 * Real.sqrt ((n : ℝ) * x))) / (Real.sqrt ((n : ℝ) * x)) ^ 2) x :=
    ((hasDerivAt_const x δ).div hd_sq (Real.sqrt_pos.mpr hnx).ne').congr_deriv (by ring)
  have hd_cdf := ((hasDerivAt_gaussianCDF _).comp x hd_quot).const_mul (Real.sqrt (n : ℝ))
  refine hd_cdf.congr_deriv ?_
  rw [Real.sq_sqrt hnx.le, Real.sqrt_mul hnR.le]
  field_simp [hnR.ne', hx.ne', (Real.sqrt_pos.mpr hnR).ne', (Real.sqrt_pos.mpr hx).ne']

/-- Normal variance-increment lower bound when `δ ≤ δ_hi < 0` (`main.tex`, lines 4180–4181). -/
theorem variance_increment_ge_neg_shift
    {n : ℕ} (hn : 0 < n)
    {δ δ_hi v s v_lo w_hi M φ_lo v₀ : ℝ}
    (hs_nn : 0 ≤ s) (hv_lo : 0 < v_lo) (hv_ge : v_lo ≤ v) (hw_hi : v + s ≤ w_hi)
    (hδ_le : δ ≤ δ_hi) (hδ_hi_neg : δ_hi < 0) (habs_δ : |δ| ≤ M)
    (hφ_lo_pos : 0 < φ_lo) (hφ_lo : φ_lo ≤ gaussianPDFReal 0 1 0)
    (ha_φ_nn : 0 ≤ φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)))
    (hv₀ : v₀ ≤ (-δ_hi) * (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) /
      (2 * (n : ℝ) * (w_hi * Real.sqrt w_hi))) :
    v₀ * ((n : ℝ) * s) ≤ Real.sqrt (n : ℝ) *
      (gaussianCDF (δ / Real.sqrt ((n : ℝ) * (v + s))) -
        gaussianCDF (δ / Real.sqrt ((n : ℝ) * v))) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv_pos : 0 < v := hv_lo.trans_le hv_ge
  have hw_hi_pos : 0 < w_hi := (add_pos_of_pos_of_nonneg hv_pos hs_nn).trans_le hw_hi
  let g : ℝ → ℝ := fun r => Real.sqrt (n : ℝ) * gaussianCDF (δ / Real.sqrt ((n : ℝ) * r))
  have hg_hd : ∀ r ∈ Icc v (v + s),
      HasDerivAt g (-δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) /
        (2 * (r * Real.sqrt r))) r :=
    fun r hr => hasDerivAt_sqrt_mul_gaussianCDF_var hn δ (hv_pos.trans_le hr.1)
  have hslope : ∀ r ∈ Icc v (v + s), (n : ℝ) * v₀ ≤
      -δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) / (2 * (r * Real.sqrt r)) := by
    intro r hr
    have hr_lo : v_lo ≤ r := hv_ge.trans hr.1
    have hr_pos : 0 < r := hv_lo.trans_le hr_lo
    have hr_hi : r ≤ w_hi := hr.2.trans hw_hi
    have hnr_pos : 0 < (n : ℝ) * r := mul_pos hnR hr_pos
    have hsq_le : (δ / Real.sqrt ((n : ℝ) * r)) ^ 2 ≤ M ^ 2 / ((n : ℝ) * v_lo) := by
      rw [div_pow, Real.sq_sqrt hnr_pos.le]
      have h1 : δ ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs δ]
        exact pow_le_pow_left₀ (abs_nonneg _) habs_δ 2
      exact (div_le_div_of_nonneg_right h1 hnr_pos.le).trans
        (div_le_div_of_nonneg_left (sq_nonneg M) (mul_pos hnR hv_lo)
          (mul_le_mul_of_nonneg_left hr_lo hnR.le))
    have hbr_nn : 0 ≤ 1 - M ^ 2 / (2 * (n : ℝ) * v_lo) :=
      nonneg_of_mul_nonneg_right ha_φ_nn hφ_lo_pos
    have hpdf_ge :
        φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)) ≤
          gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) := by
      calc
        φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)) ≤
            gaussianPDFReal 0 1 0 * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo)) :=
          mul_le_mul_of_nonneg_right hφ_lo hbr_nn
        _ ≤ gaussianPDFReal 0 1 0 * (1 - (δ / Real.sqrt ((n : ℝ) * r)) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left
            (by have : M ^ 2 / ((n : ℝ) * v_lo) / 2 = M ^ 2 / (2 * (n : ℝ) * v_lo) := by ring
                linarith)
            (gaussianPDFReal_pos 0 1 0 (by norm_num)).le
        _ ≤ gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) :=
          gaussianPDFReal_ge_one_sub_half_sq _
    have hnum_ge :
        (-δ_hi) * (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) ≤
          (-δ) * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) :=
      mul_le_mul (by linarith) hpdf_ge ha_φ_nn (by linarith)
    have hden_le : 2 * (r * Real.sqrt r) ≤ 2 * (w_hi * Real.sqrt w_hi) := by
      have hm := mul_le_mul hr_hi (Real.sqrt_le_sqrt hr_hi) (Real.sqrt_nonneg r) hw_hi_pos.le
      linarith
    have hnv₀_le : (n : ℝ) * v₀ ≤
        (-δ_hi) * (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) /
          (2 * (w_hi * Real.sqrt w_hi)) := by
      have hm := mul_le_mul_of_nonneg_left hv₀ hnR.le
      refine hm.trans_eq ?_
      field_simp [hnR.ne', hw_hi_pos.ne', (Real.sqrt_pos.mpr hw_hi_pos).ne']
    refine hnv₀_le.trans ?_
    calc
      (-δ_hi) * (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) / (2 * (w_hi * Real.sqrt w_hi)) ≤
          (-δ_hi) * (φ_lo * (1 - M ^ 2 / (2 * (n : ℝ) * v_lo))) / (2 * (r * Real.sqrt r)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by linarith) ha_φ_nn)
          (by positivity) hden_le
      _ ≤ (-δ) * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) / (2 * (r * Real.sqrt r)) :=
        div_le_div_of_nonneg_right hnum_ge (by positivity)
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc v (v + s))
    (HasDerivAt.continuousOn hg_hd)
    (fun r hr => (hg_hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(hg_hd r (interior_subset hr)).deriv]; exact hslope r (interior_subset hr))
    v (left_mem_Icc.mpr (by linarith)) (v + s) (right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp [g] at hmvt
  linarith

/-- General normal variance-increment lower bound for arbitrary sign of `δ ≤ δ_hi`
(`main.tex`, lines 4181–4184). -/
theorem variance_increment_ge_general
    {n : ℕ} (hn : 0 < n)
    {δ δ_hi v s v_lo φ_hi v₀ : ℝ}
    (hs_nn : 0 ≤ s) (hv_lo : 0 < v_lo) (hv_ge : v_lo ≤ v)
    (hδ_le : δ ≤ δ_hi) (hφ_hi : gaussianPDFReal 0 1 0 ≤ φ_hi)
    (hv₀ : v₀ ≤ -φ_hi * max 0 δ_hi / (2 * (n : ℝ) * (v_lo * Real.sqrt v_lo))) :
    v₀ * ((n : ℝ) * s) ≤ Real.sqrt (n : ℝ) *
      (gaussianCDF (δ / Real.sqrt ((n : ℝ) * (v + s))) -
        gaussianCDF (δ / Real.sqrt ((n : ℝ) * v))) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hv_pos : 0 < v := hv_lo.trans_le hv_ge
  have hφ_hi_pos : 0 < φ_hi := (gaussianPDFReal_pos 0 1 0 (by norm_num)).trans_le hφ_hi
  let g : ℝ → ℝ := fun r => Real.sqrt (n : ℝ) * gaussianCDF (δ / Real.sqrt ((n : ℝ) * r))
  have hg_hd : ∀ r ∈ Icc v (v + s),
      HasDerivAt g (-δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) /
        (2 * (r * Real.sqrt r))) r :=
    fun r hr => hasDerivAt_sqrt_mul_gaussianCDF_var hn δ (hv_pos.trans_le hr.1)
  have hslope : ∀ r ∈ Icc v (v + s), (n : ℝ) * v₀ ≤
      -δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) / (2 * (r * Real.sqrt r)) := by
    intro r hr
    have hr_lo : v_lo ≤ r := hv_ge.trans hr.1
    have hr_pos : 0 < r := hv_lo.trans_le hr_lo
    have hnv₀_le : (n : ℝ) * v₀ ≤ -φ_hi * max 0 δ_hi / (2 * (v_lo * Real.sqrt v_lo)) := by
      have hm := mul_le_mul_of_nonneg_left hv₀ hnR.le
      refine hm.trans_eq ?_
      field_simp [hnR.ne', hv_lo.ne', (Real.sqrt_pos.mpr hv_lo).ne']
    refine hnv₀_le.trans ?_
    rcases le_or_gt δ 0 with hδ_np | hδ_pos
    · have hlhs_np : -φ_hi * max 0 δ_hi / (2 * (v_lo * Real.sqrt v_lo)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_max_left 0 δ_hi)) (by positivity)
      have hrhs_nn : 0 ≤
          -δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) / (2 * (r * Real.sqrt r)) :=
        div_nonneg (mul_nonneg (by linarith) (gaussianPDFReal_pos 0 1 _ (by norm_num)).le)
          (by positivity)
      exact hlhs_np.trans hrhs_nn
    · have hmax_ge : δ ≤ max 0 δ_hi := hδ_le.trans (le_max_right 0 δ_hi)
      have hpdf_le : gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) ≤ φ_hi :=
        (gaussianPDFReal_bounds_of_abs_le le_rfl).2.trans hφ_hi
      have hnum_le :
          δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) ≤ φ_hi * max 0 δ_hi := by
        calc
          δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) ≤
              max 0 δ_hi * φ_hi :=
            mul_le_mul hmax_ge hpdf_le (gaussianPDFReal_pos 0 1 _ (by norm_num)).le
              (le_max_left 0 δ_hi)
          _ = φ_hi * max 0 δ_hi := mul_comm _ _
      have hden_ge : 2 * (v_lo * Real.sqrt v_lo) ≤ 2 * (r * Real.sqrt r) := by
        have hm := mul_le_mul hr_lo (Real.sqrt_le_sqrt hr_lo) (Real.sqrt_nonneg _) hr_pos.le
        linarith
      have hpos_div :
          δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) / (2 * (r * Real.sqrt r)) ≤
            φ_hi * max 0 δ_hi / (2 * (v_lo * Real.sqrt v_lo)) := by
        calc
          δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) / (2 * (r * Real.sqrt r)) ≤
              φ_hi * max 0 δ_hi / (2 * (r * Real.sqrt r)) :=
            div_le_div_of_nonneg_right hnum_le (by positivity)
          _ ≤ φ_hi * max 0 δ_hi / (2 * (v_lo * Real.sqrt v_lo)) :=
            div_le_div_of_nonneg_left (mul_nonneg hφ_hi_pos.le (le_max_left 0 δ_hi))
              (by positivity) hden_ge
      have hneg1 : -δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) /
          (2 * (r * Real.sqrt r)) =
          -(δ * gaussianPDFReal 0 1 (δ / Real.sqrt ((n : ℝ) * r)) /
            (2 * (r * Real.sqrt r))) := by ring
      have hneg2 : -φ_hi * max 0 δ_hi / (2 * (v_lo * Real.sqrt v_lo)) =
          -(φ_hi * max 0 δ_hi / (2 * (v_lo * Real.sqrt v_lo))) := by ring
      rw [hneg1, hneg2]
      linarith
  have hmvt := Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc v (v + s))
    (HasDerivAt.continuousOn hg_hd)
    (fun r hr => (hg_hd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(hg_hd r (interior_subset hr)).deriv]; exact hslope r (interior_subset hr))
    v (left_mem_Icc.mpr (by linarith)) (v + s) (right_mem_Icc.mpr (by linarith)) (by linarith)
  dsimp [g] at hmvt
  linarith

/-- Combined normal increment lower bound `f₀ * u + v₀ * (n * s)` (`main.tex`, line 4184),
supplying hypothesis `hnorm_inc` of `Theorem dc:finite-test32`. -/
theorem normal_increment_ge_phase_add_variance
    {n : ℕ} {δ u v s f₀ v₀ : ℝ}
    (hphase : f₀ * u ≤ Real.sqrt (n : ℝ) *
      (gaussianCDF ((δ + u) / Real.sqrt ((n : ℝ) * (v + s))) -
        gaussianCDF (δ / Real.sqrt ((n : ℝ) * (v + s)))))
    (hvar : v₀ * ((n : ℝ) * s) ≤ Real.sqrt (n : ℝ) *
      (gaussianCDF (δ / Real.sqrt ((n : ℝ) * (v + s))) -
        gaussianCDF (δ / Real.sqrt ((n : ℝ) * v)))) :
    f₀ * u + v₀ * ((n : ℝ) * s) ≤ Real.sqrt (n : ℝ) *
      (gaussianCDF ((δ + u) / Real.sqrt ((n : ℝ) * (v + s))) -
        gaussianCDF (δ / Real.sqrt ((n : ℝ) * v))) := by
  linarith

/-! ## 2. Exact binomial mass unimodality and ratio monotonicity (`lines 4192–4198`) -/

/-- Nonnegativity `0 ≤ bernoulliSumMass p n k` on `[0, 1]`. -/
theorem bernoulliSumMass_nonneg_of_mem_Icc {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (n k : ℕ) :
    0 ≤ bernoulliSumMass p n k := by
  unfold bernoulliSumMass
  have hp0 : 0 ≤ p := hp.1
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  positivity

/-- Exact derivative of a single binomial mass `π_k(p)` on `(0, 1)`:
`d/dp π_k(p) = π_k(p) * (k - n p) / (p (1 - p))` for every `k ≤ n`. -/
theorem hasDerivAt_bernoulliSumMass {n k : ℕ} (hk : k ≤ n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => bernoulliSumMass x n k)
      (bernoulliSumMass p n k * ((k : ℝ) - (n : ℝ) * p) / (p * (1 - p))) p := by
  have hp_ne : p ≠ 0 := hp.1.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  unfold bernoulliSumMass
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
  · simp only [pow_zero, mul_one, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.cast_zero, zero_sub]
    have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id p).const_sub 1
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn_pos
    · simpa using hasDerivAt_const p (1 : ℝ)
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
      refine (hd_sub.pow (m + 1)).congr_deriv ?_
      push_cast
      rw [pow_succ (1 - p) m]
      field_simp [hp_ne, h1p_ne]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
    rcases eq_or_lt_of_le hk with hkn | hk_lt
    · subst hkn
      simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul]
      refine (hasDerivAt_pow (j + 1) p).congr_deriv ?_
      push_cast
      rw [pow_succ p j]
      field_simp [hp_ne, h1p_ne]
    · have hsub_pos : 0 < n - (j + 1) := Nat.sub_pos_of_lt hk_lt
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero hsub_pos.ne'
      have hd1 : HasDerivAt (fun x : ℝ => x ^ (j + 1)) (((j + 1 : ℕ) : ℝ) * p ^ j) p :=
        hasDerivAt_pow (j + 1) p
      have hd_sub : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
        simpa using (hasDerivAt_id p).const_sub 1
      have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (r + 1))
          (((r + 1 : ℕ) : ℝ) * (1 - p) ^ r * (-1)) p :=
        (hd_sub.pow (r + 1)).congr_deriv (by simp)
      have hfn : (fun x : ℝ => (n.choose (j + 1) : ℝ) * x ^ (j + 1) * (1 - x) ^ (n - (j + 1))) =
          fun x : ℝ => (n.choose (j + 1) : ℝ) * (x ^ (j + 1) * (1 - x) ^ (r + 1)) := by
        funext x
        rw [hr]
        dsimp only [Nat.succ_eq_add_one]
        ring
      rw [hfn, hr]
      refine ((hd1.mul hd2).const_mul (n.choose (j + 1) : ℝ)).congr_deriv ?_
      have hn_eq : (n : ℝ) = ((j + 1 : ℕ) : ℝ) + ((r + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n = (j + 1) + (r + 1))
      dsimp only [Nat.succ_eq_add_one]
      rw [hn_eq, pow_succ p j, pow_succ (1 - p) r]
      field_simp [hp_ne, h1p_ne]
      ring

/-- `bernoulliSumMass p n k` increases on `[0, k / n]` (`main.tex`, line 4192). -/
theorem bernoulliSumMass_monotoneOn_left {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    MonotoneOn (fun p : ℝ => bernoulliSumMass p n k) (Icc 0 ((k : ℝ) / (n : ℝ))) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmode_le_one : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (Nat.cast_le.mpr hk)
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 ((k : ℝ) / (n : ℝ)))
  · unfold bernoulliSumMass
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hmode_le_one⟩
    exact (hasDerivAt_bernoulliSumMass hk hx_ioo).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_le hmode_le_one⟩
    rw [(hasDerivAt_bernoulliSumMass hk hx_ioo).deriv]
    have hmass_nn : 0 ≤ bernoulliSumMass x n k :=
      bernoulliSumMass_nonneg_of_mem_Icc ⟨hx_ioo.1.le, hx_ioo.2.le⟩ n k
    have hkn : (n : ℝ) * x ≤ (k : ℝ) := by
      have := (lt_div_iff₀ hnR).mp hx.2
      linarith
    exact div_nonneg (mul_nonneg hmass_nn (by linarith))
      (mul_pos hx_ioo.1 (sub_pos.mpr hx_ioo.2)).le

/-- `bernoulliSumMass p n k` decreases on `[k / n, 1]` (`main.tex`, lines 4192–4193). -/
theorem bernoulliSumMass_antitoneOn_right {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    AntitoneOn (fun p : ℝ => bernoulliSumMass p n k) (Icc ((k : ℝ) / (n : ℝ)) 1) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmode_nn : 0 ≤ (k : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg k) hnR.le
  apply antitoneOn_of_deriv_nonpos (convex_Icc ((k : ℝ) / (n : ℝ)) 1)
  · unfold bernoulliSumMass
    fun_prop
  · intro x hx
    rw [interior_Icc] at hx
    have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmode_nn.trans_lt hx.1, hx.2⟩
    exact (hasDerivAt_bernoulliSumMass hk hx_ioo).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hmode_nn.trans_lt hx.1, hx.2⟩
    rw [(hasDerivAt_bernoulliSumMass hk hx_ioo).deriv]
    have hmass_nn : 0 ≤ bernoulliSumMass x n k :=
      bernoulliSumMass_nonneg_of_mem_Icc ⟨hx_ioo.1.le, hx_ioo.2.le⟩ n k
    have hkn : (k : ℝ) ≤ (n : ℝ) * x := by
      have := (div_lt_iff₀ hnR).mp hx.1
      linarith
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hmass_nn (by linarith))
      (mul_pos hx_ioo.1 (sub_pos.mpr hx_ioo.2)).le

/-- **Exact endpoint minimum and clipped-mode maximum of `bernoulliSumMass` on `[l, h] ⊆ [0, 1]`
(`main.tex`, lines 4192–4195):**
for `p ∈ [l, h] ⊆ [0, 1]`, `min (π_k(l)) (π_k(h)) ≤ π_k(p) ≤ π_k(min h (max l (k / n)))`. -/
theorem bernoulliSumMass_enclosure_on_Icc
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {l h p : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h) (hh : h ≤ 1) (hp : p ∈ Icc l h) :
    let m := min h (max l ((k : ℝ) / (n : ℝ)))
    min (bernoulliSumMass l n k) (bernoulliSumMass h n k) ≤ bernoulliSumMass p n k ∧
      bernoulliSumMass p n k ≤ bernoulliSumMass m n k := by
  dsimp only
  set μ : ℝ := (k : ℝ) / (n : ℝ)
  set m : ℝ := min h (max l μ)
  have hmono := bernoulliSumMass_monotoneOn_left hn hk
  have hanti := bernoulliSumMass_antitoneOn_right hn hk
  have hp_lo : 0 ≤ p := hl.trans hp.1
  have hp_hi : p ≤ 1 := hp.2.trans hh
  constructor
  · rcases le_total p μ with hp_le | hμ_le
    · have hl_mem : l ∈ Icc 0 μ := ⟨hl, hp.1.trans hp_le⟩
      have hp_mem : p ∈ Icc 0 μ := ⟨hp_lo, hp_le⟩
      exact (min_le_left _ _).trans (hmono hl_mem hp_mem hp.1)
    · have hp_mem : p ∈ Icc μ 1 := ⟨hμ_le, hp_hi⟩
      have hh_mem : h ∈ Icc μ 1 := ⟨hμ_le.trans hp.2, hh⟩
      exact (min_le_right _ _).trans (hanti hp_mem hh_mem hp.2)
  · rcases le_total h μ with hh_le | hμ_le_h
    · have hm_eq : m = h := min_eq_left (hh_le.trans (le_max_right l μ))
      rw [hm_eq]
      exact hmono ⟨hp_lo, hp.2.trans hh_le⟩ ⟨hl.trans hlh, hh_le⟩ hp.2
    · rcases le_total μ l with hμ_le_l | hl_le_μ
      · have hm_eq : m = l := by
          dsimp [m]
          rw [max_eq_left hμ_le_l, min_eq_right hlh]
        rw [hm_eq]
        exact hanti ⟨hμ_le_l, hlh.trans hh⟩ ⟨hμ_le_l.trans hp.1, hp_hi⟩ hp.1
      · have hm_eq : m = μ := by
          dsimp [m]
          rw [max_eq_right hl_le_μ, min_eq_right hμ_le_h]
        rw [hm_eq]
        rcases le_total p μ with hp_le | hμ_le
        · exact hmono ⟨hp_lo, hp_le⟩ ⟨hp_lo.trans hp_le, le_rfl⟩ hp_le
        · exact hanti ⟨le_rfl, hμ_le.trans hp_hi⟩ ⟨hμ_le, hp_hi⟩ hμ_le

/-- **Monotonicity of binomial count ratios `π_j(p) / π_k(p)` for `k ≤ j ≤ n` (`main.tex`,
lines 4196–4197):**
for `p ∈ [l, h] ⊂ (0, 1)`, `π_j(p) / π_k(p) ≤ π_j(h) / π_k(h)` and
`π_j(p) ≤ (π_j(h) / π_k(h)) * π_k(p)`. -/
theorem bernoulliSumMass_ratio_mono
    {n k j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n)
    {p h : ℝ} (hp_pos : 0 < p) (hph : p ≤ h) (hh_lt : h < 1) :
    bernoulliSumMass p n j / bernoulliSumMass p n k ≤
        bernoulliSumMass h n j / bernoulliSumMass h n k ∧
      bernoulliSumMass p n j ≤
        (bernoulliSumMass h n j / bernoulliSumMass h n k) * bernoulliSumMass p n k := by
  have hh_pos : 0 < h := hp_pos.trans_le hph
  have h1p_pos : 0 < 1 - p := by linarith
  have h1h_pos : 0 < 1 - h := sub_pos.mpr hh_lt
  have hkn : k ≤ n := hkj.trans hjn
  have hπp_pos : 0 < bernoulliSumMass p n k := by
    unfold bernoulliSumMass
    have hc : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    positivity
  have hπh_pos : 0 < bernoulliSumMass h n k := by
    unfold bernoulliSumMass
    have hc : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hkn)
    positivity
  have hratio_id : ∀ x : ℝ, 0 < x → x < 1 →
      bernoulliSumMass x n j / bernoulliSumMass x n k =
        ((n.choose j : ℝ) / (n.choose k : ℝ)) * (x / (1 - x)) ^ (j - k) := by
    intro x hx0 hx1
    have h1x : 0 < 1 - x := sub_pos.mpr hx1
    have hck : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hkn)).ne'
    have hpow_x : x ^ j = x ^ k * x ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hkj]
    have hpow_1x : (1 - x) ^ (n - k) = (1 - x) ^ (n - j) * (1 - x) ^ (j - k) := by
      rw [← pow_add, show n - j + (j - k) = n - k by omega]
    unfold bernoulliSumMass
    rw [hpow_x, hpow_1x, div_pow]
    field_simp [hck, (pow_pos hx0 k).ne', (pow_pos h1x (n - j)).ne', (pow_pos h1x (j - k)).ne']
  have hodds_le : p / (1 - p) ≤ h / (1 - h) := by
    rw [div_le_div_iff₀ h1p_pos h1h_pos]
    nlinarith
  have hpow_le : (p / (1 - p)) ^ (j - k) ≤ (h / (1 - h)) ^ (j - k) :=
    pow_le_pow_left₀ (div_nonneg hp_pos.le h1p_pos.le) hodds_le (j - k)
  have hrat_le : bernoulliSumMass p n j / bernoulliSumMass p n k ≤
      bernoulliSumMass h n j / bernoulliSumMass h n k := by
    rw [hratio_id p hp_pos (hph.trans_lt hh_lt), hratio_id h hh_pos hh_lt]
    exact mul_le_mul_of_nonneg_left hpow_le (by positivity)
  exact ⟨hrat_le, (div_le_iff₀ hπp_pos).mp hrat_le⟩

/-! ## 3. Quantitative binary reserve and `C^2` chord derivatives (`Subsubsection dc:binary`) -/

/-- `∑_{j ≤ k} bernoulliSumMass p n j` is antitone on `[0, 1]` for all `n, k : ℕ`
(`main.tex`, line 4224). -/
theorem sum_bernoulliSumMass_antitoneOn (n k : ℕ) :
    AntitoneOn (fun p : ℝ => ∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) (Icc 0 1) := by
  by_cases hkn : k < n
  · apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact ((Differentiable.continuous fun t =>
        (hasDerivAt_sum_bernoulliSumMass hkn t).differentiableAt)).continuousOn
    · intro x _hx
      exact (hasDerivAt_sum_bernoulliSumMass hkn x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hasDerivAt_sum_bernoulliSumMass hkn x).deriv]
      have hpos : 0 ≤ (n : ℝ) * ((n - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k) := by
        have h1x : 0 ≤ 1 - x := by linarith [hx.2]
        have hx0 : 0 ≤ x := hx.1.le
        positivity
      linarith
  · have hnk : n ≤ k := not_lt.mp hkn
    have hconst : ∀ p : ℝ, (∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) = 1 := by
      intro p
      have hsplit : Finset.range (n + 1) ⊆ Finset.range (k + 1) :=
        Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsplit]
      · have hbinom : (p + (1 - p)) ^ n =
            ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) :=
          add_pow p (1 - p) n
        have h1 : (p + (1 - p)) ^ n = 1 := by ring
        rw [h1] at hbinom
        rw [hbinom]
        apply Finset.sum_congr rfl
        intro j _
        unfold bernoulliSumMass
        ring
      · intro j hj hnot
        have hjn : n < j := by
          simp only [Finset.mem_range, not_lt] at hnot
          omega
        unfold bernoulliSumMass
        simp [Nat.choose_eq_zero_of_lt hjn]
    intro x _ y _ _
    simp [hconst]

/-- Exact first derivative of `z_k(p) = bernoulliSumAtom p n k` (`main.tex`, eq. 4248):
`z_k'(p) = -(k + (n - 2k) p) / (2 √n (p (1 - p))^(3/2))` on `(0, 1)`. -/
theorem hasDerivAt_bernoulliSumAtom
    {n : ℕ} (hn : 0 < n) (k : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let v := p * (1 - p)
    HasDerivAt (fun x : ℝ => bernoulliSumAtom x n k)
      (-((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * p) /
        (2 * Real.sqrt (n : ℝ) * (v * Real.sqrt v))) p := by
  dsimp only
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set v : ℝ := p * (1 - p)
  have hv_pos : 0 < v := mul_one_sub_pos_of_mem_Ioo hp
  have hnv_pos : 0 < (n : ℝ) * v := mul_pos hnR hv_pos
  have hd_num : HasDerivAt (fun x : ℝ => (k : ℝ) - (n : ℝ) * x) (-(n : ℝ)) p := by
    simpa using ((hasDerivAt_id p).const_mul (n : ℝ)).const_sub (k : ℝ)
  have hd_nv : HasDerivAt (fun x : ℝ => (n : ℝ) * (x * (1 - x))) ((n : ℝ) * (1 - 2 * p)) p :=
    (hasDerivAt_mul_one_sub p).const_mul (n : ℝ)
  have hd_den : HasDerivAt (fun x : ℝ => Real.sqrt ((n : ℝ) * (x * (1 - x))))
      ((n : ℝ) * (1 - 2 * p) / (2 * Real.sqrt ((n : ℝ) * v))) p :=
    ((Real.hasDerivAt_sqrt hnv_pos.ne').comp p hd_nv).congr_deriv (by ring)
  unfold bernoulliSumAtom
  refine (hd_num.div hd_den (Real.sqrt_pos.mpr hnv_pos).ne').congr_deriv ?_
  have hv_def : v = p * (1 - p) := rfl
  rw [← hv_def, Real.sq_sqrt hnv_pos.le, Real.sqrt_mul hnR.le]
  have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
  field_simp [hnR.ne', hv_pos.ne', (Real.sqrt_pos.mpr hnR).ne', (Real.sqrt_pos.mpr hv_pos).ne']
  rw [Real.sq_sqrt hnR.le, hsq, hv_def]
  ring

/-- `p ↦ bernoulliSumAtom p n k` is strictly decreasing on `(0, 1 / 2]` for `0 < n`
(`main.tex`, line 4225). -/
theorem bernoulliSumAtom_strictAntiOn {n : ℕ} (hn : 0 < n) (k : ℕ) :
    StrictAntiOn (fun p : ℝ => bernoulliSumAtom p n k) (Ioc 0 (1 / 2)) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  intro x hx y hy hxy
  have hsub : Icc x y ⊆ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨hx.1.trans_le ht.1, ht.2.trans_lt (hy.2.trans_lt (by norm_num))⟩
  have hanti : StrictAntiOn (fun p : ℝ => bernoulliSumAtom p n k) (Icc x y) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc x y)
    · exact (HasDerivAt.continuousOn fun t ht => hasDerivAt_bernoulliSumAtom hn k (hsub ht))
    · intro t ht
      rw [interior_Icc] at ht
      have ht_ioo : t ∈ Ioo (0 : ℝ) 1 := hsub ⟨ht.1.le, ht.2.le⟩
      rw [(hasDerivAt_bernoulliSumAtom hn k ht_ioo).deriv]
      have ht_pos : 0 < t := ht_ioo.1
      have ht_half : t < 1 / 2 := ht.2.trans_le hy.2
      have hnum_pos : 0 < (k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * t := by
        have hid : (k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * t =
            (k : ℝ) * (1 - 2 * t) + (n : ℝ) * t := by ring
        rw [hid]
        have h1 : 0 ≤ (k : ℝ) * (1 - 2 * t) :=
          mul_nonneg (Nat.cast_nonneg k) (by linarith)
        have h2 : 0 < (n : ℝ) * t := mul_pos hnR ht_pos
        linarith
      have hv_pos : 0 < t * (1 - t) := mul_one_sub_pos_of_mem_Ioo ht_ioo
      exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  exact hanti (left_mem_Icc.mpr hxy.le) (right_mem_Icc.mpr hxy.le) hxy

/-- **Monotone endpoint enclosures for the Bernoulli closed and strict discrepancies on
`[l, h] ⊆ (0, 1 / 2]` (`main.tex`, eq. 4227 and eq. 4230):**
`F_B(k; p) - Φ(z_k(p)) ≤ F_B(k; l) - Φ(z_k(h))` and
`Φ(z_k(p)) - F_B(k - 1; p) ≤ Φ(z_k(l)) - F_B(k - 1; h)`. -/
theorem binary_discrepancy_endpoint_enclosures
    {n : ℕ} (hn : 0 < n) (k : ℕ)
    {l h p : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hh : h ≤ 1 / 2) (hp : p ∈ Icc l h) :
    ((∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) -
        gaussianCDF (bernoulliSumAtom p n k) ≤
      (∑ j ∈ Finset.range (k + 1), bernoulliSumMass l n j) -
        gaussianCDF (bernoulliSumAtom h n k)) ∧
      (0 < k →
        gaussianCDF (bernoulliSumAtom p n k) -
            (∑ j ∈ Finset.range k, bernoulliSumMass p n j) ≤
          gaussianCDF (bernoulliSumAtom l n k) -
            (∑ j ∈ Finset.range k, bernoulliSumMass h n j)) := by
  have hl_ioc : l ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hl, hlh.trans hh⟩
  have hp_ioc : p ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hl.trans_le hp.1, hp.2.trans hh⟩
  have hh_ioc : h ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hl.trans_le hlh, hh⟩
  have hanti_z := (bernoulliSumAtom_strictAntiOn hn k).antitoneOn
  have hz_ph : bernoulliSumAtom h n k ≤ bernoulliSumAtom p n k :=
    hanti_z hp_ioc hh_ioc hp.2
  have hz_lp : bernoulliSumAtom p n k ≤ bernoulliSumAtom l n k :=
    hanti_z hl_ioc hp_ioc hp.1
  have hΦ_ph : gaussianCDF (bernoulliSumAtom h n k) ≤ gaussianCDF (bernoulliSumAtom p n k) :=
    gaussianCDF_strictMono.monotone hz_ph
  have hΦ_lp : gaussianCDF (bernoulliSumAtom p n k) ≤ gaussianCDF (bernoulliSumAtom l n k) :=
    gaussianCDF_strictMono.monotone hz_lp
  have hl_icc : l ∈ Icc (0 : ℝ) 1 := ⟨hl.le, (hlh.trans hh).trans (by norm_num)⟩
  have hp_icc : p ∈ Icc (0 : ℝ) 1 := ⟨(hl.trans_le hp.1).le, (hp.2.trans hh).trans (by norm_num)⟩
  have hh_icc : h ∈ Icc (0 : ℝ) 1 := ⟨(hl.trans_le hlh).le, hh.trans (by norm_num)⟩
  have hF_lp := sum_bernoulliSumMass_antitoneOn n k hl_icc hp_icc hp.1
  dsimp only at hF_lp
  refine ⟨sub_le_sub hF_lp hΦ_ph, fun hk_pos => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hF_ph := sum_bernoulliSumMass_antitoneOn n m hp_icc hh_icc hp.2
  dsimp only at hF_ph
  exact sub_le_sub hΦ_lp hF_ph

/-- Exact second derivative of `F_B(j; p)` on `(0, 1)` for `j < n` (`main.tex`, eq. 4242):
`F_B''(j; p) = n * C(n - 1, j) * p^j * (1 - p)^(n - 1 - j) * ((n - 1) p - j) / (p (1 - p))`. -/
theorem hasDerivAt_second_sum_bernoulliSumMass
    {n j : ℕ} (hj : j < n) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun t : ℝ => -((n : ℝ) * ((n - 1).choose j : ℝ) * t ^ j * (1 - t) ^ (n - 1 - j)))
      ((n : ℝ) * ((n - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) *
        (((n - 1 : ℕ) : ℝ) * p - (j : ℝ)) / (p * (1 - p))) p := by
  have hjn1 : j ≤ n - 1 := by omega
  have hfn :
      (fun t : ℝ => -((n : ℝ) * ((n - 1).choose j : ℝ) * t ^ j * (1 - t) ^ (n - 1 - j))) =
        fun t : ℝ => -(n : ℝ) * bernoulliSumMass t (n - 1) j := by
    funext t
    unfold bernoulliSumMass
    ring
  rw [hfn]
  refine ((hasDerivAt_bernoulliSumMass hjn1 hp).const_mul (-(n : ℝ))).congr_deriv ?_
  have hp_ne : p ≠ 0 := hp.1.ne'
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  unfold bernoulliSumMass
  field_simp [hp_ne, h1p_ne]
  ring

/-- Exact second derivative of `z_k(p) = bernoulliSumAtom p n k` on `(0, 1)`
(`main.tex`, eq. 4249–4250). -/
theorem hasDerivAt_second_bernoulliSumAtom
    {n : ℕ} (hn : 0 < n) (k : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let v := p * (1 - p)
    HasDerivAt
      (fun x : ℝ =>
        -((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) /
          (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x)))))
      (-((n : ℝ) - 2 * (k : ℝ)) / (2 * Real.sqrt (n : ℝ) * (v * Real.sqrt v)) +
        3 * ((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * p) * (1 - 2 * p) /
          (4 * Real.sqrt (n : ℝ) * (v ^ 2 * Real.sqrt v))) p := by
  dsimp only
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set v : ℝ := p * (1 - p)
  have hv_pos : 0 < v := mul_one_sub_pos_of_mem_Ioo hp
  have hv_sq_pos : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv_pos
  have hd_num : HasDerivAt (fun x : ℝ => -((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x))
      (-((n : ℝ) - 2 * (k : ℝ))) p := by
    have hd1 : HasDerivAt (fun x : ℝ => (k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x)
        ((n : ℝ) - 2 * (k : ℝ)) p := by
      simpa using ((hasDerivAt_id p).const_mul ((n : ℝ) - 2 * (k : ℝ))).const_add (k : ℝ)
    exact hd1.neg
  have hd_v : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * p) p :=
    hasDerivAt_mul_one_sub p
  have hd_sqv : HasDerivAt (fun x : ℝ => Real.sqrt (x * (1 - x)))
      ((1 - 2 * p) / (2 * Real.sqrt v)) p :=
    ((Real.hasDerivAt_sqrt hv_pos.ne').comp p hd_v).congr_deriv (by ring)
  have hd_v32 : HasDerivAt (fun x : ℝ => (x * (1 - x)) * Real.sqrt (x * (1 - x)))
      ((3 / 2 : ℝ) * (1 - 2 * p) * Real.sqrt v) p := by
    refine (hd_v.mul hd_sqv).congr_deriv ?_
    have hv_def : v = p * (1 - p) := rfl
    rw [← hv_def]
    have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
    field_simp [hv_sq_pos.ne']
    rw [hsq]
    ring
  have hd_den := hd_v32.const_mul (2 * Real.sqrt (n : ℝ))
  refine (hd_num.div hd_den (by positivity)).congr_deriv ?_
  have hv_def : v = p * (1 - p) := rfl
  rw [← hv_def]
  field_simp [(Real.sqrt_pos.mpr hnR).ne', hv_pos.ne', hv_sq_pos.ne']
  ring

/-- **Second derivative and bound for `Φ ∘ z_k` (`main.tex`, eq. 4252):**
`|(Φ ∘ z_k)''(p)| ≤ φ_+ * (|z_k''(p)| + |z_k(p)| * (z_k'(p))^2)` whenever `φ(0) ≤ φ_+`,
ready for direct substitution into `c2_le_max_endpoints_add`. -/
theorem abs_secondDeriv_gaussianCDF_comp_bernoulliSumAtom_le
    {n : ℕ} (hn : 0 < n) (k : ℕ) {p φ_hi : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hφ_hi : gaussianPDFReal 0 1 0 ≤ φ_hi) :
    let z : ℝ → ℝ := fun x => bernoulliSumAtom x n k
    let z₁ : ℝ → ℝ := fun x =>
      -((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) /
        (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x))))
    let z₂ : ℝ → ℝ := fun x =>
      -((n : ℝ) - 2 * (k : ℝ)) /
          (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x)))) +
        3 * ((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) * (1 - 2 * x) /
          (4 * Real.sqrt (n : ℝ) * ((x * (1 - x)) ^ 2 * Real.sqrt (x * (1 - x))))
    HasDerivAt (fun x : ℝ => gaussianCDF (z x)) (gaussianPDFReal 0 1 (z p) * z₁ p) p ∧
      HasDerivAt (fun x : ℝ => gaussianPDFReal 0 1 (z x) * z₁ x)
        (gaussianPDFReal 0 1 (z p) * (z₂ p - z p * (z₁ p) ^ 2)) p ∧
      |gaussianPDFReal 0 1 (z p) * (z₂ p - z p * (z₁ p) ^ 2)| ≤
        φ_hi * (|z₂ p| + |z p| * (z₁ p) ^ 2) := by
  dsimp only
  let z : ℝ → ℝ := fun x => bernoulliSumAtom x n k
  let z₁ : ℝ → ℝ := fun x =>
    -((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) /
      (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x))))
  let z₂ : ℝ → ℝ := fun x =>
    -((n : ℝ) - 2 * (k : ℝ)) /
        (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x)))) +
      3 * ((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) * (1 - 2 * x) /
        (4 * Real.sqrt (n : ℝ) * ((x * (1 - x)) ^ 2 * Real.sqrt (x * (1 - x))))
  have hz₁ : HasDerivAt z (z₁ p) p := hasDerivAt_bernoulliSumAtom hn k hp
  have hz₂ : HasDerivAt z₁ (z₂ p) p := hasDerivAt_second_bernoulliSumAtom hn k hp
  have hd_first : HasDerivAt (fun x : ℝ => gaussianCDF (z x))
      (gaussianPDFReal 0 1 (z p) * z₁ p) p :=
    (hasDerivAt_gaussianCDF (z p)).comp p hz₁
  have hd_pdf : ∀ y : ℝ,
      HasDerivAt (gaussianPDFReal 0 1) (-y * gaussianPDFReal 0 1 y) y := by
    intro y
    have hfn : gaussianPDFReal 0 1 = fun t : ℝ => gaussianPDFReal 0 1 0 * Real.exp (-(t ^ 2 / 2)) := by
      funext t
      unfold gaussianPDFReal
      simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div,
        Real.exp_zero, neg_div]
    rw [hfn]
    have hd_arg : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-y) y :=
      (((hasDerivAt_pow 2 y).div_const 2).neg).congr_deriv (by ring)
    refine (hd_arg.exp.const_mul (gaussianPDFReal 0 1 0)).congr_deriv ?_
    ring
  have hd_pdf_comp : HasDerivAt (fun x : ℝ => gaussianPDFReal 0 1 (z x))
      ((-z p * gaussianPDFReal 0 1 (z p)) * z₁ p) p :=
    (hd_pdf (z p)).comp p hz₁
  have hd_second : HasDerivAt (fun x : ℝ => gaussianPDFReal 0 1 (z x) * z₁ x)
      (gaussianPDFReal 0 1 (z p) * (z₂ p - z p * (z₁ p) ^ 2)) p := by
    refine (hd_pdf_comp.mul hz₂).congr_deriv ?_
    ring
  refine ⟨hd_first, hd_second, ?_⟩
  have hpdf_pos : 0 < gaussianPDFReal 0 1 (z p) := gaussianPDFReal_pos 0 1 _ (by norm_num)
  have hpdf_le : gaussianPDFReal 0 1 (z p) ≤ φ_hi :=
    (gaussianPDFReal_bounds_of_abs_le le_rfl).2.trans hφ_hi
  rw [abs_mul, abs_of_pos hpdf_pos]
  have htri : |z₂ p - z p * (z₁ p) ^ 2| ≤ |z₂ p| + |z p| * (z₁ p) ^ 2 := by
    calc
      |z₂ p - z p * (z₁ p) ^ 2| ≤ |z₂ p| + |z p * (z₁ p) ^ 2| := abs_sub _ _
      _ = |z₂ p| + |z p| * (z₁ p) ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg (z₁ p))]
  exact mul_le_mul hpdf_le htri (abs_nonneg _) (hpdf_pos.le.trans hpdf_le)

/-! ## 4. Uniform-tail normalizations for `n ≥ N` (`Subsection dc:tail-normalization`) -/

private theorem mul_one_sub_ge_on_sub_half {r_lo r_hi r : ℝ}
    (hr_hi : r_hi ≤ 1 / 2) (hr : r ∈ Icc r_lo r_hi) :
    r_lo * (1 - r_lo) ≤ r * (1 - r) := by
  have hid : r * (1 - r) - r_lo * (1 - r_lo) = (r - r_lo) * (1 - r - r_lo) := by ring
  rw [← sub_nonneg, hid]
  exact mul_nonneg (sub_nonneg.mpr hr.1) (by linarith [hr.1, hr.2, hr_hi])

/-- **Equation `dc:stirling` (`main.tex`, lines 4295–4320):**
finite-index Gaussian-tilt enclosure of the scaled binomial mass `√n * bernoulliSumMass p n k`
for all `n ≥ N`, proved from Robbins' remainder `0 ≤ stirlingLogRemainder j ≤ 1 / (12 j)`
and the third-order Taylor remainder of Bernoulli relative entropy. -/
theorem sqrt_mul_bernoulliSumMass_stirling_tilt
    {N n k : ℕ} (hN_pos : 0 < N) (hn : N ≤ n) (hk : k ≤ n)
    {l h p Δ : ℝ}
    (hp_mem : p ∈ Icc l h) (hΔ_pos : 0 < Δ)
    (hr_lo_pos : 0 < l - Δ / (N : ℝ))
    (hr_hi_lt : h + Δ / (N : ℝ) < 1 / 2)
    (hNr_gt : 1 < (N : ℝ) * (l - Δ / (N : ℝ)))
    (hδ : |(k : ℝ) - (n : ℝ) * p| ≤ Δ) :
    let v := p * (1 - p)
    let δ := (k : ℝ) - (n : ℝ) * p
    let r_lo := l - Δ / (N : ℝ)
    let v₀ := r_lo * (1 - r_lo)
    let Z := (1 - 2 * r_lo) * Δ / (2 * v₀) + 1 / (12 * v₀) +
      (1 - 2 * r_lo) * Δ ^ 3 / (6 * (N : ℝ) * v₀ ^ 2)
    ∃ ζ : ℝ,
      Real.sqrt (n : ℝ) * bernoulliSumMass p n k =
        (gaussianPDFReal 0 1 0 / Real.sqrt v) * Real.exp (-δ ^ 2 / (2 * (n : ℝ) * v) + ζ) ∧
        |ζ| ≤ Z / (n : ℝ) := by
  dsimp only
  have hN_R : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_ge_R : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  set r_lo : ℝ := l - Δ / (N : ℝ)
  set r_hi : ℝ := h + Δ / (N : ℝ)
  set v₀ : ℝ := r_lo * (1 - r_lo)
  set δ : ℝ := (k : ℝ) - (n : ℝ) * p
  set qhat : ℝ := (k : ℝ) / (n : ℝ)
  have hΔ_div_le : Δ / (n : ℝ) ≤ Δ / (N : ℝ) :=
    div_le_div_of_nonneg_left hΔ_pos.le hN_R hn_ge_R
  have hqhat_sub : qhat - p = δ / (n : ℝ) := by
    dsimp [qhat, δ]
    field_simp [hnR.ne']
  have habs_qhat_sub : |qhat - p| ≤ Δ / (n : ℝ) := by
    rw [hqhat_sub, abs_div, abs_of_pos hnR]
    exact div_le_div_of_nonneg_right hδ hnR.le
  have hp_in_r : p ∈ Icc r_lo r_hi := by
    have hΔN_pos : 0 < Δ / (N : ℝ) := div_pos hΔ_pos hN_R
    exact ⟨by dsimp [r_lo]; linarith [hp_mem.1], by dsimp [r_hi]; linarith [hp_mem.2]⟩
  have hqhat_in_r : qhat ∈ Icc r_lo r_hi := by
    have habs_N : |qhat - p| ≤ Δ / (N : ℝ) := habs_qhat_sub.trans hΔ_div_le
    obtain ⟨h1, h2⟩ := abs_le.mp habs_N
    exact ⟨by dsimp [r_lo]; linarith [hp_mem.1], by dsimp [r_hi]; linarith [hp_mem.2]⟩
  have hr_lo_lt_hi : r_lo ≤ r_hi := hp_in_r.1.trans hp_in_r.2
  have hr_lo_lt_half : r_lo < 1 / 2 := hr_lo_lt_hi.trans_lt hr_hi_lt
  have hv₀_pos : 0 < v₀ := mul_pos hr_lo_pos (by linarith)
  have hv₀_lt_quarter : v₀ < 1 / 4 := by
    dsimp [v₀]
    nlinarith [sq_nonneg (r_lo - 1 / 2), hr_lo_lt_half]
  set v : ℝ := p * (1 - p)
  have hv_ge : v₀ ≤ v := mul_one_sub_ge_on_sub_half hr_hi_lt.le hp_in_r
  have hv_pos : 0 < v := hv₀_pos.trans_le hv_ge
  have hqv_ge : v₀ ≤ qhat * (1 - qhat) := mul_one_sub_ge_on_sub_half hr_hi_lt.le hqhat_in_r
  have hqv_pos : 0 < qhat * (1 - qhat) := hv₀_pos.trans_le hqv_ge
  -- Strictly interior count bounds `0 < k` and `0 < n - k`.
  have hk_gt_one : (1 : ℝ) < (k : ℝ) := by
    have h1 : (N : ℝ) * r_lo ≤ (n : ℝ) * qhat :=
      mul_le_mul hn_ge_R hqhat_in_r.1 hr_lo_pos.le hnR.le
    have h2 : (n : ℝ) * qhat = (k : ℝ) := by dsimp [qhat]; field_simp [hnR.ne']
    linarith
  have hk_pos : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := by linarith
    exact Nat.cast_pos.mp this
  have hnk_gt_one : (1 : ℝ) < ((n - k : ℕ) : ℝ) := by
    have hN_gt_two : (2 : ℝ) < (N : ℝ) := by nlinarith [hNr_gt, hr_lo_lt_half]
    have h1q : 1 / 2 < 1 - qhat := by linarith [hqhat_in_r.2, hr_hi_lt]
    have hsub : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - qhat) := by
      rw [Nat.cast_sub hk]
      dsimp [qhat]
      field_simp [hnR.ne']
    rw [hsub]
    nlinarith
  have hnk_pos : 0 < n - k := by
    have : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by linarith
    exact Nat.cast_pos.mp this
  have hp_pos : 0 < p := hr_lo_pos.trans_le hp_in_r.1
  have h1p_pos : 0 < 1 - p := by linarith [hp_in_r.2, hr_hi_lt]
  have hqhat_pos : 0 < qhat := hr_lo_pos.trans_le hqhat_in_r.1
  have h1qhat_pos : 0 < 1 - qhat := by linarith [hqhat_in_r.2, hr_hi_lt]
  -- Exact decomposition of `ζ` into `t₁ + t₂ + t₃`.
  let relEnt : ℝ → ℝ := fun r =>
    r * Real.log (r / p) + (1 - r) * Real.log ((1 - r) / (1 - p))
  set t₁ : ℝ := -(1 / 2 : ℝ) * Real.log (qhat * (1 - qhat) / v)
  set t₂ : ℝ := stirlingLogRemainder n - stirlingLogRemainder k - stirlingLogRemainder (n - k)
  set t₃ : ℝ := -(n : ℝ) * relEnt qhat + δ ^ 2 / (2 * (n : ℝ) * v)
  set ζ : ℝ := t₁ + t₂ + t₃
  refine ⟨ζ, ?_, ?_⟩
  · -- Verify `√n * π_k = (φ(0) / √v) * exp(-δ^2 / (2 n v) + ζ)` by taking logs of positive reals.
    have hlhs_pos : 0 < Real.sqrt (n : ℝ) * bernoulliSumMass p n k := by
      unfold bernoulliSumMass
      have hc : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
      positivity
    have hrhs_pos : 0 < (gaussianPDFReal 0 1 0 / Real.sqrt v) *
        Real.exp (-δ ^ 2 / (2 * (n : ℝ) * v) + ζ) := by
      have hφ0 := gaussianPDFReal_pos 0 1 0 (by norm_num)
      positivity
    rw [← Real.log_injOn_pos (mem_Ioi.mpr hlhs_pos) (mem_Ioi.mpr hrhs_pos)]
    have hchoose_fac : (n.choose k : ℝ) =
        (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
      have hc : (n.choose k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
          (n.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
      have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hfnk : ((n - k).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
      rw [eq_div_iff (mul_ne_zero hfk hfnk)]
      linarith
    have hfac_log : ∀ m : ℕ, 0 < m →
        Real.log (m.factorial : ℝ) =
          (m : ℝ) * Real.log (m : ℝ) - (m : ℝ) +
            Real.log (2 * Real.pi * (m : ℝ)) / 2 + stirlingLogRemainder m := by
      intro m _hm
      unfold stirlingLogRemainder
      ring
    have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk_pos
    have hnkR : 0 < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr hnk_pos
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hmass_eq : bernoulliSumMass p n k =
        ((n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ))) *
          (p ^ k * (1 - p) ^ (n - k)) := by
      unfold bernoulliSumMass
      rw [hchoose_fac]
      ring
    have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hfnk_pos : (0 : ℝ) < ((n - k).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (n - k))
    have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [hmass_eq, Real.log_mul (Real.sqrt_pos.mpr hnR).ne' (by positivity),
      Real.log_sqrt hnR.le,
      Real.log_mul (div_pos hfn_pos (mul_pos hfk_pos hfnk_pos)).ne' (by positivity),
      Real.log_div hfn_pos.ne' (mul_pos hfk_pos hfnk_pos).ne',
      Real.log_mul hfk_pos.ne' hfnk_pos.ne',
      Real.log_mul (pow_pos hp_pos k).ne' (pow_pos h1p_pos (n - k)).ne',
      Real.log_pow, Real.log_pow,
      hfac_log n hn_pos, hfac_log k hk_pos, hfac_log (n - k) hnk_pos]
    rw [Real.log_mul (div_pos (gaussianPDFReal_pos 0 1 0 (by norm_num))
      (Real.sqrt_pos.mpr hv_pos)).ne' (Real.exp_pos _).ne',
      Real.log_exp,
      Real.log_div (gaussianPDFReal_pos 0 1 0 (by norm_num)).ne' (Real.sqrt_pos.mpr hv_pos).ne',
      gaussianPDFReal_zero_eq, Real.log_div one_ne_zero (Real.sqrt_pos.mpr h2pi_pos).ne',
      Real.log_one, zero_sub, Real.log_sqrt h2pi_pos.le, Real.log_sqrt hv_pos.le]
    dsimp [ζ, t₁, t₂, t₃, relEnt]
    have h1q_eq : 1 - qhat = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      dsimp [qhat]
      rw [Nat.cast_sub hk]
      field_simp [hnR.ne']
    have hn_sum : ((n - k : ℕ) : ℝ) + (k : ℝ) = (n : ℝ) := by
      rw [Nat.cast_sub hk]
      ring
    rw [Real.log_div hqv_pos.ne' hv_pos.ne',
      Real.log_mul hqhat_pos.ne' h1qhat_pos.ne',
      Real.log_div hqhat_pos.ne' hp_pos.ne',
      Real.log_div h1qhat_pos.ne' h1p_pos.ne']
    have hlog_qhat : Real.log qhat = Real.log (k : ℝ) - Real.log (n : ℝ) :=
      Real.log_div hkR.ne' hnR.ne'
    have hlog_1qhat : Real.log (1 - qhat) = Real.log ((n - k : ℕ) : ℝ) - Real.log (n : ℝ) := by
      rw [h1q_eq]
      exact Real.log_div hnkR.ne' hnR.ne'
    rw [hlog_qhat, hlog_1qhat,
      Real.log_mul h2pi_pos.ne' hnR.ne',
      Real.log_mul h2pi_pos.ne' hkR.ne',
      Real.log_mul h2pi_pos.ne' hnkR.ne']
    have hq_def : qhat = (k : ℝ) / (n : ℝ) := rfl
    rw [hq_def]
    field_simp [hnR.ne']
    rw [← hn_sum]
    ring
  · -- Bound `|t₁|`, `|t₂|`, and `|t₃|` separately.
    -- 1. Bound `|t₁| ≤ ((1 - 2 * r_lo) * Δ / (2 * v₀)) / n`.
    have ht₁_bound : |t₁| ≤ ((1 - 2 * r_lo) * Δ / (2 * v₀)) / (n : ℝ) := by
      let f₁ : ℝ → ℝ := fun r => -(1 / 2 : ℝ) * Real.log (r * (1 - r))
      have ht₁_eq : t₁ = f₁ qhat - f₁ p := by
        dsimp [t₁, f₁, v]
        rw [Real.log_div hqv_pos.ne' hv_pos.ne']
        ring
      have hf₁_hd : ∀ r ∈ Icc r_lo r_hi,
          HasDerivAt f₁ (-(1 - 2 * r) / (2 * (r * (1 - r)))) r := by
        intro r hr
        have hr_v : 0 < r * (1 - r) := hv₀_pos.trans_le (mul_one_sub_ge_on_sub_half hr_hi_lt.le hr)
        refine (((hasDerivAt_mul_one_sub r).log hr_v.ne').const_mul (-(1 / 2 : ℝ))).congr_deriv ?_
        field_simp [hr_v.ne']
      have hf₁_norm : ∀ r ∈ Icc r_lo r_hi,
          ‖-(1 - 2 * r) / (2 * (r * (1 - r)))‖ ≤ (1 - 2 * r_lo) / (2 * v₀) := by
        intro r hr
        rw [Real.norm_eq_abs, abs_div]
        have h12r_pos : 0 < 1 - 2 * r := by linarith [hr.2, hr_hi_lt]
        have hrv_ge : v₀ ≤ r * (1 - r) := mul_one_sub_ge_on_sub_half hr_hi_lt.le hr
        rw [abs_of_neg (by linarith), neg_neg, abs_of_pos (by linarith)]
        calc
          (1 - 2 * r) / (2 * (r * (1 - r))) ≤ (1 - 2 * r_lo) / (2 * (r * (1 - r))) :=
            div_le_div_of_nonneg_right (by linarith [hr.1]) (by linarith)
          _ ≤ (1 - 2 * r_lo) / (2 * v₀) :=
            div_le_div_of_nonneg_left (by linarith [hr_lo_lt_half]) (by positivity)
              (by linarith)
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r hr => (hf₁_hd r hr).hasDerivWithinAt) hf₁_norm (convex_Icc r_lo r_hi)
        hp_in_r hqhat_in_r
      simp only [Real.norm_eq_abs] at hmvt
      rw [ht₁_eq]
      calc
        |f₁ qhat - f₁ p| ≤ (1 - 2 * r_lo) / (2 * v₀) * |qhat - p| := hmvt
        _ ≤ (1 - 2 * r_lo) / (2 * v₀) * (Δ / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left habs_qhat_sub
            (div_nonneg (by linarith [hr_lo_lt_half]) (by positivity))
        _ = ((1 - 2 * r_lo) * Δ / (2 * v₀)) / (n : ℝ) := by ring
    -- 2. Bound `|t₂| ≤ (1 / (12 * v₀)) / n`.
    have ht₂_bound : |t₂| ≤ (1 / (12 * v₀)) / (n : ℝ) := by
      have hrn0 := stirlingLogRemainder_nonneg hn_pos
      have hrn1 := stirlingLogRemainder_le hn_pos
      have hrk0 := stirlingLogRemainder_nonneg hk_pos
      have hrk1 := stirlingLogRemainder_le hk_pos
      have hrnk0 := stirlingLogRemainder_nonneg hnk_pos
      have hrnk1 := stirlingLogRemainder_le hnk_pos
      rw [abs_le]
      constructor
      · have hsum_k : 1 / (12 * (k : ℝ)) + 1 / (12 * ((n - k : ℕ) : ℝ)) =
            1 / (12 * (n : ℝ) * (qhat * (1 - qhat))) := by
          have hk_eq : (k : ℝ) = (n : ℝ) * qhat := by dsimp [qhat]; field_simp [hnR.ne']
          have hnk_eq : ((n - k : ℕ) : ℝ) = (n : ℝ) * (1 - qhat) := by
            rw [Nat.cast_sub hk]
            dsimp [qhat]
            field_simp [hnR.ne']
          rw [hk_eq, hnk_eq]
          field_simp [hnR.ne', hqhat_pos.ne', h1qhat_pos.ne']
          ring
        have hle_v₀ : 1 / (12 * (n : ℝ) * (qhat * (1 - qhat))) ≤ (1 / (12 * v₀)) / (n : ℝ) := by
          have hrew : (1 / (12 * v₀)) / (n : ℝ) = 1 / (12 * (n : ℝ) * v₀) := by
            field_simp [hnR.ne', hv₀_pos.ne']
          rw [hrew]
          exact div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left hqv_ge (by positivity))
        dsimp [t₂]
        linarith
      · have hle_v₀ : 1 / (12 * (n : ℝ)) ≤ (1 / (12 * v₀)) / (n : ℝ) := by
          have hrew : (1 / (12 * v₀)) / (n : ℝ) = (1 / v₀) * (1 / (12 * (n : ℝ))) := by
            field_simp [hnR.ne', hv₀_pos.ne']
          rw [hrew]
          have h1v₀ : 1 ≤ 1 / v₀ := (one_le_div hv₀_pos).mpr (by linarith [hv₀_lt_quarter])
          exact le_mul_of_one_le_left (by positivity) h1v₀
        dsimp [t₂]
        linarith
    -- 3. Bound `|t₃| ≤ ((1 - 2 * r_lo) * Δ^3 / (6 * N * v₀^2)) / n`.
    have ht₃_bound : |t₃| ≤ ((1 - 2 * r_lo) * Δ ^ 3 / (6 * (N : ℝ) * v₀ ^ 2)) / (n : ℝ) := by
      have hu_sub : uIcc p qhat ⊆ Icc r_lo r_hi :=
        Icc_subset_Icc (le_inf hp_in_r.1 hqhat_in_r.1) (sup_le hp_in_r.2 hqhat_in_r.2)
      let g₁ : ℝ → ℝ := fun r => Real.log (r / p) - Real.log ((1 - r) / (1 - p))
      let g₂ : ℝ → ℝ := fun r => 1 / (r * (1 - r))
      let g₃ : ℝ → ℝ := fun r => -(1 - 2 * r) / (r * (1 - r)) ^ 2
      have hg_d1 : ∀ r ∈ uIcc p qhat, HasDerivAt relEnt (g₁ r) r := by
        intro r hr
        have hr_in := hu_sub hr
        have hr_pos : 0 < r := hr_lo_pos.trans_le hr_in.1
        have h1r_pos : 0 < 1 - r := by linarith [hr_in.2, hr_hi_lt]
        have hd_a : HasDerivAt (fun x : ℝ => x * Real.log (x / p))
            (Real.log (r / p) + 1) r := by
          have hd_div : HasDerivAt (fun x : ℝ => x / p) (1 / p) r := by
            simpa using (hasDerivAt_id r).div_const p
          refine ((hasDerivAt_id r).mul (hd_div.log (div_pos hr_pos hp_pos).ne')).congr_deriv ?_
          dsimp only [id_eq]
          field_simp [hr_pos.ne', hp_pos.ne']
        have hd_b : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((1 - x) / (1 - p)))
            (-Real.log ((1 - r) / (1 - p)) - 1) r := by
          have hd_1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
            simpa using (hasDerivAt_id r).const_sub 1
          have hd_div : HasDerivAt (fun x : ℝ => (1 - x) / (1 - p)) (-1 / (1 - p)) r := by
            simpa [neg_div] using hd_1x.div_const (1 - p)
          refine (hd_1x.mul (hd_div.log (div_pos h1r_pos h1p_pos).ne')).congr_deriv ?_
          field_simp [h1r_pos.ne', h1p_pos.ne']
          ring
        refine (hd_a.add hd_b).congr_deriv ?_
        dsimp [g₁]
        ring
      have hg_d2 : ∀ r ∈ uIcc p qhat, HasDerivAt g₁ (g₂ r) r := by
        intro r hr
        have hr_in := hu_sub hr
        have hr_pos : 0 < r := hr_lo_pos.trans_le hr_in.1
        have h1r_pos : 0 < 1 - r := by linarith [hr_in.2, hr_hi_lt]
        have hd_a : HasDerivAt (fun x : ℝ => Real.log (x / p)) (1 / r) r := by
          have hd_div : HasDerivAt (fun x : ℝ => x / p) (1 / p) r := by
            simpa using (hasDerivAt_id r).div_const p
          refine (hd_div.log (div_pos hr_pos hp_pos).ne').congr_deriv ?_
          field_simp [hr_pos.ne', hp_pos.ne']
        have hd_b : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 - p))) (-1 / (1 - r)) r := by
          have hd_div : HasDerivAt (fun x : ℝ => (1 - x) / (1 - p)) (-1 / (1 - p)) r := by
            simpa [neg_div] using ((hasDerivAt_id r).const_sub 1).div_const (1 - p)
          refine (hd_div.log (div_pos h1r_pos h1p_pos).ne').congr_deriv ?_
          field_simp [h1r_pos.ne', h1p_pos.ne']
        refine (hd_a.sub hd_b).congr_deriv ?_
        dsimp [g₂]
        field_simp [hr_pos.ne', h1r_pos.ne']
        ring
      have hg_d3 : ∀ r ∈ uIcc p qhat, HasDerivAt g₂ (g₃ r) r := by
        intro r hr
        have hr_in := hu_sub hr
        have hr_v : 0 < r * (1 - r) := hv₀_pos.trans_le (mul_one_sub_ge_on_sub_half hr_hi_lt.le hr_in)
        refine ((hasDerivAt_const r (1 : ℝ)).div (hasDerivAt_mul_one_sub r) hr_v.ne').congr_deriv ?_
        dsimp [g₃]
        ring
      have hg_M : ∀ r ∈ uIcc p qhat, |g₃ r| ≤ (1 - 2 * r_lo) / v₀ ^ 2 := by
        intro r hr
        have hr_in := hu_sub hr
        have h12r_pos : 0 < 1 - 2 * r := by linarith [hr_in.2, hr_hi_lt]
        have hrv_ge : v₀ ≤ r * (1 - r) := mul_one_sub_ge_on_sub_half hr_hi_lt.le hr_in
        dsimp [g₃]
        rw [abs_div, abs_of_neg (by linarith), neg_neg, abs_of_nonneg (sq_nonneg _)]
        calc
          (1 - 2 * r) / (r * (1 - r)) ^ 2 ≤ (1 - 2 * r_lo) / (r * (1 - r)) ^ 2 :=
            div_le_div_of_nonneg_right (by linarith [hr_in.1]) (sq_nonneg _)
          _ ≤ (1 - 2 * r_lo) / v₀ ^ 2 :=
            div_le_div_of_nonneg_left (by linarith [hr_lo_lt_half]) (sq_pos_of_pos hv₀_pos)
              (pow_le_pow_left₀ hv₀_pos.le hrv_ge 2)
      have htay := abs_second_order_remainder_le p qhat ((1 - 2 * r_lo) / v₀ ^ 2)
        hg_d1 hg_d2 hg_d3 hg_M
      have hg0 : relEnt p = 0 := by simp [relEnt, div_self hp_pos.ne', div_self h1p_pos.ne']
      have hg10 : g₁ p = 0 := by simp [g₁, div_self hp_pos.ne', div_self h1p_pos.ne']
      have hg20 : g₂ p = 1 / v := rfl
      rw [hg0, hg10, hg20, mul_zero, sub_zero, sub_zero] at htay
      have ht₃_id : t₃ = -(n : ℝ) * (relEnt qhat - (qhat - p) ^ 2 / 2 * (1 / v)) := by
        dsimp [t₃]
        rw [hqhat_sub]
        field_simp [hnR.ne', hv_pos.ne']
        ring
      rw [ht₃_id, abs_mul, abs_of_neg (by linarith), neg_neg]
      have hmul := mul_le_mul_of_nonneg_left htay hnR.le
      refine hmul.trans ?_
      have hpow_le : |qhat - p| ^ 3 ≤ (Δ / (n : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_qhat_sub 3
      calc
        (n : ℝ) * (((1 - 2 * r_lo) / v₀ ^ 2) * |qhat - p| ^ 3 / 6) ≤
            (n : ℝ) * (((1 - 2 * r_lo) / v₀ ^ 2) * (Δ / (n : ℝ)) ^ 3 / 6) := by
          apply mul_le_mul_of_nonneg_left _ hnR.le
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le
              (div_nonneg (by linarith [hr_lo_lt_half]) (sq_nonneg v₀)))
            (by norm_num)
        _ = ((1 - 2 * r_lo) * Δ ^ 3 / (6 * (n : ℝ) * v₀ ^ 2)) / (n : ℝ) := by
          field_simp [hnR.ne', hv₀_pos.ne']
        _ ≤ ((1 - 2 * r_lo) * Δ ^ 3 / (6 * (N : ℝ) * v₀ ^ 2)) / (n : ℝ) := by
          apply div_le_div_of_nonneg_right _ hnR.le
          exact div_le_div_of_nonneg_left
            (mul_nonneg (by linarith [hr_lo_lt_half]) (pow_nonneg hΔ_pos.le 3))
            (by positivity)
            (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg v₀))
    -- Combine `|t₁| + |t₂| + |t₃|`.
    calc
      |ζ| = |t₁ + t₂ + t₃| := rfl
      _ ≤ |t₁ + t₂| + |t₃| := abs_add_le _ _
      _ ≤ (|t₁| + |t₂|) + |t₃| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ ((1 - 2 * r_lo) * Δ / (2 * v₀)) / (n : ℝ) +
            (1 / (12 * v₀)) / (n : ℝ) +
            ((1 - 2 * r_lo) * Δ ^ 3 / (6 * (N : ℝ) * v₀ ^ 2)) / (n : ℝ) :=
        add_le_add (add_le_add ht₁_bound ht₂_bound) ht₃_bound
      _ = ((1 - 2 * r_lo) * Δ / (2 * v₀) + 1 / (12 * v₀) +
            (1 - 2 * r_lo) * Δ ^ 3 / (6 * (N : ℝ) * v₀ ^ 2)) / (n : ℝ) := by ring

/-- Exact identity for `log f'(u)` from the Stirling Gaussian tilt (`main.tex`, eq. 4326). -/
theorem log_deriv_gaussianPhase_eq
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {p s u ζ : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hs : 0 ≤ s)
    (htilt : Real.sqrt (n : ℝ) * bernoulliSumMass p n k =
      (gaussianPDFReal 0 1 0 / Real.sqrt (p * (1 - p))) *
        Real.exp (-((k : ℝ) - (n : ℝ) * p) ^ 2 / (2 * (n : ℝ) * (p * (1 - p))) + ζ)) :
    let v := p * (1 - p)
    let δ := (k : ℝ) - (n : ℝ) * p
    let h_sc := Real.sqrt ((n : ℝ) * (v + s))
    Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u) =
      -(1 / 2 : ℝ) * Real.log (1 + s / v) +
        δ ^ 2 / (2 * (n : ℝ) * v) -
        (δ + u) ^ 2 / (2 * (n : ℝ) * (v + s)) - ζ := by
  dsimp only
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  set v : ℝ := p * (1 - p)
  have hv_pos : 0 < v := mul_one_sub_pos_of_mem_Ioo hp
  have hw_pos : 0 < v + s := by positivity
  set δ : ℝ := (k : ℝ) - (n : ℝ) * p
  set h_sc : ℝ := Real.sqrt ((n : ℝ) * (v + s))
  have hh_pos : 0 < h_sc := Real.sqrt_pos.mpr (mul_pos hnR hw_pos)
  have hπ_pos : 0 < bernoulliSumMass p n k := by
    unfold bernoulliSumMass
    have hc : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hp0 : 0 < p := hp.1
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    positivity
  rw [deriv_gaussianPhase]
  have hpdf_eq : gaussianPDFReal 0 1 ((δ + u) / h_sc) =
      gaussianPDFReal 0 1 0 * Real.exp (-((δ + u) ^ 2 / (2 * (n : ℝ) * (v + s)))) := by
    have hsq : h_sc ^ 2 = (n : ℝ) * (v + s) := Real.sq_sqrt (mul_pos hnR hw_pos).le
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero, zero_pow two_ne_zero, neg_zero, zero_div,
      Real.exp_zero]
    congr 1
    congr 1
    rw [div_pow, hsq]
    field_simp [hnR.ne', hw_pos.ne']
  have hden_eq : bernoulliSumMass p n k * h_sc =
      gaussianPDFReal 0 1 0 * Real.sqrt (1 + s / v) *
        Real.exp (-δ ^ 2 / (2 * (n : ℝ) * v) + ζ) := by
    have hh_split : h_sc = Real.sqrt (n : ℝ) * Real.sqrt (v + s) := Real.sqrt_mul hnR.le _
    have hratio : (v + s) / v = 1 + s / v := by field_simp [hv_pos.ne']
    calc
      bernoulliSumMass p n k * h_sc =
          (Real.sqrt (n : ℝ) * bernoulliSumMass p n k) * Real.sqrt (v + s) := by
        rw [hh_split]; ring
      _ = (gaussianPDFReal 0 1 0 / Real.sqrt v) *
            Real.exp (-δ ^ 2 / (2 * (n : ℝ) * v) + ζ) * Real.sqrt (v + s) := by
        rw [htilt]
      _ = gaussianPDFReal 0 1 0 * (Real.sqrt (v + s) / Real.sqrt v) *
            Real.exp (-δ ^ 2 / (2 * (n : ℝ) * v) + ζ) := by ring
      _ = gaussianPDFReal 0 1 0 * Real.sqrt (1 + s / v) *
            Real.exp (-δ ^ 2 / (2 * (n : ℝ) * v) + ζ) := by
        rw [← Real.sqrt_div hw_pos.le, hratio]
  have hφ0_pos := gaussianPDFReal_pos 0 1 0 (by norm_num)
  have h1sv_pos : 0 < 1 + s / v := by positivity
  rw [hpdf_eq, hden_eq,
    Real.log_div (mul_pos hφ0_pos (Real.exp_pos _)).ne'
      (mul_pos (mul_pos hφ0_pos (Real.sqrt_pos.mpr h1sv_pos)) (Real.exp_pos _)).ne',
    Real.log_mul hφ0_pos.ne' (Real.exp_pos _).ne',
    Real.log_mul (mul_pos hφ0_pos (Real.sqrt_pos.mpr h1sv_pos)).ne' (Real.exp_pos _).ne',
    Real.log_mul hφ0_pos.ne' (Real.sqrt_pos.mpr h1sv_pos).ne',
    Real.log_exp, Real.log_exp, Real.log_sqrt h1sv_pos.le]
  ring

/-- **Uniform phase-derivative log bound `|log f'(u)| ≤ B / n` and slope bounds
`1 - B / N ≤ f'(u) ≤ (1 - B / N)⁻¹` (`main.tex`, lines 4305–4306 and 4322–4327).** -/
theorem abs_log_deriv_gaussianPhase_le
    {N n k : ℕ} (hN_pos : 0 < N) (hn : N ≤ n) (hk : k ≤ n)
    {p s u v_lo Δ U Z B ζ : ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1) (hv_lo_pos : 0 < v_lo) (hv_ge : v_lo ≤ p * (1 - p))
    (hs_nn : 0 ≤ s) (hlam_hi : (n : ℝ) * s ≤ U)
    (hΔ_nn : 0 ≤ Δ) (hδ : |(k : ℝ) - (n : ℝ) * p| ≤ Δ)
    (hu : |u| ≤ 1 / 2)
    (hZ_nn : 0 ≤ Z) (hζ : |ζ| ≤ Z / (n : ℝ))
    (htilt : Real.sqrt (n : ℝ) * bernoulliSumMass p n k =
      (gaussianPDFReal 0 1 0 / Real.sqrt (p * (1 - p))) *
        Real.exp (-((k : ℝ) - (n : ℝ) * p) ^ 2 / (2 * (n : ℝ) * (p * (1 - p))) + ζ))
    (hB : U / (2 * v_lo) + Δ ^ 2 * U / (2 * (N : ℝ) * v_lo ^ 2) +
      (Δ + 1 / 4) / (2 * v_lo) + Z ≤ B) :
    let v := p * (1 - p)
    let δ := (k : ℝ) - (n : ℝ) * p
    let h_sc := Real.sqrt ((n : ℝ) * (v + s))
    |Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u)| ≤ B / (n : ℝ) ∧
      (B < (N : ℝ) →
        1 - B / (N : ℝ) ≤ deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u ∧
          deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u ≤ (1 - B / (N : ℝ))⁻¹) := by
  dsimp only
  have hN_R : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_R : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  set v : ℝ := p * (1 - p)
  have hv_pos : 0 < v := hv_lo_pos.trans_le hv_ge
  have hw_pos : 0 < v + s := by positivity
  set δ : ℝ := (k : ℝ) - (n : ℝ) * p
  set h_sc : ℝ := Real.sqrt ((n : ℝ) * (v + s))
  have hU_nn : 0 ≤ U := (mul_nonneg hnR.le hs_nn).trans hlam_hi
  have hlog_id :
      Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u) =
        -(1 / 2 : ℝ) * Real.log (1 + s / v) +
          (δ ^ 2 / (2 * (n : ℝ) * v) -
            (δ + u) ^ 2 / (2 * (n : ℝ) * (v + s))) - ζ := by
    have h0 := log_deriv_gaussianPhase_eq hn_pos hk (u := u) hp hs_nn htilt
    dsimp only at h0
    change Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u) =
      -(1 / 2 : ℝ) * Real.log (1 + s / v) +
        δ ^ 2 / (2 * (n : ℝ) * v) -
        (δ + u) ^ 2 / (2 * (n : ℝ) * (v + s)) - ζ at h0
    rw [h0]
    ring
  -- Split `δ^2 / (2 n v) - (δ + u)^2 / (2 n (v + s))` into variance-shift and phase-shift pieces.
  have hquad_split :
      δ ^ 2 / (2 * (n : ℝ) * v) - (δ + u) ^ 2 / (2 * (n : ℝ) * (v + s)) =
        δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s)) -
          (2 * δ * u + u ^ 2) / (2 * (n : ℝ) * (v + s)) := by
    field_simp [hnR.ne', hv_pos.ne', hw_pos.ne']
    ring
  -- Piece 1: `|-(1/2) log(1 + s/v)| ≤ (U / (2 * v_lo)) / n`.
  have hp1 : |-(1 / 2 : ℝ) * Real.log (1 + s / v)| ≤ (U / (2 * v_lo)) / (n : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (1 + s / v) :=
      Real.log_nonneg (by have : 0 ≤ s / v := div_nonneg hs_nn hv_pos.le; linarith)
    have hlog_le : Real.log (1 + s / v) ≤ s / v := by
      rw [Real.log_le_iff_le_exp (by positivity)]
      linarith [Real.add_one_le_exp (s / v)]
    have hsv_le : s / v ≤ (U / v_lo) / (n : ℝ) := by
      have hs_le : s ≤ U / (n : ℝ) := (le_div_iff₀ hnR).mpr (by linarith)
      calc
        s / v ≤ (U / (n : ℝ)) / v := div_le_div_of_nonneg_right hs_le hv_pos.le
        _ ≤ (U / (n : ℝ)) / v_lo := div_le_div_of_nonneg_left (by positivity) hv_lo_pos hv_ge
        _ = (U / v_lo) / (n : ℝ) := by ring
    rw [abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg, abs_of_nonneg hlog_nn]
    calc
      (1 / 2 : ℝ) * Real.log (1 + s / v) ≤ (1 / 2 : ℝ) * ((U / v_lo) / (n : ℝ)) :=
        mul_le_mul_of_nonneg_left (hlog_le.trans hsv_le) (by norm_num)
      _ = (U / (2 * v_lo)) / (n : ℝ) := by ring
  -- Piece 2: `|δ^2 * (n s) / (2 n^2 v (v + s))| ≤ (Δ^2 * U / (2 * N * v_lo^2)) / n`.
  have hp2 : |δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s))| ≤
      (Δ ^ 2 * U / (2 * (N : ℝ) * v_lo ^ 2)) / (n : ℝ) := by
    have hδ_sq : δ ^ 2 ≤ Δ ^ 2 := by
      rw [← sq_abs δ]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
    have hnn : 0 ≤ δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s)) := by positivity
    rw [abs_of_nonneg hnn]
    have hnum_le : δ ^ 2 * ((n : ℝ) * s) ≤ Δ ^ 2 * U :=
      mul_le_mul hδ_sq hlam_hi (mul_nonneg hnR.le hs_nn) (sq_nonneg Δ)
    have hden_ge : 2 * (N : ℝ) * (n : ℝ) * v_lo ^ 2 ≤ 2 * (n : ℝ) ^ 2 * v * (v + s) := by
      have hv_w : v_lo ^ 2 ≤ v * (v + s) := by
        rw [sq]
        exact mul_le_mul hv_ge (hv_ge.trans (by linarith)) hv_lo_pos.le hv_pos.le
      have hn_N : 2 * (N : ℝ) * (n : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by nlinarith
      rw [mul_assoc (2 * (n : ℝ) ^ 2) v (v + s)]
      exact mul_le_mul hn_N hv_w (sq_nonneg v_lo) (by positivity)
    calc
      δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s)) ≤
          (Δ ^ 2 * U) / (2 * (n : ℝ) ^ 2 * v * (v + s)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (Δ ^ 2 * U) / (2 * (N : ℝ) * (n : ℝ) * v_lo ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = (Δ ^ 2 * U / (2 * (N : ℝ) * v_lo ^ 2)) / (n : ℝ) := by ring
  -- Piece 3: `|-(2 δ u + u^2) / (2 n (v + s))| ≤ ((Δ + 1/4) / (2 * v_lo)) / n`.
  have hp3 : |-(2 * δ * u + u ^ 2) / (2 * (n : ℝ) * (v + s))| ≤
      ((Δ + 1 / 4) / (2 * v_lo)) / (n : ℝ) := by
    have hden_pos : 0 < 2 * (n : ℝ) * (v + s) := by positivity
    rw [neg_div, abs_neg, abs_div, abs_of_pos hden_pos]
    have hu_sq : u ^ 2 ≤ 1 / 4 := by
      have h := pow_le_pow_left₀ (abs_nonneg u) hu 2
      rw [sq_abs] at h
      linarith
    have hnum_le : |2 * δ * u + u ^ 2| ≤ Δ + 1 / 4 := by
      have h1 : |2 * δ * u + u ^ 2| ≤ |2 * δ * u| + |u ^ 2| := abs_add_le _ _
      have h2 : |2 * δ * u| ≤ Δ := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos]
        have hm := mul_le_mul hδ hu (abs_nonneg u) hΔ_nn
        linarith
      rw [abs_of_nonneg (sq_nonneg u)] at h1
      linarith
    calc
      |2 * δ * u + u ^ 2| / (2 * (n : ℝ) * (v + s)) ≤
          (Δ + 1 / 4) / (2 * (n : ℝ) * (v + s)) :=
        div_le_div_of_nonneg_right hnum_le (by positivity)
      _ ≤ (Δ + 1 / 4) / (2 * (n : ℝ) * v_lo) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (hv_ge.trans (by linarith)) (by positivity))
      _ = ((Δ + 1 / 4) / (2 * v_lo)) / (n : ℝ) := by ring
  have habs_log :
      |Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u)| ≤ B / (n : ℝ) := by
    rw [hlog_id, hquad_split]
    have hsplit4 :
        -(1 / 2 : ℝ) * Real.log (1 + s / v) +
            (δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s)) -
              (2 * δ * u + u ^ 2) / (2 * (n : ℝ) * (v + s))) - ζ =
          (-(1 / 2 : ℝ) * Real.log (1 + s / v) +
            δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s))) +
            (-(2 * δ * u + u ^ 2) / (2 * (n : ℝ) * (v + s)) + (-ζ)) := by ring
    rw [hsplit4]
    have htri :
        |(-(1 / 2 : ℝ) * Real.log (1 + s / v) +
            δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s))) +
            (-(2 * δ * u + u ^ 2) / (2 * (n : ℝ) * (v + s)) + (-ζ))| ≤
          |-(1 / 2 : ℝ) * Real.log (1 + s / v)| +
            |δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s))| +
            |-(2 * δ * u + u ^ 2) / (2 * (n : ℝ) * (v + s))| + |ζ| := by
      have a1 := abs_add_le
        (-(1 / 2 : ℝ) * Real.log (1 + s / v) +
          δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s)))
        (-(2 * δ * u + u ^ 2) / (2 * (n : ℝ) * (v + s)) + (-ζ))
      have a2 := abs_add_le (-(1 / 2 : ℝ) * Real.log (1 + s / v))
        (δ ^ 2 * ((n : ℝ) * s) / (2 * (n : ℝ) ^ 2 * v * (v + s)))
      have a3 := abs_add_le (-(2 * δ * u + u ^ 2) / (2 * (n : ℝ) * (v + s))) (-ζ)
      rw [abs_neg] at a3
      linarith
    refine htri.trans ?_
    have hsum_le :
        (U / (2 * v_lo)) / (n : ℝ) +
          (Δ ^ 2 * U / (2 * (N : ℝ) * v_lo ^ 2)) / (n : ℝ) +
          ((Δ + 1 / 4) / (2 * v_lo)) / (n : ℝ) + Z / (n : ℝ) ≤ B / (n : ℝ) := by
      rw [← add_div, ← add_div, ← add_div]
      exact div_le_div_of_nonneg_right hB hnR.le
    linarith
  refine ⟨habs_log, fun hBN => ?_⟩
  have hB_nn : 0 ≤ B := by
    refine le_trans ?_ hB
    positivity
  have hBN_div : B / (n : ℝ) ≤ B / (N : ℝ) :=
    div_le_div_of_nonneg_left hB_nn hN_R hn_ge_R
  have hlog_BN : |Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u)| ≤ B / (N : ℝ) :=
    habs_log.trans hBN_div
  obtain ⟨hlog_lo, hlog_hi⟩ := abs_le.mp hlog_BN
  have hf'_pos : 0 < deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u := by
    apply deriv_gaussianPhase_pos _ _ _ _ (Real.sqrt_pos.mpr (mul_pos hnR hw_pos))
    unfold bernoulliSumMass
    have hc : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    have hp0 : 0 < p := hp.1
    have h1p : 0 < 1 - p := sub_pos.mpr hp.2
    positivity
  have h1BN_pos : 0 < 1 - B / (N : ℝ) := by
    rw [sub_pos, div_lt_one hN_R]
    exact hBN
  constructor
  · calc
      1 - B / (N : ℝ) ≤ 1 + Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u) := by
        linarith
      _ ≤ Real.exp (Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u)) := by
        linarith [Real.add_one_le_exp (Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u))]
      _ = deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u := Real.exp_log hf'_pos
  · have hinv_ge : 1 - B / (N : ℝ) ≤ (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u)⁻¹ := by
      calc
        1 - B / (N : ℝ) ≤
            1 - Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u) := by linarith
        _ ≤ Real.exp (-Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u)) := by
          linarith [Real.add_one_le_exp (-Real.log (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u))]
        _ = (deriv (gaussianPhase δ h_sc (bernoulliSumMass p n k)) u)⁻¹ := by
          rw [Real.exp_neg, Real.exp_log hf'_pos]
    exact (le_inv_comm₀ h1BN_pos hf'_pos).mp hinv_ge

/-- **Lower bound `b_k ≥ m` (`main.tex`, eq. 4328–4329):**
from the Stirling Gaussian tilt and `39886 / 100000 < φ(0)` (`certConstPhi0_lower`),
`√n * π_k ≥ (39886 / 100000 / sq_v_hi) * (1 - (Δ^2 / (2 * v_lo) + Z) / N)`. -/
theorem sqrt_mul_bernoulliSumMass_ge_tail_m
    {N n k : ℕ} (hN_pos : 0 < N) (hn : N ≤ n)
    {p v_lo sq_v_hi Δ Z ζ : ℝ}
    (_hp : p ∈ Ioo (0 : ℝ) 1) (hv_lo_pos : 0 < v_lo) (hv_lo : v_lo ≤ p * (1 - p))
    (hsq_v_hi_pos : 0 < sq_v_hi) (hsq_v_hi : Real.sqrt (p * (1 - p)) ≤ sq_v_hi)
    (hδ : |(k : ℝ) - (n : ℝ) * p| ≤ Δ) (hZ_nn : 0 ≤ Z) (hζ : |ζ| ≤ Z / (n : ℝ))
    (hbr_nn : 0 ≤ 1 - (Δ ^ 2 / (2 * v_lo) + Z) / (N : ℝ))
    (htilt : Real.sqrt (n : ℝ) * bernoulliSumMass p n k =
      (gaussianPDFReal 0 1 0 / Real.sqrt (p * (1 - p))) *
        Real.exp (-((k : ℝ) - (n : ℝ) * p) ^ 2 / (2 * (n : ℝ) * (p * (1 - p))) + ζ)) :
    ((39886 / 100000 : ℝ) / sq_v_hi) * (1 - (Δ ^ 2 / (2 * v_lo) + Z) / (N : ℝ)) ≤
      Real.sqrt (n : ℝ) * bernoulliSumMass p n k := by
  have hN_R : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_R : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  set v : ℝ := p * (1 - p)
  have hv_pos : 0 < v := hv_lo_pos.trans_le hv_lo
  set δ : ℝ := (k : ℝ) - (n : ℝ) * p
  have hδ_sq : δ ^ 2 ≤ Δ ^ 2 := by
    rw [← sq_abs δ]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
  have hexp_arg_ge :
      -((Δ ^ 2 / (2 * v_lo) + Z) / (N : ℝ)) ≤ -δ ^ 2 / (2 * (n : ℝ) * v) + ζ := by
    have h1 : δ ^ 2 / (2 * (n : ℝ) * v) ≤ (Δ ^ 2 / (2 * v_lo)) / (n : ℝ) := by
      calc
        δ ^ 2 / (2 * (n : ℝ) * v) ≤ Δ ^ 2 / (2 * (n : ℝ) * v) :=
          div_le_div_of_nonneg_right hδ_sq (by positivity)
        _ ≤ Δ ^ 2 / (2 * (n : ℝ) * v_lo) :=
          div_le_div_of_nonneg_left (sq_nonneg Δ) (by positivity) (by nlinarith)
        _ = (Δ ^ 2 / (2 * v_lo)) / (n : ℝ) := by ring
    have h2 : -(Z / (n : ℝ)) ≤ ζ := (abs_le.mp hζ).1
    have hsum_n :
        (Δ ^ 2 / (2 * v_lo) + Z) / (n : ℝ) ≤ (Δ ^ 2 / (2 * v_lo) + Z) / (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hN_R hn_ge_R
    have hsplit : (Δ ^ 2 / (2 * v_lo) + Z) / (n : ℝ) =
        (Δ ^ 2 / (2 * v_lo)) / (n : ℝ) + Z / (n : ℝ) := add_div _ _ _
    have hneg_div : -δ ^ 2 / (2 * (n : ℝ) * v) = -(δ ^ 2 / (2 * (n : ℝ) * v)) := neg_div _ _
    linarith
  have hexp_ge :
      1 - (Δ ^ 2 / (2 * v_lo) + Z) / (N : ℝ) ≤
        Real.exp (-δ ^ 2 / (2 * (n : ℝ) * v) + ζ) := by
    have h1 := Real.add_one_le_exp (-δ ^ 2 / (2 * (n : ℝ) * v) + ζ)
    linarith
  have hpref_ge : (39886 / 100000 : ℝ) / sq_v_hi ≤ gaussianPDFReal 0 1 0 / Real.sqrt v := by
    calc
      (39886 / 100000 : ℝ) / sq_v_hi ≤ gaussianPDFReal 0 1 0 / sq_v_hi :=
        div_le_div_of_nonneg_right certConstPhi0_lower.le hsq_v_hi_pos.le
      _ ≤ gaussianPDFReal 0 1 0 / Real.sqrt v :=
        div_le_div_of_nonneg_left (gaussianPDFReal_pos 0 1 0 (by norm_num)).le
          (Real.sqrt_pos.mpr hv_pos) hsq_v_hi
  rw [htilt]
  exact mul_le_mul hpref_ge hexp_ge hbr_nn
    (div_nonneg (gaussianPDFReal_pos 0 1 0 (by norm_num)).le (Real.sqrt_nonneg v))

/-- **Step-ratio bound `π_j ≤ R₀ * π_k` for all `k < j ≤ n` (`main.tex`, eq. 4330,
lines 4330–4334):**
the first step obeys `π_{k+1} ≤ R₀ * π_k`, while all subsequent steps `i ≥ k + 1` satisfy
`π_{i+1} ≤ π_i` because `h + Δ < 2`. -/
theorem bernoulliSumMass_le_tail_R0
    {N n k : ℕ} (hN_pos : 0 < N) (hn : N ≤ n)
    {l h p Δ : ℝ}
    (hl_pos : 0 < l) (hh_half : h ≤ 1 / 2) (hp_mem : p ∈ Icc l h)
    (hΔ_ge_one : 1 ≤ Δ) (hhΔ_lt_two : h + Δ < 2)
    (hden_pos : 0 < 1 - (Δ - 1) / ((N : ℝ) * l))
    (hδ : |(k : ℝ) - (n : ℝ) * p| ≤ Δ) :
    let v_lo := l * (1 - l)
    let R₀ := 1 + max 0 (h + Δ - 1) / ((N : ℝ) * v_lo * (1 - (Δ - 1) / ((N : ℝ) * l)))
    ∀ j : ℕ, k < j → j ≤ n → bernoulliSumMass p n j ≤ R₀ * bernoulliSumMass p n k := by
  dsimp only
  have hN_R : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_R : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hp_pos : 0 < p := hl_pos.trans_le hp_mem.1
  have h1p_pos : 0 < 1 - p := by linarith [hp_mem.2, hh_half]
  set v_lo : ℝ := l * (1 - l)
  have hv_lo_pos : 0 < v_lo := mul_pos hl_pos (by linarith [hp_mem.1, hp_mem.2, hh_half])
  have hv_ge : v_lo ≤ p * (1 - p) := mul_one_sub_ge_on_sub_half hh_half hp_mem
  set R₀ : ℝ := 1 + max 0 (h + Δ - 1) / ((N : ℝ) * v_lo * (1 - (Δ - 1) / ((N : ℝ) * l)))
  -- Exact single-step identity `((i + 1) * (1 - p)) * π_{i + 1} = ((n - i) * p) * π_i`.
  have hstep_id : ∀ i : ℕ, i < n →
      (((i + 1 : ℕ) : ℝ) * (1 - p)) * bernoulliSumMass p n (i + 1) =
        (((n - i : ℕ) : ℝ) * p) * bernoulliSumMass p n i := by
    intro i hi
    have hchoose : n.choose (i + 1) * (i + 1) = n.choose i * (n - i) :=
      Nat.choose_succ_right_eq n i
    have hchoose_R : (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) =
        (n.choose i : ℝ) * ((n - i : ℕ) : ℝ) := by exact_mod_cast hchoose
    have hsub : n - i = (n - (i + 1)) + 1 := by omega
    have hpow_1p : (1 - p) ^ (n - i) = (1 - p) ^ (n - (i + 1)) * (1 - p) := by
      rw [hsub, pow_succ]
    unfold bernoulliSumMass
    rw [pow_succ p i, hpow_1p]
    linear_combination p ^ i * (1 - p) ^ (n - (i + 1)) * p * (1 - p) * hchoose_R
  have hk_ge : (n : ℝ) * p - Δ ≤ (k : ℝ) := by linarith [(abs_le.mp hδ).1]
  -- First step `i = k`: `π_{k + 1} ≤ R₀ * π_k` when `k < n`.
  have hfirst : k < n → bernoulliSumMass p n (k + 1) ≤ R₀ * bernoulliSumMass p n k := by
    intro hkn
    have hk1_ge : (N : ℝ) * v_lo * (1 - (Δ - 1) / ((N : ℝ) * l)) ≤
        ((k + 1 : ℕ) : ℝ) * (1 - p) := by
      have hnp_ge : (N : ℝ) * l ≤ (n : ℝ) * p :=
        mul_le_mul hn_ge_R hp_mem.1 hl_pos.le hnR.le
      have hdiv_le : (Δ - 1) / ((n : ℝ) * p) ≤ (Δ - 1) / ((N : ℝ) * l) :=
        div_le_div_of_nonneg_left (by linarith) (mul_pos hN_R hl_pos) hnp_ge
      have hk1_np : (n : ℝ) * p * (1 - (Δ - 1) / ((N : ℝ) * l)) ≤ ((k + 1 : ℕ) : ℝ) := by
        calc
          (n : ℝ) * p * (1 - (Δ - 1) / ((N : ℝ) * l)) ≤
              (n : ℝ) * p * (1 - (Δ - 1) / ((n : ℝ) * p)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (n : ℝ) * p - (Δ - 1) := by
            field_simp [(mul_pos hnR hp_pos).ne']
          _ ≤ (k : ℝ) + 1 := by linarith
          _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
      calc
        (N : ℝ) * v_lo * (1 - (Δ - 1) / ((N : ℝ) * l)) ≤
            (n : ℝ) * (p * (1 - p)) * (1 - (Δ - 1) / ((N : ℝ) * l)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hn_ge_R hv_ge hv_lo_pos.le hnR.le) hden_pos.le
        _ = ((n : ℝ) * p * (1 - (Δ - 1) / ((N : ℝ) * l))) * (1 - p) := by ring
        _ ≤ ((k + 1 : ℕ) : ℝ) * (1 - p) := mul_le_mul_of_nonneg_right hk1_np h1p_pos.le
    have hk1_pos : 0 < ((k + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hnum_diff : ((n - k : ℕ) : ℝ) * p - ((k + 1 : ℕ) : ℝ) * (1 - p) ≤ max 0 (h + Δ - 1) := by
      have hid : ((n - k : ℕ) : ℝ) * p - ((k + 1 : ℕ) : ℝ) * (1 - p) =
          ((n : ℝ) * p - (k : ℝ)) + p - 1 := by
        rw [Nat.cast_sub hkn.le]
        push_cast
        ring
      have h1 : ((n : ℝ) * p - (k : ℝ)) + p - 1 ≤ h + Δ - 1 := by linarith [hp_mem.2]
      rw [hid]
      exact h1.trans (le_max_right 0 _)
    have hrat : ((n - k : ℕ) : ℝ) * p / (((k + 1 : ℕ) : ℝ) * (1 - p)) ≤ R₀ := by
      have hid : ((n - k : ℕ) : ℝ) * p / (((k + 1 : ℕ) : ℝ) * (1 - p)) =
          1 + (((n - k : ℕ) : ℝ) * p - ((k + 1 : ℕ) : ℝ) * (1 - p)) /
            (((k + 1 : ℕ) : ℝ) * (1 - p)) := by
        field_simp [hk1_pos.ne']
        ring
      rw [hid]
      dsimp [R₀]
      have hdiv :
          (((n - k : ℕ) : ℝ) * p - ((k + 1 : ℕ) : ℝ) * (1 - p)) /
              (((k + 1 : ℕ) : ℝ) * (1 - p)) ≤
            max 0 (h + Δ - 1) / ((N : ℝ) * v_lo * (1 - (Δ - 1) / ((N : ℝ) * l))) := by
        calc
          (((n - k : ℕ) : ℝ) * p - ((k + 1 : ℕ) : ℝ) * (1 - p)) /
              (((k + 1 : ℕ) : ℝ) * (1 - p)) ≤
              max 0 (h + Δ - 1) / (((k + 1 : ℕ) : ℝ) * (1 - p)) :=
            div_le_div_of_nonneg_right hnum_diff hk1_pos.le
          _ ≤ max 0 (h + Δ - 1) / ((N : ℝ) * v_lo * (1 - (Δ - 1) / ((N : ℝ) * l))) :=
            div_le_div_of_nonneg_left (le_max_left 0 _) (by positivity) hk1_ge
      linarith
    have hid_step := hstep_id k hkn
    have hπk_nn : 0 ≤ bernoulliSumMass p n k :=
      bernoulliSumMass_nonneg_of_mem_Icc ⟨hp_pos.le, by linarith⟩ n k
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hk1_pos).mp hrat) hπk_nn
    have hcancel : (((k + 1 : ℕ) : ℝ) * (1 - p)) * bernoulliSumMass p n (k + 1) ≤
        (((k + 1 : ℕ) : ℝ) * (1 - p)) * (R₀ * bernoulliSumMass p n k) := by
      rw [hid_step]
      linarith
    exact le_of_mul_le_mul_left hcancel hk1_pos
  -- Later steps `i ≥ k + 1`: `π_{i + 1} ≤ π_i` because `h + Δ < 2`.
  have hlater : ∀ i : ℕ, k + 1 ≤ i → i < n →
      bernoulliSumMass p n (i + 1) ≤ bernoulliSumMass p n i := by
    intro i hik hi_lt
    have hi_ge : (k : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hik
    have hcoef_le : ((n - i : ℕ) : ℝ) * p ≤ ((i + 1 : ℕ) : ℝ) * (1 - p) := by
      have hid : ((n - i : ℕ) : ℝ) * p - ((i + 1 : ℕ) : ℝ) * (1 - p) =
          ((n : ℝ) * p - (i : ℝ)) + p - 1 := by
        rw [Nat.cast_sub hi_lt.le]
        push_cast
        ring
      linarith [hp_mem.2, hhΔ_lt_two]
    have hi1_pos : 0 < ((i + 1 : ℕ) : ℝ) * (1 - p) := by positivity
    have hπi_nn : 0 ≤ bernoulliSumMass p n i :=
      bernoulliSumMass_nonneg_of_mem_Icc ⟨hp_pos.le, by linarith⟩ n i
    have hid_step := hstep_id i hi_lt
    have hmul : (((i + 1 : ℕ) : ℝ) * (1 - p)) * bernoulliSumMass p n (i + 1) ≤
        (((i + 1 : ℕ) : ℝ) * (1 - p)) * bernoulliSumMass p n i := by
      rw [hid_step]
      exact mul_le_mul_of_nonneg_right hcoef_le hπi_nn
    exact le_of_mul_le_mul_left hmul hi1_pos
  -- Induct from `k + 1` to `j`.
  intro j hkj hjn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = k + 1 + m := ⟨j - (k + 1), by omega⟩
  have hkn : k < n := by omega
  have hdec : ∀ m : ℕ, k + 1 + m ≤ n →
      bernoulliSumMass p n (k + 1 + m) ≤ bernoulliSumMass p n (k + 1) := by
    intro m
    induction m with
    | zero => intro _; exact le_rfl
    | succ m ih =>
      intro hm
      have hm0 : k + 1 + m < n := by omega
      exact (hlater (k + 1 + m) (by omega) hm0).trans (ih hm0.le)
  exact (hdec m hjn).trans (hfirst hkn)

/-- **Fixed-count variance comparison `(1 - Δ / (N l)) λ ≤ signCountVariance P n k ≤ (1 + Δ / (N l)) λ`
(`main.tex`, eq. 4331, lines 4331–4338)** on any actual `StandardizedLaw P`. -/
theorem signCountVariance_mem_tail_band
    (P : ProbabilityMeasure ℝ) (_hP : StandardizedLaw P)
    {N n k : ℕ} (hN_pos : 0 < N) (hn : N ≤ n) (hk : k ≤ n)
    {l Δ : ℝ} (hl_pos : 0 < l)
    (hp_lo : l ≤ (P (Set.Ioi 0) : ℝ)) (hp_half : (P (Set.Ioi 0) : ℝ) ≤ 1 / 2)
    (hΔ_nn : 0 ≤ Δ) (hδ : |(k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)| ≤ Δ) :
    let lam := (n : ℝ) * Mixture.signNoiseBudget P
    (1 - Δ / ((N : ℝ) * l)) * lam ≤ Mixture.signCountVariance P n k ∧
      Mixture.signCountVariance P n k ≤ (1 + Δ / ((N : ℝ) * l)) * lam := by
  dsimp only
  have hN_R : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_R : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Set.Ioi 0) : ℝ)
  set q : ℝ := 1 - p
  have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = q := by dsimp [q]; linarith
  have hq_ge_l : l ≤ q := by dsimp [q]; linarith
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun x => sq_nonneg x
  have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun x => sq_nonneg x
  set s : ℝ := Mixture.signNoiseBudget P
  have hs_eq : s = q * s₀ + p * s₁ := by
    dsimp [s]
    unfold Mixture.signNoiseBudget
    rw [hqc]
  have hdiff_abs : |s₁ - s₀| ≤ s / l := by
    rw [le_div_iff₀ hl_pos]
    have hsum : |s₁ - s₀| ≤ s₀ + s₁ := by
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    calc
      |s₁ - s₀| * l ≤ (s₀ + s₁) * l := mul_le_mul_of_nonneg_right hsum hl_pos.le
      _ = l * s₀ + l * s₁ := by ring
      _ ≤ q * s₀ + p * s₁ := add_le_add
          (mul_le_mul_of_nonneg_right hq_ge_l hs₀_nn)
          (mul_le_mul_of_nonneg_right hp_lo hs₁_nn)
      _ = s := hs_eq.symm
  set δ : ℝ := (k : ℝ) - (n : ℝ) * p
  set lam : ℝ := (n : ℝ) * s
  have hlam_nn : 0 ≤ lam := mul_nonneg hnR.le (Mixture.signNoiseBudget_nonneg P)
  have hprod_abs : |δ * (s₁ - s₀)| ≤ (Δ / ((N : ℝ) * l)) * lam := by
    rw [abs_mul]
    calc
      |δ| * |s₁ - s₀| ≤ Δ * (s / l) :=
        mul_le_mul hδ hdiff_abs (abs_nonneg _) hΔ_nn
      _ = (Δ / ((n : ℝ) * l)) * lam := by
        dsimp [lam]
        field_simp [hnR.ne', hl_pos.ne']
      _ ≤ (Δ / ((N : ℝ) * l)) * lam := by
        apply mul_le_mul_of_nonneg_right _ hlam_nn
        exact div_le_div_of_nonneg_left hΔ_nn (mul_pos hN_R hl_pos)
          (mul_le_mul_of_nonneg_right hn_ge_R hl_pos.le)
  have hid := Mixture.signCountVariance_eq_budget P n k hk
  change Mixture.signCountVariance P n k = lam + δ * (s₁ - s₀) at hid
  obtain ⟨hlo, hhi⟩ := abs_le.mp hprod_abs
  rw [hid]
  exact ⟨by linarith, by linarith⟩

/-- Concrete specialization to the 19 retained central rows (`l ≥ 199 / 500`, `Δ ≤ 1067 / 1000`,
`N = 1000`, `main.tex` lines 4336–4338), supplying the exact `1067 / 398000` band to
`centralTail_rhoB_mul_score_sub_le`. -/
theorem centralTail_variance_band_19_rows
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 1000 ≤ n) (hk : k ≤ n)
    {l Δ : ℝ} (hl : (199 / 500 : ℝ) ≤ l)
    (hp_lo : l ≤ (P (Set.Ioi 0) : ℝ)) (hp_half : (P (Set.Ioi 0) : ℝ) ≤ 1 / 2)
    (hΔ_nn : 0 ≤ Δ) (hΔ_hi : Δ ≤ 1067 / 1000)
    (hδ : |(k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)| ≤ Δ) :
    let lam := (n : ℝ) * Mixture.signNoiseBudget P
    (1 - 1067 / 398000 : ℝ) * lam ≤ Mixture.signCountVariance P n k ∧
      Mixture.signCountVariance P n k ≤ (1 + 1067 / 398000 : ℝ) * lam := by
  dsimp only
  have hl_pos : 0 < l := by linarith
  obtain ⟨hlo, hhi⟩ := signCountVariance_mem_tail_band P hP (by decide : 0 < 1000) hn hk
    hl_pos hp_lo hp_half hΔ_nn hδ
  have hlam_nn : 0 ≤ (n : ℝ) * Mixture.signNoiseBudget P :=
    mul_nonneg (Nat.cast_nonneg n) (Mixture.signNoiseBudget_nonneg P)
  have hfrac : Δ / ((1000 : ℝ) * l) ≤ 1067 / 398000 := by
    calc
      Δ / ((1000 : ℝ) * l) ≤ (1067 / 1000 : ℝ) / ((1000 : ℝ) * l) :=
        div_le_div_of_nonneg_right hΔ_hi (by positivity)
      _ ≤ (1067 / 1000 : ℝ) / ((1000 : ℝ) * (199 / 500 : ℝ)) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      _ = 1067 / 398000 := by norm_num
  have hm1 := mul_le_mul_of_nonneg_right (by linarith : 1 - (1067 / 398000 : ℝ) ≤ 1 - Δ / ((1000 : ℝ) * l)) hlam_nn
  have hm2 := mul_le_mul_of_nonneg_right (by linarith : 1 + Δ / ((1000 : ℝ) * l) ≤ 1 + (1067 / 398000 : ℝ)) hlam_nn
  exact ⟨hm1.trans hlo, hhi.trans hm2⟩

/-- **Equation `dc:tail-repair` (`Ratio repair`, `main.tex` lines 4340–4356):**
for every actual `StandardizedLaw P` with `n ≥ N`, `p ∈ [l, h] ⊆ (0, 1/2]`, `n s ≤ U`,
`|k - n p| ≤ Δ`, inward support `U₀ ≤ a₀`, `-a₁ ≤ U₁` (`a₀ + a₁ ≤ d_star`), `J ≥ 0`,
and `2 / 5 ≤ positiveCdfScore P n (signPhaseThreshold P n k u)`,
`centralTailRepair P n k u ≤ κ * (n * signNoiseBudget P) / n`. -/
theorem tail_ratio_repair_le
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {N n k : ℕ} (hN_pos : 0 < N) (hn : N ≤ n)
    {l h a₀ a₁ d_star Δ U u sq_v_lo sq_w_hi : ℝ}
    (hl_pos : 0 < l) (hh_half : h ≤ 1 / 2)
    (hp_mem : (P (Set.Ioi 0) : ℝ) ∈ Icc l h)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hinward : a₀ + a₁ ≤ d_star)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hΔ_nn : 0 ≤ Δ) (hδ : |(k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)| ≤ Δ)
    (hlam_hi : (n : ℝ) * Mixture.signNoiseBudget P ≤ U)
    (hsq_v_lo_pos : 0 < sq_v_lo) (hsq_v_lo : sq_v_lo ≤ Real.sqrt (l * (1 - l)))
    (hsq_w_hi_pos : 0 < sq_w_hi)
    (hsq_w_hi : Real.sqrt (h * (1 - h) + U / (N : ℝ)) ≤ sq_w_hi)
    (hJ_nn : 0 ≤ 6 * l - 3 * l ^ 2 - 3 / 2 - d_star -
      3 * (1 - 2 * (l * (1 - l))) * U / (8 * (l * (1 - l)) * (N : ℝ)))
    (hC_ge : (2 / 5 : ℝ) ≤ Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u)) :
    let v_lo := l * (1 - l)
    let v_hi := h * (1 - h)
    let J := 6 * l - 3 * l ^ 2 - 3 / 2 - d_star -
      3 * (1 - 2 * v_lo) * U / (8 * v_lo * (N : ℝ))
    let κ := (2 / 5 : ℝ) * Δ / (2 * v_lo * sq_v_lo) -
      (2 / 5 : ℝ) * J / ((v_hi + U / (N : ℝ)) * sq_w_hi)
    centralTailRepair P n k u ≤ κ * ((n : ℝ) * Mixture.signNoiseBudget P) / (n : ℝ) := by
  dsimp only
  have hN_R : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hn_pos : 0 < n := lt_of_lt_of_le hN_pos hn
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hn_ge_R : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hw_part : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Set.Ioi 0) : ℝ)
  set q : ℝ := 1 - p
  have hqc : (P (Set.Ioi 0)ᶜ : ℝ) = q := by dsimp [q]; linarith
  set v_lo : ℝ := l * (1 - l)
  set v_hi : ℝ := h * (1 - h)
  set v : ℝ := p * q
  have hv_lo_pos : 0 < v_lo := mul_pos hl_pos (by linarith [hp_mem.1, hp_mem.2, hh_half])
  have hv_ge : v_lo ≤ v := mul_one_sub_ge_on_sub_half hh_half hp_mem
  have hv_le : v ≤ v_hi := by
    have hid : v_hi - v = (h - p) * (1 - h - p) := by dsimp [v_hi, v, q]; ring
    have hnn : 0 ≤ (h - p) * (1 - h - p) :=
      mul_nonneg (sub_nonneg.mpr hp_mem.2) (by linarith [hp_mem.2, hh_half])
    linarith
  have hv_pos : 0 < v := hv_lo_pos.trans_le hv_ge
  set s : ℝ := Mixture.signNoiseBudget P
  have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  set lam : ℝ := (n : ℝ) * s
  have hU_nn : 0 ≤ U := (mul_nonneg hnR.le hs_nn).trans hlam_hi
  set w : ℝ := Mixture.signTotalVariance P
  have hw_eq : w = v + s := by
    dsimp [w]
    unfold Mixture.signTotalVariance
    dsimp [v, q, s, p]
    rw [hqc]
  have hw_pos : 0 < w := by rw [hw_eq]; positivity
  set δ : ℝ := (k : ℝ) - (n : ℝ) * p
  set C : ℝ := Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u)
  -- Part 1: normal variance shift `√n (Φ(δ / √(n v)) - Φ(δ / √(n w))) ≤ ((2/5) Δ / (2 v_lo sq_v_lo)) * s`.
  have hvar_shift :
      Real.sqrt (n : ℝ) *
          (gaussianCDF (Mixture.binaryPhaseThreshold P n k) -
            gaussianCDF (Mixture.signPhaseThreshold P n k 0)) ≤
        ((2 / 5 : ℝ) * Δ / (2 * v_lo * sq_v_lo)) * s := by
    have hbin_eq : Mixture.binaryPhaseThreshold P n k = δ / Real.sqrt ((n : ℝ) * v) := by
      unfold Mixture.binaryPhaseThreshold
      dsimp [δ, v, q, p]
      rw [hqc]
    have hsig_eq : Mixture.signPhaseThreshold P n k 0 = δ / Real.sqrt ((n : ℝ) * (v + s)) := by
      unfold Mixture.signPhaseThreshold
      dsimp [δ, p]
      rw [add_zero, ← hw_eq]
    rw [hbin_eq, hsig_eq]
    have hrew : Real.sqrt (n : ℝ) *
        (gaussianCDF (δ / Real.sqrt ((n : ℝ) * v)) -
          gaussianCDF (δ / Real.sqrt ((n : ℝ) * (v + s)))) =
        -(Real.sqrt (n : ℝ) *
          (gaussianCDF (δ / Real.sqrt ((n : ℝ) * (v + s))) -
            gaussianCDF (δ / Real.sqrt ((n : ℝ) * v)))) := by ring
    rw [hrew]
    have hv₀_cond :
        -((2 / 5 : ℝ) * Δ / (2 * (n : ℝ) * (v_lo * sq_v_lo))) ≤
          -(2 / 5 : ℝ) * max 0 Δ / (2 * (n : ℝ) * (v_lo * Real.sqrt v_lo)) := by
      rw [max_eq_right hΔ_nn]
      have h1 : (2 / 5 : ℝ) * Δ / (2 * (n : ℝ) * (v_lo * Real.sqrt v_lo)) ≤
          (2 / 5 : ℝ) * Δ / (2 * (n : ℝ) * (v_lo * sq_v_lo)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsq_v_lo hv_lo_pos.le) (by positivity))
      have h2 : -(2 / 5 : ℝ) * Δ / (2 * (n : ℝ) * (v_lo * Real.sqrt v_lo)) =
          -((2 / 5 : ℝ) * Δ / (2 * (n : ℝ) * (v_lo * Real.sqrt v_lo))) := by ring
      linarith
    have hgen := variance_increment_ge_general hn_pos hs_nn hv_lo_pos hv_ge
      ((le_abs_self δ).trans hδ) certConstPhi0_upper.le hv₀_cond
    have hmul_eq :
        (-((2 / 5 : ℝ) * Δ / (2 * (n : ℝ) * (v_lo * sq_v_lo)))) * ((n : ℝ) * s) =
          -(((2 / 5 : ℝ) * Δ / (2 * v_lo * sq_v_lo)) * s) := by
      field_simp [hnR.ne', hv_lo_pos.ne', hsq_v_lo_pos.ne']
    rw [hmul_eq] at hgen
    linarith
  -- Part 2: third-moment repair `C (ρ_B - ρ) ≤ -((2/5) J / ((v_hi + U/N) sq_w_hi)) * s`.
  set J : ℝ := 6 * l - 3 * l ^ 2 - 3 / 2 - d_star -
    3 * (1 - 2 * v_lo) * U / (8 * v_lo * (N : ℝ))
  have hmoment_repair :
      C * (rhoB p - thirdAbsoluteMoment P) ≤
        -((2 / 5 : ℝ) * J / ((v_hi + U / (N : ℝ)) * sq_w_hi)) * s := by
    have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) hC_ge
    have hcube := target_mul_rho_sub_rhoB_ge hP hn_pos hC_pos.le
    dsimp only at hcube
    set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    have hs₀_nn : 0 ≤ s₀ := integral_nonneg fun x => sq_nonneg x
    have hs₁_nn : 0 ≤ s₁ := integral_nonneg fun x => sq_nonneg x
    -- `μ₀ ≤ a₀ * s₀` and `-a₁ * s₁ ≤ μ₁` using `signNoises_integrable_sq/cube` (no outer bound `A`!).
    have hμ₀_le : μ₀ ≤ a₀ * s₀ := by
      have hae : ∀ᵐ x ∂Mixture.negativeSignNoise P, 0 ≤ (a₀ - x) * x ^ 2 := by
        filter_upwards [hBound₀] with x hx
        exact mul_nonneg (by linarith) (sq_nonneg x)
      have hnn := integral_nonneg_of_ae hae
      have hexp : (fun x : ℝ => (a₀ - x) * x ^ 2) = fun x : ℝ => a₀ * x ^ 2 - x ^ 3 := by
        funext x; ring
      rw [hexp, integral_sub ((Mixture.signNoises_integrable_sq hP).1.const_mul a₀)
        (Mixture.signNoises_integrable_cube hP).1, integral_const_mul] at hnn
      change 0 ≤ a₀ * s₀ - μ₀ at hnn
      linarith
    have hμ₁_ge : -a₁ * s₁ ≤ μ₁ := by
      have hae : ∀ᵐ x ∂Mixture.positiveSignNoise P, 0 ≤ (x + a₁) * x ^ 2 := by
        filter_upwards [hBound₁] with x hx
        exact mul_nonneg (by linarith) (sq_nonneg x)
      have hnn := integral_nonneg_of_ae hae
      have hexp : (fun x : ℝ => (x + a₁) * x ^ 2) = fun x : ℝ => x ^ 3 + a₁ * x ^ 2 := by
        funext x; ring
      rw [hexp, integral_add (Mixture.signNoises_integrable_cube hP).2
        ((Mixture.signNoises_integrable_sq hP).2.const_mul a₁), integral_const_mul] at hnn
      change 0 ≤ μ₁ + a₁ * s₁ at hnn
      linarith
    have hs_eq_sum : s = q * s₀ + p * s₁ := by
      dsimp [s]
      unfold Mixture.signNoiseBudget
      rw [hqc]
    have hp_pos : 0 < p := hl_pos.trans_le hp_mem.1
    have hq_pos : 0 < q := by dsimp [q]; linarith [hp_mem.2, hh_half]
    have hG_ge : s * (3 * p - d_star) ≤ 3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁ := by
      have hm0 : -q * (a₀ * s₀) ≤ -q * μ₀ := by nlinarith
      have hm1 : p * (-a₁ * s₁) ≤ p * μ₁ := mul_le_mul_of_nonneg_left hμ₁_ge hp_pos.le
      have h1 : 3 * v * (s₀ + s₁) - q * (a₀ * s₀) + p * (-a₁ * s₁) ≤
          3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁ := by linarith
      refine le_trans ?_ h1
      have hid : 3 * v * (s₀ + s₁) - q * (a₀ * s₀) + p * (-a₁ * s₁) -
          (q * s₀ + p * s₁) * (3 * p - d_star) =
          q * s₀ * (d_star - a₀) + p * s₁ * (3 * (1 - 2 * p) + (d_star - a₁)) := by
        dsimp [v, q]
        ring
      rw [hs_eq_sum]
      have hp_half : p ≤ 1 / 2 := hp_mem.2.trans hh_half
      have hnn1 : 0 ≤ q * s₀ * (d_star - a₀) :=
        mul_nonneg (mul_nonneg hq_pos.le hs₀_nn) (by linarith)
      have hnn2 : 0 ≤ p * s₁ * (3 * (1 - 2 * p) + (d_star - a₁)) :=
        mul_nonneg (mul_nonneg hp_pos.le hs₁_nn) (by linarith)
      linarith
    have hbr_J : s * J ≤
        (3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁) -
          s * ((3 / 2 : ℝ) * (1 - 2 * v) + 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) := by
      have hp_quad : 6 * l - 3 * l ^ 2 - 3 / 2 ≤ 3 * p - (3 / 2 : ℝ) * (1 - 2 * v) := by
        have hid : 3 * p - (3 / 2 : ℝ) * (1 - 2 * v) - (6 * l - 3 * l ^ 2 - 3 / 2) =
            3 * (p - l) * (2 - p - l) := by
          dsimp [v, q]
          ring
        have hp_half : p ≤ 1 / 2 := hp_mem.2.trans hh_half
        have hl_half : l ≤ 1 / 2 := (hp_mem.1.trans hp_mem.2).trans hh_half
        have hnn : 0 ≤ 3 * (p - l) * (2 - p - l) :=
          mul_nonneg (by linarith [hp_mem.1]) (by linarith)
        linarith
      have hquad_term : 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v) ≤
          3 * (1 - 2 * v_lo) * U / (8 * v_lo * (N : ℝ)) := by
        have h12v_pos : 0 < 1 - 2 * v := by
          dsimp [v, q]
          linarith [one_sub_two_mul_self_sub_pos p]
        have h12v_ratio : (1 - 2 * v) / v ≤ (1 - 2 * v_lo) / v_lo := by
          have e1 : (1 - 2 * v) / v = 1 / v - 2 := by field_simp [hv_pos.ne']
          have e2 : (1 - 2 * v_lo) / v_lo = 1 / v_lo - 2 := by field_simp [hv_lo_pos.ne']
          rw [e1, e2]
          have := one_div_le_one_div_of_le hv_lo_pos hv_ge
          linarith
        have hlam_ratio : lam / (8 * (n : ℝ)) ≤ U / (8 * (N : ℝ)) := by
          calc
            lam / (8 * (n : ℝ)) ≤ U / (8 * (n : ℝ)) :=
              div_le_div_of_nonneg_right hlam_hi (by positivity)
            _ ≤ U / (8 * (N : ℝ)) :=
              div_le_div_of_nonneg_left hU_nn (by positivity) (by linarith)
        calc
          3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v) =
              3 * ((1 - 2 * v) / v) * (lam / (8 * (n : ℝ))) := by
            field_simp [hnR.ne', hv_pos.ne']
          _ ≤ 3 * ((1 - 2 * v_lo) / v_lo) * (U / (8 * (N : ℝ))) := by
            have hm := mul_le_mul h12v_ratio hlam_ratio (by positivity)
              (div_nonneg (by linarith [hv_lo_pos, hv_ge, h12v_pos]) hv_lo_pos.le)
            linarith
          _ = 3 * (1 - 2 * v_lo) * U / (8 * v_lo * (N : ℝ)) := by
            field_simp [hN_R.ne', hv_lo_pos.ne']
      have hJ_le : J ≤ (3 * p - d_star) -
          ((3 / 2 : ℝ) * (1 - 2 * v) + 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v)) := by
        dsimp [J]
        linarith
      have hm := mul_le_mul_of_nonneg_left hJ_le hs_nn
      linarith
    have hw_le_hi : w ≤ v_hi + U / (N : ℝ) := by
      rw [hw_eq]
      have hs_le : s ≤ U / (N : ℝ) := by
        calc
          s = lam / (n : ℝ) := by dsimp [lam]; field_simp [hnR.ne']
          _ ≤ U / (n : ℝ) := div_le_div_of_nonneg_right hlam_hi hnR.le
          _ ≤ U / (N : ℝ) := div_le_div_of_nonneg_left hU_nn hN_R hn_ge_R
      linarith
    have hsq_w_le : Real.sqrt w ≤ sq_w_hi :=
      (Real.sqrt_le_sqrt hw_le_hi).trans hsq_w_hi
    have hw32_le : w * Real.sqrt w ≤ (v_hi + U / (N : ℝ)) * sq_w_hi :=
      mul_le_mul hw_le_hi hsq_w_le (Real.sqrt_nonneg w) (hw_pos.le.trans hw_le_hi)
    have hvh_pos : 0 < (v_hi + U / (N : ℝ)) * sq_w_hi :=
      mul_pos (hw_pos.trans_le hw_le_hi) hsq_w_hi_pos
    have hchi_ge : (2 / 5 : ℝ) / ((v_hi + U / (N : ℝ)) * sq_w_hi) ≤ C / (w * Real.sqrt w) := by
      calc
        (2 / 5 : ℝ) / ((v_hi + U / (N : ℝ)) * sq_w_hi) ≤ C / ((v_hi + U / (N : ℝ)) * sq_w_hi) :=
          div_le_div_of_nonneg_right hC_ge hvh_pos.le
        _ ≤ C / (w * Real.sqrt w) :=
          div_le_div_of_nonneg_left hC_pos.le (mul_pos hw_pos (Real.sqrt_pos.mpr hw_pos)) hw32_le
    change (C / (w * Real.sqrt w)) *
        ((3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁) -
          s * ((3 / 2 : ℝ) * (1 - 2 * v) + 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v))) ≤
      C * (thirdAbsoluteMoment P - rhoB p) at hcube
    have hlower :
        ((2 / 5 : ℝ) * J / ((v_hi + U / (N : ℝ)) * sq_w_hi)) * s ≤
          C * (thirdAbsoluteMoment P - rhoB p) := by
      refine le_trans ?_ hcube
      calc
        ((2 / 5 : ℝ) * J / ((v_hi + U / (N : ℝ)) * sq_w_hi)) * s =
            ((2 / 5 : ℝ) / ((v_hi + U / (N : ℝ)) * sq_w_hi)) * (s * J) := by ring
        _ ≤ (C / (w * Real.sqrt w)) *
            ((3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁) -
              s * ((3 / 2 : ℝ) * (1 - 2 * v) + 3 * (1 - 2 * v) * lam / (8 * (n : ℝ) * v))) :=
          mul_le_mul hchi_ge hbr_J (mul_nonneg hs_nn hJ_nn)
            (div_nonneg hC_pos.le (mul_pos hw_pos (Real.sqrt_pos.mpr hw_pos)).le)
    linarith
  -- Combine Part 1 and Part 2.
  unfold centralTailRepair
  change Real.sqrt (n : ℝ) *
      (gaussianCDF (Mixture.binaryPhaseThreshold P n k) -
        gaussianCDF (Mixture.signPhaseThreshold P n k 0)) +
    C * (rhoB p - thirdAbsoluteMoment P) ≤ _
  have hs_div : s = lam / (n : ℝ) := by dsimp [lam]; field_simp [hnR.ne']
  have hrhs_eq :
      ((2 / 5 : ℝ) * Δ / (2 * v_lo * sq_v_lo)) * s +
        (-((2 / 5 : ℝ) * J / ((v_hi + U / (N : ℝ)) * sq_w_hi)) * s) =
      ((2 / 5 : ℝ) * Δ / (2 * v_lo * sq_v_lo) -
        (2 / 5 : ℝ) * J / ((v_hi + U / (N : ℝ)) * sq_w_hi)) * lam / (n : ℝ) := by
    rw [hs_div]
    ring
  linarith

end BerryEsseen
