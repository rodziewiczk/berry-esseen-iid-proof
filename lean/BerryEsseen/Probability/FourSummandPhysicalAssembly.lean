module

public import BerryEsseen.Analysis.FourSummandQuadrature
public import BerryEsseen.Analysis.TwoDiskResponse
public import BerryEsseen.Probability.BoundedNoiseMoments
public import BerryEsseen.Probability.FourSummandDefectPricing
public import BerryEsseen.Probability.FiniteSupportFourier
public import BerryEsseen.Probability.OriginalLawMixture
public import BerryEsseen.Probability.PartitionSecondMoments
public import BerryEsseen.Probability.CommonNoiseVariance

/-!
# Four-Summand Physical Comparison Assembly (`j:finite:n4physical`)

Formalizes the complete analytic and probabilistic assembly of Section `j:finite:n4physical`
(`main.tex`, lines 2595–2743) for actual four-summand product laws `(P : Measure ℝ)^⊗4` with
arbitrary atoms (including `P {0} ≥ 0` and threshold atoms of `S_4`):

1. **Beurling–Prawitz majorant `J_P(x)` and smooth compensated integrand `F_x(t)`
   (`main.tex`, lines 2620–2640):**
   - `n4MajorantJ P x` (`J_P(x)`), proved equal both to the `ε → 0⁺` `Set.Ioc ε 1` Fourier limit
     (`tendsto_n4MajorantJ_Ioc`) and to `1 / 2 + ∫ t in (0 : ℝ)..1, n4CompensatedIntegrand P x t`
     (`n4MajorantJ_eq_intervalIntegral_compensated`).
   - Closed-event majorant `rawSumCDF_four_le_n4MajorantJ : rawSumCDF P 4 H ≤ n4MajorantJ P (H / 2)`
     valid at every `H : ℝ` (including atoms of `S_4`).

2. **Physical moments of `D_x = x - S_4 / 2` and composite `N`-panel midpoint quadrature reserve `Q_H`
   (`main.tex`, lines 2626–2670):**
   - Whole-cell cubic and quartic moment bounds `abs_integral_cube_le_min_n4` and
     `integral_pow_four_le_min_n4` (`κ_*` and `M_{4,*}`).
   - Exact fourth-summand polynomial moments `integral_normalizedSumLaw_four_moments`,
     Cauchy–Schwarz bounds `integral_normalizedSumLaw_four_cauchy_schwarz`, localized bound
     `n4_localized_D4_lt_54`, and composite `N`-panel midpoint error bound
     `abs_two_mul_n4MajorantJ_sub_midpoint_le_min_687` (`≤ Q_H`).

3. **Smooth discrepancy majorant `h(H) = 2 J_P(H / 2) - 2 Φ(H / 2)` and `$C^2$` threshold-join
   reserve `E_H` (`main.tex`, lines 2671–2689):**
   - Exact differentiation of `n4MajorantJ P` twice under `(0, 1)` (`hasDerivAt_n4MajorantJ_twice`),
     panel Lipschitz modulus bound `P_j = min(1, a_j + E_j + 3 / (2 N))`, exact subinterval kernel
     integral majorant `n4SubintervalD N j` (`d_j`), and closed-event chord bound
     `two_mul_rawSumCDF_four_sub_le_max_endpoints_add_joinReserve` (`E_H = (B + 1 / 4) / (16 * 8^2)`).

4. **Assembled low-excess inequality `(j:finite:n4low)` and convex endpoint sufficiency
   (`main.tex`, lines 2690–2710):**
   - Exact algebraic split `n4_midpoint_fourPower_decomp` into `C_H(Q)` (`n4RefScoreC`), retained
     signed linear response, and nonlinear/unretained two-disk response.
   - Complete low-excess theorem `n4_low_excess_bound` (`2(F_{4,P}(H) - Φ(H/2)) - T ρ ≤ P_H(η)`)
     and two-endpoint convexity test `n4_low_excess_lt_of_convex_endpoints`.

5. **Large-excess conditional sign-count Cantelli mixture, outer tails, and Shevtsova-free `c_S`
   exclusion (`main.tex`, lines 2711–2742):**
   - Atom-preserving sign-mass enclosure `n4SignMass_mem_Icc`
     (`P(X ≥ 0) ∈ [w(1 - β)/2, 1 - w(1 + β)/2] ⊆ (0, 1)`).
   - Conditional sign-count Cantelli mixture bound `rawSumCDF_four_le_signCountCantelli`,
     outer-tail bound `two_mul_rawSumCDF_four_sub_le_two_fifths_of_outer_tail`, and
     large-excess score/maximizer exclusions `n4_large_excess_cantelli_score_lt` and
     `n4_large_excess_cS_lt_of_attains`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real NNReal ENNReal BigOperators

namespace BerryEsseen

/-! ## 1. Four-Summand Majorant `J_P(x)`, Compensated Integrand `F_x(t)`, and Midpoint Nodes -/

/-- Smooth compensated expectation integrand
`F_x(t) = ∫ z, f_{x - z}(t) ∂(normalizedSumLaw P 4)` (`main.tex`, line 2637). -/
def n4CompensatedIntegrand (P : ProbabilityMeasure ℝ) (x t : ℝ) : ℝ :=
  ∫ z : ℝ, n4CompensatedElem (x - z) t ∂normalizedSumLaw P 4

/-- Beurling–Prawitz four-summand closed-CDF majorant
`J_P(x) = 1 / 2 + ∫_{t ∈ (0, 1)} Re(K_2(t) e^{-6 i t x} φ_P(3 t)^4) dt`
(`main.tex`, line 2624, where `\widehat K = K_2 = 2 K`). -/
def n4MajorantJ (P : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) +
    ∫ t in Ioo (0 : ℝ) 1,
      (prawitzKernelK2 t *
        Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
        marginalCharFun P (3 * t) ^ 4).re

/-- First derivative `J_P'(x)` wrt `x`. -/
def n4MajorantJ1 (P : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1,
    ((-6 * Complex.I * (t : ℂ)) * prawitzKernelK2 t *
      Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
      marginalCharFun P (3 * t) ^ 4).re

/-- Second derivative `J_P''(x)` wrt `x` (`main.tex`, line 2680). -/
def n4MajorantJ2 (P : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  ∫ t in Ioo (0 : ℝ) 1,
    -36 * t ^ 2 *
      (prawitzKernelK2 t *
        Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
        marginalCharFun P (3 * t) ^ 4).re

/-- Midpoint quadrature node `t_j = (j + 1 / 2) / N` on `[0, 1]` (`j : Fin N`). -/
def n4NodeT (N : ℕ) (j : Fin N) : ℝ :=
  ((j : ℝ) + 1 / 2) / (N : ℝ)

/-- Scaled marginal frequency node `q_j = 3 * t_j` (`main.tex`, line 2628). -/
def n4NodeQ (N : ℕ) (j : Fin N) : ℝ :=
  3 * n4NodeT N j

/-- Complex quadrature weight `\kappa_j(H) = (1 / N) * K_2(t_j) * exp(-3 i t_j H)`
(`main.tex`, lines 2427, 2628). -/
def n4WeightKappa (N : ℕ) (H : ℝ) (j : Fin N) : ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) * prawitzKernelK2 (n4NodeT N j) *
    Complex.exp (-3 * Complex.I * (n4NodeT N j : ℂ) * (H : ℂ))

/-- Doubled reference midpoint score
`C_H(Q) = 1 + 2 Re ∑_{j=0}^{N-1} \kappa_j(H) g(q_j)^4 - 2 Φ(H / 2)`
(`main.tex`, line 2667). -/
def n4RefScoreC (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (N : ℕ) (H : ℝ) : ℝ :=
  1 + 2 * (∑ j : Fin N,
      n4WeightKappa N H j * marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 4).re -
    2 * gaussianCDF (H / 2)

theorem n4NodeT_mem_Ioo {N : ℕ} (j : Fin N) : n4NodeT N j ∈ Ioo (0 : ℝ) 1 := by
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  have hj_nn : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hj_lt : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
  unfold n4NodeT
  exact ⟨div_pos (by linarith) hN_pos, (div_lt_one hN_pos).mpr (by linarith)⟩

private theorem n4MajorantJ_eq_beurling_rhs (P : ProbabilityMeasure ℝ) (x : ℝ) :
    n4MajorantJ P x =
      (1 / 2 : ℝ) +
        2 * ∫ t in Ioo (0 : ℝ) 1,
          (prawitzKernelK t *
            Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
            marginalCharFun P (3 * t) ^ 4).re := by
  unfold n4MajorantJ
  rw [← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  unfold prawitzKernelK2
  have hmul :
      (2 * prawitzKernelK t) * Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
          marginalCharFun P (3 * t) ^ 4 =
        ((2 : ℝ) : ℂ) *
          (prawitzKernelK t * Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
            marginalCharFun P (3 * t) ^ 4) := by
    push_cast; ring
  rw [hmul, Complex.re_ofReal_mul]

/-- Exact `ε → 0⁺` limit identification for `n4MajorantJ P x` (`main.tex`, line 2624). -/
theorem tendsto_n4MajorantJ_Ioc {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (x : ℝ) :
    Tendsto
      (fun ε : ℝ => (1 / 2 : ℝ) +
        (∫ t in Ioc ε 1,
          prawitzKernelK2 t *
            Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
            marginalCharFun P (3 * t) ^ 4).re)
      (nhdsWithin 0 (Ioi 0)) (nhds (n4MajorantJ P x)) := by
  rw [n4MajorantJ_eq_beurling_rhs]
  have hlim := tendsto_beurling_Ioc_integral (normalizedSumLaw P 4)
    (integrable_id_normalizedSumLaw_of_integrable hP.integrable_id 4) x (A := 6) (by norm_num)
  have htarget :
      (1 / 2 : ℝ) +
          2 * (∫ t in Ioo (0 : ℝ) 1,
            (prawitzKernelK t *
              Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
              marginalCharFun P (3 * t) ^ 4).re) =
        (1 / 2 : ℝ) +
          2 * (∫ t in Ioo (0 : ℝ) 1,
            (prawitzKernelK t *
              Complex.exp (-Complex.I * ((6 : ℝ) : ℂ) * (t : ℂ) * (x : ℂ)) *
              MeasureTheory.charFun (normalizedSumLaw P 4) (6 * t)).re) := by
    congr 2
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp [charFun_normalizedSumLaw_four_six_mul]
  rw [htarget]
  refine hlim.congr fun ε => ?_
  congr 1
  have h2 :
      2 * (∫ t in Ioc ε 1,
          prawitzKernelK t *
            Complex.exp (-Complex.I * ((6 : ℝ) : ℂ) * (t : ℂ) * (x : ℂ)) *
            MeasureTheory.charFun (normalizedSumLaw P 4) (6 * t)).re =
        (∫ t in Ioc ε 1,
          ((2 : ℝ) : ℂ) *
            (prawitzKernelK t *
              Complex.exp (-Complex.I * ((6 : ℝ) : ℂ) * (t : ℂ) * (x : ℂ)) *
              MeasureTheory.charFun (normalizedSumLaw P 4) (6 * t))).re := by
    rw [integral_const_mul, Complex.re_ofReal_mul]
  rw [h2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [charFun_normalizedSumLaw_four_six_mul]
  unfold prawitzKernelK2
  push_cast
  ring

/-- **Closed-event four-summand majorant inequality (`main.tex`, line 2622):**
`rawSumCDF P 4 H ≤ n4MajorantJ P (H / 2)` for every `StandardizedLaw P` and every `H : ℝ`,
including atoms of `S_4`. -/
theorem rawSumCDF_four_le_n4MajorantJ {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (H : ℝ) :
    rawSumCDF P 4 H ≤ n4MajorantJ P (H / 2) := by
  have hraw : rawSumCDF P 4 H = closedCDF (normalizedSumLaw P 4) (H / 2) := by
    have h := closedCDF_normalizedSumLaw_raw P 4 (by decide) H
    have hs4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
      rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs4] at h
    exact h.symm
  rw [hraw, n4MajorantJ_eq_beurling_rhs]
  exact closedCDF_normalizedSumLaw_four_le_beurling_integral P hP.integrable_id (H / 2)

private theorem abs_n4CompensatedElem_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (d : ℝ) :
    |n4CompensatedElem d t| ≤ 1 + 2 * |d| := by
  obtain ⟨_, _, hS0, hS_third, _, _, _⟩ := prawitzScaledS_deriv_and_bounds ht
  unfold n4CompensatedElem
  have h1 : |(1 - t) * Real.cos (6 * t * d)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t)]
    have hc := Real.abs_cos_le_one (6 * t * d)
    nlinarith [ht.1, ht.2, abs_nonneg (Real.cos (6 * t * d))]
  have h2 : |prawitzScaledS t * (6 * d * Real.sinc (6 * t * d))| ≤ 2 * |d| := by
    rw [abs_mul, abs_of_nonneg hS0, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    have hsinc := Real.abs_sinc_le_one (6 * t * d)
    have hm1 : 6 * |d| * |Real.sinc (6 * t * d)| ≤ 6 * |d| := by
      have := mul_le_mul_of_nonneg_left hsinc (by positivity : 0 ≤ 6 * |d|)
      linarith
    have hm2 := mul_le_mul hS_third hm1 (by positivity) (by norm_num)
    linarith
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem integrable_n4CompensatedElem {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (x : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable (fun z : ℝ => n4CompensatedElem (x - z) t) (normalizedSumLaw P 4) := by
  have hz_int : Integrable (fun z : ℝ => 1 + 2 * |x - z|) (normalizedSumLaw P 4) :=
    (integrable_const (1 : ℝ)).add
      ((((integrable_const x).sub (integrable_id_normalizedSumLaw hP 4)).abs).const_mul 2)
  have hm : Measurable (fun z : ℝ => n4CompensatedElem (x - z) t) := by
    unfold n4CompensatedElem
    fun_prop
  refine hz_int.mono' hm.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_n4CompensatedElem_le ht (x - z)

/-- On `(0, 1)`, the smooth compensated expectation `n4CompensatedIntegrand P x t` coincides
identically with `(K_2(t) e^{-6 i t x} φ_P(3 t)^4).re` (`main.tex`, lines 2635–2639). -/
theorem n4CompensatedIntegrand_eq_re {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P)
    (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    n4CompensatedIntegrand P x t =
      (prawitzKernelK2 t *
        Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
        marginalCharFun P (3 * t) ^ 4).re := by
  rw [← charFun_normalizedSumLaw_four_six_mul P t, MeasureTheory.charFun_apply_real]
  have hcexp_int : Integrable
      (fun z : ℝ => Complex.exp (((6 * t : ℝ) : ℂ) * (z : ℂ) * Complex.I))
      (normalizedSumLaw P 4) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with z
    have harg : ((6 * t : ℝ) : ℂ) * (z : ℂ) * Complex.I = ((6 * t * z : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [← integral_const_mul]
  have hprod_int : Integrable
      (fun z : ℝ =>
        (prawitzKernelK2 t * Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ))) *
          Complex.exp (((6 * t : ℝ) : ℂ) * (z : ℂ) * Complex.I))
      (normalizedSumLaw P 4) := hcexp_int.const_mul _
  have hre_comm :
      (∫ z : ℝ,
          (prawitzKernelK2 t * Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ))) *
            Complex.exp (((6 * t : ℝ) : ℂ) * (z : ℂ) * Complex.I)
          ∂normalizedSumLaw P 4).re =
        ∫ z : ℝ,
          ((prawitzKernelK2 t * Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ))) *
            Complex.exp (((6 * t : ℝ) : ℂ) * (z : ℂ) * Complex.I)).re
          ∂normalizedSumLaw P 4 := by
    simpa using (Complex.reCLM.integral_comp_comm hprod_int).symm
  rw [hre_comm]
  unfold n4CompensatedIntegrand
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  set d : ℝ := x - z
  have hexp :
      Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
          Complex.exp (((6 * t : ℝ) : ℂ) * (z : ℂ) * Complex.I) =
        Complex.exp (((-(6 * t * d) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    dsimp [d]
    push_cast
    ring
  have htrig :
      Complex.exp (((-(6 * t * d) : ℝ) : ℂ) * Complex.I) =
        (Real.cos (6 * t * d) : ℂ) - (Real.sin (6 * t * d) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  rw [mul_assoc, hexp, htrig]
  have hre :
      (prawitzKernelK2 t *
          ((Real.cos (6 * t * d) : ℂ) - (Real.sin (6 * t * d) : ℂ) * Complex.I)).re =
        (1 - t) * Real.cos (6 * t * d) + prawitzCotReal t * Real.sin (6 * t * d) := by
    calc
      (prawitzKernelK2 t *
          ((Real.cos (6 * t * d) : ℂ) - (Real.sin (6 * t * d) : ℂ) * Complex.I)).re
        = (prawitzKernelK2 t).re * Real.cos (6 * t * d) -
            (prawitzKernelK2 t).im * (-Real.sin (6 * t * d)) := by
          simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
      _ = (1 - t) * Real.cos (6 * t * d) + prawitzCotReal t * Real.sin (6 * t * d) := by
          rw [prawitzKernelK2_re, prawitzKernelK2_im]; ring
  rw [hre]
  unfold n4CompensatedElem
  congr 1
  have hts : t * prawitzCotReal t = prawitzScaledS t := mul_prawitzCotReal_eq_prawitzScaledS ht
  have hsinc : (6 * t * d) * Real.sinc (6 * t * d) = Real.sin (6 * t * d) := by
    by_cases hu : 6 * t * d = 0
    · rw [hu, zero_mul, Real.sin_zero]
    · rw [Real.sinc_of_ne_zero hu, mul_div_cancel₀ _ hu]
  have hmul_t :
      t * (prawitzScaledS t * (6 * d * Real.sinc (6 * t * d))) =
        t * (prawitzCotReal t * Real.sin (6 * t * d)) := by
    calc
      t * (prawitzScaledS t * (6 * d * Real.sinc (6 * t * d)))
        = prawitzScaledS t * ((6 * t * d) * Real.sinc (6 * t * d)) := by ring
      _ = (t * prawitzCotReal t) * Real.sin (6 * t * d) := by rw [hsinc, hts]
      _ = t * (prawitzCotReal t * Real.sin (6 * t * d)) := by ring
  exact mul_left_cancel₀ ht.1.ne' hmul_t

/-- Smooth `[0, 1]` interval-integral representation of `n4MajorantJ P x`
(`main.tex`, lines 2624, 2637). -/
theorem n4MajorantJ_eq_intervalIntegral_compensated {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (x : ℝ) :
    n4MajorantJ P x = (1 / 2 : ℝ) + ∫ t in (0 : ℝ)..1, n4CompensatedIntegrand P x t := by
  unfold n4MajorantJ
  rw [intervalIntegral.integral_of_le (zero_le_one' ℝ), integral_Ioc_eq_integral_Ioo]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact (n4CompensatedIntegrand_eq_re hP x ht).symm

/-! ## 2. Physical Moments (`D_2`, `D_4`) and Composite Midpoint Quadrature Reserve `Q_H` -/

/-- Whole-cell signed third-moment enclosure (`main.tex`, line 2652):
`|E[X^3]| ≤ min(ρ, |b - a| + (ρ - r))`. -/
theorem abs_integral_cube_le_min_n4 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    |∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ)| ≤
      min (thirdAbsoluteMoment P)
        (|n4RefB P - n4RefA P| + (thirdAbsoluteMoment P - n4RefR P)) := by
  refine le_min ?_ ?_
  · have hn := norm_integral_le_integral_norm (μ := (P : Measure ℝ)) (fun y : ℝ => y ^ 3)
    rw [Real.norm_eq_abs] at hn
    refine hn.trans_eq ?_
    unfold thirdAbsoluteMoment
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [Real.norm_eq_abs, abs_pow]
  · rw [integral_cube_eq_n4Physical hP]
    refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
    have hm_sign : Measurable realSign := by
      unfold realSign
      exact Measurable.ite measurableSet_Ioi measurable_const
        (Measurable.ite measurableSet_Iio measurable_const measurable_const)
    calc
      |∫ y : ℝ, realSign y * n4ExcessIntegrand P y ∂(P : Measure ℝ)|
        ≤ ∫ y : ℝ, ‖realSign y * n4ExcessIntegrand P y‖ ∂(P : Measure ℝ) := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := (P : Measure ℝ))
              (fun y : ℝ => realSign y * n4ExcessIntegrand P y)
      _ ≤ ∫ y : ℝ, n4ExcessIntegrand P y ∂(P : Measure ℝ) := by
          refine integral_mono_ae
            (by
              refine hP.integrable_n4ExcessIntegrand.mono' ?_ (Eventually.of_forall fun y => ?_)
              · exact ((hm_sign.aestronglyMeasurable.mul
                  hP.integrable_n4ExcessIntegrand.aestronglyMeasurable).norm)
              · simp only [Real.norm_eq_abs, abs_abs, abs_mul,
                  abs_of_nonneg (n4ExcessIntegrand_nonneg P y)]
                have hs : |realSign y| ≤ 1 := by
                  unfold realSign; split_ifs <;> norm_num
                nlinarith [n4ExcessIntegrand_nonneg P y])
            hP.integrable_n4ExcessIntegrand (Eventually.of_forall fun y => ?_)
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (n4ExcessIntegrand_nonneg P y)]
          have hs : |realSign y| ≤ 1 := by unfold realSign; split_ifs <;> norm_num
          nlinarith [n4ExcessIntegrand_nonneg P y]
      _ = thirdAbsoluteMoment P - n4RefR P := (integral_n4ExcessIntegrand_eq hP).1

/-- Whole-cell fourth-moment enclosure under `∀ᵐ y ∂P, |y| ≤ R_*` (`main.tex`, line 2653):
`E[X^4] ≤ min(R_* ρ, a^2 - a b + b^2 + (R_* + 2 max(a, b))(ρ - r))`. -/
theorem integral_pow_four_le_min_n4 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {Rstar : ℝ} (_hR0 : 0 ≤ Rstar) (hsupp : ∀ᵐ y ∂(P : Measure ℝ), |y| ≤ Rstar) :
    Integrable (fun y : ℝ => y ^ 4) (P : Measure ℝ) ∧
      (∫ y : ℝ, y ^ 4 ∂(P : Measure ℝ)) ≤
        min (Rstar * thirdAbsoluteMoment P)
          (n4RefA P ^ 2 - n4RefA P * n4RefB P + n4RefB P ^ 2 +
            (Rstar + 2 * max (n4RefA P) (n4RefB P)) *
              (thirdAbsoluteMoment P - n4RefR P)) := by
  have h4 : Integrable (fun y : ℝ => y ^ 4) (P : Measure ℝ) := by
    refine (hP.integrable_abs_cube.const_mul Rstar).mono'
      (measurable_id.pow_const 4).aestronglyMeasurable ?_
    filter_upwards [hsupp] with y hy
    rw [Real.norm_eq_abs, abs_pow]
    calc
      |y| ^ 4 = |y| * |y| ^ 3 := by ring
      _ ≤ Rstar * |y| ^ 3 := mul_le_mul_of_nonneg_right hy (by positivity)
  refine ⟨h4, le_min ?_ ?_⟩
  · have hmono :
        (∫ y : ℝ, y ^ 4 ∂(P : Measure ℝ)) ≤
          ∫ y : ℝ, Rstar * |y| ^ 3 ∂(P : Measure ℝ) := by
      refine integral_mono_ae h4 (hP.integrable_abs_cube.const_mul Rstar) ?_
      filter_upwards [hsupp] with y hy
      have h4_eq : y ^ 4 = |y| * |y| ^ 3 := by
        have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
        calc y ^ 4 = (y ^ 2) ^ 2 := by ring
          _ = (|y| ^ 2) ^ 2 := by rw [hsq]
          _ = |y| * |y| ^ 3 := by ring
      rw [h4_eq]
      exact mul_le_mul_of_nonneg_right hy (by positivity)
    simpa [integral_const_mul, thirdAbsoluteMoment] using hmono
  · rw [integral_pow_four_eq_n4Physical hP h4]
    have hrem_int :
        Integrable (fun y : ℝ => (|y| + 2 * n4ScaleC P y) * n4ExcessIntegrand P y)
          (P : Measure ℝ) := by
      refine (hP.integrable_n4ExcessIntegrand.const_mul
        (Rstar + 2 * max (n4RefA P) (n4RefB P))).mono' ?_ ?_
      · have hm_c : Measurable (n4ScaleC P) := by
          unfold n4ScaleC
          exact Measurable.ite measurableSet_Ioi
            measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
        exact ((measurable_id.norm.add (hm_c.const_mul 2)).aestronglyMeasurable).mul
          hP.integrable_n4ExcessIntegrand.aestronglyMeasurable
      · filter_upwards [hsupp] with y hy
        have hc_nn : 0 ≤ n4ScaleC P y := by
          unfold n4ScaleC
          split_ifs
          · exact hP.n4RefB_pos.le
          · exact hP.n4RefA_pos.le
          · norm_num
        have hc_le : n4ScaleC P y ≤ max (n4RefA P) (n4RefB P) := by
          unfold n4ScaleC
          split_ifs
          · exact le_max_right _ _
          · exact le_max_left _ _
          · exact hP.n4RefA_pos.le.trans (le_max_left _ _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
          abs_of_nonneg (n4ExcessIntegrand_nonneg P y)]
        exact mul_le_mul_of_nonneg_right (by linarith) (n4ExcessIntegrand_nonneg P y)
    have hrem_le :
        (∫ y : ℝ, (|y| + 2 * n4ScaleC P y) * n4ExcessIntegrand P y ∂(P : Measure ℝ)) ≤
          (Rstar + 2 * max (n4RefA P) (n4RefB P)) * (thirdAbsoluteMoment P - n4RefR P) := by
      calc
        (∫ y : ℝ, (|y| + 2 * n4ScaleC P y) * n4ExcessIntegrand P y ∂(P : Measure ℝ))
          ≤ ∫ y : ℝ, (Rstar + 2 * max (n4RefA P) (n4RefB P)) * n4ExcessIntegrand P y
              ∂(P : Measure ℝ) := by
            refine integral_mono_ae hrem_int
              (hP.integrable_n4ExcessIntegrand.const_mul _) ?_
            filter_upwards [hsupp] with y hy
            have hc_le : n4ScaleC P y ≤ max (n4RefA P) (n4RefB P) := by
              unfold n4ScaleC
              split_ifs
              · exact le_max_right _ _
              · exact le_max_left _ _
              · exact hP.n4RefA_pos.le.trans (le_max_left _ _)
            exact mul_le_mul_of_nonneg_right (by linarith) (n4ExcessIntegrand_nonneg P y)
        _ = (Rstar + 2 * max (n4RefA P) (n4RefB P)) * (thirdAbsoluteMoment P - n4RefR P) := by
            rw [integral_const_mul, (integral_n4ExcessIntegrand_eq hP).1]
    linarith

/-- Exact second and fourth moments of `D_x = x - Z` under `Z ~ normalizedSumLaw P 4`
for bounded-support standardized laws (`main.tex`, lines 2654–2657). -/
theorem integral_normalizedSumLaw_four_moments {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {Rstar : ℝ} (_hR0 : 0 ≤ Rstar)
    (hsupp : ∀ᵐ y ∂(P : Measure ℝ), |y| ≤ Rstar) (x : ℝ) :
    Integrable (fun z : ℝ => (x - z) ^ 4) (normalizedSumLaw P 4) ∧
      (∫ z : ℝ, (x - z) ^ 2 ∂normalizedSumLaw P 4) = x ^ 2 + 1 ∧
      (∫ z : ℝ, (x - z) ^ 4 ∂normalizedSumLaw P 4) =
        x ^ 4 + 6 * x ^ 2 - 2 * x * (∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ)) +
          ((∫ y : ℝ, y ^ 4 ∂(P : Measure ℝ)) + 9) / 4 := by
  let μ4 : Measure (Fin 4 → ℝ) := Measure.pi fun _ : Fin 4 => (P : Measure ℝ)
  let U : Fin 4 → (Fin 4 → ℝ) → ℝ := fun i ω => ω i
  have hUm : ∀ i : Fin 4, Measurable (U i) := fun i => measurable_pi_apply i
  have hUind : iIndepFun U μ4 := iIndepFun_pi (X := fun _ : Fin 4 => id) (fun _ => aemeasurable_id)
  have hUb : ∀ i : Fin 4, ∀ᵐ ω ∂μ4, |U i ω| ≤ Rstar := fun i =>
    (measurePreserving_eval (fun _ : Fin 4 => (P : Measure ℝ)) i).quasiMeasurePreserving.ae hsupp
  have hU1 (i : Fin 4) : (∫ ω, U i ω ∂μ4) = 0 := by
    have hp := measurePreserving_eval (fun _ : Fin 4 => (P : Measure ℝ)) i
    have hi := integral_map (f := fun y : ℝ => y) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm.trans hP.mean_zero
  have hU2 (i : Fin 4) : (∫ ω, U i ω ^ 2 ∂μ4) = 1 := by
    have hp := measurePreserving_eval (fun _ : Fin 4 => (P : Measure ℝ)) i
    have hi := integral_map (f := fun y : ℝ => y ^ 2) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm.trans hP.second_moment_one
  have hU3 (i : Fin 4) : (∫ ω, U i ω ^ 3 ∂μ4) = ∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ) := by
    have hp := measurePreserving_eval (fun _ : Fin 4 => (P : Measure ℝ)) i
    have hi := integral_map (f := fun y : ℝ => y ^ 3) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm
  have hU4 (i : Fin 4) : (∫ ω, U i ω ^ 4 ∂μ4) = ∫ y : ℝ, y ^ 4 ∂(P : Measure ℝ) := by
    have hp := measurePreserving_eval (fun _ : Fin 4 => (P : Measure ℝ)) i
    have hi := integral_map (f := fun y : ℝ => y ^ 4) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm
  have hsum_mom : ∀ s : Finset (Fin 4),
      (∀ᵐ ω ∂μ4, |∑ i ∈ s, U i ω| ≤ (s.card : ℝ) * Rstar) ∧
      (∫ ω, ∑ i ∈ s, U i ω ∂μ4) = 0 ∧
      (∫ ω, (∑ i ∈ s, U i ω) ^ 2 ∂μ4) = (s.card : ℝ) ∧
      (∫ ω, (∑ i ∈ s, U i ω) ^ 3 ∂μ4) = (s.card : ℝ) * (∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ)) ∧
      (∫ ω, (∑ i ∈ s, U i ω) ^ 4 ∂μ4) =
        (s.card : ℝ) * (∫ y : ℝ, y ^ 4 ∂(P : Measure ℝ)) +
          3 * (s.card : ℝ) * ((s.card : ℝ) - 1) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rcases ih with ⟨hsb, hs1, hs2, hs3, hs4⟩
      have hSm : Measurable (fun ω => ∑ j ∈ s, U j ω) := s.measurable_sum fun j _ => hUm j
      have hpair : IndepFun (U i) (fun ω => ∑ j ∈ s, U j ω) μ4 := by
        have heq : (∑ j ∈ s, U j) = fun ω => ∑ j ∈ s, U j ω := by
          funext ω; simp [Finset.sum_apply]
        rw [← heq]
        exact (hUind.indepFun_finsetSum_of_notMem hUm hi).symm
      have hmom := BoundedNoise.independent_add_moments hpair (hUm i) hSm
        (hUb i) hsb (hU1 i) hs1
      have hcard : ((insert i s).card : ℝ) = (s.card : ℝ) + 1 := by
        rw [Finset.card_insert_of_notMem hi]; push_cast; ring
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · filter_upwards [hUb i, hsb] with ω hωi hωs
        rw [Finset.sum_insert hi, hcard]
        calc
          |U i ω + ∑ j ∈ s, U j ω| ≤ |U i ω| + |∑ j ∈ s, U j ω| := abs_add_le _ _
          _ ≤ Rstar + (s.card : ℝ) * Rstar := add_le_add hωi hωs
          _ = ((s.card : ℝ) + 1) * Rstar := by ring
      · simp_rw [Finset.sum_insert hi]
        have hiU : Integrable (U i) μ4 := by
          refine (integrable_const Rstar).mono' (hUm i).aestronglyMeasurable ?_
          filter_upwards [hUb i] with ω hω; simpa using hω
        have hiS : Integrable (fun ω => ∑ j ∈ s, U j ω) μ4 := by
          refine (integrable_const ((s.card : ℝ) * Rstar)).mono' hSm.aestronglyMeasurable ?_
          filter_upwards [hsb] with ω hω; simpa using hω
        rw [integral_add hiU hiS, hU1 i, hs1, add_zero]
      · simp_rw [Finset.sum_insert hi]
        rw [hmom.1, hU2 i, hs2, hcard]; ring
      · simp_rw [Finset.sum_insert hi]
        rw [hmom.2.1, hU3 i, hs3, hcard]; ring
      · simp_rw [Finset.sum_insert hi]
        rw [hmom.2.2, hU4 i, hs4, hU2 i, hs2, hcard]; ring
  obtain ⟨hub_univ, _, _, hS3, hS4⟩ := hsum_mom Finset.univ
  have hcard4 : ((Finset.univ : Finset (Fin 4)).card : ℝ) = 4 := by norm_num
  rw [hcard4] at hub_univ hS3 hS4
  have hsqrt4 : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hZ_bdd : ∀ᵐ z ∂normalizedSumLaw P 4, |z| ≤ 2 * Rstar := by
    unfold normalizedSumLaw
    rw [ae_map_iff (measurable_normalizedSum 4).aemeasurable
      (measurableSet_le continuous_abs.measurable measurable_const)]
    filter_upwards [hub_univ] with ω hω
    change |normalizedSum 4 ω| ≤ 2 * Rstar
    unfold normalizedSum
    rw [hsqrt4, abs_div, show |(2 : ℝ)| = 2 by norm_num]
    change |∑ i : Fin 4, ω i| / 2 ≤ 2 * Rstar
    linarith
  have hZ_pow_int (p : ℕ) : Integrable (fun z : ℝ => z ^ p) (normalizedSumLaw P 4) := by
    refine (integrable_const ((2 * Rstar) ^ p)).mono'
      (measurable_id.pow_const p).aestronglyMeasurable ?_
    filter_upwards [hZ_bdd] with z hz
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg z) hz p
  have hZ1 : (∫ z : ℝ, z ∂normalizedSumLaw P 4) = 0 := integral_id_normalizedSumLaw hP 4
  have hZ2 : (∫ z : ℝ, z ^ 2 ∂normalizedSumLaw P 4) = 1 :=
    integral_sq_normalizedSumLaw hP 4 (by decide)
  have hZ3 : (∫ z : ℝ, z ^ 3 ∂normalizedSumLaw P 4) =
      (1 / 2 : ℝ) * ∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ) := by
    unfold normalizedSumLaw
    rw [integral_map (measurable_normalizedSum 4).aemeasurable (by fun_prop)]
    have heq : (fun ω : Fin 4 → ℝ => normalizedSum 4 ω ^ 3) =
        fun ω => (1 / 8 : ℝ) * (∑ i : Fin 4, U i ω) ^ 3 := by
      funext ω; unfold normalizedSum U; rw [hsqrt4]; ring
    change (∫ ω, normalizedSum 4 ω ^ 3 ∂μ4) = _
    rw [heq, integral_const_mul, hS3]; ring
  have hZ4 : (∫ z : ℝ, z ^ 4 ∂normalizedSumLaw P 4) =
      ((∫ y : ℝ, y ^ 4 ∂(P : Measure ℝ)) + 9) / 4 := by
    unfold normalizedSumLaw
    rw [integral_map (measurable_normalizedSum 4).aemeasurable (by fun_prop)]
    have heq : (fun ω : Fin 4 → ℝ => normalizedSum 4 ω ^ 4) =
        fun ω => (1 / 16 : ℝ) * (∑ i : Fin 4, U i ω) ^ 4 := by
      funext ω; unfold normalizedSum U; rw [hsqrt4]; ring
    change (∫ ω, normalizedSum 4 ω ^ 4 ∂μ4) = _
    rw [heq, integral_const_mul, hS4]; ring
  have hD4_int : Integrable (fun z : ℝ => (x - z) ^ 4) (normalizedSumLaw P 4) := by
    refine (integrable_const ((|x| + 2 * Rstar) ^ 4)).mono'
      (((measurable_const.sub measurable_id).pow_const 4).aestronglyMeasurable) ?_
    filter_upwards [hZ_bdd] with z hz
    rw [Real.norm_eq_abs, abs_pow]
    have htri : |x - z| ≤ |x| + 2 * Rstar := (abs_sub x z).trans (add_le_add_right hz _)
    exact pow_le_pow_left₀ (abs_nonneg _) htri 4
  have hD2_eq : (∫ z : ℝ, (x - z) ^ 2 ∂normalizedSumLaw P 4) = x ^ 2 + 1 := by
    have hexp : (fun z : ℝ => (x - z) ^ 2) = fun z : ℝ => (x ^ 2 - 2 * x * z) + z ^ 2 := by
      funext z; ring
    have hi1 : Integrable (fun z : ℝ => x ^ 2 - 2 * x * z) (normalizedSumLaw P 4) :=
      (integrable_const _).sub ((integrable_id_normalizedSumLaw hP 4).const_mul _)
    rw [hexp, integral_add hi1 (hZ_pow_int 2),
      integral_sub (integrable_const _) ((integrable_id_normalizedSumLaw hP 4).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hZ1, hZ2]
    ring
  have hD4_eq : (∫ z : ℝ, (x - z) ^ 4 ∂normalizedSumLaw P 4) =
      x ^ 4 + 6 * x ^ 2 - 2 * x * (∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ)) +
        ((∫ y : ℝ, y ^ 4 ∂(P : Measure ℝ)) + 9) / 4 := by
    have hexp : (fun z : ℝ => (x - z) ^ 4) =
        fun z : ℝ => (((x ^ 4 - 4 * x ^ 3 * z) + 6 * x ^ 2 * z ^ 2) - 4 * x * z ^ 3) + z ^ 4 := by
      funext z; ring
    have i1 := integrable_id_normalizedSumLaw hP 4
    have i2 := hZ_pow_int 2
    have i3 := hZ_pow_int 3
    have i4 := hZ_pow_int 4
    have s1 : Integrable (fun z : ℝ => x ^ 4 - 4 * x ^ 3 * z) (normalizedSumLaw P 4) :=
      (integrable_const _).sub (i1.const_mul _)
    have s2 : Integrable (fun z : ℝ => (x ^ 4 - 4 * x ^ 3 * z) + 6 * x ^ 2 * z ^ 2)
        (normalizedSumLaw P 4) := s1.add (i2.const_mul _)
    have s3 : Integrable
        (fun z : ℝ => ((x ^ 4 - 4 * x ^ 3 * z) + 6 * x ^ 2 * z ^ 2) - 4 * x * z ^ 3)
        (normalizedSumLaw P 4) := s2.sub (i3.const_mul _)
    rw [hexp, integral_add s3 i4, integral_sub s2 (i3.const_mul _),
      integral_add s1 (i2.const_mul _), integral_sub (integrable_const _) (i1.const_mul _),
      integral_const, probReal_univ, one_smul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      hZ1, hZ2, hZ3, hZ4]
    ring
  exact ⟨hD4_int, hD2_eq, hD4_eq⟩

/-- Localized `n = 4` candidates (`|H| ≤ 4`, `ρ ≤ 46 / 25`, `|X| ≤ 17 / 4` a.e.) satisfy
`E[(H / 2 - Z)^4] < 54` (`main.tex`, line 2662). -/
theorem n4_localized_D4_lt_54 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H : ℝ} (hH : |H| ≤ 4)
    (hρ : thirdAbsoluteMoment P ≤ 46 / 25)
    (hsupp : ∀ᵐ y ∂(P : Measure ℝ), |y| ≤ (17 / 4 : ℝ)) :
    Integrable (fun z : ℝ => (H / 2 - z) ^ 4) (normalizedSumLaw P 4) ∧
      (∫ z : ℝ, (H / 2 - z) ^ 4 ∂normalizedSumLaw P 4) < 54 := by
  obtain ⟨hD4_int, _, hD4_eq⟩ :=
    integral_normalizedSumLaw_four_moments hP (by norm_num : (0 : ℝ) ≤ 17 / 4) hsupp (H / 2)
  refine ⟨hD4_int, ?_⟩
  rw [hD4_eq]
  have hx : |H / 2| ≤ 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
  have hx2 : (H / 2) ^ 2 ≤ 4 := by nlinarith [sq_abs (H / 2), abs_nonneg (H / 2)]
  have hx4 : (H / 2) ^ 4 ≤ 16 := by nlinarith [sq_nonneg ((H / 2) ^ 2)]
  have h3_le : |∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ)| ≤ 46 / 25 :=
    ((abs_integral_cube_le_min_n4 hP).trans (min_le_left _ _)).trans hρ
  have hprod_3 : -2 * (H / 2) * (∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ)) ≤ 2 * 2 * (46 / 25) := by
    have habs : |-2 * (H / 2) * (∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ))| ≤
        2 * |H / 2| * |∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ)| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
    have hle := mul_le_mul (by linarith : 2 * |H / 2| ≤ 4) h3_le (abs_nonneg _) (by norm_num)
    linarith [le_abs_self (-2 * (H / 2) * (∫ y : ℝ, y ^ 3 ∂(P : Measure ℝ)))]
  have h4_le : (∫ y : ℝ, y ^ 4 ∂(P : Measure ℝ)) ≤ (17 / 4) * (46 / 25) := by
    have := (integral_pow_four_le_min_n4 hP (by norm_num) hsupp).2.trans (min_le_left _ _)
    exact this.trans (mul_le_mul_of_nonneg_left hρ (by norm_num))
  linarith

/-- Cauchy–Schwarz bounds `E|D_x| ≤ √D_2` and `E|D_x|^3 ≤ √(D_2 D_4)` (`main.tex`, line 2660). -/
theorem integral_normalizedSumLaw_four_cauchy_schwarz {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (x : ℝ) {D4 : ℝ}
    (hD4_int : Integrable (fun z : ℝ => (x - z) ^ 4) (normalizedSumLaw P 4))
    (hD4_le : (∫ z : ℝ, (x - z) ^ 4 ∂normalizedSumLaw P 4) ≤ D4) :
    (∫ z : ℝ, |x - z| ∂normalizedSumLaw P 4) ≤ Real.sqrt (x ^ 2 + 1) ∧
      Integrable (fun z : ℝ => |x - z| ^ 3) (normalizedSumLaw P 4) ∧
      (∫ z : ℝ, |x - z| ^ 3 ∂normalizedSumLaw P 4) ≤ Real.sqrt ((x ^ 2 + 1) * D4) := by
  let μ := normalizedSumLaw P 4
  set D2 : ℝ := x ^ 2 + 1
  have hD2_pos : 0 < D2 := by dsimp [D2]; positivity
  have hsD2_pos : 0 < Real.sqrt D2 := Real.sqrt_pos.mpr hD2_pos
  have hD2_int : Integrable (fun z : ℝ => (x - z) ^ 2) μ := by
    have hexp : (fun z : ℝ => (x - z) ^ 2) = fun z : ℝ => (x ^ 2 - 2 * x * z) + z ^ 2 := by
      funext z; ring
    rw [hexp]
    exact ((integrable_const _).sub ((integrable_id_normalizedSumLaw hP 4).const_mul _)).add
      (integrable_sq_normalizedSumLaw hP 4)
  have hD2_eq : (∫ z : ℝ, (x - z) ^ 2 ∂μ) = D2 := by
    have hexp : (fun z : ℝ => (x - z) ^ 2) = fun z : ℝ => (x ^ 2 - 2 * x * z) + z ^ 2 := by
      funext z; ring
    have hi1 : Integrable (fun z : ℝ => x ^ 2 - 2 * x * z) μ :=
      (integrable_const _).sub ((integrable_id_normalizedSumLaw hP 4).const_mul _)
    rw [hexp, integral_add hi1 (integrable_sq_normalizedSumLaw hP 4),
      integral_sub (integrable_const _) ((integrable_id_normalizedSumLaw hP 4).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_id_normalizedSumLaw hP 4, integral_sq_normalizedSumLaw hP 4 (by decide)]
    dsimp [D2]; ring
  have hD1_int : Integrable (fun z : ℝ => |x - z|) μ :=
    ((integrable_const x).sub (integrable_id_normalizedSumLaw hP 4)).abs
  have hD1_le : (∫ z : ℝ, |x - z| ∂μ) ≤ Real.sqrt D2 := by
    have hpt : ∀ z : ℝ, |x - z| ≤ ((x - z) ^ 2 + D2) / (2 * Real.sqrt D2) := fun z => by
      rw [le_div_iff₀ (by positivity)]
      have hsq : Real.sqrt D2 ^ 2 = D2 := Real.sq_sqrt hD2_pos.le
      nlinarith [sq_nonneg (|x - z| - Real.sqrt D2), sq_abs (x - z)]
    have hi_sum : Integrable (fun z : ℝ => (x - z) ^ 2 + D2) μ :=
      hD2_int.add (integrable_const D2)
    have hm := integral_mono hD1_int (hi_sum.div_const _) hpt
    rw [integral_div, integral_add hD2_int (integrable_const D2), hD2_eq,
      integral_const, probReal_univ, one_smul] at hm
    refine hm.trans_eq ?_
    have hsq : Real.sqrt D2 ^ 2 = D2 := Real.sq_sqrt hD2_pos.le
    field_simp [hsD2_pos.ne']
    linarith
  have hD3_int : Integrable (fun z : ℝ => |x - z| ^ 3) μ := by
    refine (hD2_int.add hD4_int).mono'
      (((measurable_const.sub measurable_id).norm.pow_const 3).aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_pow, abs_abs]
    have hsq2 : |x - z| ^ 2 = (x - z) ^ 2 := sq_abs (x - z)
    have hsq4 : |x - z| ^ 4 = (x - z) ^ 4 := by
      calc |x - z| ^ 4 = (|x - z| ^ 2) ^ 2 := by ring
        _ = ((x - z) ^ 2) ^ 2 := by rw [hsq2]
        _ = (x - z) ^ 4 := by ring
    dsimp only [Pi.add_apply]
    rw [← hsq2, ← hsq4]
    have : 0 ≤ |x - z| ^ 2 * (|x - z| - 1) ^ 2 := by positivity
    nlinarith [abs_nonneg (x - z)]
  have hD3_le : (∫ z : ℝ, |x - z| ^ 3 ∂μ) ≤ Real.sqrt (D2 * D4) := by
    set I3 : ℝ := ∫ z : ℝ, |x - z| ^ 3 ∂μ
    have hquad_nn :
        0 ≤ ∫ z : ℝ, (I3 * |x - z| - D2 * (x - z) ^ 2) ^ 2 ∂μ :=
      integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun z : ℝ => (I3 * |x - z| - D2 * (x - z) ^ 2) ^ 2) =
        fun z : ℝ =>
          (I3 ^ 2 * (x - z) ^ 2 - 2 * I3 * D2 * |x - z| ^ 3) + D2 ^ 2 * (x - z) ^ 4 := by
      funext z
      have hsq : |x - z| ^ 2 = (x - z) ^ 2 := sq_abs (x - z)
      have h3 : |x - z| * (x - z) ^ 2 = |x - z| ^ 3 := by rw [← hsq]; ring
      calc
        (I3 * |x - z| - D2 * (x - z) ^ 2) ^ 2
          = I3 ^ 2 * |x - z| ^ 2 - 2 * I3 * D2 * (|x - z| * (x - z) ^ 2) +
              D2 ^ 2 * (x - z) ^ 4 := by ring
        _ = (I3 ^ 2 * (x - z) ^ 2 - 2 * I3 * D2 * |x - z| ^ 3) + D2 ^ 2 * (x - z) ^ 4 := by
          rw [hsq, h3]
    have hi_a : Integrable (fun z : ℝ => I3 ^ 2 * (x - z) ^ 2 - 2 * I3 * D2 * |x - z| ^ 3) μ :=
      (hD2_int.const_mul _).sub (hD3_int.const_mul _)
    rw [hexp, integral_add hi_a (hD4_int.const_mul _),
      integral_sub (hD2_int.const_mul _) (hD3_int.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hD2_eq] at hquad_nn
    change 0 ≤ I3 ^ 2 * D2 - 2 * I3 * D2 * I3 + D2 ^ 2 * ∫ z : ℝ, (x - z) ^ 4 ∂μ at hquad_nn
    have hfac :
        I3 ^ 2 * D2 - 2 * I3 * D2 * I3 + D2 ^ 2 * (∫ z : ℝ, (x - z) ^ 4 ∂μ) =
          D2 * (D2 * (∫ z : ℝ, (x - z) ^ 4 ∂μ) - I3 ^ 2) := by ring
    rw [hfac] at hquad_nn
    have hsub_nn : 0 ≤ D2 * (∫ z : ℝ, (x - z) ^ 4 ∂μ) - I3 ^ 2 :=
      nonneg_of_mul_nonneg_right hquad_nn hD2_pos
    have hI3_sq : I3 ^ 2 ≤ D2 * D4 := by
      have hm := mul_le_mul_of_nonneg_left hD4_le hD2_pos.le
      linarith
    exact Real.le_sqrt_of_sq_le hI3_sq
  exact ⟨hD1_le, hD3_int, hD3_le⟩

/-- Moment-based quadrature reserve `(42 √D_2 + 108 D_2 + 24 √(D_2 D_4)) / (12 N^2)`
(`main.tex`, line 2632). -/
def n4QuadReserveQ (N : ℕ) (D2 D4 : ℝ) : ℝ :=
  (42 * Real.sqrt D2 + 108 * D2 + 24 * Real.sqrt (D2 * D4)) / (12 * (N : ℝ) ^ 2)

private theorem panel_compensated_fubini_error {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (x : ℝ)
    (hD3_i : Integrable (fun z : ℝ => |x - z| ^ 3) (normalizedSumLaw P 4)) {a b : ℝ}
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb1 : b ≤ 1) :
    IntervalIntegrable (n4CompensatedIntegrand P x) volume a b ∧
      |(∫ t in a..b, n4CompensatedIntegrand P x t) -
          (b - a) * n4CompensatedIntegrand P x ((a + b) / 2)| ≤
        (b - a) ^ 3 / 24 *
          ∫ z : ℝ, (42 * |x - z| + 108 * (x - z) ^ 2 + 24 * |x - z| ^ 3)
            ∂normalizedSumLaw P 4 := by
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let μ : Measure ℝ := normalizedSumLaw P 4
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hS_cont : ContinuousOn prawitzScaledS (Icc 0 1) :=
    fun t ht => (prawitzScaledS_deriv_and_bounds ht).1.continuousAt.continuousWithinAt
  have hm_prod : AEStronglyMeasurable (fun p : ℝ × ℝ => n4CompensatedElem (x - p.2) p.1)
      (ν.prod μ) := by
    have hc : ContinuousOn (fun p : ℝ × ℝ => n4CompensatedElem (x - p.2) p.1)
        (Icc a b ×ˢ univ) := by
      unfold n4CompensatedElem
      have hS1 : ContinuousOn (fun p : ℝ × ℝ => prawitzScaledS p.1) (Icc a b ×ˢ univ) :=
        hS_cont.comp continuousOn_fst (fun p hp => ⟨ha0.trans hp.1.1, hp.1.2.trans hb1⟩)
      have hd_c : ContinuousOn (fun p : ℝ × ℝ => x - p.2) (Icc a b ×ˢ univ) :=
        continuousOn_const.sub continuousOn_snd
      have harg_c : ContinuousOn (fun p : ℝ × ℝ => 6 * p.1 * (x - p.2)) (Icc a b ×ˢ univ) :=
        (continuousOn_const.mul continuousOn_fst).mul hd_c
      exact ((continuousOn_const.sub continuousOn_fst).mul
        (Real.continuous_cos.comp_continuousOn harg_c)).add
        (hS1.mul ((continuousOn_const.mul hd_c).mul
          (Real.continuous_sinc.comp_continuousOn harg_c)))
    have hd_prod : ν.prod μ = (volume.prod μ).restrict (Ioc a b ×ˢ univ) := by
      have h1 : ν.prod μ = (volume.restrict (Ioc a b)).prod (μ.restrict univ) := by
        rw [Measure.restrict_univ]
      rw [h1, Measure.prod_restrict]
    rw [hd_prod]
    exact (hc.mono (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hz_dom : Integrable (fun z : ℝ => 1 + 2 * |x - z|) μ :=
    (integrable_const (1 : ℝ)).add
      ((((integrable_const x).sub (integrable_id_normalizedSumLaw hP 4)).abs).const_mul 2)
  have hdom_prod : Integrable (fun p : ℝ × ℝ => 1 + 2 * |x - p.2|) (ν.prod μ) := by
    have hm_dom : Measurable (fun p : ℝ × ℝ => 1 + 2 * |x - p.2|) := by fun_prop
    rw [integrable_prod_iff hm_dom.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun _ => hz_dom,
      integrable_const (∫ y : ℝ, ‖1 + 2 * |x - y|‖ ∂μ)⟩
  have hprod_int : Integrable (fun p : ℝ × ℝ => n4CompensatedElem (x - p.2) p.1) (ν.prod μ) := by
    refine hdom_prod.mono' hm_prod ?_
    have ht_ae : ∀ᵐ p : ℝ × ℝ ∂(ν.prod μ), p.1 ∈ Ioc a b :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [ht_ae] with p hp
    rw [Real.norm_eq_abs]
    exact abs_n4CompensatedElem_le ⟨ha0.trans hp.1.le, hp.2.trans hb1⟩ (x - p.2)
  have hint_ab : IntervalIntegrable (n4CompensatedIntegrand P x) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact hprod_int.integral_prod_left
  refine ⟨hint_ab, ?_⟩
  have hswap :
      (∫ t in a..b, n4CompensatedIntegrand P x t) =
        ∫ z : ℝ, (∫ t in a..b, n4CompensatedElem (x - z) t) ∂μ := by
    simp_rw [n4CompensatedIntegrand, intervalIntegral.integral_of_le hab]
    exact MeasureTheory.integral_integral_swap hprod_int
  have hmid_int : Integrable (fun z : ℝ => n4CompensatedElem (x - z) ((a + b) / 2)) μ :=
    integrable_n4CompensatedElem hP x ⟨by linarith, by linarith⟩
  have hslice_int : Integrable (fun z : ℝ => ∫ t in a..b, n4CompensatedElem (x - z) t) μ := by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact hprod_int.integral_prod_right
  rw [hswap, n4CompensatedIntegrand, ← integral_const_mul, ← integral_sub hslice_int
    (hmid_int.const_mul _)]
  have hM_int : Integrable
      (fun z : ℝ => (b - a) ^ 3 * (42 * |x - z| + 108 * (x - z) ^ 2 + 24 * |x - z| ^ 3) / 24)
      μ := by
    have h1 : Integrable (fun z : ℝ => |x - z|) μ :=
      ((integrable_const x).sub (integrable_id_normalizedSumLaw hP 4)).abs
    have h2 : Integrable (fun z : ℝ => (x - z) ^ 2) μ := by
      have hexp : (fun z : ℝ => (x - z) ^ 2) = fun z : ℝ => (x ^ 2 - 2 * x * z) + z ^ 2 := by
        funext z; ring
      rw [hexp]
      exact ((integrable_const _).sub ((integrable_id_normalizedSumLaw hP 4).const_mul _)).add
        (integrable_sq_normalizedSumLaw hP 4)
    exact ((((h1.const_mul 42).add (h2.const_mul 108)).add (hD3_i.const_mul 24)).const_mul
      ((b - a) ^ 3)).div_const 24
  calc
    |∫ z : ℝ, ((∫ t in a..b, n4CompensatedElem (x - z) t) -
        (b - a) * n4CompensatedElem (x - z) ((a + b) / 2)) ∂μ|
      ≤ ∫ z : ℝ, ‖(∫ t in a..b, n4CompensatedElem (x - z) t) -
          (b - a) * n4CompensatedElem (x - z) ((a + b) / 2)‖ ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (μ := μ)
            (fun z : ℝ => (∫ t in a..b, n4CompensatedElem (x - z) t) -
              (b - a) * n4CompensatedElem (x - z) ((a + b) / 2))
    _ ≤ ∫ z : ℝ,
          (b - a) ^ 3 * (42 * |x - z| + 108 * (x - z) ^ 2 + 24 * |x - z| ^ 3) / 24 ∂μ := by
        refine integral_mono_ae (hslice_int.sub (hmid_int.const_mul _)).norm hM_int
          (Eventually.of_forall fun z => ?_)
        dsimp only
        rw [Real.norm_eq_abs]
        exact abs_intervalIntegral_n4CompensatedElem_sub_midpoint_le ha0 hab hb1 (x - z)
    _ = (b - a) ^ 3 / 24 *
          ∫ z : ℝ, (42 * |x - z| + 108 * (x - z) ^ 2 + 24 * |x - z| ^ 3) ∂μ := by
        have heq :
            (fun z : ℝ =>
              (b - a) ^ 3 * (42 * |x - z| + 108 * (x - z) ^ 2 + 24 * |x - z| ^ 3) / 24) =
            fun z : ℝ =>
              ((b - a) ^ 3 / 24) * (42 * |x - z| + 108 * (x - z) ^ 2 + 24 * |x - z| ^ 3) := by
          funext z; ring
        rw [heq, integral_const_mul]

/-- **Composite `N`-panel midpoint quadrature bound on `2 J_P(H / 2)` (`main.tex`, line 2628):**
`|2 J_P(H / 2) - 1 - 2 Re ∑_{j=0}^{N-1} κ_j(H) φ_P(q_j)^4| ≤ n4QuadReserveQ N ((H / 2)^2 + 1) D_4`. -/
theorem abs_two_mul_n4MajorantJ_sub_midpoint_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {N : ℕ} (hN : 0 < N) (H : ℝ) {D4 : ℝ}
    (hD4_int : Integrable (fun z : ℝ => (H / 2 - z) ^ 4) (normalizedSumLaw P 4))
    (hD4_le : (∫ z : ℝ, (H / 2 - z) ^ 4 ∂normalizedSumLaw P 4) ≤ D4) :
    |2 * n4MajorantJ P (H / 2) - 1 -
        2 * (∑ j : Fin N, n4WeightKappa N H j * marginalCharFun P (n4NodeQ N j) ^ 4).re| ≤
      n4QuadReserveQ N ((H / 2) ^ 2 + 1) D4 := by
  set x : ℝ := H / 2
  set D2 : ℝ := x ^ 2 + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨hCS1, hD3_int, hCS3⟩ := integral_normalizedSumLaw_four_cauchy_schwarz hP x hD4_int hD4_le
  have hD1_int : Integrable (fun z : ℝ => |x - z|) (normalizedSumLaw P 4) :=
    ((integrable_const x).sub (integrable_id_normalizedSumLaw hP 4)).abs
  have hD2_int : Integrable (fun z : ℝ => (x - z) ^ 2) (normalizedSumLaw P 4) := by
    have hexp : (fun z : ℝ => (x - z) ^ 2) = fun z : ℝ => (x ^ 2 - 2 * x * z) + z ^ 2 := by
      funext z; ring
    rw [hexp]
    exact ((integrable_const _).sub ((integrable_id_normalizedSumLaw hP 4).const_mul _)).add
      (integrable_sq_normalizedSumLaw hP 4)
  have hD2_eq : (∫ z : ℝ, (x - z) ^ 2 ∂normalizedSumLaw P 4) = D2 := by
    have hexp : (fun z : ℝ => (x - z) ^ 2) = fun z : ℝ => (x ^ 2 - 2 * x * z) + z ^ 2 := by
      funext z; ring
    have hi1 : Integrable (fun z : ℝ => x ^ 2 - 2 * x * z) (normalizedSumLaw P 4) :=
      (integrable_const _).sub ((integrable_id_normalizedSumLaw hP 4).const_mul _)
    rw [hexp, integral_add hi1 (integrable_sq_normalizedSumLaw hP 4),
      integral_sub (integrable_const _) ((integrable_id_normalizedSumLaw hP 4).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_id_normalizedSumLaw hP 4, integral_sq_normalizedSumLaw hP 4 (by decide)]
    dsimp [D2]; ring
  -- Split `∫_0^1` into `N` equal panels `[j / N, (j + 1) / N]`.
  have hsplit_N :
      (∫ t in (0 : ℝ)..1, n4CompensatedIntegrand P x t) =
        ∑ j : Fin N, ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N),
          n4CompensatedIntegrand P x t := by
    have hadj : ∀ k : ℕ, k ≤ N →
        (∫ t in (0 : ℝ)..((k : ℝ) / N), n4CompensatedIntegrand P x t) =
          ∑ j ∈ Finset.range k,
            ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), n4CompensatedIntegrand P x t := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
        have hm0 : 0 ≤ (m : ℝ) / N := div_nonneg (Nat.cast_nonneg m) hN_pos.le
        have hm1 : (m : ℝ) / N ≤ ((m : ℝ) + 1) / N :=
          div_le_div_of_nonneg_right (by linarith) hN_pos.le
        have hmN : ((m : ℝ) + 1) / N ≤ 1 := by
          rw [div_le_one hN_pos]; exact_mod_cast hk
        have hi_left := (panel_compensated_fubini_error hP x hD3_int le_rfl hm0
          (hm1.trans hmN)).1
        have hi_right := (panel_compensated_fubini_error hP x hD3_int hm0 hm1 hmN).1
        have hcast : ((m + 1 : ℕ) : ℝ) / N = ((m : ℝ) + 1) / N := by push_cast; ring
        rw [hcast]
        exact (intervalIntegral.integral_add_adjacent_intervals hi_left hi_right).symm
    have h1 := hadj N le_rfl
    rw [div_self hN_pos.ne'] at h1
    rw [h1, ← Fin.sum_univ_eq_sum_range]
  -- Identify `(1 / N) * n4CompensatedIntegrand P x (n4NodeT N j)` with `(κ_j * φ_P(q_j)^4).re`.
  have hnode_eq : ∀ j : Fin N,
      (1 / (N : ℝ)) * n4CompensatedIntegrand P x (n4NodeT N j) =
        (n4WeightKappa N H j * marginalCharFun P (n4NodeQ N j) ^ 4).re := by
    intro j
    rw [n4CompensatedIntegrand_eq_re hP x (n4NodeT_mem_Ioo j)]
    unfold n4WeightKappa n4NodeQ
    have hexp_eq :
        -Complex.I * 6 * (n4NodeT N j : ℂ) * (x : ℂ) =
          -3 * Complex.I * (n4NodeT N j : ℂ) * (H : ℂ) := by
      dsimp [x]; push_cast; ring
    rw [hexp_eq]
    have hmul :
        ((1 / (N : ℝ) : ℝ) : ℂ) * prawitzKernelK2 (n4NodeT N j) *
            Complex.exp (-3 * Complex.I * (n4NodeT N j : ℂ) * (H : ℂ)) *
            marginalCharFun P (3 * n4NodeT N j) ^ 4 =
          ((1 / (N : ℝ) : ℝ) : ℂ) *
            (prawitzKernelK2 (n4NodeT N j) *
              Complex.exp (-3 * Complex.I * (n4NodeT N j : ℂ) * (H : ℂ)) *
              marginalCharFun P (3 * n4NodeT N j) ^ 4) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  have hlhs_eq :
      2 * n4MajorantJ P x - 1 -
          2 * (∑ j : Fin N, n4WeightKappa N H j * marginalCharFun P (n4NodeQ N j) ^ 4).re =
        2 * ∑ j : Fin N,
          ((∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), n4CompensatedIntegrand P x t) -
            (1 / (N : ℝ)) * n4CompensatedIntegrand P x (n4NodeT N j)) := by
    rw [n4MajorantJ_eq_intervalIntegral_compensated hP x, hsplit_N, Complex.re_sum]
    simp_rw [← hnode_eq, Finset.sum_sub_distrib]
    ring
  rw [hlhs_eq, abs_mul, abs_of_pos two_pos]
  let I_mom : ℝ :=
    ∫ z : ℝ, (42 * |x - z| + 108 * (x - z) ^ 2 + 24 * |x - z| ^ 3) ∂normalizedSumLaw P 4
  have hsum_le :
      |∑ j : Fin N,
          ((∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N), n4CompensatedIntegrand P x t) -
            (1 / (N : ℝ)) * n4CompensatedIntegrand P x (n4NodeT N j))| ≤
        ∑ _j : Fin N, ((1 / (N : ℝ)) ^ 3 / 24 * I_mom) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hj0 : 0 ≤ (j : ℝ) / N := div_nonneg (Nat.cast_nonneg j) hN_pos.le
    have hj1 : (j : ℝ) / N ≤ ((j : ℝ) + 1) / N :=
      div_le_div_of_nonneg_right (by linarith) hN_pos.le
    have hjN : ((j : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hp_err := (panel_compensated_fubini_error hP x hD3_int hj0 hj1 hjN).2
    have hlen : ((j : ℝ) + 1) / N - (j : ℝ) / N = 1 / (N : ℝ) := by
      field_simp [hN_pos.ne']; ring
    have hmid : ((j : ℝ) / N + ((j : ℝ) + 1) / N) / 2 = n4NodeT N j := by
      unfold n4NodeT; field_simp [hN_pos.ne']; ring
    rw [hlen, hmid] at hp_err
    exact hp_err
  have hI_mom_eq :
      I_mom =
        42 * (∫ z : ℝ, |x - z| ∂normalizedSumLaw P 4) +
          108 * D2 +
          24 * (∫ z : ℝ, |x - z| ^ 3 ∂normalizedSumLaw P 4) := by
    dsimp [I_mom]
    have i12 : Integrable (fun z : ℝ => 42 * |x - z| + 108 * (x - z) ^ 2)
        (normalizedSumLaw P 4) := (hD1_int.const_mul 42).add (hD2_int.const_mul 108)
    rw [integral_add i12 (hD3_int.const_mul 24),
      integral_add (hD1_int.const_mul 42) (hD2_int.const_mul 108),
      integral_const_mul, integral_const_mul, integral_const_mul, hD2_eq]
  have hI_mom_le : I_mom ≤ 42 * Real.sqrt D2 + 108 * D2 + 24 * Real.sqrt (D2 * D4) := by
    rw [hI_mom_eq]
    linarith
  calc
    2 * |∑ j : Fin N, _|
      ≤ 2 * ∑ _j : Fin N, ((1 / (N : ℝ)) ^ 3 / 24 * I_mom) :=
        mul_le_mul_of_nonneg_left hsum_le two_pos.le
    _ = I_mom / (12 * (N : ℝ) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hN_pos.ne']; ring
    _ ≤ n4QuadReserveQ N D2 D4 := by
        unfold n4QuadReserveQ
        exact div_le_div_of_nonneg_right hI_mom_le (by positivity)

/-- Complete `Q_H = min(687 / (8 N^2), ...)` midpoint quadrature reserve on `|H| ≤ 4`, `D_4 ≤ 54`
(`main.tex`, lines 2628–2632). -/
theorem abs_two_mul_n4MajorantJ_sub_midpoint_le_min_687 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {N : ℕ} (hN : 0 < N) {H : ℝ} (hH : |H| ≤ 4) {D4 : ℝ}
    (hD4_int : Integrable (fun z : ℝ => (H / 2 - z) ^ 4) (normalizedSumLaw P 4))
    (hD4_le : (∫ z : ℝ, (H / 2 - z) ^ 4 ∂normalizedSumLaw P 4) ≤ D4)
    (hD4_54 : D4 ≤ 54) :
    |2 * n4MajorantJ P (H / 2) - 1 -
        2 * (∑ j : Fin N, n4WeightKappa N H j * marginalCharFun P (n4NodeQ N j) ^ 4).re| ≤
      min (687 / (8 * (N : ℝ) ^ 2)) (n4QuadReserveQ N ((H / 2) ^ 2 + 1) D4) := by
  have hmain := abs_two_mul_n4MajorantJ_sub_midpoint_le hP hN H hD4_int hD4_le
  refine le_min (hmain.trans ?_) hmain
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hD2_le : (H / 2) ^ 2 + 1 ≤ 5 := by
    have : |H / 2| ≤ 2 := by rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]; linarith
    nlinarith [sq_abs (H / 2), abs_nonneg (H / 2)]
  have hD2_nn : 0 ≤ (H / 2) ^ 2 + 1 := by positivity
  have hs1 : Real.sqrt ((H / 2) ^ 2 + 1) ≤ Real.sqrt 5 := Real.sqrt_le_sqrt hD2_le
  have hD4_nn : 0 ≤ D4 :=
    (integral_nonneg fun z => by positivity).trans hD4_le
  have hs2 : Real.sqrt (((H / 2) ^ 2 + 1) * D4) ≤ Real.sqrt (5 * 54) :=
    Real.sqrt_le_sqrt (mul_le_mul hD2_le hD4_54 hD4_nn (by norm_num))
  have huniv := n4QuadratureUniversal_lt
  unfold n4QuadReserveQ
  have hnum :
      (42 * Real.sqrt ((H / 2) ^ 2 + 1) + 108 * ((H / 2) ^ 2 + 1) +
          24 * Real.sqrt (((H / 2) ^ 2 + 1) * D4)) / 12 ≤ 687 / 8 := by
    linarith
  calc
    (42 * Real.sqrt ((H / 2) ^ 2 + 1) + 108 * ((H / 2) ^ 2 + 1) +
        24 * Real.sqrt (((H / 2) ^ 2 + 1) * D4)) / (12 * (N : ℝ) ^ 2)
      = ((42 * Real.sqrt ((H / 2) ^ 2 + 1) + 108 * ((H / 2) ^ 2 + 1) +
          24 * Real.sqrt (((H / 2) ^ 2 + 1) * D4)) / 12) / (N : ℝ) ^ 2 := by ring
    _ ≤ (687 / 8) / (N : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 687 / (8 * (N : ℝ) ^ 2) := by ring

/-! ## 3. Smooth Discrepancy `h(H)` and `$C^2$` Threshold-Join Reserve `E_H` -/

/-- Smooth discrepancy majorant `h(H) = 2 J_P(H / 2) - 2 Φ(H / 2)` (`main.tex`, line 2673). -/
def n4SmoothDiscrepancy (P : ProbabilityMeasure ℝ) (H : ℝ) : ℝ :=
  2 * n4MajorantJ P (H / 2) - 2 * gaussianCDF (H / 2)

/-- Exact closed-form rational subinterval majorant `d_j` for `∫_{j/N}^{(j+1)/N} t^2 ‖K_2(t)‖ dt`
taking the minimum of the two polynomial antiderivatives (`main.tex`, lines 2682–2685). -/
def n4SubintervalD (N : ℕ) (j : Fin N) : ℝ :=
  let a : ℝ := (j : ℝ) / (N : ℝ)
  let b : ℝ := ((j : ℝ) + 1) / (N : ℝ)
  min ((b ^ 3 / 3 - b ^ 4 / 4 + b ^ 2 / 6) - (a ^ 3 / 3 - a ^ 4 / 4 + a ^ 2 / 6))
      ((b ^ 2 / 4 + b ^ 3 / 6 - b ^ 4 / 4) - (a ^ 2 / 4 + a ^ 3 / 6 - a ^ 4 / 4))

/-- Mesh-`1 / 8` threshold-join reserve `E_H = (B + 1 / 4) / (16 * 8^2)` (`main.tex`, line 2678). -/
def n4JoinReserveE (B : ℝ) : ℝ :=
  (B + 1 / 4) / (16 * 8 ^ 2)

/-- `2 (rawSumCDF P 4 H - Φ(H / 2)) ≤ n4SmoothDiscrepancy P H` at every real `H`, including
atoms of `S_4` (`main.tex`, line 2686). -/
theorem two_mul_rawSumCDF_four_sub_le_n4SmoothDiscrepancy {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (H : ℝ) :
    2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) ≤ n4SmoothDiscrepancy P H := by
  unfold n4SmoothDiscrepancy
  linarith [rawSumCDF_four_le_n4MajorantJ hP H]

/-- Unit-Lipschitz property `‖marginalCharFun P q₁ - marginalCharFun P q₂‖ ≤ |q₁ - q₂|`
for any `StandardizedLaw P` (`E|X| ≤ 1`, `main.tex`, line 2681). -/
theorem norm_marginalCharFun_sub_le_abs {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (q₁ q₂ : ℝ) :
    ‖marginalCharFun P q₁ - marginalCharFun P q₂‖ ≤ |q₁ - q₂| := by
  have habs_le_one : (∫ y : ℝ, |y| ∂(P : Measure ℝ)) ≤ 1 := by
    have hpt : ∀ y : ℝ, |y| ≤ (y ^ 2 + 1) / 2 := fun y => by
      nlinarith [sq_nonneg (|y| - 1), sq_abs y]
    have hi_sum : Integrable (fun y : ℝ => y ^ 2 + 1) (P : Measure ℝ) :=
      hP.integrable_sq.add (integrable_const 1)
    have hm := integral_mono hP.integrable_id.abs (hi_sum.div_const 2) hpt
    rw [integral_div, integral_add hP.integrable_sq (integrable_const 1),
      hP.second_moment_one, integral_const, probReal_univ, one_smul] at hm
    exact hm.trans_eq (by norm_num)
  unfold marginalCharFun
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real]
  have hc1 : Integrable (fun y : ℝ => Complex.exp ((q₁ : ℂ) * (y : ℂ) * Complex.I))
      (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with y
    have harg : (q₁ : ℂ) * (y : ℂ) * Complex.I = ((q₁ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hc2 : Integrable (fun y : ℝ => Complex.exp ((q₂ : ℂ) * (y : ℂ) * Complex.I))
      (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards with y
    have harg : (q₂ : ℂ) * (y : ℂ) * Complex.I = ((q₂ * y : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [← integral_sub hc1 hc2]
  calc
    ‖∫ y : ℝ, (Complex.exp ((q₁ : ℂ) * (y : ℂ) * Complex.I) -
        Complex.exp ((q₂ : ℂ) * (y : ℂ) * Complex.I)) ∂(P : Measure ℝ)‖
      ≤ ∫ y : ℝ, ‖Complex.exp ((q₁ : ℂ) * (y : ℂ) * Complex.I) -
          Complex.exp ((q₂ : ℂ) * (y : ℂ) * Complex.I)‖ ∂(P : Measure ℝ) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y : ℝ, |q₁ - q₂| * |y| ∂(P : Measure ℝ) := by
        refine integral_mono (hc1.sub hc2).norm (hP.integrable_id.abs.const_mul _) fun y => ?_
        dsimp only
        have hfac :
            Complex.exp ((q₁ : ℂ) * (y : ℂ) * Complex.I) -
                Complex.exp ((q₂ : ℂ) * (y : ℂ) * Complex.I) =
              Complex.exp (((q₂ * y : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (Complex.I * (((q₁ - q₂) * y : ℝ) : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 1
          · congr 1; push_cast; ring
          · congr 1; push_cast; ring
        rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        simpa [abs_mul] using norm_cexp_I_mul_ofReal_sub_one_le ((q₁ - q₂) * y)
    _ = |q₁ - q₂| * ∫ y : ℝ, |y| ∂(P : Measure ℝ) := integral_const_mul _ _
    _ ≤ |q₁ - q₂| * 1 := mul_le_mul_of_nonneg_left habs_le_one (abs_nonneg _)
    _ = |q₁ - q₂| := mul_one _

/-- Twice differentiability of `n4MajorantJ P` on `ℝ` (`main.tex`, line 2680). -/
theorem hasDerivAt_n4MajorantJ_twice {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (x : ℝ) :
    HasDerivAt (n4MajorantJ P) (n4MajorantJ1 P x) x ∧
      HasDerivAt (n4MajorantJ1 P) (n4MajorantJ2 P x) x := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  have : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  let F₀ : ℝ → ℝ → ℝ := fun z t =>
    (prawitzKernelK2 t *
      Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ)) *
      marginalCharFun P (3 * t) ^ 4).re
  let F₁ : ℝ → ℝ → ℝ := fun z t =>
    ((-6 * Complex.I * (t : ℂ)) * prawitzKernelK2 t *
      Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ)) *
      marginalCharFun P (3 * t) ^ 4).re
  let F₂ : ℝ → ℝ → ℝ := fun z t => -36 * t ^ 2 * F₀ z t
  have hchar_le_one : ∀ t : ℝ, ‖marginalCharFun P (3 * t) ^ 4‖ ≤ 1 := fun t => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_marginalCharFun_le_one P (3 * t))
  have hexp_one : ∀ z t : ℝ, ‖Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ))‖ = 1 := fun z t => by
    have harg : -Complex.I * 6 * (t : ℂ) * (z : ℂ) = ((-(6 * t * z) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hK2_inv : ∀ {t : ℝ}, t ∈ Ioo (0 : ℝ) 1 → ‖prawitzKernelK2 t‖ ≤ 2 / t := by
    intro t ht
    unfold prawitzKernelK2
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      2 * ‖prawitzKernelK t‖ ≤ 2 * (1 / t) :=
        mul_le_mul_of_nonneg_left (norm_prawitzKernelK_le_inv ht) two_pos.le
      _ = 2 / t := by ring
  have hd_cexp : ∀ z t : ℝ,
      HasDerivAt (fun w : ℝ => Complex.exp (-Complex.I * 6 * (t : ℂ) * (w : ℂ)))
        ((-6 * Complex.I * (t : ℂ)) * Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ))) z := by
    intro z t
    have hl : HasDerivAt (fun w : ℝ => -Complex.I * 6 * (t : ℂ) * (w : ℂ))
        (-6 * Complex.I * (t : ℂ)) z := by
      have hc : HasDerivAt (fun w : ℝ => (w : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
      exact (hc.const_mul (-Complex.I * 6 * (t : ℂ))).congr_deriv (by ring)
    exact (hl.cexp).congr_deriv (by ring)
  have hd_F₀ : ∀ z t : ℝ, HasDerivAt (fun w : ℝ => F₀ w t) (F₁ z t) z := by
    intro z t
    dsimp [F₀, F₁]
    have hc := ((hd_cexp z t).const_mul (prawitzKernelK2 t)).mul_const
      (marginalCharFun P (3 * t) ^ 4)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hc
    exact hre.congr_deriv (by simp; ring)
  have hd_F₁ : ∀ z t : ℝ, HasDerivAt (fun w : ℝ => F₁ w t) (F₂ z t) z := by
    intro z t
    dsimp [F₁, F₂, F₀]
    have hc := ((hd_cexp z t).const_mul ((-6 * Complex.I * (t : ℂ)) * prawitzKernelK2 t)).mul_const
      (marginalCharFun P (3 * t) ^ 4)
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z hc
    refine hre.congr_deriv ?_
    change (Complex.reCLM _) = _
    have hmul :
        ((-6 * Complex.I * (t : ℂ)) * prawitzKernelK2 t *
            (-6 * Complex.I * (t : ℂ) * Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ))) *
            marginalCharFun P (3 * t) ^ 4) =
          ((-36 * t ^ 2 : ℝ) : ℂ) *
            (prawitzKernelK2 t *
              Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ)) *
              marginalCharFun P (3 * t) ^ 4) := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    change (((-6 * Complex.I * (t : ℂ)) * prawitzKernelK2 t *
        (-6 * Complex.I * (t : ℂ) * Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ))) *
        marginalCharFun P (3 * t) ^ 4)).re = _
    rw [hmul, Complex.re_ofReal_mul]
  have hm_char4 : Measurable (fun t : ℝ => marginalCharFun P (3 * t) ^ 4) :=
    (((continuous_marginalCharFun P).comp (continuous_const.mul continuous_id)).pow 4).measurable
  have hm_exp : ∀ z : ℝ, Measurable (fun t : ℝ => Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ))) :=
    fun z => by fun_prop
  have hm_F₀_m : ∀ z : ℝ, Measurable (F₀ z) := fun z =>
    Complex.continuous_re.measurable.comp
      ((measurable_prawitzKernelK2.mul (hm_exp z)).mul hm_char4)
  have hm_F₀ : ∀ z : ℝ, AEStronglyMeasurable (F₀ z) ν := fun z =>
    (hm_F₀_m z).aestronglyMeasurable
  have hm_F₁ : ∀ z : ℝ, AEStronglyMeasurable (F₁ z) ν := fun z => by
    have hm_t : Measurable (fun t : ℝ => (-6 * Complex.I * (t : ℂ))) := by fun_prop
    exact (Complex.continuous_re.measurable.comp
      (((hm_t.mul measurable_prawitzKernelK2).mul (hm_exp z)).mul hm_char4)).aestronglyMeasurable
  have hm_F₂ : AEStronglyMeasurable (F₂ x) ν := by
    exact (((measurable_const.mul (measurable_id.pow_const 2)).mul (hm_F₀_m x))).aestronglyMeasurable
  have hint_F₀ : Integrable (F₀ x) ν := by
    have h1 := integrableOn_re_prawitzKernelK_mul_charFun (normalizedSumLaw P 4)
      (integrable_id_normalizedSumLaw_of_integrable hP.integrable_id 4) x (A := 6) (by norm_num)
    refine (h1.const_mul 2).congr (Eventually.of_forall fun t => ?_)
    dsimp [F₀]
    rw [charFun_normalizedSumLaw_four_six_mul]
    unfold prawitzKernelK2
    have hmul :
        (2 * prawitzKernelK t) * Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
            marginalCharFun P (3 * t) ^ 4 =
          ((2 : ℝ) : ℂ) *
            (prawitzKernelK t * Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
              marginalCharFun P (3 * t) ^ 4) := by push_cast; ring
    rw [hmul, Complex.re_ofReal_mul]
  have hb_F₁ : ∀ᵐ t ∂ν, ∀ z ∈ Metric.ball x 1, ‖F₁ z t‖ ≤ (12 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z _
    dsimp [F₁]
    refine (Complex.abs_re_le_norm _).trans ?_
    have h6I : ‖(-6 * Complex.I : ℂ)‖ = 6 := by simp
    rw [norm_mul, norm_mul, norm_mul, norm_mul, h6I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos ht.1, hexp_one z t, mul_one]
    have h1 : 6 * t * ‖prawitzKernelK2 t‖ ≤ 12 := by
      have ht0 : 0 < t := ht.1
      have hk := hK2_inv ht
      have hm := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 6 * t)
      have heq : 6 * t * (2 / t) = 12 := by field_simp [ht0.ne']; ring
      linarith
    have hc := hchar_le_one t
    nlinarith [norm_nonneg (marginalCharFun P (3 * t) ^ 4)]
  have hb_F₂ : ∀ᵐ t ∂ν, ∀ z ∈ Metric.ball x 1, ‖F₂ z t‖ ≤ (48 : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht z _
    dsimp [F₂, F₀]
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 36),
      abs_of_nonneg (sq_nonneg t)]
    have hre_le :
        |(prawitzKernelK2 t * Complex.exp (-Complex.I * 6 * (t : ℂ) * (z : ℂ)) *
            marginalCharFun P (3 * t) ^ 4).re| ≤ ‖prawitzKernelK2 t‖ := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, hexp_one z t, mul_one]
      have hc := hchar_le_one t
      nlinarith [norm_nonneg (prawitzKernelK2 t)]
    have hsqK := (sq_mul_norm_prawitzKernelK2_le_min ht).trans (min_le_left _ _)
    have htk : t ^ 2 * (1 - t) + t / 3 ≤ 4 / 3 := by nlinarith [ht.1, ht.2, sq_nonneg t]
    have hm1 := mul_le_mul_of_nonneg_left hre_le (by positivity : 0 ≤ 36 * t ^ 2)
    nlinarith
  have hdom1 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := F₀) (F' := F₁) (bound := fun _ => (12 : ℝ))
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall hm_F₀) hint_F₀ (hm_F₁ x) hb_F₁ (integrable_const _)
    (Eventually.of_forall fun t z _ => hd_F₀ z t)
  have hdom2 := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := ν) (F := F₁) (F' := F₂) (bound := fun _ => (48 : ℝ))
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall hm_F₁) hdom1.1 hm_F₂ hb_F₂ (integrable_const _)
    (Eventually.of_forall fun t z _ => hd_F₁ z t)
  refine ⟨?_, hdom2.2⟩
  unfold n4MajorantJ n4MajorantJ1
  exact ((hasDerivAt_const x (1 / 2 : ℝ)).fun_add hdom1.2).congr_deriv (by ring)

/-- Subinterval bound `|J_P''(x)| ≤ 36 ∑_{j=0}^{N-1} d_j P_j^4` where
`P_j = min(1, a_j + E_j + 3 / (2 N))` (`main.tex`, lines 2680–2685). -/
theorem abs_n4MajorantJ2_le_sum {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℕ} (hN : 0 < N) (a E : Fin N → ℝ)
    (ha : ∀ j : Fin N, ‖marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j)‖ ≤ a j)
    (hE : ∀ j : Fin N,
      ‖marginalCharFun P (n4NodeQ N j) - marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j)‖ ≤ E j)
    (x : ℝ) :
    let Pj : Fin N → ℝ := fun j => min 1 (a j + E j + 3 / (2 * (N : ℝ)))
    |n4MajorantJ2 P x| ≤ 36 * ∑ j : Fin N, n4SubintervalD N j * Pj j ^ 4 := by
  dsimp only
  let Pj : Fin N → ℝ := fun j => min 1 (a j + E j + 3 / (2 * (N : ℝ)))
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hPj_nn : ∀ j : Fin N, 0 ≤ Pj j := fun j => by
    dsimp [Pj]
    refine le_min zero_le_one ?_
    have ha0 : 0 ≤ a j := (norm_nonneg _).trans (ha j)
    have hE0 : 0 ≤ E j := (norm_nonneg _).trans (hE j)
    positivity
  -- Bound `|J_P''(x)|` by `36 * ∫_{0..1} k_min(t) * ‖φ_P(3 t)‖^4 dt`.
  let kmin : ℝ → ℝ := fun t =>
    min (t ^ 2 * (1 - t) + t / 3) (t ^ 2 * (1 - t) + t * (1 - t) / 2)
  have hkmin_cont : Continuous kmin := by dsimp [kmin]; fun_prop
  have hphi_cont : Continuous (fun t : ℝ => ‖marginalCharFun P (3 * t)‖ ^ 4) := by
    have hlip : LipschitzWith 3 (fun t : ℝ => marginalCharFun P (3 * t)) := by
      refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
      rw [dist_eq_norm, Real.dist_eq]
      have h := norm_marginalCharFun_sub_le_abs hP (3 * t₁) (3 * t₂)
      have heq : |3 * t₁ - 3 * t₂| = 3 * |t₁ - t₂| := by
        rw [show 3 * t₁ - 3 * t₂ = 3 * (t₁ - t₂) by ring, abs_mul, abs_of_pos (by norm_num)]
      simpa [heq] using h
    exact (hlip.continuous.norm).pow 4
  have hint_prod : Continuous (fun t : ℝ => kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4) :=
    hkmin_cont.mul hphi_cont
  have hJ2_int_le :
      |n4MajorantJ2 P x| ≤
        36 * ∫ t in (0 : ℝ)..1, kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4 := by
    unfold n4MajorantJ2
    let g₂ : ℝ → ℝ := fun t =>
      -36 * t ^ 2 *
        (prawitzKernelK2 t *
          Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
          marginalCharFun P (3 * t) ^ 4).re
    have hg₂_meas : Measurable g₂ := by
      have hm_c : Measurable (fun t : ℝ => marginalCharFun P (3 * t) ^ 4) :=
        (((continuous_marginalCharFun P).comp (continuous_const.mul continuous_id)).pow 4).measurable
      have hm_e : Measurable (fun t : ℝ => Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ))) := by
        fun_prop
      exact (measurable_const.mul (measurable_id.pow_const 2)).mul
        (Complex.continuous_re.measurable.comp ((measurable_prawitzKernelK2.mul hm_e).mul hm_c))
    have hF2_int : IntegrableOn g₂ (Ioo (0 : ℝ) 1) := by
      refine ((hint_prod.const_mul 36).integrableOn_Icc.mono_set Ioo_subset_Icc_self).mono'
        hg₂_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      dsimp [g₂]
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 36),
        abs_of_nonneg (sq_nonneg t)]
      have hre :
          |(prawitzKernelK2 t *
              Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
              marginalCharFun P (3 * t) ^ 4).re| ≤
            ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (3 * t)‖ ^ 4 := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_pow]
        have harg : -Complex.I * 6 * (t : ℂ) * (x : ℂ) = ((-(6 * t * x) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hm1 := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 36 * t ^ 2)
      have hm2 := mul_le_mul_of_nonneg_right (sq_mul_norm_prawitzKernelK2_le_min ht)
        (by positivity : 0 ≤ 36 * ‖marginalCharFun P (3 * t)‖ ^ 4)
      dsimp [kmin]
      linarith
    change |∫ t in Ioo (0 : ℝ) 1, g₂ t| ≤ _
    calc
      |∫ t in Ioo (0 : ℝ) 1, g₂ t|
        ≤ ∫ t in Ioo (0 : ℝ) 1, ‖g₂ t‖ := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Ioo (0 : ℝ) 1)) g₂
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, 36 * (kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4) := by
          refine integral_mono_ae hF2_int.norm
            ((hint_prod.const_mul 36).integrableOn_Icc.mono_set Ioo_subset_Icc_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          dsimp [g₂]
          rw [abs_mul, abs_mul, abs_neg,
            abs_of_pos (by norm_num : (0 : ℝ) < 36), abs_of_nonneg (sq_nonneg t)]
          have hre :
              |(prawitzKernelK2 t *
                  Complex.exp (-Complex.I * 6 * (t : ℂ) * (x : ℂ)) *
                  marginalCharFun P (3 * t) ^ 4).re| ≤
                ‖prawitzKernelK2 t‖ * ‖marginalCharFun P (3 * t)‖ ^ 4 := by
            refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, norm_mul, norm_pow]
            have harg : -Complex.I * 6 * (t : ℂ) * (x : ℂ) =
                ((-(6 * t * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
          have hm1 := mul_le_mul_of_nonneg_left hre (by positivity : 0 ≤ 36 * t ^ 2)
          have hm2 := mul_le_mul_of_nonneg_right (sq_mul_norm_prawitzKernelK2_le_min ht)
            (by positivity : 0 ≤ 36 * ‖marginalCharFun P (3 * t)‖ ^ 4)
          dsimp [kmin]
          linarith
      _ = 36 * ∫ t in (0 : ℝ)..1, kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4 := by
          rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (zero_le_one' ℝ)]
  refine hJ2_int_le.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  -- Split `∫_{0..1}` into `N` panels and bound on each panel.
  have hsplit :
      (∫ t in (0 : ℝ)..1, kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4) =
        ∑ j : Fin N, ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N),
          kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4 := by
    have hadj : ∀ k : ℕ, k ≤ N →
        (∫ t in (0 : ℝ)..((k : ℝ) / N), kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4) =
          ∑ j ∈ Finset.range k,
            ∫ t in ((j : ℝ) / N)..(((j : ℝ) + 1) / N),
              kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4 := by
      intro k hk
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hk)]
        have hcast : ((m + 1 : ℕ) : ℝ) / N = ((m : ℝ) + 1) / N := by push_cast; ring
        rw [hcast]
        exact (intervalIntegral.integral_add_adjacent_intervals
          (hint_prod.intervalIntegrable _ _) (hint_prod.intervalIntegrable _ _)).symm
    have h1 := hadj N le_rfl
    rw [div_self hN_pos.ne'] at h1
    rw [h1, ← Fin.sum_univ_eq_sum_range]
  rw [hsplit]
  refine Finset.sum_le_sum fun j _ => ?_
  set aj : ℝ := (j : ℝ) / N
  set bj : ℝ := ((j : ℝ) + 1) / N
  have haj0 : 0 ≤ aj := div_nonneg (Nat.cast_nonneg j) hN_pos.le
  have habj : aj ≤ bj := div_le_div_of_nonneg_right (by linarith) hN_pos.le
  have hbj1 : bj ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast (Nat.succ_le_of_lt j.isLt))
  -- On `[aj, bj]`, `‖marginalCharFun P (3 t)‖ ≤ Pj j`.
  have hphi_panel : ∀ t ∈ Icc aj bj, ‖marginalCharFun P (3 * t)‖ ^ 4 ≤ Pj j ^ 4 := by
    intro t ht
    refine pow_le_pow_left₀ (norm_nonneg _)
      (le_min (norm_marginalCharFun_le_one P (3 * t)) ?_) 4
    have hlip := norm_marginalCharFun_sub_le_abs hP (3 * t) (n4NodeQ N j)
    have hmid : |3 * t - n4NodeQ N j| ≤ 3 / (2 * (N : ℝ)) := by
      unfold n4NodeQ n4NodeT
      have h1 : aj ≤ t := ht.1
      have h2 : t ≤ bj := ht.2
      dsimp [aj, bj] at h1 h2
      have hlo : -(1 / (2 * (N : ℝ))) ≤ t - ((j : ℝ) + 1 / 2) / N := by
        have : (j : ℝ) / N - ((j : ℝ) + 1 / 2) / N = -(1 / (2 * (N : ℝ))) := by
          field_simp [hN_pos.ne']; ring
        linarith
      have hhi : t - ((j : ℝ) + 1 / 2) / N ≤ 1 / (2 * (N : ℝ)) := by
        have : ((j : ℝ) + 1) / N - ((j : ℝ) + 1 / 2) / N = 1 / (2 * (N : ℝ)) := by
          field_simp [hN_pos.ne']; ring
        linarith
      have habs_t : |t - ((j : ℝ) + 1 / 2) / N| ≤ 1 / (2 * (N : ℝ)) := abs_le.mpr ⟨hlo, hhi⟩
      have heq : 3 * t - 3 * (((j : ℝ) + 1 / 2) / N) = 3 * (t - ((j : ℝ) + 1 / 2) / N) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hm3 := mul_le_mul_of_nonneg_left habs_t (by norm_num : (0 : ℝ) ≤ 3)
      linarith [show 3 * (1 / (2 * (N : ℝ))) = 3 / (2 * (N : ℝ)) by ring]
    have htri1 := norm_add_le (marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j))
      (marginalCharFun P (n4NodeQ N j) - marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j))
    rw [add_sub_cancel] at htri1
    have htri2 := norm_add_le (marginalCharFun P (n4NodeQ N j))
      (marginalCharFun P (3 * t) - marginalCharFun P (n4NodeQ N j))
    rw [add_sub_cancel] at htri2
    linarith [ha j, hE j]
  have hkmin_int_le : (∫ t in aj..bj, kmin t) ≤ n4SubintervalD N j := by
    unfold n4SubintervalD
    dsimp only
    refine le_min ?_ ?_
    · have hmono :
          (∫ t in aj..bj, kmin t) ≤ ∫ t in aj..bj, (t ^ 2 * (1 - t) + t / 3) :=
        intervalIntegral.integral_mono_on habj (hkmin_cont.intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => min_le_left _ _
      refine hmono.trans_eq ?_
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 3 / 3 - s ^ 4 / 4 + s ^ 2 / 6)
          (t ^ 2 * (1 - t) + t / 3) t := fun t => by
        have p1 := (hasDerivAt_pow 3 t).div_const 3
        have p2 := (hasDerivAt_pow 4 t).div_const 4
        have p3 := (hasDerivAt_pow 2 t).div_const 6
        exact ((p1.fun_sub p2).fun_add p3).congr_deriv (by ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
    · have hmono :
          (∫ t in aj..bj, kmin t) ≤ ∫ t in aj..bj, (t ^ 2 * (1 - t) + t * (1 - t) / 2) :=
        intervalIntegral.integral_mono_on habj (hkmin_cont.intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) fun t _ => min_le_right _ _
      refine hmono.trans_eq ?_
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 4 + s ^ 3 / 6 - s ^ 4 / 4)
          (t ^ 2 * (1 - t) + t * (1 - t) / 2) t := fun t => by
        have p1 := (hasDerivAt_pow 2 t).div_const 4
        have p2 := (hasDerivAt_pow 3 t).div_const 6
        have p3 := (hasDerivAt_pow 4 t).div_const 4
        exact ((p1.fun_add p2).fun_sub p3).congr_deriv (by ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
  calc
    (∫ t in aj..bj, kmin t * ‖marginalCharFun P (3 * t)‖ ^ 4)
      ≤ ∫ t in aj..bj, kmin t * Pj j ^ 4 := by
        refine intervalIntegral.integral_mono_on habj (hint_prod.intervalIntegrable _ _)
          ((hkmin_cont.mul_const _).intervalIntegrable _ _) fun t ht => ?_
        have ht01 : t ∈ Icc (0 : ℝ) 1 := ⟨haj0.trans ht.1, ht.2.trans hbj1⟩
        have hk_nn : 0 ≤ kmin t := le_min
          (by nlinarith [ht01.1, ht01.2, sq_nonneg t])
          (by nlinarith [ht01.1, ht01.2, sq_nonneg t])
        exact mul_le_mul_of_nonneg_left (hphi_panel t ht) hk_nn
    _ = (∫ t in aj..bj, kmin t) * Pj j ^ 4 := intervalIntegral.integral_mul_const _ _
    _ ≤ n4SubintervalD N j * Pj j ^ 4 :=
        mul_le_mul_of_nonneg_right hkmin_int_le (pow_nonneg (hPj_nn j) 4)

/-- **Closed-event threshold-join inequality (`main.tex`, lines 2672–2688):**
on any raw threshold interval `H ∈ [H₀, H₁]` of width `H₁ - H₀ ≤ 1 / 8`, if
`|n4MajorantJ2 P x| ≤ B` (`0 ≤ B`), then
`2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) ≤ max (h H₀) (h H₁) + n4JoinReserveE B`
holds at every `H ∈ [H₀, H₁]` (including atoms of `S_4`). -/
theorem two_mul_rawSumCDF_four_sub_le_max_endpoints_add_joinReserve {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {H₀ H₁ B : ℝ}
    (hH₀₁ : H₀ ≤ H₁) (hstep : H₁ - H₀ ≤ 1 / 8) (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Icc (H₀ / 2) (H₁ / 2), |n4MajorantJ2 P x| ≤ B)
    {H : ℝ} (hH : H ∈ Icc H₀ H₁) :
    2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) ≤
      max (n4SmoothDiscrepancy P H₀) (n4SmoothDiscrepancy P H₁) + n4JoinReserveE B := by
  refine (two_mul_rawSumCDF_four_sub_le_n4SmoothDiscrepancy hP H).trans ?_
  let h₁ : ℝ → ℝ := fun z => n4MajorantJ1 P (z / 2) - gaussianPDFReal 0 1 (z / 2)
  let h₂ : ℝ → ℝ := fun z => (n4MajorantJ2 P (z / 2) - gaussianDensityD1 (z / 2)) / 2
  have hh_d1 : ∀ z : ℝ, HasDerivAt (n4SmoothDiscrepancy P) (h₁ z) z := fun z => by
    unfold n4SmoothDiscrepancy
    have hl : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) z :=
      ((hasDerivAt_id z).div_const 2).congr_deriv (by ring)
    have hdJ := HasDerivAt.comp z (hasDerivAt_n4MajorantJ_twice hP (z / 2)).1 hl
    have hdG := HasDerivAt.comp z (hasDerivAt_gaussianCDF (z / 2)) hl
    have p1 : HasDerivAt (fun w : ℝ => 2 * n4MajorantJ P (w / 2)) (n4MajorantJ1 P (z / 2)) z := by
      simpa [Function.comp_def] using (hdJ.const_mul 2).congr_deriv (by ring)
    have p2 : HasDerivAt (fun w : ℝ => 2 * gaussianCDF (w / 2)) (gaussianPDFReal 0 1 (z / 2)) z := by
      simpa [Function.comp_def] using (hdG.const_mul 2).congr_deriv (by ring)
    exact p1.fun_sub p2
  have hh_d2 : ∀ z : ℝ, HasDerivAt h₁ (h₂ z) z := fun z => by
    dsimp [h₁, h₂]
    have hl : HasDerivAt (fun w : ℝ => w / 2) (1 / 2) z :=
      ((hasDerivAt_id z).div_const 2).congr_deriv (by ring)
    have hdJ1 : HasDerivAt (fun w : ℝ => n4MajorantJ1 P (w / 2))
        (n4MajorantJ2 P (z / 2) / 2) z := by
      simpa [Function.comp_def] using
        (HasDerivAt.comp z (hasDerivAt_n4MajorantJ_twice hP (z / 2)).2 hl).congr_deriv (by ring)
    have hdG1 : HasDerivAt (fun w : ℝ => gaussianPDFReal 0 1 (w / 2))
        (gaussianDensityD1 (z / 2) / 2) z := by
      have hd_pdf : HasDerivAt (gaussianPDFReal 0 1) (gaussianDensityD1 (z / 2)) (z / 2) := by
        have hd1 := hasDerivAt_gaussianScaledD1_x (w := 1) zero_lt_one (z / 2)
        have hfun : gaussianScaledD1 1 = gaussianPDFReal 0 1 := by
          funext w; unfold gaussianScaledD1; simp
        have hval : gaussianScaledD2 1 (z / 2) = gaussianDensityD1 (z / 2) := by
          unfold gaussianScaledD2; simp
        rwa [hfun, hval] at hd1
      simpa [Function.comp_def] using (HasDerivAt.comp z hd_pdf hl).congr_deriv (by ring)
    exact (hdJ1.fun_sub hdG1).congr_deriv (by ring)
  have hh_b2 : ∀ z ∈ Icc H₀ H₁, |h₂ z| ≤ (B + 1 / 4) / 2 := by
    intro z hz
    dsimp [h₂]
    rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
    have hz2 : z / 2 ∈ Icc (H₀ / 2) (H₁ / 2) := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have htri := abs_sub (n4MajorantJ2 P (z / 2)) (gaussianDensityD1 (z / 2))
    have h1 := hB (z / 2) hz2
    have h2 := (abs_gaussianDensityD1_lt_quarter (z / 2)).le
    linarith
  have hc2 := c2_le_max_endpoints_add hH₀₁ (by positivity : 0 ≤ (B + 1 / 4) / 2)
    (fun z hz => hh_d1 z) (fun z hz => hh_d2 z) hh_b2 hH
  refine hc2.trans ?_
  unfold n4JoinReserveE
  have hsq : (H₁ - H₀) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hH₀₁) hstep 2
  have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (B + 1 / 4) / 2)
  linarith

/-! ## 4. Assembled Low-Excess Inequality `(j:finite:n4low)` and Convex Endpoint Sufficiency -/

/-- Exact algebraic decomposition of the doubled midpoint sum at threshold `H` into the reference
score `C_H(Q)`, the retained signed linear response, and the nonlinear/unretained fourth-power
differences (`main.tex`, lines 2667–2669). -/
theorem n4_midpoint_fourPower_decomp {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℕ} (ℒ : Finset (Fin N)) (H : ℝ) :
    let g : Fin N → ℂ := fun j => marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j)
    let ψ : Fin N → ℂ := fun j => marginalCharFun P (n4NodeQ N j)
    let κ : Fin N → ℂ := n4WeightKappa N H
    1 + 2 * (∑ j : Fin N, κ j * ψ j ^ 4).re - 2 * gaussianCDF (H / 2) =
      n4RefScoreC P hP N H +
        2 * (∑ j ∈ ℒ, 4 * κ j * g j ^ 3 * (ψ j - g j)).re +
        2 * ((∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j)).re +
          (∑ j ∈ Finset.univ \ ℒ, κ j * (ψ j ^ 4 - g j ^ 4)).re) := by
  dsimp only
  let g : Fin N → ℂ := fun j => marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j)
  let ψ : Fin N → ℂ := fun j => marginalCharFun P (n4NodeQ N j)
  let κ : Fin N → ℂ := n4WeightKappa N H
  have hdisj : Disjoint ℒ (Finset.univ \ ℒ) := disjoint_sdiff_self_right
  have hunion : ℒ ∪ (Finset.univ \ ℒ) = (Finset.univ : Finset (Fin N)) :=
    Finset.union_sdiff_of_subset (Finset.subset_univ ℒ)
  have hsum_eq :
      (∑ j : Fin N, κ j * ψ j ^ 4) =
        (∑ j : Fin N, κ j * g j ^ 4) +
          (∑ j ∈ ℒ, 4 * κ j * g j ^ 3 * (ψ j - g j)) +
          ((∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j)) +
            (∑ j ∈ Finset.univ \ ℒ, κ j * (ψ j ^ 4 - g j ^ 4))) := by
    conv_lhs => rw [← hunion, Finset.sum_union hdisj]
    conv_rhs => arg 1; arg 1; rw [← hunion, Finset.sum_union hdisj]
    have hL :
        (∑ j ∈ ℒ, κ j * ψ j ^ 4) =
          (∑ j ∈ ℒ, κ j * g j ^ 4) +
            (∑ j ∈ ℒ, 4 * κ j * g j ^ 3 * (ψ j - g j)) +
            (∑ j ∈ ℒ, κ j * twoDiskRemainder (g j) (ψ j)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold twoDiskRemainder
      ring
    have hU :
        (∑ j ∈ Finset.univ \ ℒ, κ j * ψ j ^ 4) =
          (∑ j ∈ Finset.univ \ ℒ, κ j * g j ^ 4) +
            (∑ j ∈ Finset.univ \ ℒ, κ j * (ψ j ^ 4 - g j ^ 4)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hL, hU]
    ring
  unfold n4RefScoreC
  change 1 + 2 * (∑ j : Fin N, κ j * ψ j ^ 4).re - 2 * gaussianCDF (H / 2) =
    (1 + 2 * (∑ j : Fin N, κ j * g j ^ 4).re - 2 * gaussianCDF (H / 2)) + _ + _
  rw [hsum_eq, Complex.add_re, Complex.add_re, Complex.add_re]
  ring

/-- Single-grid-point doubled discrepancy bound (`main.tex`, lines 2697–2705):
at a fixed grid threshold `H'`, combining `C_{H'}(Q) - T r ≤ M`, quadrature reserve `Q_res`,
linear response bound `Γ`, and nonlinear/unretained bound `R_2` yields
`n4SmoothDiscrepancy P H' - T ρ ≤ M + Q_res + 2 Γ + 2 R_2 - T (ρ - r)`. -/
theorem n4SmoothDiscrepancy_sub_target_le {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℕ} (ℒ : Finset (Fin N)) (H' T M Q_res Γ R2 : ℝ)
    (hquad :
      |2 * n4MajorantJ P (H' / 2) - 1 -
          2 * (∑ j : Fin N, n4WeightKappa N H' j * marginalCharFun P (n4NodeQ N j) ^ 4).re| ≤
        Q_res)
    (href : n4RefScoreC P hP N H' - T * n4RefR P ≤ M)
    (hlin :
      (∑ j ∈ ℒ, 4 * n4WeightKappa N H' j *
          marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
          (marginalCharFun P (n4NodeQ N j) -
            marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j))).re ≤ Γ)
    (hnonlin :
      |(∑ j ∈ ℒ, n4WeightKappa N H' j *
          twoDiskRemainder (marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j))
            (marginalCharFun P (n4NodeQ N j))).re +
        (∑ j ∈ Finset.univ \ ℒ, n4WeightKappa N H' j *
          (marginalCharFun P (n4NodeQ N j) ^ 4 -
            marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 4)).re| ≤ R2) :
    n4SmoothDiscrepancy P H' - T * thirdAbsoluteMoment P ≤
      M + Q_res + 2 * Γ + 2 * R2 - T * (thirdAbsoluteMoment P - n4RefR P) := by
  have hq_up := (abs_le.mp hquad).2
  have hdecomp := n4_midpoint_fourPower_decomp hP ℒ H'
  dsimp only at hdecomp
  have hnr_up := le_abs_self _ |>.trans hnonlin
  unfold n4SmoothDiscrepancy
  linarith

/-- **Complete low-excess inequality `(j:finite:n4low)` (`main.tex`, eq. 2704):**
for `H ∈ [H₀, H₁]` (`H₁ - H₀ ≤ 1 / 8`), `|n4MajorantJ2 P| ≤ B` (`0 ≤ B`), and endpoint bounds
at `H₀` and `H₁`,
`2 (rawSumCDF P 4 H - Φ(H / 2)) - T ρ ≤ M_H + Q_H + E_H + 2 Γ_H(η) + 2 R_2(η) - T η`
holds at every `H ∈ [H₀, H₁]` (including atoms of `S_4`), where `η = thirdAbsoluteMoment P - n4RefR P`. -/
theorem n4_low_excess_bound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H₀ H₁ B T M_H Q_H : ℝ} (Γ_H R_2 : ℝ → ℝ)
    (hH₀₁ : H₀ ≤ H₁) (hstep : H₁ - H₀ ≤ 1 / 8) (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ Icc (H₀ / 2) (H₁ / 2), |n4MajorantJ2 P x| ≤ B)
    (hend₀ :
      n4SmoothDiscrepancy P H₀ - T * thirdAbsoluteMoment P ≤
        M_H + Q_H + 2 * Γ_H (thirdAbsoluteMoment P - n4RefR P) +
          2 * R_2 (thirdAbsoluteMoment P - n4RefR P) -
          T * (thirdAbsoluteMoment P - n4RefR P))
    (hend₁ :
      n4SmoothDiscrepancy P H₁ - T * thirdAbsoluteMoment P ≤
        M_H + Q_H + 2 * Γ_H (thirdAbsoluteMoment P - n4RefR P) +
          2 * R_2 (thirdAbsoluteMoment P - n4RefR P) -
          T * (thirdAbsoluteMoment P - n4RefR P))
    {H : ℝ} (hH : H ∈ Icc H₀ H₁) :
    let η := thirdAbsoluteMoment P - n4RefR P
    2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) - T * thirdAbsoluteMoment P ≤
      M_H + Q_H + n4JoinReserveE B + 2 * Γ_H η + 2 * R_2 η - T * η := by
  dsimp only
  have hjoin := two_mul_rawSumCDF_four_sub_le_max_endpoints_add_joinReserve
    hP hH₀₁ hstep hB0 hB hH
  have hmax :
      max (n4SmoothDiscrepancy P H₀) (n4SmoothDiscrepancy P H₁) - T * thirdAbsoluteMoment P ≤
        M_H + Q_H + 2 * Γ_H (thirdAbsoluteMoment P - n4RefR P) +
          2 * R_2 (thirdAbsoluteMoment P - n4RefR P) -
          T * (thirdAbsoluteMoment P - n4RefR P) := by
    rcases max_choice (n4SmoothDiscrepancy P H₀) (n4SmoothDiscrepancy P H₁) with h | h <;>
      rwa [h]
  linarith

/-- **Convex endpoint test for `(j:finite:n4low)` (`main.tex`, lines 2706–2708):**
when `Γ_H(η) = γ_0 + S_H * η` is affine and `R_2` is convex on `[L, U]`, strict negativity of
`P_H(η) := M_H + Q_H + E_H + 2(γ_0 + S_H η) + 2 R_2(η) - T η` at the two endpoints `L` and `U`
implies `2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) < T * thirdAbsoluteMoment P` throughout
`η ∈ [L, U]`. -/
theorem n4_low_excess_lt_of_convex_endpoints {P : ProbabilityMeasure ℝ}
    {L U M_H Q_H E_H γ₀ S_H T H : ℝ} {R_2 : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Icc L U) R_2)
    (hη : thirdAbsoluteMoment P - n4RefR P ∈ Icc L U)
    (hlow :
      2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) - T * thirdAbsoluteMoment P ≤
        M_H + Q_H + E_H +
          2 * (γ₀ + S_H * (thirdAbsoluteMoment P - n4RefR P)) +
          2 * R_2 (thirdAbsoluteMoment P - n4RefR P) -
          T * (thirdAbsoluteMoment P - n4RefR P))
    (hL_neg : M_H + Q_H + E_H + 2 * (γ₀ + S_H * L) + 2 * R_2 L - T * L < 0)
    (hU_neg : M_H + Q_H + E_H + 2 * (γ₀ + S_H * U) + 2 * R_2 U - T * U < 0) :
    2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) < T * thirdAbsoluteMoment P := by
  set η : ℝ := thirdAbsoluteMoment P - n4RefR P
  let P_H : ℝ → ℝ := fun z => M_H + Q_H + E_H + 2 * (γ₀ + S_H * z) + 2 * R_2 z - T * z
  suffices hneg : P_H η < 0 by linarith
  by_cases hLU : L = U
  · have hηL : η = L := le_antisymm (hη.2.trans hLU.symm.le) hη.1
    rw [hηL]; exact hL_neg
  · have hL_lt_U : L < U := lt_of_le_of_ne (hη.1.trans hη.2) hLU
    have hUL_pos : 0 < U - L := sub_pos.mpr hL_lt_U
    let a : ℝ := (U - η) / (U - L)
    let b : ℝ := (η - L) / (U - L)
    have ha : 0 ≤ a := div_nonneg (by linarith [hη.2]) hUL_pos.le
    have hb : 0 ≤ b := div_nonneg (by linarith [hη.1]) hUL_pos.le
    have hab : a + b = 1 := by dsimp [a, b]; field_simp [hUL_pos.ne']; ring
    have hcomb : a * L + b * U = η := by dsimp [a, b]; field_simp [hUL_pos.ne']; ring
    have hR2_le : R_2 η ≤ a * R_2 L + b * R_2 U := by
      rw [← hcomb]
      simpa [smul_eq_mul] using
        hconv.2 (left_mem_Icc.mpr hL_lt_U.le) (right_mem_Icc.mpr hL_lt_U.le) ha hb hab
    have hPH_le : P_H η ≤ a * P_H L + b * P_H U := by
      dsimp [P_H]
      have hlin : a * L + b * U = η := hcomb
      have h1 : a + b = 1 := hab
      linear_combination (2 : ℝ) * hR2_le + (2 * S_H - T) * hlin.symm +
        (M_H + Q_H + E_H + 2 * γ₀) * h1.symm
    have hmax_neg : a * P_H L + b * P_H U < 0 := by
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [← ha0, hb1]; linarith
      · have hm1 : a * P_H L < 0 := mul_neg_of_pos_of_neg ha_pos hL_neg
        have hm2 : b * P_H U ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb hU_neg.le
        linarith
    exact hPH_le.trans_lt hmax_neg

/-! ## 5. Large-Excess Sign-Count Cantelli, Outer Tails, and Shevtsova-Free `c_S` Exclusion -/

/-- Atom-preserving sign-mass enclosure (`main.tex`, line 2714):
for every `StandardizedLaw P` (with arbitrary zero atom `P {0} ≥ 0`),
`p = (P : Measure ℝ).real (Ici 0)` satisfies
`p ∈ [w (1 - β) / 2, 1 - w (1 + β) / 2] ⊆ (0, 1)`. -/
theorem n4SignMass_mem_Icc {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let p := (P : Measure ℝ).real (Ici (0 : ℝ))
    let w := n4RefW P
    let β := signedSecondMoment P
    p ∈ Icc (w * (1 - β) / 2) (1 - w * (1 + β) / 2) ∧ p ∈ Ioo (0 : ℝ) 1 := by
  dsimp only
  set p : ℝ := (P : Measure ℝ).real (Ici (0 : ℝ))
  set w : ℝ := n4RefW P
  set β : ℝ := signedSecondMoment P
  set u : ℝ := halfAbsMean P
  have hw_pos : 0 < w := hP.n4RefW_mem_Ioc.1
  have hβ_abs : |β| < 1 := hP.abs_signedSecondMoment_lt_one
  have h1mβ : 0 < 1 - β := by linarith [(abs_lt.mp hβ_abs).2]
  have h1pβ : 0 < 1 + β := by linarith [(abs_lt.mp hβ_abs).1]
  have hv_pos_eq : posSecondMoment P = (1 + β) / 2 := posSecondMoment_eq hP
  have hv_neg_eq : negSecondMoment P = (1 - β) / 2 := negSecondMoment_eq hP
  have hw_def : w = 4 * u ^ 2 / (1 - β ^ 2) := rfl
  have hp_pos_prob : w * (1 - β) / 2 ≤ (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    have hcs := hP.halfAbsMean_sq_le_pos_prob_mul_second
    change u ^ 2 ≤ (P : Measure ℝ).real (Ioi 0) * posSecondMoment P at hcs
    rw [hv_pos_eq] at hcs
    have hsimp : w * (1 - β) / 2 = u ^ 2 / ((1 + β) / 2) := by
      rw [hw_def]
      have hden : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
      rw [hden]
      field_simp [h1mβ.ne', h1pβ.ne']; ring
    rw [hsimp, div_le_iff₀ (by positivity)]
    linarith
  have hp_lo : w * (1 - β) / 2 ≤ p :=
    hp_pos_prob.trans (measureReal_mono Ioi_subset_Ici_self)
  have hq_neg_prob : w * (1 + β) / 2 ≤ (P : Measure ℝ).real (Iio (0 : ℝ)) := by
    have hcs := hP.halfAbsMean_sq_le_neg_prob_mul_second
    change u ^ 2 ≤ (P : Measure ℝ).real (Iio 0) * negSecondMoment P at hcs
    rw [hv_neg_eq] at hcs
    have hsimp : w * (1 + β) / 2 = u ^ 2 / ((1 - β) / 2) := by
      rw [hw_def]
      have hden : 1 - β ^ 2 = (1 - β) * (1 + β) := by ring
      rw [hden]
      field_simp [h1mβ.ne', h1pβ.ne']; ring
    rw [hsimp, div_le_iff₀ (by positivity)]
    linarith
  have hp_compl : p + (P : Measure ℝ).real (Iio (0 : ℝ)) = 1 := by
    dsimp [p]
    rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]
    ring
  have hp_hi : p ≤ 1 - w * (1 + β) / 2 := by linarith
  exact ⟨⟨hp_lo, hp_hi⟩, ⟨lt_of_lt_of_le (by positivity) hp_lo,
    lt_of_le_of_lt hp_hi (by linarith [mul_pos hw_pos h1pβ])⟩⟩

/-- Conditional normalized mean `\mu_j = u (j - 4 p) / (2 p (1 - p))` of `S_4 / 2` given `j`
summands in `X ≥ 0` (`main.tex`, line 2717). -/
def n4CondMeanMu (P : ProbabilityMeasure ℝ) (j : ℕ) : ℝ :=
  let p := (P : Measure ℝ).real (Ici (0 : ℝ))
  halfAbsMean P * ((j : ℝ) - 4 * p) / (2 * p * (1 - p))

/-- Conditional normalized variance `V_j` of `S_4 / 2` given `j` summands in `X ≥ 0`
(`main.tex`, line 2718). -/
def n4CondVarV (P : ProbabilityMeasure ℝ) (j : ℕ) : ℝ :=
  let p := (P : Measure ℝ).real (Ici (0 : ℝ))
  let u := halfAbsMean P
  (1 / 4 : ℝ) *
    ((j : ℝ) * (posSecondMoment P / p - u ^ 2 / p ^ 2) +
      ((4 - j : ℕ) : ℝ) * (negSecondMoment P / (1 - p) - u ^ 2 / (1 - p) ^ 2))

/-- **Conditional sign-count Cantelli mixture bound (`main.tex`, lines 2712–2721):**
for every `StandardizedLaw P` (retaining arbitrary atoms at `0` and `H`) and every `H : ℝ`,
with `x = H / 2` and `p = (P : Measure ℝ).real (Ici 0)`,
`rawSumCDF P 4 H ≤ ∑_{j=0}^4 C(4, j) p^j (1 - p)^{4 - j} * (if μ_j ≤ x then 1 else V_j / (V_j + (μ_j - x)^2))`. -/
theorem rawSumCDF_four_le_signCountCantelli {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (H : ℝ) :
    let p := (P : Measure ℝ).real (Ici (0 : ℝ))
    let x := H / 2
    rawSumCDF P 4 H ≤
      ∑ j ∈ Finset.range 5,
        (Nat.choose 4 j : ℝ) * p ^ j * (1 - p) ^ (4 - j) *
          (if n4CondMeanMu P j ≤ x then 1
           else n4CondVarV P j / (n4CondVarV P j + (n4CondMeanMu P j - x) ^ 2)) := by
  dsimp only
  let S : Set ℝ := Ici (0 : ℝ)
  have hS : MeasurableSet S := measurableSet_Ici
  set p : ℝ := (P : Measure ℝ).real S
  set u : ℝ := halfAbsMean P
  obtain ⟨_, hp_ioo⟩ := n4SignMass_mem_Icc hP
  have hp_pos : 0 < p := hp_ioo.1
  have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
  have hu_pos : 0 < u := hP.halfAbsMean_pos
  have hPS_coe : (P S : ℝ) = p := by
    dsimp [p]
    simp [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  have hPSc_coe : (P Sᶜ : ℝ) = 1 - p := by
    have hw : (P Sᶜ : ℝ) + (P S : ℝ) = 1 := by
      exact_mod_cast BerryEsseen.Mixture.partition_masses_add P S hS
    linarith
  have hPS_ne : P S ≠ 0 := by
    intro h0; rw [h0, NNReal.coe_zero] at hPS_coe; linarith
  have hPSc_ne : P Sᶜ ≠ 0 := by
    intro h0; rw [h0, NNReal.coe_zero] at hPSc_coe; linarith
  set a : ℝ := -u / (1 - p)
  set d : ℝ := u / (p * (1 - p))
  have hd_pos : 0 < d := by dsimp [d]; positivity
  have had : a + d = u / p := by
    dsimp [a, d]; field_simp [hp_pos.ne', h1mp_pos.ne']; ring
  -- Component means and second moments on `S = Ici 0` and `Sᶜ = Iio 0`.
  have hm_S : (∫ y : ℝ, y ∂(BerryEsseen.Mixture.partitionComponent P S : Measure ℝ)) = u / p := by
    have h1 : (∫ y in S, y ∂(P : Measure ℝ)) =
        p * ∫ y : ℝ, y ∂(BerryEsseen.Mixture.partitionComponent P S : Measure ℝ) := by
      rw [← BerryEsseen.Mixture.mass_smul_partitionComponent P S,
        integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hPS_coe]
    have h2 : (∫ y in S, y ∂(P : Measure ℝ)) = u := by
      dsimp [u, S]
      unfold halfAbsMean
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · simp [not_le.mpr hy, not_lt.mpr hy.le]
      · simp
      · simp [hy.le, hy]
    rw [h2] at h1
    exact (eq_div_iff hp_pos.ne').mpr (by linarith)
  have hm_Sc : (∫ y : ℝ, y ∂(BerryEsseen.Mixture.partitionComponent P Sᶜ : Measure ℝ)) = a := by
    have hsum := BerryEsseen.Mixture.integral_marginal_partition P S hS hP.integrable_id
    rw [hP.mean_zero, hPS_coe, hPSc_coe, hm_S] at hsum
    have hmul : p * (u / p) = u := mul_div_cancel₀ u hp_pos.ne'
    dsimp [a]
    exact (eq_div_iff h1mp_pos.ne').mpr (by linarith)
  have hv_S :
      (∫ y : ℝ, y ^ 2 ∂(BerryEsseen.Mixture.partitionComponent P S : Measure ℝ)) =
        posSecondMoment P / p := by
    have h1 : (∫ y in S, y ^ 2 ∂(P : Measure ℝ)) =
        p * ∫ y : ℝ, y ^ 2 ∂(BerryEsseen.Mixture.partitionComponent P S : Measure ℝ) := by
      rw [← BerryEsseen.Mixture.mass_smul_partitionComponent P S,
        integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hPS_coe]
    have h2 : (∫ y in S, y ^ 2 ∂(P : Measure ℝ)) = posSecondMoment P := by
      dsimp [S]
      unfold posSecondMoment
      rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      rcases lt_trichotomy y 0 with hy | rfl | hy
      · simp [not_le.mpr hy, not_lt.mpr hy.le]
      · simp
      · simp [hy.le, hy]
    rw [h2] at h1
    exact (eq_div_iff hp_pos.ne').mpr (by linarith)
  have hv_Sc :
      (∫ y : ℝ, y ^ 2 ∂(BerryEsseen.Mixture.partitionComponent P Sᶜ : Measure ℝ)) =
        negSecondMoment P / (1 - p) := by
    have hsum := BerryEsseen.Mixture.integral_marginal_partition P S hS hP.integrable_sq
    rw [hP.second_moment_one, hPS_coe, hPSc_coe, hv_S,
      mul_div_cancel₀ _ hp_pos.ne'] at hsum
    have hv_tot := posSecondMoment_add_negSecondMoment hP
    exact (eq_div_iff h1mp_pos.ne').mpr (by linarith)
  -- Mixture identity for `rawSumCDF P 4 H`.
  let ν₀ := BerryEsseen.Mixture.partitionNoise P Sᶜ a d
  let ν₁ := BerryEsseen.Mixture.partitionNoise P S (a + d) d
  have hmix := BerryEsseen.Mixture.original_iid_closedProbability_commonNoise P S hS a d hd_pos 4 H
  dsimp only at hmix
  unfold rawSumCDF
  rw [hmix]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj4 : j ≤ 4 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hbw : (BerryEsseen.Mixture.binomialWeight 4 (P Sᶜ) (P S) j : ℝ) =
      (Nat.choose 4 j : ℝ) * p ^ j * (1 - p) ^ (4 - j) := by
    unfold BerryEsseen.Mixture.binomialWeight
    push_cast
    rw [hPS_coe, hPSc_coe]
  rw [hbw]
  have hbw_nn : 0 ≤ (Nat.choose 4 j : ℝ) * p ^ j * (1 - p) ^ (4 - j) := by positivity
  refine mul_le_mul_of_nonneg_left ?_ hbw_nn
  -- Centering and variance of `Y_j = (d / 2) * commonNoiseSum 4 j`.
  have hmean₀ : (∫ y : ℝ, y ∂ν₀) = 0 := by
    dsimp [ν₀]
    rw [← hm_Sc]
    exact BerryEsseen.Mixture.integral_partitionNoise_centered P Sᶜ hPSc_ne hP.integrable_id d
  have hmean₁ : (∫ y : ℝ, y ∂ν₁) = 0 := by
    dsimp [ν₁]
    rw [had, ← hm_S]
    exact BerryEsseen.Mixture.integral_partitionNoise_centered P S hPS_ne hP.integrable_id d
  have hint_sq₀ := BerryEsseen.Mixture.partitionNoise_integrable_sq P Sᶜ hPSc_ne
    hP.integrable_id hP.integrable_sq a d
  have hint_sq₁ := BerryEsseen.Mixture.partitionNoise_integrable_sq P S hPS_ne
    hP.integrable_id hP.integrable_sq (a + d) d
  have hsec₀ := BerryEsseen.Mixture.partitionNoise_second_moment P Sᶜ hPSc_ne
    hP.integrable_id hP.integrable_sq a d hd_pos.ne'
  have hsec₁ := BerryEsseen.Mixture.partitionNoise_second_moment P S hPS_ne
    hP.integrable_id hP.integrable_sq (a + d) d hd_pos.ne'
  rw [hm_Sc, hv_Sc] at hsec₀
  rw [hm_S, hv_S] at hsec₁
  let μ_pair := BerryEsseen.Mixture.pairedNoiseLaw ν₀ ν₁ 4
  let W_j : (Fin 4 → ℝ × ℝ) → ℝ := fun ω =>
    (d / 2) * commonNoiseSum 4 j (fun i => (ω i).1) (fun i => (ω i).2)
  have hWj_meas : Measurable W_j := by
    dsimp [W_j]
    exact measurable_const.mul (measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) j)
  let μ_W : Measure ℝ := μ_pair.map W_j
  have : IsProbabilityMeasure μ_W :=
    ⟨by rw [Measure.map_apply hWj_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  -- Event equivalence: `commonCountPosition 4 j ≤ (H - 4 a) / d ↔ W_j ≤ H / 2 - μ_j`.
  have hevent :
      {ω : Fin 4 → ℝ × ℝ |
          commonCountPosition 4 j (fun i => (ω i).1) (fun i => (ω i).2) ≤
            (H - (4 : ℕ) * a) / d} =
        W_j ⁻¹' Iic (H / 2 - n4CondMeanMu P j) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Iic, commonCountPosition, W_j,
      n4CondMeanMu]
    change (j : ℝ) + commonNoiseSum 4 j _ _ ≤ (H - 4 * a) / d ↔
      d / 2 * commonNoiseSum 4 j _ _ ≤
        H / 2 - u * ((j : ℝ) - 4 * p) / (2 * p * (1 - p))
    set S_ω := commonNoiseSum 4 j (fun i => (ω i).1) (fun i => (ω i).2)
    have hthr : (H - 4 * a) / d - (j : ℝ) =
        (H / 2 - u * ((j : ℝ) - 4 * p) / (2 * p * (1 - p))) / (d / 2) := by
      dsimp [a, d]
      field_simp [hp_pos.ne', h1mp_pos.ne', hu_pos.ne']
      ring
    constructor
    · intro hle
      have h1 : S_ω ≤ (H - 4 * a) / d - (j : ℝ) := by linarith
      rw [hthr, le_div_iff₀ (half_pos hd_pos)] at h1
      linarith
    · intro hle
      have h1 : S_ω ≤ (H / 2 - u * ((j : ℝ) - 4 * p) / (2 * p * (1 - p))) / (d / 2) :=
        (le_div_iff₀' (half_pos hd_pos)).mpr hle
      rw [← hthr] at h1
      linarith
  have hprob_eq :
      μ_pair.real {ω | commonCountPosition 4 j
          (fun i => (ω i).1) (fun i => (ω i).2) ≤ (H - (4 : ℕ) * a) / d} =
        closedCDF μ_W (H / 2 - n4CondMeanMu P j) := by
    rw [hevent]
    unfold closedCDF μ_W
    rw [map_measureReal_apply hWj_meas measurableSet_Iic]
  rw [hprob_eq]
  split_ifs with hmu
  · exact measureReal_le_one
  · have hlt : H / 2 < n4CondMeanMu P j := lt_of_not_ge hmu
    have hvar_W : (∫ y : ℝ, y ^ 2 ∂μ_W) = n4CondVarV P j := by
      dsimp [μ_W]
      rw [integral_map hWj_meas.aemeasurable (by fun_prop)]
      have heq : (fun ω => W_j ω ^ 2) =
          fun ω => (d ^ 2 / 4) * (commonNoiseSum 4 j
            (fun i => (ω i).1) (fun i => (ω i).2)) ^ 2 := by
        funext ω; dsimp [W_j]; ring
      rw [heq, integral_const_mul,
        BerryEsseen.Mixture.commonNoiseSum_second_moment ν₀ ν₁ hint_sq₀ hint_sq₁
          hmean₀ hmean₁ 4 j hj4]
      unfold n4CondVarV
      dsimp only
      change d ^ 2 / 4 * (((4 - j : ℕ) : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₀) +
          (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₁)) =
        1 / 4 * ((j : ℝ) * (posSecondMoment P / p - u ^ 2 / p ^ 2) +
          ((4 - j : ℕ) : ℝ) * (negSecondMoment P / (1 - p) - u ^ 2 / (1 - p) ^ 2))
      have hd0 : d ^ 2 * (∫ x : ℝ, x ^ 2 ∂ν₀) = negSecondMoment P / (1 - p) - u ^ 2 / (1 - p) ^ 2 := by
        have : a ^ 2 - 2 * a * a = -(u ^ 2 / (1 - p) ^ 2) := by
          dsimp [a]; field_simp [h1mp_pos.ne']; ring
        linarith [hsec₀]
      have hd1 : d ^ 2 * (∫ x : ℝ, x ^ 2 ∂ν₁) = posSecondMoment P / p - u ^ 2 / p ^ 2 := by
        have hquad : -2 * (a + d) * (u / p) + (a + d) ^ 2 = -(u ^ 2 / p ^ 2) := by
          rw [had]; ring
        linarith [hsec₁, hquad]
      calc
        d ^ 2 / 4 * (((4 - j : ℕ) : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₀) + (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₁))
          = (1 / 4 : ℝ) * ((j : ℝ) * (d ^ 2 * ∫ x : ℝ, x ^ 2 ∂ν₁) +
              ((4 - j : ℕ) : ℝ) * (d ^ 2 * ∫ x : ℝ, x ^ 2 ∂ν₀)) := by ring
        _ = _ := by rw [hd0, hd1]
    have hV_nn : 0 ≤ n4CondVarV P j := by
      rw [← hvar_W]
      exact integral_nonneg fun y => sq_nonneg y
    have hsq_int : Integrable (fun y : ℝ => y ^ 2) μ_W := by
      dsimp [μ_W]
      rw [integrable_map_measure (by fun_prop) hWj_meas.aemeasurable]
      change Integrable (fun ω => W_j ω ^ 2) μ_pair
      have heq : (fun ω => W_j ω ^ 2) =
          fun ω => (d / 2) ^ 2 * (commonNoiseSum 4 j
            (fun i => (ω i).1) (fun i => (ω i).2)) ^ 2 := by funext ω; dsimp [W_j]; ring
      rw [heq]
      have hcoord_int : ∀ i : Fin 4, Integrable
          (fun ω : Fin 4 → ℝ × ℝ => (if i.val < j then (ω i).2 else (ω i).1) ^ 2) μ_pair := by
        intro i
        split
        · exact (BerryEsseen.Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ 4 i).integrable_comp_of_integrable
            hint_sq₁
        · exact (BerryEsseen.Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ 4 i).integrable_comp_of_integrable
            hint_sq₀
      have hmem : ∀ i : Fin 4, MemLp
          (fun ω : Fin 4 → ℝ × ℝ => if i.val < j then (ω i).2 else (ω i).1) 2 μ_pair := by
        intro i
        refine (memLp_two_iff_integrable_sq ?_).mpr (hcoord_int i)
        split
        · exact (measurable_snd.comp (measurable_pi_apply i)).aestronglyMeasurable
        · exact (measurable_fst.comp (measurable_pi_apply i)).aestronglyMeasurable
      have hsum_lp : MemLp
          (∑ i : Fin 4, fun ω : Fin 4 → ℝ × ℝ => if i.val < j then (ω i).2 else (ω i).1) 2 μ_pair :=
        memLp_finsetSum Finset.univ fun i _ => hmem i
      have hsum_sq := hsum_lp.integrable_sq
      have hfun_eq :
          (fun ω : Fin 4 → ℝ × ℝ =>
            ((∑ i : Fin 4, fun ω' : Fin 4 → ℝ × ℝ => if i.val < j then (ω' i).2 else (ω' i).1) ω) ^ 2) =
          fun ω => (commonNoiseSum 4 j (fun i => (ω i).1) (fun i => (ω i).2)) ^ 2 := by
        funext ω; simp [Finset.sum_apply, commonNoiseSum]
      rw [hfun_eq] at hsum_sq
      exact hsum_sq.const_mul _
    have hid_int : Integrable (fun y : ℝ => y) μ_W := integrable_id_of_integrable_sq hsq_int
    have hmean_W : (∫ y : ℝ, y ∂μ_W) = 0 := by
      dsimp [μ_W]
      rw [integral_map hWj_meas.aemeasurable (by fun_prop)]
      dsimp [W_j, commonNoiseSum]
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ => by
        split
        · exact (BerryEsseen.Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ 4 i).integrable_comp_of_integrable
            (BerryEsseen.Mixture.partitionNoise_integrable P S hPS_ne hP.integrable_id (a + d) d)
        · exact (BerryEsseen.Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ 4 i).integrable_comp_of_integrable
            (BerryEsseen.Mixture.partitionNoise_integrable P Sᶜ hPSc_ne hP.integrable_id a d)]
      have h0 : ∀ i : Fin 4,
          (∫ ω : Fin 4 → ℝ × ℝ, (if i.val < j then (ω i).2 else (ω i).1) ∂μ_pair) = 0 := by
        intro i
        split
        · have hp_m := BerryEsseen.Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ 4 i
          have hi := integral_map (f := fun y : ℝ => y) hp_m.aemeasurable (by fun_prop)
          rw [hp_m.map_eq] at hi; exact hi.symm.trans hmean₁
        · have hp_m := BerryEsseen.Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ 4 i
          have hi := integral_map (f := fun y : ℝ => y) hp_m.aemeasurable (by fun_prop)
          rw [hp_m.map_eq] at hi; exact hi.symm.trans hmean₀
      simp [h0]
    have hcant := closedCDF_le_cantelli_of_var μ_W hid_int hsq_int hmean_W hV_nn
      (sub_pos.mpr hlt).le (add_pos_of_nonneg_of_pos hV_nn (sq_pos_of_pos (sub_pos.mpr hlt)))
      hvar_W.le
    have hneg_eq : -(n4CondMeanMu P j - H / 2) = H / 2 - n4CondMeanMu P j := by ring
    rwa [hneg_eq] at hcant

/-- Outer-tail bound (`main.tex`, line 2731): on `H ≤ -4` or `25 / 8 ≤ H`,
`2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) ≤ 2 / 5` for every `StandardizedLaw P`. -/
theorem two_mul_rawSumCDF_four_sub_le_two_fifths_of_outer_tail {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {H : ℝ} (hH : H ≤ -4 ∨ (25 / 8 : ℝ) ≤ H) :
    2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) ≤ 2 / 5 := by
  rcases hH with hlo | hhi
  · have hc := hP.rawSumCDF_le_cantelli_neg (n := 4) (by decide) (by linarith)
    have hH2 : (16 : ℝ) ≤ H ^ 2 := by nlinarith
    have h15 : ((4 : ℕ) : ℝ) / ((4 : ℕ) + H ^ 2) ≤ 1 / 5 := by
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hg_nn : 0 ≤ gaussianCDF (H / 2) := gaussianCDF_nonneg _
    linarith [hc.trans h15]
  · have h1 : rawSumCDF P 4 H ≤ 1 := measureReal_le_one
    have hg_mono : gaussianCDF (25 / 16 : ℝ) ≤ gaussianCDF (H / 2) :=
      gaussianCDF_mono (by linarith)
    have hg_gt := four_fifths_lt_gaussianCDF_25_16
    linarith

/-- Large-excess Cantelli score exclusion (`main.tex`, lines 2723–2733):
if `2 (rawSumCDF P 4 H - Φ(H / 2)) ≤ d_i`, `r_i ≤ n4RefR P`, `0 < T`, and
`d_i / T - r_i < thirdAbsoluteMoment P - n4RefR P`, then the normalized four-summand ratio at `H`
is strictly below `T`. -/
theorem n4_large_excess_cantelli_score_lt {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {H d_i r_i T : ℝ} (hT : 0 < T)
    (hd : 2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) ≤ d_i)
    (hr : r_i ≤ n4RefR P)
    (hη : d_i / T - r_i < thirdAbsoluteMoment P - n4RefR P) :
    Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) < T := by
  have hρ_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hs4]
  have hdi_lt : d_i < T * thirdAbsoluteMoment P := by
    have hlt' : d_i < thirdAbsoluteMoment P * T := (div_lt_iff₀ hT).mp (by linarith)
    linarith
  have hnum_lt : 2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) < T * thirdAbsoluteMoment P :=
    hd.trans_lt hdi_lt
  have heq : 2 / thirdAbsoluteMoment P * (rawSumCDF P 4 H - gaussianCDF (H / 2)) =
      2 * (rawSumCDF P 4 H - gaussianCDF (H / 2)) / thirdAbsoluteMoment P := by ring
  rw [heq, div_lt_iff₀ hρ_pos]
  exact hnum_lt

/-- **Shevtsova-free large-excess `c_S` exclusion (`main.tex`, lines 2733–2740):**
under `optimalConstant 3 ≤ finiteConstK3`, `(256 / 625 : ℝ) < optimalConstant 4`, and a positive
closed-CDF maximizing pair `(P, H)` for `optimalConstant 4`, any cell lower bound `r_B ≤ n4RefR P`
forces `thirdAbsoluteMoment P - n4RefR P < 979013 / 533000 - r_B` (and hence `< c_S`). -/
theorem n4_large_excess_cS_lt_of_attains
    (hK3 : optimalConstant 3 ≤ finiteConstK3)
    (hC4 : (256 / 625 : ℝ) < optimalConstant 4)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H r_B : ℝ}
    (hmax : Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) = optimalConstant 4)
    (hr_B : r_B ≤ n4RefR P) :
    thirdAbsoluteMoment P - n4RefR P < (979013 / 533000 : ℝ) - r_B := by
  have hρ_lt := (n4_optimizer_localization_unrestricted hK3 hC4 hP hmax).1
  linarith

end BerryEsseen
