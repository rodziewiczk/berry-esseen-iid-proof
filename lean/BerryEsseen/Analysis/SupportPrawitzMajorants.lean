module

public import BerryEsseen.Analysis.ComplexPowerRectangle
public import BerryEsseen.Analysis.PrawitzCellMajorants
public import BerryEsseen.Analysis.RadialFourthMoment
public import BerryEsseen.Probability.FourSummandLocalization
public import BerryEsseen.Probability.SupportEnvelope

/-!
# Bounded-Support Two-Corner Prawitz Majorants (`j:finite:small-fourier`)

Analytic and probability majorants supporting verified bounded-support two-corner
Prawitz quadrature (`j:finite:small-fourier`, `j:finite:two-corners`,
`j:fourier:surrogate`, and `j:local:moments`):

1. **Bounded-support real-part bounds on `marginalCharFun P u`:**
   - `StandardizedLaw.re_marginalCharFun_le_quartic`:
     `(marginalCharFun P u).re ≤ 1 - u^2 / 2 + M_4 * u^4 / 24` under `fourthMoment P ≤ M_4`.
   - `StandardizedLaw.re_marginalCharFun_ge_sextic`:
     `1 - u^2 / 2 + ρ_l^2 * u^4 * (1 - R^2 * u^2 / 30) / 24 ≤ (marginalCharFun P u).re`
     under `∀ᵐ x ∂P, |x| ≤ R`, `0 ≤ ρ_l ≤ thirdAbsoluteMoment P`, and `R^2 * u^2 ≤ 30`.
2. **Direct `(h, |β|)` subcell feasibility and bounded-support surrogate bounds:**
   - `StandardizedLaw.surrogateZeta_eq_one_sub_sq_div`:
     `surrogateZeta P = (1 - signedSecondMoment P ^ 2) / absFirstMoment P` (valid with arbitrary
     atom mass at `0`).
   - `StandardizedLaw.inv_thirdAbsoluteMoment_le_absFirstMoment` and
     `StandardizedLaw.sq_signedSecondMoment_le_min`:
     `1 / thirdAbsoluteMoment P ≤ absFirstMoment P ≤ 1` and
     `|signedSecondMoment P|^2 ≤ min (1 - hLo^2) (r * hHi - 1)`.
   - Bounded-support ceilings on `D = thirdAbsoluteMoment P + surrogateEta P`.
3. **Division-free linear-witness signwise Hankel `fourthMoment` ceiling:**
   - `StandardizedLaw.fourthMoment_le_signwise_hankel_linear` for any `0 ≤ t ≤ s` via
     `pos_hankel_bounds` + `neg_hankel_bounds` + `reflectedLaw` symmetry.
4. **Convex-trapezoid + second-derivative quadrature for `max (F₀ t) (F₁ t)`:**
   - `setIntegral_Ioc_max_le_two_corner_quad`.
5. **Symbolically `u^3`-divided degree-17 Taylor polynomials and `j = 0, 1, 2`
   remainder bounds** for `(1 - u^2 / 2 - exp(-u^2 / 2)) / u^3` and
   `(cos u - (1 - u^2 / 2)) / u^3` on `u = c * t > 0`.
6. **Cancellation-free `(qRe_k, qIm_k)` recurrence (`twoCornerQPair`)** connecting
   to `ComplexPowerRectangle.norm_sq_complex_pow_sub_le_max_two_corners`.
7. **Optimizer polynomial support contractions (`n ≥ 4` and `n = 4`):**
   - Universal closed-form bound `|y| < 2 * r + 5 / 2` for `4 ≤ n`, `ρ ≤ r`
     (`support_abs_lt_two_mul_add_five_halves_of_attains`), and refined `n = 4`
     bounds (`R = 9 / 2, 5, 6`) up to the Cantelli threshold `27 / 10`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace BerryEsseen

/-! ## 1. Bounded-Support Real-Part Enclosures for `marginalCharFun` -/

/-- Global quartic upper bound `(marginalCharFun P u).re ≤ 1 - u^2 / 2 + M₄ * u^4 / 24`
whenever `fourthMoment P ≤ M₄`. -/
theorem StandardizedLaw.re_marginalCharFun_le_quartic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M₄ : ℝ} (hM₄ : fourthMoment P ≤ M₄) (u : ℝ) :
    (marginalCharFun P u).re ≤ 1 - u ^ 2 / 2 + M₄ * u ^ 4 / 24 := by
  rw [re_marginalCharFun_eq_integral_cos]
  have hi_cos : Integrable (fun x : ℝ => Real.cos (u * x)) (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hi_0 : Integrable (fun _ : ℝ => (1 : ℝ)) (P : Measure ℝ) := integrable_const 1
  have hi_2 : Integrable (fun x : ℝ => (-(u ^ 2 / 2)) * x ^ 2) (P : Measure ℝ) :=
    hP.integrable_sq.const_mul _
  have hi_4 : Integrable (fun x : ℝ => (u ^ 4 / 24) * x ^ 4) (P : Measure ℝ) :=
    h4.const_mul _
  have hi_maj :
      Integrable (fun x : ℝ => 1 + (-(u ^ 2 / 2)) * x ^ 2 + (u ^ 4 / 24) * x ^ 4) (P : Measure ℝ) :=
    (hi_0.fun_add hi_2).fun_add hi_4
  have hmono :
      (∫ x : ℝ, Real.cos (u * x) ∂(P : Measure ℝ)) ≤
        ∫ x : ℝ, (1 + (-(u ^ 2 / 2)) * x ^ 2 + (u ^ 4 / 24) * x ^ 4) ∂(P : Measure ℝ) := by
    refine integral_mono hi_cos hi_maj fun x => ?_
    have hc := cos_le_one_sub_sq_div_two_add_pow_four_div_twenty_four (u * x)
    linarith [show (u * x) ^ 2 = u ^ 2 * x ^ 2 by ring,
      show (u * x) ^ 4 = u ^ 4 * x ^ 4 by ring]
  have hval :
      (∫ x : ℝ, (1 + (-(u ^ 2 / 2)) * x ^ 2 + (u ^ 4 / 24) * x ^ 4) ∂(P : Measure ℝ)) =
        1 - u ^ 2 / 2 + fourthMoment P * u ^ 4 / 24 := by
    rw [integral_add (hi_0.fun_add hi_2) hi_4, integral_add hi_0 hi_2,
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hP.second_moment_one]
    unfold fourthMoment
    ring
  have hu4 : 0 ≤ u ^ 4 := by positivity
  nlinarith

/-- Bounded-support wrapper for `StandardizedLaw.re_marginalCharFun_le_quartic`. -/
theorem StandardizedLaw.re_marginalCharFun_le_quartic_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R M₄ : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM₄ : fourthMoment P ≤ M₄) (u : ℝ) :
    (marginalCharFun P u).re ≤ 1 - u ^ 2 / 2 + M₄ * u ^ 4 / 24 :=
  hP.re_marginalCharFun_le_quartic (BerryEsseen.integrable_fourth_of_ae_abs_le hsupp) hM₄ u

/-- Bounded-support sextic lower bound
`1 - u^2 / 2 + ρ_l^2 * u^4 * (1 - R^2 * u^2 / 30) / 24 ≤ (marginalCharFun P u).re`
when `∀ᵐ x ∂P, |x| ≤ R`, `0 ≤ ρ_l ≤ thirdAbsoluteMoment P`, and `R^2 * u^2 ≤ 30`. -/
theorem StandardizedLaw.re_marginalCharFun_ge_sextic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R ρ_l u : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hρ0 : 0 ≤ ρ_l) (hρ : ρ_l ≤ thirdAbsoluteMoment P)
    (hu : R ^ 2 * u ^ 2 ≤ 30) :
    1 - u ^ 2 / 2 + ρ_l ^ 2 * u ^ 4 * (1 - R ^ 2 * u ^ 2 / 30) / 24 ≤
      (marginalCharFun P u).re := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    BerryEsseen.integrable_fourth_of_ae_abs_le hsupp
  have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp
  have hR0 : 0 ≤ R := by linarith
  rw [re_marginalCharFun_eq_integral_cos]
  have hi_cos : Integrable (fun x : ℝ => Real.cos (u * x)) (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  set c4 : ℝ := u ^ 4 * (1 - R ^ 2 * u ^ 2 / 30) / 24
  have hc4_nn : 0 ≤ c4 := by
    dsimp [c4]
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by norm_num)
  have hi_0 : Integrable (fun _ : ℝ => (1 : ℝ)) (P : Measure ℝ) := integrable_const 1
  have hi_2 : Integrable (fun x : ℝ => (-(u ^ 2 / 2)) * x ^ 2) (P : Measure ℝ) :=
    hP.integrable_sq.const_mul _
  have hi_4 : Integrable (fun x : ℝ => c4 * x ^ 4) (P : Measure ℝ) :=
    h4.const_mul _
  have hi_min :
      Integrable (fun x : ℝ => 1 + (-(u ^ 2 / 2)) * x ^ 2 + c4 * x ^ 4) (P : Measure ℝ) :=
    (hi_0.fun_add hi_2).fun_add hi_4
  have hmono :
      (∫ x : ℝ, (1 + (-(u ^ 2 / 2)) * x ^ 2 + c4 * x ^ 4) ∂(P : Measure ℝ)) ≤
        ∫ x : ℝ, Real.cos (u * x) ∂(P : Measure ℝ) := by
    refine integral_mono_ae hi_min hi_cos ?_
    filter_upwards [hsupp] with x hx
    have hx2 : x ^ 2 ≤ R ^ 2 := by
      have habs : |x| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rwa [sq_abs] at habs
    have hx6 : (u * x) ^ 6 ≤ R ^ 2 * u ^ 6 * x ^ 4 := by
      calc
        (u * x) ^ 6 = (u ^ 6 * x ^ 4) * x ^ 2 := by ring
        _ ≤ (u ^ 6 * x ^ 4) * R ^ 2 := mul_le_mul_of_nonneg_left hx2 (by positivity)
        _ = R ^ 2 * u ^ 6 * x ^ 4 := by ring
    have hc := sextic_le_cos (u * x)
    dsimp [c4]
    linarith [show (u * x) ^ 2 = u ^ 2 * x ^ 2 by ring,
      show (u * x) ^ 4 = u ^ 4 * x ^ 4 by ring]
  have hval :
      (∫ x : ℝ, (1 + (-(u ^ 2 / 2)) * x ^ 2 + c4 * x ^ 4) ∂(P : Measure ℝ)) =
        1 - u ^ 2 / 2 + fourthMoment P * c4 := by
    rw [integral_add (hi_0.fun_add hi_2) hi_4, integral_add hi_0 hi_2,
      integral_const_mul, integral_const_mul]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, hP.second_moment_one]
    unfold fourthMoment
    ring
  have hβ_lt : |signedSecondMoment P| < 1 := hP.abs_signedSecondMoment_lt_one
  have h1mβ2 : 0 < 1 - signedSecondMoment P ^ 2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  have hgram := hP.fourthMoment_ge_gram_projection h4
  have hgram_nn :
      0 ≤ (thirdSignedMoment P - thirdAbsoluteMoment P * signedSecondMoment P) ^ 2 /
        (1 - signedSecondMoment P ^ 2) :=
    div_nonneg (sq_nonneg _) h1mβ2.le
  have hρ2_le_m4 : ρ_l ^ 2 ≤ fourthMoment P := by
    have h1 : ρ_l ^ 2 ≤ thirdAbsoluteMoment P ^ 2 := pow_le_pow_left₀ hρ0 hρ 2
    linarith
  have hmul : ρ_l ^ 2 * c4 ≤ fourthMoment P * c4 :=
    mul_le_mul_of_nonneg_right hρ2_le_m4 hc4_nn
  dsimp [c4] at hval hmul
  linarith

/-! ## 2. Direct `(h, |β|)` Subcell Feasibility & Bounded-Support Surrogate Ceilings -/

/-- Exact identity `surrogateZeta P = (1 - signedSecondMoment P ^ 2) / absFirstMoment P`
for every `StandardizedLaw P` (including laws with an atom at `0`). -/
theorem StandardizedLaw.surrogateZeta_eq_one_sub_sq_div
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    surrogateZeta P = (1 - signedSecondMoment P ^ 2) / absFirstMoment P := by
  unfold surrogateZeta absFirstMoment
  rw [posSecondMoment_eq hP, negSecondMoment_eq hP]
  have hm : halfAbsMean P ≠ 0 := hP.halfAbsMean_pos.ne'
  field_simp [hm]
  ring

/-- Cauchy–Schwarz lower bound `(1 + signedSecondMoment P ^ 2) / thirdAbsoluteMoment P ≤ absFirstMoment P`. -/
theorem StandardizedLaw.one_add_sq_div_le_absFirstMoment
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (1 + signedSecondMoment P ^ 2) / thirdAbsoluteMoment P ≤ absFirstMoment P := by
  unfold absFirstMoment
  have hm := (le_max_left _ _).trans hP.halfAbsMean_ge_max
  have hρ : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  rw [div_le_iff₀ hρ]
  rw [div_le_iff₀ (mul_pos (by norm_num) hρ)] at hm
  linarith

/-- Unconditional lower bound `1 / thirdAbsoluteMoment P ≤ absFirstMoment P`. -/
theorem StandardizedLaw.inv_thirdAbsoluteMoment_le_absFirstMoment
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    1 / thirdAbsoluteMoment P ≤ absFirstMoment P := by
  have hρ : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have h1 : 1 / thirdAbsoluteMoment P ≤ (1 + signedSecondMoment P ^ 2) / thirdAbsoluteMoment P :=
    div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (signedSecondMoment P)]) hρ.le
  exact h1.trans hP.one_add_sq_div_le_absFirstMoment

/-- Strip enclosure `absFirstMoment P ∈ Set.Icc hStart 1` whenever `thirdAbsoluteMoment P ≤ r`
and `hStart ≤ 1 / r`. -/
theorem StandardizedLaw.absFirstMoment_mem_Icc_of_rho_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r hStart : ℝ} (hr : thirdAbsoluteMoment P ≤ r) (hStart_le : hStart ≤ 1 / r) :
    absFirstMoment P ∈ Set.Icc hStart 1 := by
  have hρ_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hdiv : 1 / r ≤ 1 / thirdAbsoluteMoment P :=
    one_div_le_one_div_of_le hρ_pos hr
  exact ⟨hStart_le.trans (hdiv.trans hP.inv_thirdAbsoluteMoment_le_absFirstMoment),
    hP.absFirstMoment_le_one⟩

/-- Subcell feasibility cap `|signedSecondMoment P|^2 ≤ min (1 - hLo^2) (r * hHi - 1)`
on `thirdAbsoluteMoment P ≤ r` and `absFirstMoment P ∈ Set.Icc hLo hHi` (`0 ≤ hLo`). -/
theorem StandardizedLaw.sq_signedSecondMoment_le_min
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r hLo hHi : ℝ} (hr : thirdAbsoluteMoment P ≤ r)
    (hh0 : 0 ≤ hLo) (hh : absFirstMoment P ∈ Set.Icc hLo hHi) :
    |signedSecondMoment P| ^ 2 ≤ min (1 - hLo ^ 2) (r * hHi - 1) := by
  rw [sq_abs]
  refine le_min ?_ ?_
  · have h4 := hP.four_mul_halfAbsMean_sq_le.1
    have hsq_h : absFirstMoment P ^ 2 = 4 * halfAbsMean P ^ 2 := by
      unfold absFirstMoment; ring
    have hh_sq : hLo ^ 2 ≤ absFirstMoment P ^ 2 := pow_le_pow_left₀ hh0 hh.1 2
    linarith
  · have hρ_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
    have h1 := (div_le_iff₀ hρ_pos).mp hP.one_add_sq_div_le_absFirstMoment
    have hh_pos : 0 ≤ absFirstMoment P := hP.absFirstMoment_pos.le
    have hr_nn : 0 ≤ r := hρ_pos.le.trans hr
    have hmul : absFirstMoment P * thirdAbsoluteMoment P ≤ hHi * r :=
      mul_le_mul hh.2 hr hρ_pos.le (hh_pos.trans hh.2)
    linarith

/-- Quadratic upper-rounding certificate for `surrogateB`:
for `0 ≤ r` and `0 ≤ bHi`, `2 ≤ bHi ^ 2 + r * bHi` implies `surrogateB r ≤ bHi`
with zero square-root evaluation. -/
theorem surrogateB_le_of_quad {r bHi : ℝ} (hr : 0 ≤ r) (hb0 : 0 ≤ bHi)
    (hquad : 2 ≤ bHi ^ 2 + r * bHi) : surrogateB r ≤ bHi := by
  have hb_pos : 0 < surrogateB r := surrogateB_pos r
  have hb_eq : surrogateB r * (r + surrogateB r) = 2 := surrogateB_mul_add r
  have hsum_pos : 0 < bHi + surrogateB r + r := by linarith
  have hprod_nn : 0 ≤ (bHi - surrogateB r) * (bHi + surrogateB r + r) := by
    have hid :
        (bHi - surrogateB r) * (bHi + surrogateB r + r) =
          (bHi ^ 2 + r * bHi) - surrogateB r * (r + surrogateB r) := by ring
    rw [hid, hb_eq]
    linarith
  have hdiff_nn : 0 ≤ bHi - surrogateB r :=
    nonneg_of_mul_nonneg_left hprod_nn hsum_pos
  linarith

/-- Exact `URat` cross-multiplied form of `surrogateB_le_of_quad`. -/
theorem URat.surrogateB_le_toReal_of_quad {r bHi : URat}
    (hr : r.valid = true) (hb : bHi.valid = true)
    (hquad :
      Nat.ble
        (Nat.mul (Nat.mul 2 (Nat.mul bHi.den bHi.den)) r.den)
        (Nat.add (Nat.mul (Nat.mul bHi.num bHi.num) r.den)
          (Nat.mul (Nat.mul r.num bHi.num) bHi.den)) = true) :
    surrogateB r.toReal ≤ bHi.toReal := by
  refine surrogateB_le_of_quad r.toReal_nonneg bHi.toReal_nonneg ?_
  have hnat :
      2 * (bHi.den * bHi.den) * r.den ≤
        bHi.num * bHi.num * r.den + r.num * bHi.num * bHi.den :=
    Nat.le_of_ble_eq_true hquad
  have hreal :
      2 * ((bHi.den : ℝ) * (bHi.den : ℝ)) * (r.den : ℝ) ≤
        (bHi.num : ℝ) * (bHi.num : ℝ) * (r.den : ℝ) +
          (r.num : ℝ) * (bHi.num : ℝ) * (bHi.den : ℝ) := by
    exact_mod_cast hnat
  have hrd : 0 < (r.den : ℝ) := r.den_pos_of_valid hr
  have hbd : 0 < (bHi.den : ℝ) := bHi.den_pos_of_valid hb
  have hden_pos : 0 < (bHi.den : ℝ) ^ 2 * (r.den : ℝ) := by positivity
  unfold URat.toReal
  have hrew :
      ((bHi.num : ℝ) / (bHi.den : ℝ)) ^ 2 +
          ((r.num : ℝ) / (r.den : ℝ)) * ((bHi.num : ℝ) / (bHi.den : ℝ)) - 2 =
        (((bHi.num : ℝ) * (bHi.num : ℝ) * (r.den : ℝ) +
            (r.num : ℝ) * (bHi.num : ℝ) * (bHi.den : ℝ)) -
          2 * ((bHi.den : ℝ) * (bHi.den : ℝ)) * (r.den : ℝ)) /
          ((bHi.den : ℝ) ^ 2 * (r.den : ℝ)) := by
    field_simp [hrd.ne', hbd.ne']
  have hnn : 0 ≤ ((bHi.num : ℝ) / (bHi.den : ℝ)) ^ 2 +
      ((r.num : ℝ) / (r.den : ℝ)) * ((bHi.num : ℝ) / (bHi.den : ℝ)) - 2 := by
    rw [hrew]
    exact div_nonneg (by linarith) hden_pos.le
  linarith

/-- Direct `(h, |β|)` subcell `surrogateZeta` lower bounds:
on `thirdAbsoluteMoment P ≤ r`, `absFirstMoment P ∈ [hLo, hHi]`, and
`|signedSecondMoment P| ≤ betaHi` (`betaHi ≤ 1`), each of `hLo`, `2 / hHi - r`,
`surrogateB r`, and `(1 - betaHi^2) / hHi` is at most `surrogateZeta P`. -/
theorem StandardizedLaw.surrogateZeta_ge_subcell_max
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r hLo hHi bR betaHi : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r)
    (hh : absFirstMoment P ∈ Set.Icc hLo hHi)
    (hbR : bR ≤ surrogateB r)
    (hbeta : |signedSecondMoment P| ≤ betaHi) (hbeta1 : betaHi ≤ 1) :
    max (max hLo (2 / hHi - r)) (max bR ((1 - betaHi ^ 2) / hHi)) ≤ surrogateZeta P := by
  have hh_pos : 0 < absFirstMoment P := hP.absFirstMoment_pos
  have h1 : hLo ≤ surrogateZeta P := hh.1.trans hP.absFirstMoment_le_surrogateZeta
  have h2 : 2 / hHi - r ≤ surrogateZeta P := by
    have hdiv : 2 / hHi ≤ 2 / absFirstMoment P :=
      div_le_div_of_nonneg_left (by norm_num) hh_pos hh.2
    linarith [hP.two_div_absFirstMoment_le_add_surrogateZeta, hr]
  have h3 : bR ≤ surrogateZeta P :=
    hbR.trans ((antitone_surrogateB hr).trans hP.surrogateB_le_surrogateZeta)
  have h4 : (1 - betaHi ^ 2) / hHi ≤ surrogateZeta P := by
    rw [hP.surrogateZeta_eq_one_sub_sq_div]
    have hsq : signedSecondMoment P ^ 2 ≤ betaHi ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hbeta 2
    have hnum_nn : 0 ≤ 1 - betaHi ^ 2 := by
      have hb0 : 0 ≤ betaHi := (abs_nonneg _).trans hbeta
      nlinarith
    calc
      (1 - betaHi ^ 2) / hHi ≤ (1 - betaHi ^ 2) / absFirstMoment P :=
        div_le_div_of_nonneg_left hnum_nn hh_pos hh.2
      _ ≤ (1 - signedSecondMoment P ^ 2) / absFirstMoment P :=
        div_le_div_of_nonneg_right (by linarith) hh_pos.le
  exact max_le (max_le h1 h2) (max_le h3 h4)

/-- Bounded-support same-sign excess ceiling on `thirdAbsoluteMoment P + surrogateEta P`:
`thirdAbsoluteMoment P + surrogateEta P ≤ r + hHi - (hLo * (ℓ + zLo) - 2) / R`. -/
theorem StandardizedLaw.add_surrogateEta_le_of_sameSign_excess
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R ℓ r hLo hHi zLo : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hℓ : 0 ≤ ℓ) (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hh0 : 0 ≤ hLo) (hh : absFirstMoment P ∈ Set.Icc hLo hHi)
    (hz0 : 0 ≤ zLo) (hz : zLo ≤ surrogateZeta P) :
    thirdAbsoluteMoment P + surrogateEta P ≤
      r + hHi - (hLo * (ℓ + zLo) - 2) / R := by
  have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp
  have hR_pos : 0 < R := by linarith
  have hgap := hP.absFirstMoment_sub_surrogateEta_ge_of_ae_abs_le hsupp
  have hprod : hLo * (ℓ + zLo) ≤ absFirstMoment P * (thirdAbsoluteMoment P + surrogateZeta P) :=
    mul_le_mul hh.1 (add_le_add hρ.1 hz) (by positivity) (hh0.trans hh.1)
  have hdiv :
      (hLo * (ℓ + zLo) - 2) / R ≤
        (absFirstMoment P * (thirdAbsoluteMoment P + surrogateZeta P) - 2) / R :=
    div_le_div_of_nonneg_right (by linarith) hR_pos.le
  linarith [hgap, hh.2, hρ.2]

/-- When `R^2 ≤ ℓ^2 + 8` and `surrogateB r ≤ bHi`, `ρ ↦ ρ + surrogateB ρ` is monotone,
yielding `thirdAbsoluteMoment P + surrogateEta P ≤ r + bHi`. -/
theorem StandardizedLaw.add_surrogateEta_le_of_R_sq_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R ℓ r bHi : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hℓ : 0 ≤ ℓ) (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hR_sq : R ^ 2 ≤ ℓ ^ 2 + 8)
    (hb : surrogateB r ≤ bHi) :
    thirdAbsoluteMoment P + surrogateEta P ≤ r + bHi := by
  have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp
  have hR0 : 0 ≤ R := by linarith
  have hρ_sq : ℓ ^ 2 + 8 ≤ thirdAbsoluteMoment P ^ 2 + 8 := by
    nlinarith [pow_le_pow_left₀ hℓ hρ.1 2]
  have hR_le_sqrt : R ≤ Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8) := by
    rw [← Real.sqrt_sq hR0]
    exact Real.sqrt_le_sqrt (hR_sq.trans hρ_sq)
  have hη := hP.surrogateEta_le_surrogateB_of_ae_abs_le_sqrt hsupp hR_le_sqrt
  have hmono : thirdAbsoluteMoment P + surrogateB (thirdAbsoluteMoment P) ≤ r + surrogateB r := by
    unfold surrogateB
    have hsq : thirdAbsoluteMoment P ^ 2 + 8 ≤ r ^ 2 + 8 := by
      nlinarith [pow_le_pow_left₀ (hℓ.trans hρ.1) hρ.2 2]
    have hsqrt : Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8) ≤ Real.sqrt (r ^ 2 + 8) :=
      Real.sqrt_le_sqrt hsq
    linarith [hρ.2]
  linarith

/-- General bounded-support strip ceiling with square-root lower witness `sLo^2 ≤ ℓ^2 + 8`:
if `sLo ≤ R` and `surrogateB ℓ ≤ bHi`, then
`thirdAbsoluteMoment P + surrogateEta P ≤ r + bHi + (R - sLo)^2 / (4 * R)`. -/
theorem StandardizedLaw.add_surrogateEta_le_of_sqrt_witness
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R ℓ r bHi sLo : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hℓ : 0 ≤ ℓ) (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r)
    (hb : surrogateB ℓ ≤ bHi)
    (hs0 : 0 ≤ sLo) (hs_sq : sLo ^ 2 ≤ ℓ ^ 2 + 8) (hsR : sLo ≤ R) :
    thirdAbsoluteMoment P + surrogateEta P ≤ r + bHi + (R - sLo) ^ 2 / (4 * R) := by
  have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp
  have hR_pos : 0 < R := by linarith
  have hη := (hP.surrogate_cell_bounds_of_ae_abs_le hsupp hℓ hρ).1
  have hs_le_sqrt : sLo ≤ Real.sqrt (ℓ ^ 2 + 8) := by
    rw [← Real.sqrt_sq hs0]
    exact Real.sqrt_le_sqrt hs_sq
  have hmax : max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ≤ R - sLo :=
    max_le (by linarith) (by linarith)
  have hpow : max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 ≤ (R - sLo) ^ 2 :=
    pow_le_pow_left₀ (le_max_left 0 _) hmax 2
  have hdiv :
      max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 / (4 * R) ≤ (R - sLo) ^ 2 / (4 * R) :=
    div_le_div_of_nonneg_right hpow (by positivity)
  linarith [hρ.2]

/-! ## 3. Division-Free Signwise Hankel `fourthMoment` Ceiling -/

/-- Division-free linear-witness lemma for `2 × 2` Hankel inequalities:
if `0 ≤ A₀`, `0 ≤ A₂`, and `A₁ ^ 2 ≤ A₀ * A₂`, then `2 * s * A₁ - s ^ 2 * A₀ ≤ A₂`
for **every** real `s` (handling `A₀ = 0` without division). -/
theorem two_mul_sub_sq_le_of_sq_le_mul {A₀ A₁ A₂ : ℝ}
    (h0 : 0 ≤ A₀) (h2 : 0 ≤ A₂) (hdet : A₁ ^ 2 ≤ A₀ * A₂) (s : ℝ) :
    2 * s * A₁ - s ^ 2 * A₀ ≤ A₂ := by
  rcases eq_or_lt_of_le h0 with rfl | h0_pos
  · have hA1_sq : A₁ ^ 2 ≤ 0 := by simpa using hdet
    have hA1 : A₁ = 0 := sq_eq_zero_iff.mp (le_antisymm hA1_sq (sq_nonneg A₁))
    subst hA1
    simpa using h2
  · have hsq : 0 ≤ (A₁ - s * A₀) ^ 2 := sq_nonneg _
    have hprod : 0 ≤ A₀ * (A₂ - (2 * s * A₁ - s ^ 2 * A₀)) := by
      nlinarith [hsq, hdet]
    linarith [nonneg_of_mul_nonneg_right hprod h0_pos]

/-- Coarse and radial fourth-moment ceilings on `thirdAbsoluteMoment P ≤ r` under `|X| ≤ R` a.e. -/
theorem StandardizedLaw.fourthMoment_le_radial_of_rho_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hr : thirdAbsoluteMoment P ≤ r) :
    fourthMoment P ≤ R * r ∧
      fourthMoment P ≤ 1 + ((R + 1) ^ 2 / (R + 1 / 2)) * (r - 1) := by
  have hR1 : 1 ≤ R := hP.one_le_support_radius hsupp
  have hR0 : 0 ≤ R := by linarith
  have h4 := BerryEsseen.integrable_fourth_of_ae_abs_le hsupp
  refine ⟨?_, ?_⟩
  · have hmono :
        (∫ x : ℝ, x ^ 4 ∂(P : Measure ℝ)) ≤ ∫ x : ℝ, R * |x| ^ 3 ∂(P : Measure ℝ) := by
      refine integral_mono_ae h4 (hP.integrable_abs_cube.const_mul R) ?_
      filter_upwards [hsupp] with x hx
      have hx4 : x ^ 4 = |x| * |x| ^ 3 := by
        calc
          x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = (|x| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |x| * |x| ^ 3 := by ring
      rw [hx4]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    rw [integral_const_mul] at hmono
    change fourthMoment P ≤ R * thirdAbsoluteMoment P at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left hr hR0)
  · have hrad := hP.fourthMoment_le_radial hsupp
    have hfac_nn : 0 ≤ (R + 1) ^ 2 / (R + 1 / 2) := by positivity
    have hmul :
        ((R + 1) ^ 2 / (R + 1 / 2)) * (thirdAbsoluteMoment P - 1) ≤
          ((R + 1) ^ 2 / (R + 1 / 2)) * (r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hfac_nn
    linarith

private theorem fourthMoment_le_signwise_hankel_nonneg_beta
    {Q : ProbabilityMeasure ℝ} (hQ : StandardizedLaw Q)
    {R r hHi betaLo betaHi s t : ℝ}
    (hsupp : ∀ᵐ x ∂(Q : Measure ℝ), |x| ≤ R)
    (hr : thirdAbsoluteMoment Q ≤ r)
    (hh : absFirstMoment Q ≤ hHi)
    (hb_lo : betaLo ≤ signedSecondMoment Q)
    (hb_hi : signedSecondMoment Q ≤ betaHi)
    (ht0 : 0 ≤ t) (hts : t ≤ s) :
    let mHi := hHi / 2
    let apLo := (1 + betaLo) / 2
    let amLo := max 0 ((1 - betaHi) / 2)
    let bpHi := r - amLo ^ 2 / mHi
    fourthMoment Q ≤
      R * r - 2 * t * (R - r) - 2 * (s - t) * (R * apLo - bpHi) +
        s ^ 2 * (R * mHi - apLo) + t ^ 2 * (R * mHi - amLo) := by
  intro mHi apLo amLo bpHi
  have hR1 : 1 ≤ R := hQ.one_le_support_radius hsupp
  have hR0 : 0 ≤ R := by linarith
  have h4 : Integrable (fun x : ℝ => x ^ 4) (Q : Measure ℝ) :=
    BerryEsseen.integrable_fourth_of_ae_abs_le hsupp
  have hr_pos : ∀ᵐ x ∂(Q : Measure ℝ), 0 < x → x ≤ R := by
    filter_upwards [hsupp] with x hx hpos
    exact (le_abs_self x).trans hx
  have hr_neg : ∀ᵐ x ∂(Q : Measure ℝ), x < 0 → -x ≤ R := by
    filter_upwards [hsupp] with x hx _
    exact (neg_le_abs x).trans hx
  have hc4p :
      posFourthMoment Q ≤
        R * posThirdMoment Q - 2 * s * (R * posSecondMoment Q - posThirdMoment Q) +
          s ^ 2 * (R * halfAbsMean Q - posSecondMoment Q) := by
    have hp := hQ.pos_hankel_bounds hr_pos
    have hp1 : posSecondMoment Q ≤ R * halfAbsMean Q := hp.2.1.2.1
    have hp2 : posFourthMoment Q ≤ R * posThirdMoment Q := hp.2.1.2.2.2.1
    have hp_det := hp.2.2.2.1
    clear hp
    have hw := two_mul_sub_sq_le_of_sq_le_mul
      (sub_nonneg.mpr hp1) (sub_nonneg.mpr hp2) hp_det s
    linarith only [hw]
  have hc4n :
      negFourthMoment Q ≤
        R * negThirdMoment Q - 2 * t * (R * negSecondMoment Q - negThirdMoment Q) +
          t ^ 2 * (R * halfAbsMean Q - negSecondMoment Q) := by
    have hn := hQ.neg_hankel_bounds hr_neg
    have hn1 : negSecondMoment Q ≤ R * halfAbsMean Q := hn.2.1.2.1
    have hn2 : negFourthMoment Q ≤ R * negThirdMoment Q := hn.2.1.2.2.2.1
    have hn_det := hn.2.2.2.1
    clear hn
    have hw := two_mul_sub_sq_le_of_sq_le_mul
      (sub_nonneg.mpr hn1) (sub_nonneg.mpr hn2) hn_det t
    linarith only [hw]
  have hc4_sum := posFourthMoment_add_negFourthMoment h4
  have ha_sum := posSecondMoment_add_negSecondMoment hQ
  have hb_sum := posThirdMoment_add_negThirdMoment hQ
  have hm_pos : 0 < halfAbsMean Q := hQ.halfAbsMean_pos
  have hm_le : halfAbsMean Q ≤ mHi := by
    dsimp [mHi]; unfold absFirstMoment at hh; linarith only [hh]
  have hmHi_pos : 0 < mHi := hm_pos.trans_le hm_le
  have hap_ge : apLo ≤ posSecondMoment Q := by
    dsimp [apLo]; rw [posSecondMoment_eq hQ]; linarith only [hb_lo]
  have ham_ge : amLo ≤ negSecondMoment Q := by
    dsimp [amLo]
    refine max_le hQ.pos_and_neg_secondMoment_pos.2.le ?_
    rw [negSecondMoment_eq hQ]; linarith only [hb_hi]
  have hbn_ge : amLo ^ 2 / mHi ≤ negThirdMoment Q := by
    have hsq : amLo ^ 2 ≤ negSecondMoment Q ^ 2 :=
      pow_le_pow_left₀ (le_max_left 0 _) ham_ge 2
    have hcs : negSecondMoment Q ^ 2 / halfAbsMean Q ≤ negThirdMoment Q :=
      (div_le_iff₀ hm_pos).mpr (by linarith only [hQ.negSecondMoment_sq_le])
    calc
      amLo ^ 2 / mHi ≤ amLo ^ 2 / halfAbsMean Q :=
        div_le_div_of_nonneg_left (sq_nonneg _) hm_pos hm_le
      _ ≤ negSecondMoment Q ^ 2 / halfAbsMean Q :=
        div_le_div_of_nonneg_right hsq hm_pos.le
      _ ≤ negThirdMoment Q := hcs
  have hbp_le : posThirdMoment Q ≤ bpHi := by
    dsimp [bpHi]; linarith only [hb_sum, hr, hbn_ge]
  have hrho_term :
      R * thirdAbsoluteMoment Q - 2 * t * (R - thirdAbsoluteMoment Q) ≤
        R * r - 2 * t * (R - r) := by
    have hfac : (R + 2 * t) * thirdAbsoluteMoment Q ≤ (R + 2 * t) * r :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    linarith only [hfac]
  have hst_term :
      -2 * (s - t) * (R * posSecondMoment Q - posThirdMoment Q) ≤
        -2 * (s - t) * (R * apLo - bpHi) := by
    have hdiff_ge : R * apLo - bpHi ≤ R * posSecondMoment Q - posThirdMoment Q := by
      have hR_ap : R * apLo ≤ R * posSecondMoment Q := mul_le_mul_of_nonneg_left hap_ge hR0
      linarith only [hR_ap, hbp_le]
    have hneg_fac : -2 * (s - t) ≤ 0 := by linarith only [hts]
    exact mul_le_mul_of_nonpos_left hdiff_ge hneg_fac
  have hs2_term :
      s ^ 2 * (R * halfAbsMean Q - posSecondMoment Q) ≤ s ^ 2 * (R * mHi - apLo) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
    have hRm : R * halfAbsMean Q ≤ R * mHi := mul_le_mul_of_nonneg_left hm_le hR0
    linarith only [hRm, hap_ge]
  have ht2_term :
      t ^ 2 * (R * halfAbsMean Q - negSecondMoment Q) ≤ t ^ 2 * (R * mHi - amLo) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg t)
    have hRm : R * halfAbsMean Q ≤ R * mHi := mul_le_mul_of_nonneg_left hm_le hR0
    linarith only [hRm, ham_ge]
  have hcomb :
      posFourthMoment Q + negFourthMoment Q ≤
        R * thirdAbsoluteMoment Q - 2 * t * (R - thirdAbsoluteMoment Q) -
          2 * (s - t) * (R * posSecondMoment Q - posThirdMoment Q) +
          s ^ 2 * (R * halfAbsMean Q - posSecondMoment Q) +
          t ^ 2 * (R * halfAbsMean Q - negSecondMoment Q) := by
    have hid :
        R * posThirdMoment Q - 2 * s * (R * posSecondMoment Q - posThirdMoment Q) +
            (R * negThirdMoment Q - 2 * t * (R * negSecondMoment Q - negThirdMoment Q)) =
          R * (posThirdMoment Q + negThirdMoment Q) -
            2 * t * (R * (posSecondMoment Q + negSecondMoment Q) -
              (posThirdMoment Q + negThirdMoment Q)) -
            2 * (s - t) * (R * posSecondMoment Q - posThirdMoment Q) := by ring
    rw [ha_sum, mul_one, hb_sum] at hid
    linarith only [hc4p, hc4n, hid]
  linarith only [hc4_sum, hcomb, hrho_term, hst_term, hs2_term, ht2_term]

/-- **Division-free signwise Hankel `fourthMoment` ceiling (`j:local:moments`(a)):**
for any `StandardizedLaw P` with `∀ᵐ x ∂P, |x| ≤ R`, `thirdAbsoluteMoment P ≤ r`,
`absFirstMoment P ≤ hHi`, `|signedSecondMoment P| ∈ [betaLo, betaHi]`, and any
linear witnesses `0 ≤ t ≤ s` (requiring zero positive-denominator checks),
`fourthMoment P` is bounded by the explicit rational expression in `(R, r, hHi, betaLo, betaHi, s, t)`. -/
theorem StandardizedLaw.fourthMoment_le_signwise_hankel_linear
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R r hHi betaLo betaHi s t : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hh : absFirstMoment P ≤ hHi)
    (hbeta : |signedSecondMoment P| ∈ Set.Icc betaLo betaHi)
    (ht0 : 0 ≤ t) (hts : t ≤ s) :
    let mHi := hHi / 2
    let apLo := (1 + betaLo) / 2
    let amLo := max 0 ((1 - betaHi) / 2)
    let bpHi := r - amLo ^ 2 / mHi
    fourthMoment P ≤
      R * r - 2 * t * (R - r) - 2 * (s - t) * (R * apLo - bpHi) +
        s ^ 2 * (R * mHi - apLo) + t ^ 2 * (R * mHi - amLo) := by
  rcases le_total 0 (signedSecondMoment P) with hb_nn | hb_np
  · have habs : |signedSecondMoment P| = signedSecondMoment P := abs_of_nonneg hb_nn
    rw [habs] at hbeta
    exact fourthMoment_le_signwise_hankel_nonneg_beta hP hsupp hr hh hbeta.1 hbeta.2 ht0 hts
  · have habs : |signedSecondMoment P| = -signedSecondMoment P := abs_of_nonpos hb_np
    rw [habs] at hbeta
    have href_supp : ∀ᵐ x ∂(reflectedLaw P : Measure ℝ), |x| ≤ R := by
      have hm_set : MeasurableSet {x : ℝ | |x| ≤ R} :=
        measurableSet_le continuous_abs.measurable measurable_const
      rw [reflectedLaw_coe, ae_map_iff (by fun_prop) hm_set]
      filter_upwards [hsupp] with x hx
      exact (abs_neg x).le.trans hx
    have href_r : thirdAbsoluteMoment (reflectedLaw P) ≤ r := by
      rwa [thirdAbsoluteMoment_reflectedLaw]
    have href_h : absFirstMoment (reflectedLaw P) ≤ hHi := by
      unfold absFirstMoment
      rwa [hP.halfAbsMean_reflectedLaw]
    have href_b1 : betaLo ≤ signedSecondMoment (reflectedLaw P) := by
      rw [signedSecondMoment_reflectedLaw]; exact hbeta.1
    have href_b2 : signedSecondMoment (reflectedLaw P) ≤ betaHi := by
      rw [signedSecondMoment_reflectedLaw]; exact hbeta.2
    have hm4_eq : fourthMoment (reflectedLaw P) = fourthMoment P := by
      unfold fourthMoment
      rw [reflectedLaw_coe, integral_map (by fun_prop) (by fun_prop)]
      have hfn : (fun x : ℝ => (-x) ^ 4) = fun x : ℝ => x ^ 4 := funext fun x => by ring
      rw [hfn]
    rw [← hm4_eq]
    exact fourthMoment_le_signwise_hankel_nonneg_beta hP.reflected href_supp
      href_r href_h href_b1 href_b2 ht0 hts

/-! ## 4. Convex-Trapezoid + Curvature Quadrature for `max (F₀ t) (F₁ t)` -/

/-- **Whole-panel two-corner `max` quadrature bound:**
for `a ≤ b`, `t₀ = (a + b) / 2`, `w = b - a`, and smooth functions `F₀, F₁` on `[a, b]`
with `F₀'' ≤ M₀₂`, `F₁'' ≤ M₁₂`, `F₀(t₀) ≤ v0Hi`, `F₁(t₀) ≤ v1Hi`, `F₀'(t₀) ∈ [d0Lo, d0Hi]`,
and `F₁'(t₀) ∈ [d1Lo, d1Hi]`, bounds `∫_{Ioc a b} max (F₀ t) (F₁ t)` by the two-subinterval
convex trapezoid of the midpoint tangent envelope plus `max 0 (max M₀₂ M₁₂) * w^3 / 24`. -/
theorem setIntegral_Ioc_max_le_two_corner_quad
    {F₀ F₀₁ F₀₂ F₁ F₁₁ F₁₂ : ℝ → ℝ}
    {a b M₀₂ M₁₂ v0Hi v1Hi d0Lo d0Hi d1Lo d1Hi : ℝ}
    (hab : a ≤ b)
    (hF₀ : ∀ t ∈ Set.Icc a b, HasDerivAt F₀ (F₀₁ t) t)
    (hF₀₁ : ∀ t ∈ Set.Icc a b, HasDerivAt F₀₁ (F₀₂ t) t)
    (hF₀₂ : ∀ t ∈ Set.Icc a b, F₀₂ t ≤ M₀₂)
    (hF₁ : ∀ t ∈ Set.Icc a b, HasDerivAt F₁ (F₁₁ t) t)
    (hF₁₁ : ∀ t ∈ Set.Icc a b, HasDerivAt F₁₁ (F₁₂ t) t)
    (hF₁₂ : ∀ t ∈ Set.Icc a b, F₁₂ t ≤ M₁₂)
    (hv0 : F₀ ((a + b) / 2) ≤ v0Hi)
    (hv1 : F₁ ((a + b) / 2) ≤ v1Hi)
    (hd0 : F₀₁ ((a + b) / 2) ∈ Set.Icc d0Lo d0Hi)
    (hd1 : F₁₁ ((a + b) / 2) ∈ Set.Icc d1Lo d1Hi) :
    let w := b - a
    let h := w / 2
    (∫ t in Set.Ioc a b, max (F₀ t) (F₁ t)) ≤
      (w / 4) *
          (2 * max v0Hi v1Hi +
            max (v0Hi - h * d0Lo) (v1Hi - h * d1Lo) +
            max (v0Hi + h * d0Hi) (v1Hi + h * d1Hi)) +
        max 0 (max M₀₂ M₁₂) * w ^ 3 / 24 := by
  intro w h
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · have hw0 : w = 0 := sub_self a
    simp [hw0]
  · set t₀ := (a + b) / 2
    set M := max 0 (max M₀₂ M₁₂)
    have ht₀_mem : t₀ ∈ Set.Icc a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hh_pos : 0 < h := by dsimp [h, w]; linarith
    have hM0_le : ∀ t ∈ Set.Icc a b, F₀₂ t ≤ max M₀₂ M₁₂ :=
      fun t ht => (hF₀₂ t ht).trans (le_max_left _ _)
    have hM1_le : ∀ t ∈ Set.Icc a b, F₁₂ t ≤ max M₀₂ M₁₂ :=
      fun t ht => (hF₁₂ t ht).trans (le_max_right _ _)
    have hq0 := le_quadratic_of_second_deriv_le ht₀_mem hF₀ hF₀₁ hM0_le
    have hq1 := le_quadratic_of_second_deriv_le ht₀_mem hF₁ hF₁₁ hM1_le
    set Hm : ℝ := max v0Hi v1Hi
    set Ha : ℝ := max (v0Hi - h * d0Lo) (v1Hi - h * d1Lo)
    set Hb : ℝ := max (v0Hi + h * d0Hi) (v1Hi + h * d1Hi)
    have hF0_cont : ContinuousOn F₀ (Set.Icc a b) :=
      fun t ht => (hF₀ t ht).continuousAt.continuousWithinAt
    have hF1_cont : ContinuousOn F₁ (Set.Icc a b) :=
      fun t ht => (hF₁ t ht).continuousAt.continuousWithinAt
    have hmax_cont : ContinuousOn (fun t => max (F₀ t) (F₁ t)) (Set.Icc a b) :=
      hF0_cont.sup hF1_cont
    -- Split `a..b` at `t₀`:
    have hat₀ : a ≤ t₀ := ht₀_mem.1
    have ht₀b : t₀ ≤ b := ht₀_mem.2
    rw [← intervalIntegral.integral_of_le hab,
      ← intervalIntegral.integral_add_adjacent_intervals
        ((hmax_cont.mono (Set.Icc_subset_Icc_right ht₀b)).intervalIntegrable_of_Icc hat₀)
        ((hmax_cont.mono (Set.Icc_subset_Icc_left hat₀)).intervalIntegrable_of_Icc ht₀b)]
    let QL : ℝ → ℝ := fun t =>
      ((t - a) / h) * Hm + ((t₀ - t) / h) * Ha + M / 2 * (t - t₀) ^ 2
    let QR : ℝ → ℝ := fun t =>
      ((b - t) / h) * Hm + ((t - t₀) / h) * Hb + M / 2 * (t - t₀) ^ 2
    have hpwL : ∀ t ∈ Set.Icc a t₀, max (F₀ t) (F₁ t) ≤ QL t := by
      intro t ht
      have htab : t ∈ Set.Icc a b := ⟨ht.1, ht.2.trans ht₀b⟩
      have hu_nn : 0 ≤ t₀ - t := sub_nonneg.mpr ht.2
      have hta_nn : 0 ≤ t - a := sub_nonneg.mpr ht.1
      have hsum_h : (t - a) + (t₀ - t) = h := by dsimp [t₀, h, w]; ring
      have hL0 : F₀ t₀ + (t - t₀) * F₀₁ t₀ ≤ ((t - a) / h) * Hm + ((t₀ - t) / h) * Ha := by
        have h1 : F₀ t₀ ≤ Hm := hv0.trans (le_max_left _ _)
        have h2 : F₀ t₀ - h * F₀₁ t₀ ≤ Ha :=
          (sub_le_sub hv0 (mul_le_mul_of_nonneg_left hd0.1 hh_pos.le)).trans (le_max_left _ _)
        have hid : h * (F₀ t₀ + (t - t₀) * F₀₁ t₀) =
            (t - a) * F₀ t₀ + (t₀ - t) * (F₀ t₀ - h * F₀₁ t₀) := by
          linear_combination -F₀ t₀ * hsum_h
        have hle : h * (F₀ t₀ + (t - t₀) * F₀₁ t₀) ≤ (t - a) * Hm + (t₀ - t) * Ha := by
          nlinarith
        have hdiv := (le_div_iff₀' hh_pos).mpr hle
        linarith [show ((t - a) * Hm + (t₀ - t) * Ha) / h =
          ((t - a) / h) * Hm + ((t₀ - t) / h) * Ha by ring]
      have hL1 : F₁ t₀ + (t - t₀) * F₁₁ t₀ ≤ ((t - a) / h) * Hm + ((t₀ - t) / h) * Ha := by
        have h1 : F₁ t₀ ≤ Hm := hv1.trans (le_max_right _ _)
        have h2 : F₁ t₀ - h * F₁₁ t₀ ≤ Ha :=
          (sub_le_sub hv1 (mul_le_mul_of_nonneg_left hd1.1 hh_pos.le)).trans (le_max_right _ _)
        have hid : h * (F₁ t₀ + (t - t₀) * F₁₁ t₀) =
            (t - a) * F₁ t₀ + (t₀ - t) * (F₁ t₀ - h * F₁₁ t₀) := by
          linear_combination -F₁ t₀ * hsum_h
        have hle : h * (F₁ t₀ + (t - t₀) * F₁₁ t₀) ≤ (t - a) * Hm + (t₀ - t) * Ha := by
          nlinarith
        have hdiv := (le_div_iff₀' hh_pos).mpr hle
        linarith [show ((t - a) * Hm + (t₀ - t) * Ha) / h =
          ((t - a) / h) * Hm + ((t₀ - t) / h) * Ha by ring]
      dsimp [QL]
      exact max_le (by linarith [hq0 t htab]) (by linarith [hq1 t htab])
    have hpwR : ∀ t ∈ Set.Icc t₀ b, max (F₀ t) (F₁ t) ≤ QR t := by
      intro t ht
      have htab : t ∈ Set.Icc a b := ⟨hat₀.trans ht.1, ht.2⟩
      have hu_nn : 0 ≤ t - t₀ := sub_nonneg.mpr ht.1
      have hbt_nn : 0 ≤ b - t := sub_nonneg.mpr ht.2
      have hsum_h : (b - t) + (t - t₀) = h := by dsimp [t₀, h, w]; ring
      have hR0 : F₀ t₀ + (t - t₀) * F₀₁ t₀ ≤ ((b - t) / h) * Hm + ((t - t₀) / h) * Hb := by
        have h1 : F₀ t₀ ≤ Hm := hv0.trans (le_max_left _ _)
        have h2 : F₀ t₀ + h * F₀₁ t₀ ≤ Hb :=
          (add_le_add hv0 (mul_le_mul_of_nonneg_left hd0.2 hh_pos.le)).trans (le_max_left _ _)
        have hid : h * (F₀ t₀ + (t - t₀) * F₀₁ t₀) =
            (b - t) * F₀ t₀ + (t - t₀) * (F₀ t₀ + h * F₀₁ t₀) := by
          linear_combination -F₀ t₀ * hsum_h
        have hle : h * (F₀ t₀ + (t - t₀) * F₀₁ t₀) ≤ (b - t) * Hm + (t - t₀) * Hb := by
          nlinarith
        have hdiv := (le_div_iff₀' hh_pos).mpr hle
        linarith [show ((b - t) * Hm + (t - t₀) * Hb) / h =
          ((b - t) / h) * Hm + ((t - t₀) / h) * Hb by ring]
      have hR1 : F₁ t₀ + (t - t₀) * F₁₁ t₀ ≤ ((b - t) / h) * Hm + ((t - t₀) / h) * Hb := by
        have h1 : F₁ t₀ ≤ Hm := hv1.trans (le_max_right _ _)
        have h2 : F₁ t₀ + h * F₁₁ t₀ ≤ Hb :=
          (add_le_add hv1 (mul_le_mul_of_nonneg_left hd1.2 hh_pos.le)).trans (le_max_right _ _)
        have hid : h * (F₁ t₀ + (t - t₀) * F₁₁ t₀) =
            (b - t) * F₁ t₀ + (t - t₀) * (F₁ t₀ + h * F₁₁ t₀) := by
          linear_combination -F₁ t₀ * hsum_h
        have hle : h * (F₁ t₀ + (t - t₀) * F₁₁ t₀) ≤ (b - t) * Hm + (t - t₀) * Hb := by
          nlinarith
        have hdiv := (le_div_iff₀' hh_pos).mpr hle
        linarith [show ((b - t) * Hm + (t - t₀) * Hb) / h =
          ((b - t) / h) * Hm + ((t - t₀) / h) * Hb by ring]
      dsimp [QR]
      exact max_le (by linarith [hq0 t htab]) (by linarith [hq1 t htab])
    have hintL : (∫ t in a..t₀, max (F₀ t) (F₁ t)) ≤ ∫ t in a..t₀, QL t :=
      intervalIntegral.integral_mono_on hat₀
        ((hmax_cont.mono (Set.Icc_subset_Icc_right ht₀b)).intervalIntegrable_of_Icc hat₀)
        ((show Continuous QL by unfold QL; fun_prop).intervalIntegrable a t₀) hpwL
    have hintR : (∫ t in t₀..b, max (F₀ t) (F₁ t)) ≤ ∫ t in t₀..b, QR t :=
      intervalIntegral.integral_mono_on ht₀b
        ((hmax_cont.mono (Set.Icc_subset_Icc_left hat₀)).intervalIntegrable_of_Icc ht₀b)
        ((show Continuous QR by unfold QR; fun_prop).intervalIntegrable t₀ b) hpwR
    let antiL : ℝ → ℝ := fun t =>
      (t - a) ^ 2 / (2 * h) * Hm - (t₀ - t) ^ 2 / (2 * h) * Ha + M / 6 * (t - t₀) ^ 3
    let antiR : ℝ → ℝ := fun t =>
      -(b - t) ^ 2 / (2 * h) * Hm + (t - t₀) ^ 2 / (2 * h) * Hb + M / 6 * (t - t₀) ^ 3
    have hdL : ∀ t : ℝ, HasDerivAt antiL (QL t) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ => (x - a) ^ 2 / (2 * h) * Hm) (((t - a) / h) * Hm) t := by
        convert ((((hasDerivAt_id' t).sub_const a).pow 2).div_const (2 * h)).mul_const Hm using 1
        field_simp [hh_pos.ne']; ring
      have hsubL : HasDerivAt (fun x : ℝ => t₀ - x) (0 - 1) t :=
        (hasDerivAt_const t t₀).sub (hasDerivAt_id' t)
      have h2 : HasDerivAt (fun x : ℝ => (t₀ - x) ^ 2 / (2 * h) * Ha) (-(((t₀ - t) / h) * Ha)) t := by
        convert ((hsubL.pow 2).div_const (2 * h)).mul_const Ha using 1
        field_simp [hh_pos.ne']; ring
      have h3 : HasDerivAt (fun x : ℝ => M / 6 * (x - t₀) ^ 3) (M / 2 * (t - t₀) ^ 2) t := by
        convert (((hasDerivAt_id' t).sub_const t₀).pow 3).const_mul (M / 6) using 1
        ring
      have h12 :
          HasDerivAt (fun x : ℝ => (x - a) ^ 2 / (2 * h) * Hm - (t₀ - x) ^ 2 / (2 * h) * Ha)
            (((t - a) / h) * Hm - -(((t₀ - t) / h) * Ha)) t := h1.sub h2
      have h123 :
          HasDerivAt antiL
            ((((t - a) / h) * Hm - -(((t₀ - t) / h) * Ha)) + M / 2 * (t - t₀) ^ 2) t := h12.add h3
      exact h123.congr_deriv (by dsimp [QL]; ring)
    have hdR : ∀ t : ℝ, HasDerivAt antiR (QR t) t := by
      intro t
      have hsubR : HasDerivAt (fun x : ℝ => b - x) (0 - 1) t :=
        (hasDerivAt_const t b).sub (hasDerivAt_id' t)
      have h1 : HasDerivAt (fun x : ℝ => -(b - x) ^ 2 / (2 * h) * Hm) (((b - t) / h) * Hm) t := by
        convert (((hsubR.pow 2).neg).div_const (2 * h)).mul_const Hm using 1
        field_simp [hh_pos.ne']; ring
      have h2 : HasDerivAt (fun x : ℝ => (x - t₀) ^ 2 / (2 * h) * Hb) (((t - t₀) / h) * Hb) t := by
        convert ((((hasDerivAt_id' t).sub_const t₀).pow 2).div_const (2 * h)).mul_const Hb using 1
        field_simp [hh_pos.ne']; ring
      have h3 : HasDerivAt (fun x : ℝ => M / 6 * (x - t₀) ^ 3) (M / 2 * (t - t₀) ^ 2) t := by
        convert (((hasDerivAt_id' t).sub_const t₀).pow 3).const_mul (M / 6) using 1
        ring
      have h12 :
          HasDerivAt (fun x : ℝ => -(b - x) ^ 2 / (2 * h) * Hm + (x - t₀) ^ 2 / (2 * h) * Hb)
            (((b - t) / h) * Hm + ((t - t₀) / h) * Hb) t := h1.add h2
      have h123 :
          HasDerivAt antiR
            (((b - t) / h) * Hm + ((t - t₀) / h) * Hb + M / 2 * (t - t₀) ^ 2) t := h12.add h3
      exact h123.congr_deriv (by dsimp [QR])
    have hvalL : (∫ t in a..t₀, QL t) = (h / 2) * (Hm + Ha) + M * h ^ 3 / 6 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdL t)
        ((show Continuous QL by unfold QL; fun_prop).intervalIntegrable a t₀)]
      dsimp [antiL, t₀, h, w]
      field_simp [(show b - a ≠ 0 by linarith)]
      ring
    have hvalR : (∫ t in t₀..b, QR t) = (h / 2) * (Hm + Hb) + M * h ^ 3 / 6 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdR t)
        ((show Continuous QR by unfold QR; fun_prop).intervalIntegrable t₀ b)]
      dsimp [antiR, t₀, h, w]
      field_simp [(show b - a ≠ 0 by linarith)]
      ring
    have htot :
        (h / 2) * (Hm + Ha) + M * h ^ 3 / 6 + ((h / 2) * (Hm + Hb) + M * h ^ 3 / 6) =
          (w / 4) * (2 * Hm + Ha + Hb) + M * w ^ 3 / 24 := by
      dsimp [h]; ring
    linarith

/-! ## 5. Divided-`u^3` Taylor Polynomials & Remainder Bounds (`quadSubExp` and `cosSubQuad`) -/

/-- Exact divided-`u^3` function `(1 - u^2 / 2 - exp(-u^2 / 2)) / u^3`. -/
def quadSubExpDivCubeReal (u : ℝ) : ℝ :=
  (1 - u ^ 2 / 2 - Real.exp (-u ^ 2 / 2)) / u ^ 3

/-- Degree-15 (`k = 2..9`) Taylor polynomial of `(1 - u^2 / 2 - exp(-u^2 / 2)) / u^3`. -/
def quadSubExpDivCubePoly (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 9,
    (-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * u ^ (2 * k - 3)

/-- Exact divided-`u^3` function `(cos u - (1 - u^2 / 2)) / u^3`. -/
def cosSubQuadDivCubeReal (u : ℝ) : ℝ :=
  (Real.cos u - (1 - u ^ 2 / 2)) / u ^ 3

/-- Degree-15 (`k = 2..9`) Taylor polynomial of `(cos u - (1 - u^2 / 2)) / u^3`. -/
def cosSubQuadDivCubePoly (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 2 9,
    (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * u ^ (2 * k - 3)

private theorem quadSubExp_rem_eq (u : ℝ) (hu : u ≠ 0) :
    quadSubExpDivCubeReal u - quadSubExpDivCubePoly u =
      -expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 3 := by
  unfold quadSubExpDivCubeReal quadSubExpDivCubePoly expNegTaylorRem
  have hrange : Finset.range 10 = insert 0 (insert 1 (Finset.Icc 2 9)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hk0 : (-(u ^ 2 / 2)) ^ 0 / ((0 : ℕ).factorial : ℝ) = 1 := by norm_num
  have hk1 : (-(u ^ 2 / 2)) ^ 1 / ((1 : ℕ).factorial : ℝ) = -(u ^ 2 / 2) := by norm_num
  rw [hk0, hk1]
  have hsum :
      ∑ k ∈ Finset.Icc 2 9, (-(u ^ 2 / 2)) ^ k / (k.factorial : ℝ) =
        u ^ 3 * ∑ k ∈ Finset.Icc 2 9,
          (-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * u ^ (2 * k - 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hpow_neg : (-(u ^ 2 / 2)) ^ k = (-1 : ℝ) ^ k * u ^ (2 * k) / (2 : ℝ) ^ k := by
      calc
        (-(u ^ 2 / 2)) ^ k = (-1 * (u ^ 2 / 2)) ^ k := by ring
        _ = (-1 : ℝ) ^ k * (u ^ 2 / 2) ^ k := mul_pow _ _ k
        _ = (-1 : ℝ) ^ k * (u ^ (2 * k) / (2 : ℝ) ^ k) := by rw [div_pow, ← pow_mul]
        _ = (-1 : ℝ) ^ k * u ^ (2 * k) / (2 : ℝ) ^ k := by ring
    have hu_pow : u ^ 3 * u ^ (2 * k - 3) = u ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_neg]
    linear_combination (-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * hu_pow.symm
  have hpoly_neg :
      ∑ k ∈ Finset.Icc 2 9,
          (-1 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * u ^ (2 * k - 3) =
        -(∑ k ∈ Finset.Icc 2 9,
          (-1 : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) * u ^ (2 * k - 3)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ]; ring
  have hexp_eq : Real.exp (-(u ^ 2 / 2)) = Real.exp (-u ^ 2 / 2) :=
    congrArg Real.exp (by ring)
  rw [hsum, hpoly_neg, hexp_eq]
  field_simp [hu]
  ring

private theorem cosSubQuad_rem_eq (u : ℝ) (hu : u ≠ 0) :
    cosSubQuadDivCubeReal u - cosSubQuadDivCubePoly u =
      (expImagTaylorRem 20 u).re / u ^ 3 := by
  unfold cosSubQuadDivCubeReal cosSubQuadDivCubePoly
  rw [show (20 : ℕ) = 2 * 10 by norm_num, re_expImagTaylorRem_two_mul 10 u]
  have hrange : Finset.range 10 = insert 0 (insert 1 (Finset.Icc 2 9)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hk0 : (-1 : ℝ) ^ 0 * u ^ (2 * 0) / ((2 * 0).factorial : ℝ) = 1 := by norm_num
  have hk1 : (-1 : ℝ) ^ 1 * u ^ (2 * 1) / ((2 * 1).factorial : ℝ) = -(u ^ 2 / 2) := by
    norm_num [Nat.factorial]; ring
  rw [hk0, hk1]
  have hsum :
      ∑ k ∈ Finset.Icc 2 9, (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ) =
        u ^ 3 * ∑ k ∈ Finset.Icc 2 9,
          (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * u ^ (2 * k - 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hu_pow : u ^ 3 * u ^ (2 * k - 3) = u ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    linear_combination (-1 : ℝ) ^ k / ((2 * k).factorial : ℝ) * hu_pow.symm
  rw [hsum]
  field_simp [hu]
  ring

/-- First and second `t`-derivatives and remainder bounds (`j = 0, 1, 2`) for
`quadSubExpDivCubeReal (c * t) - quadSubExpDivCubePoly (c * t)` on `0 < c * t ≤ u_max`. -/
theorem quadSubExpDivCube_rem_bounds {c t u_max : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hu : c * t ≤ u_max) :
    let R₀ := fun s : ℝ => quadSubExpDivCubeReal (c * s) - quadSubExpDivCubePoly (c * s)
    let R₁ := fun s : ℝ =>
      c * (3 * expNegTaylorRem 10 ((c * s) ^ 2 / 2) / (c * s) ^ 4 +
        expNegTaylorRem 9 ((c * s) ^ 2 / 2) / (c * s) ^ 2)
    let R₂ := fun s : ℝ =>
      c ^ 2 * (-12 * expNegTaylorRem 10 ((c * s) ^ 2 / 2) / (c * s) ^ 5 -
        5 * expNegTaylorRem 9 ((c * s) ^ 2 / 2) / (c * s) ^ 3 -
        expNegTaylorRem 8 ((c * s) ^ 2 / 2) / (c * s))
    HasDerivAt R₀ (R₁ t) t ∧
      HasDerivAt R₁ (R₂ t) t ∧
      |R₀ t| ≤ u_max ^ 17 / 3715891200 ∧
      |R₁ t| ≤ 23 * c * u_max ^ 16 / 3715891200 ∧
      |R₂ t| ≤ 472 * c ^ 2 * u_max ^ 15 / 3715891200 := by
  intro R₀ R₁ R₂
  have hlin : ∀ s : ℝ, HasDerivAt (fun x : ℝ => c * x) c s :=
    fun s => by simpa using (hasDerivAt_id' s).const_mul c
  have hsq : ∀ s : ℝ, HasDerivAt (fun x : ℝ => (c * x) ^ 2 / 2) (c * (c * s)) s :=
    fun s => (((hlin s).pow 2).div_const 2).congr_deriv (by ring)
  have hd_E : ∀ (m : ℕ) (s : ℝ),
      HasDerivAt (fun x : ℝ => expNegTaylorRem (m + 1) ((c * x) ^ 2 / 2))
        (-c * (c * s) * expNegTaylorRem m ((c * s) ^ 2 / 2)) s := by
    intro m s
    have hc1 := (hasDerivAt_expNegTaylorRem_succ m ((c * s) ^ 2 / 2)).comp s (hsq s)
    change HasDerivAt (fun x : ℝ => expNegTaylorRem (m + 1) ((c * x) ^ 2 / 2))
      (-expNegTaylorRem m ((c * s) ^ 2 / 2) * (c * (c * s))) s at hc1
    exact hc1.congr_deriv (by ring)
  have hpos_nhds : ∀ᶠ s in nhds t, 0 < c * s :=
    (continuous_const.mul continuous_id).isOpen_preimage (Set.Ioi 0) isOpen_Ioi |>.mem_nhds
      (mul_pos hc ht)
  have heq_nhds : R₀ =ᶠ[nhds t] fun s => -expNegTaylorRem 10 ((c * s) ^ 2 / 2) / (c * s) ^ 3 := by
    filter_upwards [hpos_nhds] with s hs
    exact quadSubExp_rem_eq (c * s) hs.ne'
  set u := c * t
  have hu_pos : 0 < u := mul_pos hc ht
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hd1 : HasDerivAt R₀ (R₁ t) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq_nhds
    have hnum := (hd_E 9 t).neg
    have hden := (hlin t).pow 3
    refine (hnum.div hden (pow_ne_zero 3 hu_ne)).congr_deriv ?_
    dsimp [R₁, u]
    field_simp [hu_ne]
    ring
  have hd2 : HasDerivAt R₁ (R₂ t) t := by
    have hq1 : HasDerivAt
        (fun s : ℝ => 3 * expNegTaylorRem 10 ((c * s) ^ 2 / 2) / (c * s) ^ 4)
        (c * (-3 * expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 3 -
          12 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 5)) t := by
      refine (((hd_E 9 t).const_mul 3).div ((hlin t).pow 4) (pow_ne_zero 4 hu_ne)).congr_deriv ?_
      dsimp [u]
      field_simp [hu_ne]
      ring
    have hq2 : HasDerivAt
        (fun s : ℝ => expNegTaylorRem 9 ((c * s) ^ 2 / 2) / (c * s) ^ 2)
        (c * (-expNegTaylorRem 8 (u ^ 2 / 2) / u -
          2 * expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 3)) t := by
      refine ((hd_E 8 t).div ((hlin t).pow 2) (pow_ne_zero 2 hu_ne)).congr_deriv ?_
      dsimp [u]
      field_simp [hu_ne]
    exact ((hq1.add hq2).const_mul c).congr_deriv (by dsimp [R₂, u]; ring)
  -- Remainder magnitude bounds at `u = c * t`:
  have hs_nn : 0 ≤ u ^ 2 / 2 := by positivity
  have hE10 := abs_expNegTaylorRem_le 10 hs_nn
  have hE9 := abs_expNegTaylorRem_le 9 hs_nn
  have hE8 := abs_expNegTaylorRem_le 8 hs_nn
  have hf10 : (u ^ 2 / 2) ^ 10 / ((10 : ℕ).factorial : ℝ) = u ^ 20 / 3715891200 := by
    norm_num [Nat.factorial]; ring
  have hf9 : (u ^ 2 / 2) ^ 9 / ((9 : ℕ).factorial : ℝ) = 20 * u ^ 18 / 3715891200 := by
    norm_num [Nat.factorial]; ring
  have hf8 : (u ^ 2 / 2) ^ 8 / ((8 : ℕ).factorial : ℝ) = 360 * u ^ 16 / 3715891200 := by
    norm_num [Nat.factorial]; ring
  rw [hf10] at hE10
  rw [hf9] at hE9
  rw [hf8] at hE8
  have hb0 : |R₀ t| ≤ u_max ^ 17 / 3715891200 := by
    have hR0_eq : R₀ t = -expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 3 := quadSubExp_rem_eq u hu_ne
    rw [hR0_eq, abs_div, abs_neg, abs_of_pos (pow_pos hu_pos 3)]
    calc
      |expNegTaylorRem 10 (u ^ 2 / 2)| / u ^ 3 ≤ (u ^ 20 / 3715891200) / u ^ 3 :=
        div_le_div_of_nonneg_right hE10 (by positivity)
      _ = u ^ 17 / 3715891200 := by field_simp [hu_ne]
      _ ≤ u_max ^ 17 / 3715891200 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_pos.le hu 17) (by norm_num)
  have hb1 : |R₁ t| ≤ 23 * c * u_max ^ 16 / 3715891200 := by
    dsimp [R₁]
    change |c * (3 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 4 +
        expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 2)| ≤ _
    rw [abs_mul, abs_of_pos hc]
    have ht1 : |3 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 4| ≤ 3 * u ^ 16 / 3715891200 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (pow_pos hu_pos 4)]
      calc
        3 * |expNegTaylorRem 10 (u ^ 2 / 2)| / u ^ 4 ≤ 3 * (u ^ 20 / 3715891200) / u ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE10 (by norm_num)) (by positivity)
        _ = 3 * u ^ 16 / 3715891200 := by field_simp [hu_ne]
    have ht2 : |expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 2| ≤ 20 * u ^ 16 / 3715891200 := by
      rw [abs_div, abs_of_pos (pow_pos hu_pos 2)]
      calc
        |expNegTaylorRem 9 (u ^ 2 / 2)| / u ^ 2 ≤ (20 * u ^ 18 / 3715891200) / u ^ 2 :=
          div_le_div_of_nonneg_right hE9 (by positivity)
        _ = 20 * u ^ 16 / 3715891200 := by field_simp [hu_ne]
    have hsum :
        |3 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 4 +
            expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 2| ≤ 23 * u_max ^ 16 / 3715891200 := by
      have hp := pow_le_pow_left₀ hu_pos.le hu 16
      linarith [abs_add_le (3 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 4)
        (expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 2)]
    calc
      c * |3 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 4 +
          expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 2| ≤
        c * (23 * u_max ^ 16 / 3715891200) := mul_le_mul_of_nonneg_left hsum hc.le
      _ = 23 * c * u_max ^ 16 / 3715891200 := by ring
  have hb2 : |R₂ t| ≤ 472 * c ^ 2 * u_max ^ 15 / 3715891200 := by
    dsimp [R₂]
    change |c ^ 2 * (-12 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 5 -
        5 * expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 3 -
        expNegTaylorRem 8 (u ^ 2 / 2) / u)| ≤ _
    rw [abs_mul, abs_of_pos (pow_pos hc 2)]
    have ht1 : |-12 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 5| ≤ 12 * u ^ 15 / 3715891200 := by
      rw [abs_div, abs_mul, show |(-12 : ℝ)| = 12 by norm_num,
        abs_of_pos (pow_pos hu_pos 5)]
      calc
        12 * |expNegTaylorRem 10 (u ^ 2 / 2)| / u ^ 5 ≤ 12 * (u ^ 20 / 3715891200) / u ^ 5 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE10 (by norm_num)) (by positivity)
        _ = 12 * u ^ 15 / 3715891200 := by field_simp [hu_ne]
    have ht2 : |5 * expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 3| ≤ 100 * u ^ 15 / 3715891200 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
        abs_of_pos (pow_pos hu_pos 3)]
      calc
        5 * |expNegTaylorRem 9 (u ^ 2 / 2)| / u ^ 3 ≤ 5 * (20 * u ^ 18 / 3715891200) / u ^ 3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE9 (by norm_num)) (by positivity)
        _ = 100 * u ^ 15 / 3715891200 := by field_simp [hu_ne]; ring
    have ht3 : |expNegTaylorRem 8 (u ^ 2 / 2) / u| ≤ 360 * u ^ 15 / 3715891200 := by
      rw [abs_div, abs_of_pos hu_pos]
      calc
        |expNegTaylorRem 8 (u ^ 2 / 2)| / u ≤ (360 * u ^ 16 / 3715891200) / u :=
          div_le_div_of_nonneg_right hE8 hu_pos.le
        _ = 360 * u ^ 15 / 3715891200 := by field_simp [hu_ne]
    have hsum :
        |-12 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 5 -
            5 * expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 3 -
            expNegTaylorRem 8 (u ^ 2 / 2) / u| ≤ 472 * u_max ^ 15 / 3715891200 := by
      have hp := pow_le_pow_left₀ hu_pos.le hu 15
      have htri1 := abs_sub
        (-12 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 5 -
          5 * expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 3)
        (expNegTaylorRem 8 (u ^ 2 / 2) / u)
      have htri2 := abs_sub
        (-12 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 5)
        (5 * expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 3)
      linarith
    calc
      c ^ 2 * |-12 * expNegTaylorRem 10 (u ^ 2 / 2) / u ^ 5 -
          5 * expNegTaylorRem 9 (u ^ 2 / 2) / u ^ 3 -
          expNegTaylorRem 8 (u ^ 2 / 2) / u| ≤
        c ^ 2 * (472 * u_max ^ 15 / 3715891200) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 472 * c ^ 2 * u_max ^ 15 / 3715891200 := by ring
  exact ⟨hd1, hd2, hb0, hb1, hb2⟩

/-- First and second `t`-derivatives and remainder bounds (`j = 0, 1, 2`) for
`cosSubQuadDivCubeReal (c * t) - cosSubQuadDivCubePoly (c * t)` on `0 < c * t ≤ u_max`. -/
theorem cosSubQuadDivCube_rem_bounds {c t u_max : ℝ}
    (hc : 0 < c) (ht : 0 < t) (hu : c * t ≤ u_max) :
    let R₀ := fun s : ℝ => cosSubQuadDivCubeReal (c * s) - cosSubQuadDivCubePoly (c * s)
    let R₁ := fun s : ℝ =>
      c * (-(expImagTaylorRem 19 (c * s)).im / (c * s) ^ 3 -
        3 * (expImagTaylorRem 20 (c * s)).re / (c * s) ^ 4)
    let R₂ := fun s : ℝ =>
      c ^ 2 * (-(expImagTaylorRem 18 (c * s)).re / (c * s) ^ 3 +
        6 * (expImagTaylorRem 19 (c * s)).im / (c * s) ^ 4 +
        12 * (expImagTaylorRem 20 (c * s)).re / (c * s) ^ 5)
    HasDerivAt R₀ (R₁ t) t ∧
      HasDerivAt R₁ (R₂ t) t ∧
      |R₀ t| ≤ u_max ^ 17 / 3715891200 ∧
      |R₁ t| ≤ 23 * c * u_max ^ 16 / 3715891200 ∧
      |R₂ t| ≤ 512 * c ^ 2 * u_max ^ 15 / 3715891200 := by
  intro R₀ R₁ R₂
  have hlin : ∀ s : ℝ, HasDerivAt (fun x : ℝ => c * x) c s :=
    fun s => by simpa using (hasDerivAt_id' s).const_mul c
  have hd_re20 : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => (expImagTaylorRem 20 (c * x)).re)
        (-c * (expImagTaylorRem 19 (c * s)).im) s := by
    intro s
    have hc1 := (hasDerivAt_expImagTaylorRem_succ 19 (c * s)).scomp s (hlin s)
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc1).congr_deriv ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, Complex.reCLM_apply,
      Complex.mul_re, Complex.I_re, Complex.I_im]
    ring
  have hd_im19 : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => (expImagTaylorRem 19 (c * x)).im)
        (c * (expImagTaylorRem 18 (c * s)).re) s := by
    intro s
    have hc1 := (hasDerivAt_expImagTaylorRem_succ 18 (c * s)).scomp s (hlin s)
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hc1).congr_deriv ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, Complex.imCLM_apply,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hpos_nhds : ∀ᶠ s in nhds t, 0 < c * s :=
    (continuous_const.mul continuous_id).isOpen_preimage (Set.Ioi 0) isOpen_Ioi |>.mem_nhds
      (mul_pos hc ht)
  have heq_nhds : R₀ =ᶠ[nhds t] fun s => (expImagTaylorRem 20 (c * s)).re / (c * s) ^ 3 := by
    filter_upwards [hpos_nhds] with s hs
    exact cosSubQuad_rem_eq (c * s) hs.ne'
  set u := c * t
  have hu_pos : 0 < u := mul_pos hc ht
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have hd1 : HasDerivAt R₀ (R₁ t) t := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq_nhds
    refine ((hd_re20 t).div ((hlin t).pow 3) (pow_ne_zero 3 hu_ne)).congr_deriv ?_
    dsimp [R₁, u]
    field_simp [hu_ne]
  have hd2 : HasDerivAt R₁ (R₂ t) t := by
    have hq1 : HasDerivAt
        (fun s : ℝ => -(expImagTaylorRem 19 (c * s)).im / (c * s) ^ 3)
        (c * (-(expImagTaylorRem 18 u).re / u ^ 3 +
          3 * (expImagTaylorRem 19 u).im / u ^ 4)) t := by
      refine (((hd_im19 t).neg).div ((hlin t).pow 3) (pow_ne_zero 3 hu_ne)).congr_deriv ?_
      dsimp [u]
      field_simp [hu_ne]
      ring
    have hq2 : HasDerivAt
        (fun s : ℝ => 3 * (expImagTaylorRem 20 (c * s)).re / (c * s) ^ 4)
        (c * (-3 * (expImagTaylorRem 19 u).im / u ^ 4 -
          12 * (expImagTaylorRem 20 u).re / u ^ 5)) t := by
      refine (((hd_re20 t).const_mul 3).div ((hlin t).pow 4) (pow_ne_zero 4 hu_ne)).congr_deriv ?_
      dsimp [u]
      field_simp [hu_ne]
      ring
    exact ((hq1.sub hq2).const_mul c).congr_deriv (by dsimp [R₂, u]; ring)
  -- Remainder bounds using `3715891200 ≤ 20!`:
  have hC20 : |(expImagTaylorRem 20 u).re| ≤ u ^ 20 / 3715891200 := by
    have hb := (Complex.abs_re_le_norm _).trans (norm_expImagTaylorRem_le 20 u)
    rw [abs_of_pos hu_pos] at hb
    exact hb.trans (div_le_div_of_nonneg_left (pow_nonneg hu_pos.le 20) (by norm_num)
      (by norm_num [Nat.factorial]))
  have hS19 : |(expImagTaylorRem 19 u).im| ≤ 20 * u ^ 19 / 3715891200 := by
    have hb := (Complex.abs_im_le_norm _).trans (norm_expImagTaylorRem_le 19 u)
    rw [abs_of_pos hu_pos] at hb
    calc
      |(expImagTaylorRem 19 u).im| ≤ u ^ 19 / ((19 : ℕ).factorial : ℝ) := hb
      _ = 20 * u ^ 19 / (20 * ((19 : ℕ).factorial : ℝ)) := by
          field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 19))]
      _ ≤ 20 * u ^ 19 / 3715891200 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num [Nat.factorial])
  have hC18 : |(expImagTaylorRem 18 u).re| ≤ 380 * u ^ 18 / 3715891200 := by
    have hb := (Complex.abs_re_le_norm _).trans (norm_expImagTaylorRem_le 18 u)
    rw [abs_of_pos hu_pos] at hb
    calc
      |(expImagTaylorRem 18 u).re| ≤ u ^ 18 / ((18 : ℕ).factorial : ℝ) := hb
      _ = 380 * u ^ 18 / (380 * ((18 : ℕ).factorial : ℝ)) := by
          field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero 18))]
      _ ≤ 380 * u ^ 18 / 3715891200 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num [Nat.factorial])
  have hb0 : |R₀ t| ≤ u_max ^ 17 / 3715891200 := by
    have hR0_eq : R₀ t = (expImagTaylorRem 20 u).re / u ^ 3 := cosSubQuad_rem_eq u hu_ne
    rw [hR0_eq, abs_div, abs_of_pos (pow_pos hu_pos 3)]
    calc
      |(expImagTaylorRem 20 u).re| / u ^ 3 ≤ (u ^ 20 / 3715891200) / u ^ 3 :=
        div_le_div_of_nonneg_right hC20 (by positivity)
      _ = u ^ 17 / 3715891200 := by field_simp [hu_ne]
      _ ≤ u_max ^ 17 / 3715891200 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hu_pos.le hu 17) (by norm_num)
  have hb1 : |R₁ t| ≤ 23 * c * u_max ^ 16 / 3715891200 := by
    dsimp [R₁]
    change |c * (-(expImagTaylorRem 19 u).im / u ^ 3 -
        3 * (expImagTaylorRem 20 u).re / u ^ 4)| ≤ _
    rw [abs_mul, abs_of_pos hc]
    have ht1 : |-(expImagTaylorRem 19 u).im / u ^ 3| ≤ 20 * u ^ 16 / 3715891200 := by
      rw [abs_div, abs_neg, abs_of_pos (pow_pos hu_pos 3)]
      calc
        |(expImagTaylorRem 19 u).im| / u ^ 3 ≤ (20 * u ^ 19 / 3715891200) / u ^ 3 :=
          div_le_div_of_nonneg_right hS19 (by positivity)
        _ = 20 * u ^ 16 / 3715891200 := by field_simp [hu_ne]
    have ht2 : |3 * (expImagTaylorRem 20 u).re / u ^ 4| ≤ 3 * u ^ 16 / 3715891200 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (pow_pos hu_pos 4)]
      calc
        3 * |(expImagTaylorRem 20 u).re| / u ^ 4 ≤ 3 * (u ^ 20 / 3715891200) / u ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC20 (by norm_num)) (by positivity)
        _ = 3 * u ^ 16 / 3715891200 := by field_simp [hu_ne]
    have hsum :
        |-(expImagTaylorRem 19 u).im / u ^ 3 -
            3 * (expImagTaylorRem 20 u).re / u ^ 4| ≤ 23 * u_max ^ 16 / 3715891200 := by
      have hp := pow_le_pow_left₀ hu_pos.le hu 16
      linarith [abs_sub (-(expImagTaylorRem 19 u).im / u ^ 3)
        (3 * (expImagTaylorRem 20 u).re / u ^ 4)]
    calc
      c * |-(expImagTaylorRem 19 u).im / u ^ 3 -
          3 * (expImagTaylorRem 20 u).re / u ^ 4| ≤
        c * (23 * u_max ^ 16 / 3715891200) := mul_le_mul_of_nonneg_left hsum hc.le
      _ = 23 * c * u_max ^ 16 / 3715891200 := by ring
  have hb2 : |R₂ t| ≤ 512 * c ^ 2 * u_max ^ 15 / 3715891200 := by
    dsimp [R₂]
    change |c ^ 2 * (-(expImagTaylorRem 18 u).re / u ^ 3 +
        6 * (expImagTaylorRem 19 u).im / u ^ 4 +
        12 * (expImagTaylorRem 20 u).re / u ^ 5)| ≤ _
    rw [abs_mul, abs_of_pos (pow_pos hc 2)]
    have ht1 : |-(expImagTaylorRem 18 u).re / u ^ 3| ≤ 380 * u ^ 15 / 3715891200 := by
      rw [abs_div, abs_neg, abs_of_pos (pow_pos hu_pos 3)]
      calc
        |(expImagTaylorRem 18 u).re| / u ^ 3 ≤ (380 * u ^ 18 / 3715891200) / u ^ 3 :=
          div_le_div_of_nonneg_right hC18 (by positivity)
        _ = 380 * u ^ 15 / 3715891200 := by field_simp [hu_ne]
    have ht2 : |6 * (expImagTaylorRem 19 u).im / u ^ 4| ≤ 120 * u ^ 15 / 3715891200 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos (pow_pos hu_pos 4)]
      calc
        6 * |(expImagTaylorRem 19 u).im| / u ^ 4 ≤ 6 * (20 * u ^ 19 / 3715891200) / u ^ 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS19 (by norm_num)) (by positivity)
        _ = 120 * u ^ 15 / 3715891200 := by field_simp [hu_ne]; ring
    have ht3 : |12 * (expImagTaylorRem 20 u).re / u ^ 5| ≤ 12 * u ^ 15 / 3715891200 := by
      rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 12),
        abs_of_pos (pow_pos hu_pos 5)]
      calc
        12 * |(expImagTaylorRem 20 u).re| / u ^ 5 ≤ 12 * (u ^ 20 / 3715891200) / u ^ 5 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hC20 (by norm_num)) (by positivity)
        _ = 12 * u ^ 15 / 3715891200 := by field_simp [hu_ne]
    have hsum :
        |-(expImagTaylorRem 18 u).re / u ^ 3 +
            6 * (expImagTaylorRem 19 u).im / u ^ 4 +
            12 * (expImagTaylorRem 20 u).re / u ^ 5| ≤ 512 * u_max ^ 15 / 3715891200 := by
      have hp := pow_le_pow_left₀ hu_pos.le hu 15
      have htri1 := abs_add_le
        (-(expImagTaylorRem 18 u).re / u ^ 3 + 6 * (expImagTaylorRem 19 u).im / u ^ 4)
        (12 * (expImagTaylorRem 20 u).re / u ^ 5)
      have htri2 := abs_add_le
        (-(expImagTaylorRem 18 u).re / u ^ 3)
        (6 * (expImagTaylorRem 19 u).im / u ^ 4)
      linarith
    calc
      c ^ 2 * |-(expImagTaylorRem 18 u).re / u ^ 3 +
          6 * (expImagTaylorRem 19 u).im / u ^ 4 +
          12 * (expImagTaylorRem 20 u).re / u ^ 5| ≤
        c ^ 2 * (512 * u_max ^ 15 / 3715891200) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 512 * c ^ 2 * u_max ^ 15 / 3715891200 := by ring
  exact ⟨hd1, hd2, hb0, hb1, hb2⟩

/-! ## 6. Cancellation-Free Two-Corner Recurrence (`twoCornerQPair`) -/

/-- Cancellation-free real/imaginary recurrence `(qRe_k, qIm_k)` for
`((x + i Y)^k - g^k) / u^3` when `x = g + u^3 * δ` and `Y = u^3 * y0`. -/
def twoCornerQPair : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ × ℝ
  | 0, _, _, _, _, _ => (0, 0)
  | k + 1, x, Y, g, δ, y0 =>
      let p := twoCornerQPair k x Y g δ y0
      (p.1 * x - p.2 * Y + g ^ k * δ, p.1 * Y + p.2 * x + g ^ k * y0)

/-- Exact complex identity `u^3 * (qRe_k + i qIm_k) = (x + i Y)^k - g^k` whenever
`x = g + u^3 * δ` and `Y = u^3 * y0`. -/
theorem cube_mul_twoCornerQPair_eq_pow_sub (k : ℕ) {u x Y g δ y0 : ℝ}
    (hx : x = g + u ^ 3 * δ) (hY : Y = u ^ 3 * y0) :
    ((u ^ 3 : ℝ) : ℂ) *
        (((twoCornerQPair k x Y g δ y0).1 : ℂ) +
          ((twoCornerQPair k x Y g δ y0).2 : ℂ) * Complex.I) =
      ((x : ℂ) + (Y : ℂ) * Complex.I) ^ k - (g : ℂ) ^ k := by
  induction k with
  | zero =>
    simp [twoCornerQPair]
  | succ m ih =>
    simp only [twoCornerQPair]
    set qR := (twoCornerQPair m x Y g δ y0).1
    set qI := (twoCornerQPair m x Y g δ y0).2
    set z : ℂ := (x : ℂ) + (Y : ℂ) * Complex.I
    have hz_sub :
        ((u ^ 3 : ℝ) : ℂ) * ((δ : ℂ) + (y0 : ℂ) * Complex.I) = z - (g : ℂ) := by
      dsimp [z]
      rw [hx, hY]
      push_cast
      ring
    have hstep :
        ((u ^ 3 : ℝ) : ℂ) *
            (((qR * x - qI * Y + g ^ m * δ : ℝ) : ℂ) +
              ((qR * Y + qI * x + g ^ m * y0 : ℝ) : ℂ) * Complex.I) =
          (((u ^ 3 : ℝ) : ℂ) * ((qR : ℂ) + (qI : ℂ) * Complex.I)) * z +
            (g : ℂ) ^ m * (((u ^ 3 : ℝ) : ℂ) * ((δ : ℂ) + (y0 : ℂ) * Complex.I)) := by
      dsimp [z]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hstep, ih, hz_sub, pow_succ, pow_succ]
    ring

/-- Pointwise norm bound connecting `ComplexPowerRectangle.norm_sq_complex_pow_sub_le_max_two_corners`
to `twoCornerQPair` with any nonnegative regularization `0 ≤ η_reg`. -/
theorem norm_marginalCharFun_pow_sub_exp_le_max_twoCornerQPair
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 2 ≤ n)
    {u δ0 δ1 y0 η_reg : ℝ}
    (hu : 0 ≤ u) (hy0 : 0 ≤ y0) (hreg : 0 ≤ η_reg)
    (hx0_pos : 0 < Real.exp (-u ^ 2 / 2) + u ^ 3 * δ0)
    (harg :
      ((n - 2 : ℕ) : ℝ) * (u ^ 3 * y0) ≤
        (3 / 2 : ℝ) * (Real.exp (-u ^ 2 / 2) + u ^ 3 * δ0))
    (hcurv :
      ((n - 1 : ℕ) : ℝ) * Real.exp (-u ^ 2 / 2) ^ n ≤
        ((2 * n - 1 : ℕ) : ℝ) * (Real.exp (-u ^ 2 / 2) + u ^ 3 * δ0) ^ n)
    (hre :
      (marginalCharFun P u).re ∈
        Set.Icc (Real.exp (-u ^ 2 / 2) + u ^ 3 * δ0) (Real.exp (-u ^ 2 / 2) + u ^ 3 * δ1))
    (him : |(marginalCharFun P u).im| ≤ u ^ 3 * y0) :
    let g := Real.exp (-u ^ 2 / 2)
    let x0 := g + u ^ 3 * δ0
    let x1 := g + u ^ 3 * δ1
    let Y := u ^ 3 * y0
    let q0 := twoCornerQPair n x0 Y g δ0 y0
    let q1 := twoCornerQPair n x1 Y g δ1 y0
    ‖marginalCharFun P u ^ n - (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ)‖ ≤
      max (u ^ 3 * Real.sqrt (q0.1 ^ 2 + q0.2 ^ 2 + η_reg))
        (u ^ 3 * Real.sqrt (q1.1 ^ 2 + q1.2 ^ 2 + η_reg)) := by
  intro g x0 x1 Y q0 q1
  have hu3_nn : 0 ≤ u ^ 3 := pow_nonneg hu 3
  have hY_nn : 0 ≤ Y := mul_nonneg hu3_nn hy0
  have hg_nn : 0 ≤ g ^ n := pow_nonneg (Real.exp_pos _).le n
  have hexp_pow : (Real.exp (-(n : ℝ) * u ^ 2 / 2) : ℂ) = ((g ^ n : ℝ) : ℂ) := by
    dsimp [g]
    rw [← Real.exp_nat_mul]
    congr 1; congr 1; ring
  rw [hexp_pow]
  have hcf_re_im :
      marginalCharFun P u =
        ((marginalCharFun P u).re : ℂ) + ((marginalCharFun P u).im : ℂ) * Complex.I :=
    (Complex.re_add_im (marginalCharFun P u)).symm
  have hrect := norm_sq_complex_pow_sub_le_max_two_corners n hn hg_nn hx0_pos hY_nn
    harg hcurv hre (abs_le.mp him)
  rw [← hcf_re_im] at hrect
  have hcorner_norm : ∀ (x δ : ℝ), x = g + u ^ 3 * δ →
      ‖((x : ℂ) + (Y : ℂ) * Complex.I) ^ n - ((g ^ n : ℝ) : ℂ)‖ ≤
        u ^ 3 * Real.sqrt ((twoCornerQPair n x Y g δ y0).1 ^ 2 +
          (twoCornerQPair n x Y g δ y0).2 ^ 2 + η_reg) := by
    intro x δ hx_eq
    have hid := cube_mul_twoCornerQPair_eq_pow_sub n (Y := Y) (y0 := y0) hx_eq rfl
    rw [Complex.ofReal_pow]
    rw [← hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu3_nn,
      Complex.norm_add_mul_I]
    exact mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith)) hu3_nn
  have hc0 := hcorner_norm x0 δ0 rfl
  have hc1 := hcorner_norm x1 δ1 rfl
  have hmax_sq :
      max (‖((x0 : ℂ) + (Y : ℂ) * Complex.I) ^ n - ((g ^ n : ℝ) : ℂ)‖ ^ 2)
          (‖((x1 : ℂ) + (Y : ℂ) * Complex.I) ^ n - ((g ^ n : ℝ) : ℂ)‖ ^ 2) ≤
        max (u ^ 3 * Real.sqrt (q0.1 ^ 2 + q0.2 ^ 2 + η_reg))
          (u ^ 3 * Real.sqrt (q1.1 ^ 2 + q1.2 ^ 2 + η_reg)) ^ 2 := by
    refine max_le ?_ ?_
    · exact (pow_le_pow_left₀ (norm_nonneg _) hc0 2).trans
        (pow_le_pow_left₀ (by positivity) (le_max_left _ _) 2)
    · exact (pow_le_pow_left₀ (norm_nonneg _) hc1 2).trans
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2)
  have htot := hrect.trans hmax_sq
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (le_trans (by positivity) (le_max_left
      (u ^ 3 * Real.sqrt (q0.1 ^ 2 + q0.2 ^ 2 + η_reg))
      (u ^ 3 * Real.sqrt (q1.1 ^ 2 + q1.2 ^ 2 + η_reg))))]
  exact Real.sqrt_le_sqrt htot

/-! ## 7. Optimizer Polynomial Support Contractions (`n ≥ 4` and `n = 4`) -/

/-- For all real `4 ≤ w`, `supportScaleExcess w < 1 / 8`. -/
theorem supportScaleExcess_lt_one_eighth {w : ℝ} (hw : 4 ≤ w) :
    supportScaleExcess w < 1 / 8 := by
  have hw0 : 0 < w := by linarith
  have hw1 : 1 < w := by linarith
  have hw_sub : 0 < w - 1 := by linarith
  have hpoly : 64 * w ^ 3 < (w - 1) * (8 * w + 5) ^ 2 := by
    have hid :
        (w - 1) * (8 * w + 5) ^ 2 - 64 * w ^ 3 =
          16 * (w - 4) ^ 2 + 73 * (w - 4) + 11 := by ring
    have hnn : 0 ≤ 16 * (w - 4) ^ 2 + 73 * (w - 4) :=
      add_nonneg (by positivity) (mul_nonneg (by norm_num) (by linarith))
    linarith
  have hdiv : w / (w - 1) < ((8 * w + 5) / (8 * w)) ^ 2 := by
    rw [div_lt_iff₀ hw_sub, div_pow, div_mul_eq_mul_div,
      lt_div_iff₀ (show (0 : ℝ) < (8 * w) ^ 2 by positivity)]
    linarith
  rw [← supportScale_sq hw1] at hdiv
  have hs_pos : 0 < supportScale w := supportScale_pos hw1
  have hrhs_pos : 0 < (8 * w + 5) / (8 * w) := by positivity
  have hs_lt : supportScale w < (8 * w + 5) / (8 * w) := by
    nlinarith [hs_pos, hrhs_pos, hdiv]
  have hmul : w * (supportScale w - 1) < 5 / 8 := by
    have hsub : supportScale w - 1 < 5 / (8 * w) := by
      have heq : (8 * w + 5) / (8 * w) - 1 = 5 / (8 * w) := by field_simp [hw0.ne']; ring
      linarith
    have hm := mul_lt_mul_of_pos_left hsub hw0
    have hcancel : w * (5 / (8 * w)) = 5 / 8 := by field_simp [hw0.ne']
    linarith
  unfold supportScaleExcess
  linarith

/-- **Universal closed-form optimizer support contraction (`4 ≤ n`, `|y| < 2 * r + 5 / 2`):**
for any attained positive closed-CDF ratio maximizer `(P, H)` at `4 ≤ n` satisfying
`optimalConstant (n - 1) ≤ A ≤ optimalConstant n`, `256 / 625 ≤ optimalConstant n`, and
`thirdAbsoluteMoment P ≤ r`, every `y ∈ (P : Measure ℝ).support` satisfies
`|y| < 2 * r + 5 / 2`. -/
theorem support_abs_lt_two_mul_add_five_halves_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 4 ≤ n) {H A r : ℝ}
    (hA : optimalConstant (n - 1) ≤ A)
    (hCA : A ≤ optimalConstant n)
    (hC : (256 / 625 : ℝ) ≤ optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < 2 * r + 5 / 2 := by
  by_contra hnot
  have hT_ge : 2 * r + 5 / 2 ≤ |y| := not_lt.mp hnot
  have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have hr1 : 1 ≤ r := hρ1.trans hr
  set q : ℝ := r - 1
  set s : ℝ := |y| - (2 * r + 5 / 2)
  have hq0 : 0 ≤ q := sub_nonneg.mpr hr1
  have hs0 : 0 ≤ s := sub_nonneg.mpr hT_ge
  have hr_eq : r = 1 + q := by dsimp [q]; ring
  have hT_eq : |y| = 2 * (1 + q) + 5 / 2 + s := by dsimp [s, q]; ring
  have henv_pos := predecessorSupportEnvelope_pos_of_attains hP n (by omega) H A hA hmax y hy
  unfold predecessorSupportEnvelope at henv_pos
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he_lt : supportScaleExcess (n : ℝ) < 1 / 8 := supportScaleExcess_lt_one_eighth hn4
  have he_pos : 0 < supportScaleExcess (n : ℝ) := supportScaleExcess_pos (by linarith)
  have hρ_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hs_pos : 0 < supportScale (n : ℝ) := supportScale_pos (by linarith)
  have hgap_np :
      thirdAbsoluteMoment P * supportScale (n : ℝ) * (n : ℝ) * (A - optimalConstant n) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg hρ_pos.le hs_pos.le) (Nat.cast_nonneg n))
      (sub_nonpos.mpr hCA)
  have hβ_lt : |signedSecondMoment P| < 1 := hP.abs_signedSecondMoment_lt_one
  have hβ_term : 3 * signedSecondMoment P * y ≤ 3 * |y| := by
    have habs := le_abs_self (signedSecondMoment P * y)
    rw [abs_mul] at habs
    have hm : |signedSecondMoment P| * |y| ≤ 1 * |y| :=
      mul_le_mul_of_nonneg_right hβ_lt.le (abs_nonneg y)
    linarith
  have hρ_y2 : 3 / 2 * thirdAbsoluteMoment P * y ^ 2 ≤ 3 / 2 * r * |y| ^ 2 := by
    rw [← sq_abs y]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg |y|)
  have hρ_e : thirdAbsoluteMoment P * supportScaleExcess (n : ℝ) ≤ r / 8 := by
    have hm := mul_le_mul hr he_lt.le he_pos.le (by linarith)
    linarith
  set B : ℝ := -|y| ^ 3 + 3 / 2 * r * |y| ^ 2 + 3 * |y| + r / 8
  have hB_neg : B < 0 := by
    dsimp [B]
    rw [hT_eq, hr_eq]
    have hid :
        -((2 * (1 + q) + 5 / 2 + s) ^ 3 -
            3 / 2 * (1 + q) * (2 * (1 + q) + 5 / 2 + s) ^ 2 -
            3 * (2 * (1 + q) + 5 / 2 + s) - (1 + q) / 8) =
          -(377 / 8 + 58 * q + 21 * q ^ 2 + 2 * q ^ 3 +
            (177 / 4 + 69 / 2 * q + 6 * q ^ 2) * s +
            (12 + 9 / 2 * q) * s ^ 2 + s ^ 3) := by ring
    have hpos_sum :
        0 < 377 / 8 + 58 * q + 21 * q ^ 2 + 2 * q ^ 3 +
          (177 / 4 + 69 / 2 * q + 6 * q ^ 2) * s +
          (12 + 9 / 2 * q) * s ^ 2 + s ^ 3 := by positivity
    linarith
  have hbrack_le :
      -|y| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * y ^ 2 +
          3 * signedSecondMoment P * y +
          thirdAbsoluteMoment P * supportScaleExcess (n : ℝ) ≤ B := by
    dsimp [B]; linarith
  have hC_pos : 0 < optimalConstant n := by linarith
  have hC_term :
      optimalConstant n *
          (-|y| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * y ^ 2 +
            3 * signedSecondMoment P * y +
            thirdAbsoluteMoment P * supportScaleExcess (n : ℝ)) ≤
        (256 / 625 : ℝ) * B := by
    calc
      optimalConstant n *
          (-|y| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * y ^ 2 +
            3 * signedSecondMoment P * y +
            thirdAbsoluteMoment P * supportScaleExcess (n : ℝ)) ≤
        optimalConstant n * B := mul_le_mul_of_nonneg_left hbrack_le hC_pos.le
      _ ≤ (256 / 625 : ℝ) * B := mul_le_mul_of_nonpos_right hC hB_neg.le
  have hE_neg : |y| ^ 3 / 15 + |y| / 5 + 1 / 4 + (256 / 625 : ℝ) * B < 0 := by
    dsimp [B]
    rw [hT_eq, hr_eq]
    have hid :
        (2 * (1 + q) + 5 / 2 + s) ^ 3 / 15 + (2 * (1 + q) + 5 / 2 + s) / 5 + 1 / 4 +
          (256 / 625 : ℝ) *
            (-(2 * (1 + q) + 5 / 2 + s) ^ 3 +
              3 / 2 * (1 + q) * (2 * (1 + q) + 5 / 2 + s) ^ 2 +
              3 * (2 * (1 + q) + 5 / 2 + s) + (1 + q) / 8) =
          -(60387 / 5000 + 19071 / 1250 * q + 3126 / 625 * q ^ 2 + 536 / 1875 * q ^ 3 +
            (34687 / 2500 + 6582 / 625 * q + 1036 / 625 * q ^ 2) * s +
            (5019 / 1250 + 902 / 625 * q) * s ^ 2 + 643 / 1875 * s ^ 3) := by ring
    rw [hid]
    have hpos_sum :
        0 < 60387 / 5000 + 19071 / 1250 * q + 3126 / 625 * q ^ 2 + 536 / 1875 * q ^ 3 +
          (34687 / 2500 + 6582 / 625 * q + 1036 / 625 * q ^ 2) * s +
          (5019 / 1250 + 902 / 625 * q) * s ^ 2 + 643 / 1875 * s ^ 3 := by positivity
    linarith
  linarith

/-- Almost-everywhere corollary `∀ᵐ x ∂P, |x| ≤ 2 * r + 5 / 2` of
`support_abs_lt_two_mul_add_five_halves_of_attains`. -/
theorem ae_abs_le_two_mul_add_five_halves_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 4 ≤ n) {H A r : ℝ}
    (hA : optimalConstant (n - 1) ≤ A)
    (hCA : A ≤ optimalConstant n)
    (hC : (256 / 625 : ℝ) ≤ optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r) :
    ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 2 * r + 5 / 2 := by
  have hae_supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]
    exact Measure.measure_compl_support
  filter_upwards [hae_supp] with x hx
  exact (support_abs_lt_two_mul_add_five_halves_of_attains hP hn hA hCA hC hmax hr hx).le

private theorem n4_support_abs_lt_generic
    (hK3 : optimalConstant 3 ≤ finiteConstK3)
    (hC4 : (256 / 625 : ℝ) < optimalConstant 4)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H r bcap R₀ : ℝ}
    (hmax : Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) = optimalConstant 4)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hb0 : 0 ≤ bcap) (hb1 : bcap < 1)
    (hb_cert : r ^ 2 * (1 - bcap ^ 2) < (1 + bcap ^ 2) ^ 2)
    (hB_neg : ∀ s : ℝ, 0 ≤ s →
      -(R₀ + s) ^ 3 + 3 / 2 * r * (R₀ + s) ^ 2 + 3 * bcap * (R₀ + s) + r / 8 < 0)
    (hE_np : ∀ s : ℝ, 0 ≤ s →
      (R₀ + s) ^ 3 / 15 + (R₀ + s) / 5 + 1 / 15 +
        (256 / 625 : ℝ) *
          (-(R₀ + s) ^ 3 + 3 / 2 * r * (R₀ + s) ^ 2 + 3 * bcap * (R₀ + s) + r / 8) ≤ 0)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < R₀ := by
  by_contra hnot
  have hy_ge : R₀ ≤ |y| := not_lt.mp hnot
  set s : ℝ := |y| - R₀
  have hs0 : 0 ≤ s := sub_nonneg.mpr hy_ge
  have hT_eq : |y| = R₀ + s := by dsimp [s]; ring
  have hbeta_lt : |signedSecondMoment P| < bcap :=
    hP.abs_signedSecondMoment_lt_of_rho_le hr ⟨hb0, hb1⟩ hb_cert
  have hcontact := predecessor_contact_of_attains hP 4 (by decide) H finiteConstK3
    (by simpa using hK3) (by simpa using hmax) y hy
  have he4_lt : supportScaleExcess (4 : ℝ) < 1 / 8 :=
    supportScaleExcess_lt_one_eighth (by norm_num)
  have he4_pos : 0 < supportScaleExcess (4 : ℝ) := supportScaleExcess_pos (by norm_num)
  have hrho_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hr_nn : 0 ≤ r := hrho_pos.le.trans hr
  have hrho_e4 : thirdAbsoluteMoment P * supportScaleExcess (4 : ℝ) ≤ r / 8 := by
    have hm := mul_le_mul hr he4_lt.le he4_pos.le hr_nn
    linarith
  have hK3_lt_C4 : finiteConstK3 < optimalConstant 4 :=
    certFiniteConstK3_upper.trans <| (by norm_num : (409 / 1000 : ℝ) < 256 / 625).trans hC4
  have hs4_pos : 0 < supportScale (4 : ℝ) := supportScale_pos (by norm_num)
  have hgap_neg :
      thirdAbsoluteMoment P * supportScale ((4 : Nat) : ℝ) * ((4 : Nat) : ℝ) *
        (finiteConstK3 - optimalConstant 4) < 0 := by
    have hpos : 0 < thirdAbsoluteMoment P * supportScale ((4 : Nat) : ℝ) * ((4 : Nat) : ℝ) :=
      mul_pos (mul_pos hrho_pos (by simpa using hs4_pos)) (by norm_num)
    nlinarith
  have hbeta_term : 3 * signedSecondMoment P * y ≤ 3 * bcap * |y| := by
    have habs := le_abs_self (signedSecondMoment P * y)
    rw [abs_mul] at habs
    have hm : |signedSecondMoment P| * |y| ≤ bcap * |y| :=
      mul_le_mul_of_nonneg_right hbeta_lt.le (abs_nonneg y)
    linarith
  have hrho_y2 : 3 / 2 * thirdAbsoluteMoment P * y ^ 2 ≤ 3 / 2 * r * |y| ^ 2 := by
    rw [← sq_abs y]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg |y|)
  set B : ℝ := -|y| ^ 3 + 3 / 2 * r * |y| ^ 2 + 3 * bcap * |y| + r / 8
  have hB_lt0 : B < 0 := by
    dsimp [B]; rw [hT_eq]; exact hB_neg s hs0
  have hbrack_le :
      -|y| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * y ^ 2 +
          3 * signedSecondMoment P * y +
          thirdAbsoluteMoment P * supportScaleExcess ((4 : Nat) : ℝ) ≤ B := by
    have h4cast : ((4 : Nat) : ℝ) = (4 : ℝ) := by norm_num
    rw [h4cast]; dsimp [B]; linarith
  have hC4_pos : 0 < optimalConstant 4 := by linarith
  have hC_term :
      optimalConstant 4 *
          (-|y| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * y ^ 2 +
            3 * signedSecondMoment P * y +
            thirdAbsoluteMoment P * supportScaleExcess ((4 : Nat) : ℝ)) <
        (256 / 625 : ℝ) * B := by
    have h1 := mul_le_mul_of_nonneg_left hbrack_le hC4_pos.le
    have h2 := mul_lt_mul_of_neg_right hC4 hB_lt0
    exact h1.trans_lt h2
  have hgauss := (le_abs_self (predecessorGaussianTerm 4 H y)).trans_lt
    (abs_predecessorGaussianTerm_four_lt H y)
  have hphi0_lt : gaussianPDFReal 0 1 0 < (2 / 5 : ℝ) := gaussianPDFReal_zero_lt_two_fifths
  have hcubic_phi0 : (1 / 6 : ℝ) * gaussianPDFReal 0 1 0 * |y| ^ 3 ≤ |y| ^ 3 / 15 := by
    have h3 : 0 ≤ |y| ^ 3 := by positivity
    nlinarith
  have hE_le0 : |y| ^ 3 / 15 + |y| / 5 + 1 / 15 + (256 / 625 : ℝ) * B ≤ 0 := by
    dsimp [B]; rw [hT_eq]; exact hE_np s hs0
  norm_num at hcontact hgap_neg
  linarith

/-- Refined `n = 4` optimizer support contraction (`|y| < 9 / 2`) for `ρ ≤ 2`. -/
theorem n4_support_abs_lt_of_rho_le_two
    (hK3 : optimalConstant 3 ≤ finiteConstK3)
    (hC4 : (256 / 625 : ℝ) < optimalConstant 4)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hmax : Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) = optimalConstant 4)
    (hr : thirdAbsoluteMoment P ≤ 2) :
    ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (9 / 2 : ℝ) := by
  have hae_supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  filter_upwards [hae_supp] with y hy
  refine (n4_support_abs_lt_generic hK3 hC4 hP hmax hr
    (bcap := 343 / 500) (R₀ := 9 / 2)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hy).le
  · intro s hs
    have hid :
        -(9 / 2 + s) ^ 3 + 3 / 2 * (2 : ℝ) * (9 / 2 + s) ^ 2 +
            3 * (343 / 500 : ℝ) * (9 / 2 + s) + (2 : ℝ) / 8 =
          -(2608 / 125 + 7923 / 250 * s + 21 / 2 * s ^ 2 + s ^ 3) := by ring
    rw [hid]
    have hp : 0 < 2608 / 125 + 7923 / 250 * s + 21 / 2 * s ^ 2 + s ^ 3 := by positivity
    linarith
  · intro s hs
    have hid :
        (9 / 2 + s) ^ 3 / 15 + (9 / 2 + s) / 5 + 1 / 15 +
          (256 / 625 : ℝ) *
            (-(9 / 2 + s) ^ 3 + 3 / 2 * (2 : ℝ) * (9 / 2 + s) ^ 2 +
              3 * (343 / 500 : ℝ) * (9 / 2 + s) + (2 : ℝ) / 8) =
          -(2820427 / 1875000 + 2728451 / 312500 * s + 4251 / 1250 * s ^ 2 +
            643 / 1875 * s ^ 3) := by ring
    rw [hid]
    have hp :
        0 < 2820427 / 1875000 + 2728451 / 312500 * s + 4251 / 1250 * s ^ 2 +
          643 / 1875 * s ^ 3 := by positivity
    linarith

/-- Refined `n = 4` optimizer support contraction (`|y| < 5`) for `ρ ≤ 9 / 4`. -/
theorem n4_support_abs_lt_of_rho_le_nine_fourths
    (hK3 : optimalConstant 3 ≤ finiteConstK3)
    (hC4 : (256 / 625 : ℝ) < optimalConstant 4)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hmax : Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) = optimalConstant 4)
    (hr : thirdAbsoluteMoment P ≤ (9 / 4 : ℝ)) :
    ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 5 := by
  have hae_supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  filter_upwards [hae_supp] with y hy
  refine (n4_support_abs_lt_generic hK3 hC4 hP hmax hr
    (bcap := 183 / 250) (R₀ := 5)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hy).le
  · intro s hs
    have hid :
        -(5 + s) ^ 3 + 3 / 2 * (9 / 4 : ℝ) * (5 + s) ^ 2 +
            3 * (183 / 250 : ℝ) * (5 + s) + (9 / 4 : ℝ) / 8 =
          -(23491 / 800 + 19527 / 500 * s + 93 / 8 * s ^ 2 + s ^ 3) := by ring
    rw [hid]
    have hp : 0 < 23491 / 800 + 19527 / 500 * s + 93 / 8 * s ^ 2 + s ^ 3 := by positivity
    linarith
  · intro s hs
    have hid :
        (5 + s) ^ 3 / 15 + (5 + s) / 5 + 1 / 15 +
          (256 / 625 : ℝ) *
            (-(5 + s) ^ 3 + 3 / 2 * (9 / 4 : ℝ) * (5 + s) ^ 2 +
              3 * (183 / 250 : ℝ) * (5 + s) + (9 / 4 : ℝ) / 8) =
          -(41053 / 15625 + 843478 / 78125 * s + 2351 / 625 * s ^ 2 +
            643 / 1875 * s ^ 3) := by ring
    rw [hid]
    have hp :
        0 < 41053 / 15625 + 843478 / 78125 * s + 2351 / 625 * s ^ 2 +
          643 / 1875 * s ^ 3 := by positivity
    linarith

/-- Refined `n = 4` optimizer support contraction (`|y| < 6`) for `ρ ≤ 27 / 10`. -/
theorem n4_support_abs_lt_of_rho_le_27_div_10
    (hK3 : optimalConstant 3 ≤ finiteConstK3)
    (hC4 : (256 / 625 : ℝ) < optimalConstant 4)
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {H : ℝ}
    (hmax : Real.sqrt (4 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 4 H - gaussianCDF (H / Real.sqrt (4 : ℝ))) = optimalConstant 4)
    (hr : thirdAbsoluteMoment P ≤ (27 / 10 : ℝ)) :
    ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 6 := by
  have hae_supp : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  filter_upwards [hae_supp] with y hy
  refine (n4_support_abs_lt_generic hK3 hC4 hP hmax hr
    (bcap := 4 / 5) (R₀ := 6)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_ hy).le
  · intro s hs
    have hid :
        -(6 + s) ^ 3 + 3 / 2 * (27 / 10 : ℝ) * (6 + s) ^ 2 +
            3 * (4 / 5 : ℝ) * (6 + s) + (27 / 10 : ℝ) / 8 =
          -(4437 / 80 + 57 * s + 279 / 20 * s ^ 2 + s ^ 3) := by ring
    rw [hid]
    have hp : 0 < 4437 / 80 + 57 * s + 279 / 20 * s ^ 2 + s ^ 3 := by positivity
    linarith
  · intro s hs
    have hid :
        (6 + s) ^ 3 / 15 + (6 + s) / 5 + 1 / 15 +
          (256 / 625 : ℝ) *
            (-(6 + s) ^ 3 + 3 / 2 * (27 / 10 : ℝ) * (6 + s) ^ 2 +
              3 * (4 / 5 : ℝ) * (6 + s) + (27 / 10 : ℝ) / 8) =
          -(66101 / 9375 + 9967 / 625 * s + 14106 / 3125 * s ^ 2 +
            643 / 1875 * s ^ 3) := by ring
    rw [hid]
    have hp :
        0 < 66101 / 9375 + 9967 / 625 * s + 14106 / 3125 * s ^ 2 +
          643 / 1875 * s ^ 3 := by positivity
    linarith

end BerryEsseen

end
