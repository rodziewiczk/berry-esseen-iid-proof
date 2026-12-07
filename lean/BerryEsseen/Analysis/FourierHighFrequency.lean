module

public import BerryEsseen.Analysis.FourierPeriodBounds
public import BerryEsseen.Analysis.PearsonAndPairedRectangle
public import BerryEsseen.Analysis.HankelAndCubicLoss

/-!
# Complete High-Frequency Half-Line Estimate (`j:fourier:high`)

This module proves Proposition `j:fourier:high` (`sections/fourier.tex`, lines 2103–2210),
bounding `√n * fourierHighIntegral P n` on the infinite half-line `(1 / 2, ∞)` for any actual
standardized probability measure `P` with fourth-moment cap `fourthMoment P ≤ M` and pair-separation
event `𝓔 ⊆ ℝ × ℝ` under `pairLaw P = P ⊗ P`:

1. **Fourth-moment and skewness bounds (`sections/fourier.tex`, line 2199):**
   - `StandardizedLaw.abs_thirdSignedMoment_le_sqrt_fourthMoment_sub_one` and
     `StandardizedLaw.abs_thirdSignedMoment_le_sqrt_sub_one` (`1 ≤ M` and
     `|γ| ≤ √(μ_4 - 1) ≤ √(M - 1)`, building on `StandardizedLaw.one_le_fourthMoment`).

2. **Gaussian comparison tail `T_6` (`sections/fourier.tex`, lines 2197–2202):**
   - `integrableOn_norm_edgeworthCharFun_div_cube` and
     `StandardizedLaw.sqrt_mul_integral_norm_edgeworthCharFun_le_highTerm6`.

3. **Symmetrization and `[1 / 2, highCutoffB]` estimates (`T_1`, `T_{1,opt}`):**
   - `norm_marginalCharFun_sq_eq_pairLaw_cos`: `‖f(t)‖^2 = ∫ cos(t (x - y)) d(P ⊗ P)`.
   - `StandardizedLaw.norm_marginalCharFun_pow_le_exp_highQuadC`:
     `‖f(t)‖^n ≤ exp(-n * highQuadC M (t^2))`.
   - Concave endpoint minimum `highCStar_le_highQuadC` and `C19` chord bound
     `highChord_le_highQuadC` on `[1 / 4, 81 / 100]`, yielding both `highTerm1` and
     `min (highTerm1 M n) (highTerm1Opt M n)` when `0 < highChordSlope M`.

4. **Conditioning on `𝓔`, convex Jensen, and Tonelli on `(highCutoffB, ∞)` (`T_2`–`T_5`):**
   - `norm_marginalCharFun_sq_le_one_sub_two_pairCondExpect_sin_sq` and
     `norm_marginalCharFun_pow_le_pairCondExpect_exp_sin_sq` (normalized by the exact event mass
     `(pairLaw P).real 𝓔`).
   - Joint product integrability `integrable_exp_neg_sin_sq_div_cube_prod`, Fubini/Tonelli
     exchange, and integration of the fixed-`D` period bound against `(pairLaw P).restrict 𝓔`.

5. **Floor monotonicity and Proposition `j:fourier:high` (basic and refined):**
   - `antitoneOn_highBasicSum` and `antitoneOn_highRefinedSum` on `[N, ∞)`.
   - `StandardizedLaw.sqrt_mul_fourierHighIntegral_le_basic`, `_basic_floor`,
     `_refined`, `_refined_floor`, plus opposite-sign `pairCondSqDist` corollaries bridging to
     `HankelAndCubicLoss.lean` while preserving exact zero-atom hypotheses.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set

namespace BerryEsseen

/-! ## 1. Continuity, measurability, and half-line integrability of characteristic functions -/

/-- Measurability of `marginalCharFun P`. -/
theorem measurable_marginalCharFun (P : ProbabilityMeasure ℝ) :
    Measurable (marginalCharFun P) :=
  MeasureTheory.measurable_charFun

/-- Continuity of `marginalCharFun P` on `ℝ`. -/
theorem continuous_marginalCharFun (P : ProbabilityMeasure ℝ) :
    Continuous (marginalCharFun P) := by
  have heq : marginalCharFun P =
      fun t : ℝ => ∫ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) ∂(P : Measure ℝ) :=
    funext (marginalCharFun_apply P)
  rw [heq]
  refine continuous_of_dominated
    (bound := fun _ : ℝ => (1 : ℝ))
    (fun t => ((by fun_prop : Continuous fun x : ℝ =>
      Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))).aestronglyMeasurable)
    (fun t => Filter.Eventually.of_forall fun x => ?_)
    (integrable_const (1 : ℝ))
    (Filter.Eventually.of_forall fun x => by fun_prop)
  rw [Complex.norm_exp]
  simp

/-- Integrability of `t ↦ ‖marginalCharFun P t‖ ^ n / t ^ 3` on `(b, ∞)` for every `0 < b`. -/
theorem integrableOn_norm_marginalCharFun_pow_div_cube (P : ProbabilityMeasure ℝ) (n : ℕ)
    {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => ‖marginalCharFun P t‖ ^ n / t ^ 3) (Set.Ioi b) := by
  have hm : Measurable (fun t : ℝ => ‖marginalCharFun P t‖ ^ n / t ^ 3) :=
    ((measurable_marginalCharFun P).norm.pow_const n).div (measurable_id.pow_const 3)
  refine (integrableOn_inv_cube_Ioi hb).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := hb.trans ht
  have hpow_nn : 0 ≤ ‖marginalCharFun P t‖ ^ n := pow_nonneg (norm_nonneg _) n
  have hpow_le : ‖marginalCharFun P t‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (norm_marginalCharFun_le_one P t)
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpow_nn (pow_nonneg ht_pos.le 3))]
  exact div_le_div_of_nonneg_right hpow_le (pow_nonneg ht_pos.le 3)

/-- Pointwise modulus bound `‖edgeworthCharFun P n t‖ ≤ exp(-n t^2 / 2) * (1 + n |γ| t^3 / 6)`
for `0 ≤ t` (`sections/fourier.tex`, line 2198). -/
theorem norm_edgeworthCharFun_le (P : ProbabilityMeasure ℝ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖edgeworthCharFun P n t‖ ≤
      Real.exp (-((n : ℝ) * t ^ 2 / 2)) *
        (1 + (n : ℝ) * |thirdSignedMoment P| * t ^ 3 / 6) := by
  unfold edgeworthCharFun
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have htri := norm_sub_le (1 : ℂ)
    (Complex.I * (n : ℂ) * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6)
  refine htri.trans_eq ?_
  rw [norm_one, norm_div, norm_mul, norm_mul, norm_mul, norm_pow,
    Complex.norm_I, Complex.norm_natCast, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht]
  norm_num

/-- Integrability of `t ↦ ‖edgeworthCharFun P n t‖ / t ^ 3` on `(b, ∞)` for `0 < n` and `0 < b`. -/
theorem integrableOn_norm_edgeworthCharFun_div_cube (P : ProbabilityMeasure ℝ)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => ‖edgeworthCharFun P n t‖ / t ^ 3) (Set.Ioi b) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hcont : Continuous (edgeworthCharFun P n) := by unfold edgeworthCharFun; fun_prop
  have hm : Measurable (fun t : ℝ => ‖edgeworthCharFun P n t‖ / t ^ 3) :=
    hcont.norm.measurable.div (measurable_id.pow_const 3)
  have hdom1 : IntegrableOn (fun t : ℝ => Real.exp (-((n : ℝ) / 2) * t ^ 2) / t ^ 3)
      (Set.Ioi b) :=
    integrableOn_exp_neg_mul_sq_div_cube (by positivity) hb
  have hdom2 : IntegrableOn
      (fun t : ℝ => ((n : ℝ) * |thirdSignedMoment P| / 6) *
        (t ^ 0 * Real.exp (-((n : ℝ) / 2) * t ^ 2)))
      (Set.Ioi b) :=
    (integrableOn_pow_mul_exp_neg_mul_sq_Ioi 0 (c := (n : ℝ) / 2) (by positivity) hb.le).const_mul _
  refine (hdom1.add hdom2).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := hb.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg ht_pos.le 3))]
  dsimp only [Pi.add_apply]
  have hle := div_le_div_of_nonneg_right
    (norm_edgeworthCharFun_le P n ht_pos.le) (pow_nonneg ht_pos.le 3)
  refine hle.trans_eq ?_
  have hexp : -((n : ℝ) * t ^ 2 / 2) = -((n : ℝ) / 2) * t ^ 2 := by ring
  rw [hexp]
  simp only [pow_zero, one_mul]
  field_simp [ht_pos.ne']

/-- Integrability of `t ↦ ‖compensatedCharDiff P n t‖ / t ^ 3` on `(b, ∞)` for `0 < n` and
`0 < b` (in particular on `(1 / 2, ∞)` for `fourierHighIntegral P n`). -/
theorem integrableOn_norm_compensatedCharDiff_div_cube (P : ProbabilityMeasure ℝ)
    {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => ‖compensatedCharDiff P n t‖ / t ^ 3) (Set.Ioi b) := by
  have hm_edge : Continuous (edgeworthCharFun P n) := by unfold edgeworthCharFun; fun_prop
  have hm_diff : Measurable (fun t : ℝ => ‖compensatedCharDiff P n t‖ / t ^ 3) := by
    unfold compensatedCharDiff
    exact (((measurable_marginalCharFun P).pow_const n).sub hm_edge.measurable).norm.div
      (measurable_id.pow_const 3)
  have h1 := integrableOn_norm_marginalCharFun_pow_div_cube P n hb
  have h2 := integrableOn_norm_edgeworthCharFun_div_cube P hn hb
  refine (h1.add h2).mono' hm_diff.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := hb.trans ht
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg ht_pos.le 3))]
  unfold compensatedCharDiff
  have htri := norm_sub_le (marginalCharFun P t ^ n) (edgeworthCharFun P n t)
  rw [norm_pow] at htri
  have hdiv := div_le_div_of_nonneg_right htri (pow_nonneg ht_pos.le 3)
  rwa [add_div] at hdiv

/-! ## 2. Fourth-moment bounds and the Gaussian comparison tail `T_6` -/

/-- Skewness bound `|thirdSignedMoment P| ≤ √(fourthMoment P - 1)` from Pearson defect
nonnegativity (`sections/fourier.tex`, line 2199). -/
theorem StandardizedLaw.abs_thirdSignedMoment_le_sqrt_fourthMoment_sub_one
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    |thirdSignedMoment P| ≤ Real.sqrt (fourthMoment P - 1) := by
  have h := hP.fourthMoment_ge_one_add_sq_thirdSignedMoment h4
  have hsq : |thirdSignedMoment P| ^ 2 ≤ fourthMoment P - 1 := by
    rw [sq_abs]
    linarith
  rw [← Real.sqrt_sq (abs_nonneg (thirdSignedMoment P))]
  exact Real.sqrt_le_sqrt hsq

/-- Under `fourthMoment P ≤ M`, both `1 ≤ M` and `|thirdSignedMoment P| ≤ √(M - 1)` hold. -/
theorem StandardizedLaw.abs_thirdSignedMoment_le_sqrt_sub_one
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) :
    1 ≤ M ∧ |thirdSignedMoment P| ≤ Real.sqrt (M - 1) := by
  refine ⟨(hP.one_le_fourthMoment h4).trans hM, ?_⟩
  exact (hP.abs_thirdSignedMoment_le_sqrt_fourthMoment_sub_one h4).trans
    (Real.sqrt_le_sqrt (by linarith))

/-- **Gaussian comparison tail bound (`T_6`, `sections/fourier.tex`, lines 2197–2202):**
for `0 < n` and `fourthMoment P ≤ M`,
`√n * ∫_{t > 1/2} ‖edgeworthCharFun P n t‖ / t^3 dt ≤ highTerm6 M n`. -/
theorem StandardizedLaw.sqrt_mul_integral_norm_edgeworthCharFun_le_highTerm6
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) *
        (∫ t in Set.Ioi (1 / 2 : ℝ), ‖edgeworthCharFun P n t‖ / t ^ 3) ≤
      highTerm6 M (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨_, hγ⟩ := hP.abs_thirdSignedMoment_le_sqrt_sub_one h4 hM
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hint_lhs := integrableOn_norm_edgeworthCharFun_div_cube P hn hb
  have hint_lead : IntegrableOn
      (fun t : ℝ => Real.exp (-(n : ℝ) * (1 / 2 : ℝ) * t ^ 2) / t ^ 3)
      (Set.Ioi (1 / 2 : ℝ)) :=
    integrableOn_exp_div_cube hn_pos hb hb
  have hint_cub : IntegrableOn
      (fun t : ℝ => ((n : ℝ) * Real.sqrt (M - 1) / 3) *
        (t * Real.exp (-((n : ℝ) / 2) * t ^ 2)))
      (Set.Ioi (1 / 2 : ℝ)) := by
    have h1 := integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1
      (c := (n : ℝ) / 2) (b := 1 / 2) (by positivity) hb.le
    refine (h1.congr_fun (fun _ _ => by ring) measurableSet_Ioi).const_mul _
  have hmono :
      (∫ t in Set.Ioi (1 / 2 : ℝ), ‖edgeworthCharFun P n t‖ / t ^ 3) ≤
        ∫ t in Set.Ioi (1 / 2 : ℝ),
          (Real.exp (-(n : ℝ) * (1 / 2 : ℝ) * t ^ 2) / t ^ 3 +
            ((n : ℝ) * Real.sqrt (M - 1) / 3) *
              (t * Real.exp (-((n : ℝ) / 2) * t ^ 2))) := by
    refine setIntegral_mono_on hint_lhs (hint_lead.add hint_cub) measurableSet_Ioi fun t ht => ?_
    have ht_gt : (1 / 2 : ℝ) < t := ht
    have ht_pos : 0 < t := hb.trans ht_gt
    have h1 := div_le_div_of_nonneg_right
      (norm_edgeworthCharFun_le P n ht_pos.le) (pow_nonneg ht_pos.le 3)
    have hsplit :
        Real.exp (-((n : ℝ) * t ^ 2 / 2)) *
            (1 + (n : ℝ) * |thirdSignedMoment P| * t ^ 3 / 6) / t ^ 3 =
          Real.exp (-(n : ℝ) * (1 / 2 : ℝ) * t ^ 2) / t ^ 3 +
            ((n : ℝ) * |thirdSignedMoment P| / 6) *
              Real.exp (-((n : ℝ) / 2) * t ^ 2) := by
      field_simp [ht_pos.ne']
    have hcub_le :
        ((n : ℝ) * |thirdSignedMoment P| / 6) * Real.exp (-((n : ℝ) / 2) * t ^ 2) ≤
          ((n : ℝ) * Real.sqrt (M - 1) / 3) * (t * Real.exp (-((n : ℝ) / 2) * t ^ 2)) := by
      have hcoef : (n : ℝ) * |thirdSignedMoment P| / 6 ≤
          ((n : ℝ) * Real.sqrt (M - 1) / 3) * t := by
        have hstep1 : (n : ℝ) * |thirdSignedMoment P| / 6 ≤
            (n : ℝ) * Real.sqrt (M - 1) / 6 := by gcongr
        have hstep2 : (n : ℝ) * Real.sqrt (M - 1) / 6 ≤
            ((n : ℝ) * Real.sqrt (M - 1) / 3) * t := by
          have hnn : 0 ≤ (n : ℝ) * Real.sqrt (M - 1) := by positivity
          nlinarith
        exact hstep1.trans hstep2
      have hrew : ((n : ℝ) * Real.sqrt (M - 1) / 3) * (t * Real.exp (-((n : ℝ) / 2) * t ^ 2)) =
          (((n : ℝ) * Real.sqrt (M - 1) / 3) * t) * Real.exp (-((n : ℝ) / 2) * t ^ 2) := by
        ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right hcoef (Real.exp_pos _).le
    linarith [h1, hsplit]
  rw [integral_add hint_lead hint_cub, integral_const_mul,
    integral_Ioi_mul_exp_neg_mul_sq (c := (n : ℝ) / 2) (b := 1 / 2) (by positivity) hb.le] at hmono
  have hmul := mul_le_mul_of_nonneg_left hmono (Real.sqrt_nonneg (n : ℝ))
  rw [mul_add] at hmul
  have htail := sqrt_mul_integral_exp_div_cube_le_rationalL hn_pos hb hb
  dsimp only at htail
  have hsum_le :
      Real.sqrt (n : ℝ) *
          (∫ t in Set.Ioi (1 / 2 : ℝ), ‖edgeworthCharFun P n t‖ / t ^ 3) ≤
        ((Real.sqrt (n : ℝ) * Real.exp (-((n : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2)) /
            (2 * (1 / 2 : ℝ) ^ 2)) *
          highTailRationalL ((n : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2)) +
          Real.sqrt (n : ℝ) *
            (((n : ℝ) * Real.sqrt (M - 1) / 3) *
              (Real.exp (-((n : ℝ) / 2) * (1 / 2 : ℝ) ^ 2) / (2 * ((n : ℝ) / 2)))) := by
    linarith
  refine hsum_le.trans_eq ?_
  unfold highTerm6
  have hexp1 : -((n : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2) = -(n : ℝ) / 8 := by ring
  have hexp2 : -((n : ℝ) / 2) * (1 / 2 : ℝ) ^ 2 = -(n : ℝ) / 8 := by ring
  have harg : (n : ℝ) * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ 2 = (n : ℝ) / 8 := by ring
  rw [hexp1, hexp2, harg]
  field_simp [hn_pos.ne']

/-! ## 3. Symmetrization and `[1 / 2, highCutoffB]` estimates (`T_1`, `T_{1,opt}`) -/

/-- **Characteristic-function symmetrization identity (`sections/fourier.tex`, line 2173):**
`‖marginalCharFun P t‖ ^ 2 = ∫ p, cos(t * (p.1 - p.2)) ∂pairLaw P` for every probability
measure `P` and `t : ℝ`. -/
theorem norm_marginalCharFun_sq_eq_pairLaw_cos (P : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖marginalCharFun P t‖ ^ 2 =
      ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂pairLaw P := by
  let e : ℝ → ℂ := fun x => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)
  have he_cont : Continuous e := by unfold e; fun_prop
  have he_int : Integrable e (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' he_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp [e]
    rw [Complex.norm_exp]
    simp
  have he_conj_int : Integrable (fun y : ℝ => (starRingEnd ℂ) (e y)) (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Complex.continuous_conj.comp he_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => ?_)
    dsimp [e]
    rw [RingHomIsometric.norm_map, Complex.norm_exp]
    simp
  have hprod_int : Integrable (fun p : ℝ × ℝ => e p.1 * (starRingEnd ℂ) (e p.2)) (pairLaw P) := by
    unfold pairLaw
    exact he_int.mul_prod he_conj_int
  have hz : ‖marginalCharFun P t‖ ^ 2 =
      (marginalCharFun P t * (starRingEnd ℂ) (marginalCharFun P t)).re := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
  have hprod_eq : marginalCharFun P t * (starRingEnd ℂ) (marginalCharFun P t) =
      ∫ p : ℝ × ℝ, e p.1 * (starRingEnd ℂ) (e p.2) ∂pairLaw P := by
    rw [marginalCharFun_apply, ← integral_conj]
    unfold pairLaw
    exact (integral_prod_mul e (fun y => (starRingEnd ℂ) (e y))).symm
  rw [hz, hprod_eq]
  have hre := (integral_re hprod_int).symm
  change RCLike.re (∫ p : ℝ × ℝ, e p.1 * (starRingEnd ℂ) (e p.2) ∂pairLaw P) = _
  rw [hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  change (e p.1 * (starRingEnd ℂ) (e p.2)).re = Real.cos (t * (p.1 - p.2))
  have he1 : e p.1 = Complex.exp (((t * p.1 : ℝ) : ℂ) * Complex.I) := by
    dsimp [e]; push_cast; ring_nf
  have he2 : e p.2 = Complex.exp (((t * p.2 : ℝ) : ℂ) * Complex.I) := by
    dsimp [e]; push_cast; ring_nf
  have hmul_re : (e p.1 * (starRingEnd ℂ) (e p.2)).re =
      (e p.1).re * (e p.2).re + (e p.1).im * (e p.2).im := by
    simp
  rw [hmul_re, he1, he2, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, ← Real.cos_sub]
  congr 1
  ring

/-- Integrability of `(p.1 - p.2)^2` under `pairLaw P` for any `StandardizedLaw P`. -/
theorem StandardizedLaw.integrable_pair_sub_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (pairLaw P) := by
  unfold pairLaw
  have hexp : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) =
      fun p : ℝ × ℝ => (p.1 ^ 2 * (1 : ℝ)) - 2 * (p.1 * p.2) + ((1 : ℝ) * p.2 ^ 2) := by
    funext p; ring
  rw [hexp]
  exact ((hP.integrable_sq.mul_prod (integrable_const 1)).sub
    ((hP.integrable_id.mul_prod hP.integrable_id).const_mul 2)).add
    ((integrable_const 1).mul_prod hP.integrable_sq)

/-- Exact second difference moment `E_{P ⊗ P}[(X - X')^2] = 2` for `StandardizedLaw P`. -/
theorem StandardizedLaw.integral_pair_sub_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂pairLaw P) = 2 := by
  unfold pairLaw
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * (1 : ℝ))
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    hP.integrable_sq.mul_prod (integrable_const 1)
  have h2 : Integrable (fun p : ℝ × ℝ => 2 * (p.1 * p.2))
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_id.mul_prod hP.integrable_id).const_mul 2
  have h3 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * p.2 ^ 2)
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (integrable_const 1).mul_prod hP.integrable_sq
  have h12 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 * (1 : ℝ)) - 2 * (p.1 * p.2))
      ((P : Measure ℝ).prod (P : Measure ℝ)) := h1.sub h2
  have hexp : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) =
      fun p : ℝ × ℝ => (p.1 ^ 2 * (1 : ℝ)) - 2 * (p.1 * p.2) + ((1 : ℝ) * p.2 ^ 2) := by
    funext p; ring
  rw [hexp, integral_add h12 h3, integral_sub h1 h2, integral_const_mul,
    integral_prod_mul (fun x => x ^ 2) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun x => x) (fun y => y),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun y => y ^ 2),
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    hP.second_moment_one, hP.mean_zero]
  ring

/-- Integrability of `(p.1 - p.2)^4` under `pairLaw P` when `x^4` is `P`-integrable. -/
theorem StandardizedLaw.integrable_pair_sub_pow4 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 4) (pairLaw P) := by
  unfold pairLaw
  have hexp : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 4) =
      fun p : ℝ × ℝ =>
        (p.1 ^ 4 * (1 : ℝ)) - 4 * (p.1 ^ 3 * p.2) + 6 * (p.1 ^ 2 * p.2 ^ 2) -
          4 * (p.1 * p.2 ^ 3) + ((1 : ℝ) * p.2 ^ 4) := by
    funext p; ring
  rw [hexp]
  exact ((((h4.mul_prod (integrable_const 1)).sub
    ((hP.integrable_cube.mul_prod hP.integrable_id).const_mul 4)).add
    ((hP.integrable_sq.mul_prod hP.integrable_sq).const_mul 6)).sub
    ((hP.integrable_id.mul_prod hP.integrable_cube).const_mul 4)).add
    ((integrable_const 1).mul_prod h4)

/-- Exact fourth difference moment `E_{P ⊗ P}[(X - X')^4] = 2 * fourthMoment P + 6`. -/
theorem StandardizedLaw.integral_pair_sub_pow4 {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂pairLaw P) = 2 * fourthMoment P + 6 := by
  unfold pairLaw
  have hi1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 4 * (1 : ℝ))
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    h4.mul_prod (integrable_const 1)
  have hi2 : Integrable (fun p : ℝ × ℝ => 4 * (p.1 ^ 3 * p.2))
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_cube.mul_prod hP.integrable_id).const_mul 4
  have hi3 : Integrable (fun p : ℝ × ℝ => 6 * (p.1 ^ 2 * p.2 ^ 2))
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_sq.mul_prod hP.integrable_sq).const_mul 6
  have hi4 : Integrable (fun p : ℝ × ℝ => 4 * (p.1 * p.2 ^ 3))
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_id.mul_prod hP.integrable_cube).const_mul 4
  have hi5 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * p.2 ^ 4)
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (integrable_const 1).mul_prod h4
  have hc12 : Integrable (fun p : ℝ × ℝ => (p.1 ^ 4 * (1 : ℝ)) - 4 * (p.1 ^ 3 * p.2))
      ((P : Measure ℝ).prod (P : Measure ℝ)) := hi1.sub hi2
  have hc123 : Integrable
      (fun p : ℝ × ℝ => (p.1 ^ 4 * (1 : ℝ)) - 4 * (p.1 ^ 3 * p.2) + 6 * (p.1 ^ 2 * p.2 ^ 2))
      ((P : Measure ℝ).prod (P : Measure ℝ)) := hc12.add hi3
  have hc1234 : Integrable
      (fun p : ℝ × ℝ =>
        (p.1 ^ 4 * (1 : ℝ)) - 4 * (p.1 ^ 3 * p.2) + 6 * (p.1 ^ 2 * p.2 ^ 2) -
          4 * (p.1 * p.2 ^ 3))
      ((P : Measure ℝ).prod (P : Measure ℝ)) := hc123.sub hi4
  have hexp : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 4) =
      fun p : ℝ × ℝ =>
        (p.1 ^ 4 * (1 : ℝ)) - 4 * (p.1 ^ 3 * p.2) + 6 * (p.1 ^ 2 * p.2 ^ 2) -
          4 * (p.1 * p.2 ^ 3) + ((1 : ℝ) * p.2 ^ 4) := by
    funext p; ring
  rw [hexp,
    integral_add hc1234 hi5,
    integral_sub hc123 hi4,
    integral_add hc12 hi3,
    integral_sub hi1 hi2,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_prod_mul (fun x => x ^ 4) (fun _ => (1 : ℝ)),
    integral_prod_mul (fun x => x ^ 3) (fun y => y),
    integral_prod_mul (fun x => x ^ 2) (fun y => y ^ 2),
    integral_prod_mul (fun x => x) (fun y => y ^ 3),
    integral_prod_mul (fun _ => (1 : ℝ)) (fun y => y ^ 4),
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    hP.second_moment_one, hP.mean_zero]
  unfold fourthMoment
  ring

/-- Quartic cosine bound `‖marginalCharFun P t‖ ^ 2 ≤ 1 - 2 * highQuadC M (t ^ 2)` under
`fourthMoment P ≤ M` (`sections/fourier.tex`, line 2163). -/
theorem StandardizedLaw.norm_marginalCharFun_sq_le_one_sub_two_highQuadC
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) (t : ℝ) :
    ‖marginalCharFun P t‖ ^ 2 ≤ 1 - 2 * highQuadC M (t ^ 2) := by
  rw [norm_marginalCharFun_sq_eq_pairLaw_cos]
  have hcos_int : Integrable (fun p : ℝ × ℝ => Real.cos (t * (p.1 - p.2))) (pairLaw P) := by
    refine (integrable_const (1 : ℝ)).mono'
      ((by fun_prop : Continuous fun p : ℝ × ℝ => Real.cos (t * (p.1 - p.2)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hmaj1 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (pairLaw P) := integrable_const 1
  have hmaj2 : Integrable (fun p : ℝ × ℝ => (t ^ 2 / 2) * (p.1 - p.2) ^ 2) (pairLaw P) :=
    hP.integrable_pair_sub_sq.const_mul _
  have hmaj12 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) - (t ^ 2 / 2) * (p.1 - p.2) ^ 2)
      (pairLaw P) := hmaj1.sub hmaj2
  have hmaj3 : Integrable (fun p : ℝ × ℝ => (t ^ 4 / 24) * (p.1 - p.2) ^ 4) (pairLaw P) :=
    (hP.integrable_pair_sub_pow4 h4).const_mul _
  have hmono :
      (∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂pairLaw P) ≤
        ∫ p : ℝ × ℝ,
          ((1 : ℝ) - (t ^ 2 / 2) * (p.1 - p.2) ^ 2 + (t ^ 4 / 24) * (p.1 - p.2) ^ 4)
          ∂pairLaw P := by
    refine integral_mono hcos_int (hmaj12.add hmaj3) fun p => ?_
    have hc := cos_le_one_sub_sq_div_two_add_pow4_div_24 (t * (p.1 - p.2))
    linarith [show (t * (p.1 - p.2)) ^ 2 / 2 = (t ^ 2 / 2) * (p.1 - p.2) ^ 2 by ring,
      show (t * (p.1 - p.2)) ^ 4 / 24 = (t ^ 4 / 24) * (p.1 - p.2) ^ 4 by ring]
  rw [integral_add hmaj12 hmaj3, integral_sub hmaj1 hmaj2,
    integral_const, probReal_univ, smul_eq_mul, mul_one,
    integral_const_mul, integral_const_mul,
    hP.integral_pair_sub_sq, hP.integral_pair_sub_pow4 h4] at hmono
  refine hmono.trans ?_
  unfold highQuadC
  have ht4_nn : 0 ≤ t ^ 4 := by positivity
  nlinarith

/-- Exponential form `1 - 2 * highQuadC M (t ^ 2) ≤ exp(-2 * highQuadC M (t ^ 2))`. -/
theorem one_sub_two_highQuadC_le_exp (M t : ℝ) :
    1 - 2 * highQuadC M (t ^ 2) ≤ Real.exp (-2 * highQuadC M (t ^ 2)) := by
  linarith [Real.add_one_le_exp (-2 * highQuadC M (t ^ 2))]

/-- Power bound `‖marginalCharFun P t‖ ^ n ≤ exp(-n * highQuadC M (t ^ 2))` for all `n : ℕ`
and `t : ℝ` (`sections/fourier.tex`, line 2163). -/
theorem StandardizedLaw.norm_marginalCharFun_pow_le_exp_highQuadC
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) (n : ℕ) (t : ℝ) :
    ‖marginalCharFun P t‖ ^ n ≤ Real.exp (-(n : ℝ) * highQuadC M (t ^ 2)) := by
  have hsq : ‖marginalCharFun P t‖ ^ 2 ≤ (Real.exp (-highQuadC M (t ^ 2))) ^ 2 := by
    refine (hP.norm_marginalCharFun_sq_le_one_sub_two_highQuadC h4 hM t).trans ?_
    refine (one_sub_two_highQuadC_le_exp M t).trans_eq ?_
    rw [sq (Real.exp _), ← Real.exp_add]
    congr 1; ring
  have hbase : ‖marginalCharFun P t‖ ≤ Real.exp (-highQuadC M (t ^ 2)) := by
    nlinarith [norm_nonneg (marginalCharFun P t), Real.exp_pos (-highQuadC M (t ^ 2))]
  refine (pow_le_pow_left₀ (norm_nonneg _) hbase n).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1; ring

/-- Chord lower bound `highChordCq M + highChordSlope M * (u - 1 / 4) ≤ highQuadC M u`
on `[1 / 4, 81 / 100]` for `-3 ≤ M` via `C19` (`certFourierHighChord`). -/
theorem highChord_le_highQuadC {M u : ℝ} (hM : -3 ≤ M)
    (hu : u ∈ Set.Icc (1 / 4 : ℝ) (81 / 100)) :
    highChordCq M + highChordSlope M * (u - 1 / 4) ≤ highQuadC M u := by
  have h := certFourierHighChord M u
  have hnn : 0 ≤ (M + 3) * (u - 1 / 4) * (81 / 100 - u) / 24 :=
    div_nonneg
      (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hu.1)) (sub_nonneg.mpr hu.2))
      (by norm_num)
  linarith

/-- Concave endpoint minimum `highCStar M ≤ highQuadC M u` on `[1 / 4, 81 / 100]` for `-3 ≤ M`
(`sections/fourier.tex`, lines 2163–2165). -/
theorem highCStar_le_highQuadC {M u : ℝ} (hM : -3 ≤ M)
    (hu : u ∈ Set.Icc (1 / 4 : ℝ) (81 / 100)) :
    highCStar M ≤ highQuadC M u := by
  have hchord := highChord_le_highQuadC hM hu
  have h1 : highCStar M ≤ highQuadC M (1 / 4) := min_le_left _ _
  have h2 : highCStar M ≤ highQuadC M (81 / 100) := min_le_right _ _
  have hlin :
      highChordCq M + highChordSlope M * (u - 1 / 4) =
        ((81 / 100 - u) / (14 / 25)) * highQuadC M (1 / 4) +
          ((u - 1 / 4) / (14 / 25)) * highQuadC M (81 / 100) := by
    unfold highChordCq highChordSlope highQuadC
    ring
  have hw1 : 0 ≤ (81 / 100 - u) / (14 / 25) := div_nonneg (sub_nonneg.mpr hu.2) (by norm_num)
  have hw2 : 0 ≤ (u - 1 / 4) / (14 / 25) := div_nonneg (sub_nonneg.mpr hu.1) (by norm_num)
  have hw_sum : (81 / 100 - u) / (14 / 25) + (u - 1 / 4) / (14 / 25) = 1 := by ring
  have hcomb :
      highCStar M ≤
        ((81 / 100 - u) / (14 / 25)) * highQuadC M (1 / 4) +
          ((u - 1 / 4) / (14 / 25)) * highQuadC M (81 / 100) := by
    calc
      highCStar M =
          ((81 / 100 - u) / (14 / 25) + (u - 1 / 4) / (14 / 25)) * highCStar M := by
        rw [hw_sum, one_mul]
      _ = ((81 / 100 - u) / (14 / 25)) * highCStar M +
            ((u - 1 / 4) / (14 / 25)) * highCStar M := by ring
      _ ≤ ((81 / 100 - u) / (14 / 25)) * highQuadC M (1 / 4) +
            ((u - 1 / 4) / (14 / 25)) * highQuadC M (81 / 100) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hw1) (mul_le_mul_of_nonneg_left h2 hw2)
  linarith

/-- Basic `[1 / 2, highCutoffB]` integral bound (`T_1`, `sections/fourier.tex`, lines 2162–2165):
`√n * ∫_{t ∈ (1/2, highCutoffB]} ‖f(t)‖^n / t^3 dt ≤ highTerm1 M n`. -/
theorem StandardizedLaw.sqrt_mul_integral_Ioc_highCutoffB_le_highTerm1
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) (n : ℕ) :
    Real.sqrt (n : ℝ) *
        (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
      highTerm1 M (n : ℝ) := by
  have h1M : 1 ≤ M := (hP.one_le_fourthMoment h4).trans hM
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hint_lhs : IntegrableOn (fun t : ℝ => ‖marginalCharFun P t‖ ^ n / t ^ 3)
      (Set.Ioc (1 / 2 : ℝ) highCutoffB) :=
    (integrableOn_norm_marginalCharFun_pow_div_cube P n hb).mono_set Set.Ioc_subset_Ioi_self
  have hmaj : IntegrableOn
      (fun t : ℝ => Real.exp (-(n : ℝ) * highCStar M) * (1 / t ^ 3))
      (Set.Ioi (1 / 2 : ℝ)) :=
    (integrableOn_inv_cube_Ioi hb).const_mul _
  have hstep1 :
      (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
        ∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB,
          Real.exp (-(n : ℝ) * highCStar M) * (1 / t ^ 3) := by
    refine setIntegral_mono_on hint_lhs (hmaj.mono_set Set.Ioc_subset_Ioi_self)
      measurableSet_Ioc fun t ht => ?_
    have ht_pos : 0 < t := hb.trans ht.1
    have ht2 : t ^ 2 ∈ Set.Icc (1 / 4 : ℝ) (81 / 100) := by
      have htb : t ≤ 9 / 10 := by simpa [highCutoffB] using ht.2
      exact ⟨by nlinarith [ht.1], by nlinarith [htb]⟩
    have hc_le : highCStar M ≤ highQuadC M (t ^ 2) :=
      highCStar_le_highQuadC (M := M) (by linarith) ht2
    have hexp_le :
        Real.exp (-(n : ℝ) * highQuadC M (t ^ 2)) ≤ Real.exp (-(n : ℝ) * highCStar M) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hpow := (hP.norm_marginalCharFun_pow_le_exp_highQuadC h4 hM n t).trans hexp_le
    calc
      ‖marginalCharFun P t‖ ^ n / t ^ 3 = ‖marginalCharFun P t‖ ^ n * (1 / t ^ 3) := by ring
      _ ≤ Real.exp (-(n : ℝ) * highCStar M) * (1 / t ^ 3) :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
  have hstep2 :
      (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB,
          Real.exp (-(n : ℝ) * highCStar M) * (1 / t ^ 3)) ≤
        ∫ t in Set.Ioi (1 / 2 : ℝ),
          Real.exp (-(n : ℝ) * highCStar M) * (1 / t ^ 3) := by
    refine setIntegral_mono_set hmaj ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hb.trans ht
      positivity
    · exact Filter.Eventually.of_forall fun _ ht => ht.1
  have hrhs :
      (∫ t in Set.Ioi (1 / 2 : ℝ), Real.exp (-(n : ℝ) * highCStar M) * (1 / t ^ 3)) =
        2 * Real.exp (-(n : ℝ) * highCStar M) := by
    rw [integral_const_mul, integral_Ioi_inv_cube hb]
    ring
  have hmul := mul_le_mul_of_nonneg_left
    (hstep1.trans (hstep2.trans_eq hrhs)) (Real.sqrt_nonneg (n : ℝ))
  refine hmul.trans_eq ?_
  unfold highTerm1
  ring

/-- Optional chord `[1 / 2, highCutoffB]` integral bound (`T_{1,opt}`, `sections/fourier.tex`,
lines 2165–2168): when `0 < highChordSlope M` and `0 < n`,
`√n * ∫_{t ∈ (1/2, highCutoffB]} ‖f(t)‖^n / t^3 dt ≤ highTerm1Opt M n`. -/
theorem StandardizedLaw.sqrt_mul_integral_Ioc_highCutoffB_le_highTerm1Opt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) (hs : 0 < highChordSlope M)
    {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) *
        (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
      highTerm1Opt M (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1M : 1 ≤ M := (hP.one_le_fourthMoment h4).trans hM
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  set c₀ : ℝ := Real.exp (-(n : ℝ) * (highChordCq M - highChordSlope M / 4))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hint_lhs : IntegrableOn (fun t : ℝ => ‖marginalCharFun P t‖ ^ n / t ^ 3)
      (Set.Ioc (1 / 2 : ℝ) highCutoffB) :=
    (integrableOn_norm_marginalCharFun_pow_div_cube P n hb).mono_set Set.Ioc_subset_Ioi_self
  have hmaj : IntegrableOn
      (fun t : ℝ => c₀ * (Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3))
      (Set.Ioi (1 / 2 : ℝ)) :=
    (integrableOn_exp_div_cube hn_pos hs hb).const_mul c₀
  have hstep1 :
      (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
        ∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB,
          c₀ * (Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3) := by
    refine setIntegral_mono_on hint_lhs (hmaj.mono_set Set.Ioc_subset_Ioi_self)
      measurableSet_Ioc fun t ht => ?_
    have ht_pos : 0 < t := hb.trans ht.1
    have ht2 : t ^ 2 ∈ Set.Icc (1 / 4 : ℝ) (81 / 100) := by
      have htb : t ≤ 9 / 10 := by simpa [highCutoffB] using ht.2
      exact ⟨by nlinarith [ht.1], by nlinarith [htb]⟩
    have hchord := highChord_le_highQuadC (M := M) (by linarith) ht2
    have hexp_le :
        Real.exp (-(n : ℝ) * highQuadC M (t ^ 2)) ≤
          Real.exp (-(n : ℝ) * (highChordCq M + highChordSlope M * (t ^ 2 - 1 / 4))) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hpow := (hP.norm_marginalCharFun_pow_le_exp_highQuadC h4 hM n t).trans hexp_le
    have hexp_split :
        Real.exp (-(n : ℝ) * (highChordCq M + highChordSlope M * (t ^ 2 - 1 / 4))) =
          c₀ * Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) := by
      dsimp [c₀]
      rw [← Real.exp_add]
      congr 1; ring
    rw [hexp_split] at hpow
    calc
      ‖marginalCharFun P t‖ ^ n / t ^ 3 ≤
          (c₀ * Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2)) / t ^ 3 :=
        div_le_div_of_nonneg_right hpow (pow_nonneg ht_pos.le 3)
      _ = c₀ * (Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3) :=
        mul_div_assoc _ _ _
  have hstep2 :
      (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB,
          c₀ * (Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3)) ≤
        ∫ t in Set.Ioi (1 / 2 : ℝ),
          c₀ * (Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3) := by
    refine setIntegral_mono_set hmaj ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht_pos : 0 < t := hb.trans ht
      positivity
    · exact Filter.Eventually.of_forall fun _ ht => ht.1
  have hrhs2 :
      (∫ t in Set.Ioi (1 / 2 : ℝ),
          c₀ * (Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3)) =
        c₀ * ∫ t in Set.Ioi (1 / 2 : ℝ),
          Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3 :=
    integral_const_mul c₀ _
  have htail := sqrt_mul_integral_exp_div_cube_le_rationalL hn_pos hs hb
  dsimp only at htail
  have hcomb :
      Real.sqrt (n : ℝ) *
          (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
        c₀ * ((Real.sqrt (n : ℝ) * Real.exp (-((n : ℝ) * highChordSlope M * (1 / 2 : ℝ) ^ 2)) /
            (2 * (1 / 2 : ℝ) ^ 2)) *
          highTailRationalL ((n : ℝ) * highChordSlope M * (1 / 2 : ℝ) ^ 2)) := by
    have hm1 := mul_le_mul_of_nonneg_left (hstep1.trans (hstep2.trans_eq hrhs2))
      (Real.sqrt_nonneg (n : ℝ))
    have hrew :
        Real.sqrt (n : ℝ) *
            (c₀ * ∫ t in Set.Ioi (1 / 2 : ℝ),
              Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3) =
          c₀ * (Real.sqrt (n : ℝ) *
            ∫ t in Set.Ioi (1 / 2 : ℝ),
              Real.exp (-(n : ℝ) * highChordSlope M * t ^ 2) / t ^ 3) := by ring
    rw [hrew] at hm1
    exact hm1.trans (mul_le_mul_of_nonneg_left htail hc₀_pos.le)
  refine hcomb.trans_eq ?_
  unfold highTerm1Opt
  dsimp [c₀]
  have harg : (n : ℝ) * highChordSlope M * (1 / 2 : ℝ) ^ 2 = (n : ℝ) * highChordSlope M / 4 := by
    ring
  rw [harg]
  have h2b : (2 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 / 2 := by norm_num
  rw [h2b]
  have hprod_exp :
      Real.exp (-(n : ℝ) * (highChordCq M - highChordSlope M / 4)) *
          (Real.sqrt (n : ℝ) * Real.exp (-((n : ℝ) * highChordSlope M / 4)) / (1 / 2) *
            highTailRationalL ((n : ℝ) * highChordSlope M / 4)) =
        2 * Real.sqrt (n : ℝ) *
          (Real.exp (-(n : ℝ) * (highChordCq M - highChordSlope M / 4)) *
            Real.exp (-((n : ℝ) * highChordSlope M / 4))) *
          highTailRationalL ((n : ℝ) * highChordSlope M / 4) := by ring
  rw [hprod_exp, ← Real.exp_add]
  congr 2
  congr 1
  ring

/-- Refined `[1 / 2, highCutoffB]` bound combining `T_1` and `T_{1,opt}` (`sections/fourier.tex`,
line 2122). -/
theorem StandardizedLaw.sqrt_mul_integral_Ioc_highCutoffB_le_refined
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) *
        (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
      if 0 < highChordSlope M then min (highTerm1 M (n : ℝ)) (highTerm1Opt M (n : ℝ))
      else highTerm1 M (n : ℝ) := by
  split_ifs with hs
  · exact le_min
      (hP.sqrt_mul_integral_Ioc_highCutoffB_le_highTerm1 h4 hM n)
      (hP.sqrt_mul_integral_Ioc_highCutoffB_le_highTerm1Opt h4 hM hs hn)
  · exact hP.sqrt_mul_integral_Ioc_highCutoffB_le_highTerm1 h4 hM n

/-! ## 4. Conditioning on `𝓔`, convex Jensen, and Tonelli on `(highCutoffB, ∞)` -/

/-- **Conditioned symmetrization bound (`sections/fourier.tex`, line 2173):**
for measurable `𝓔 ⊆ ℝ × ℝ` with `0 < α ≤ (pairLaw P).real 𝓔`,
`‖marginalCharFun P t‖ ^ 2 ≤ 1 - 2 * α * E_{P ⊗ P}[sin^2(t |X - X'| / 2) | 𝓔]`. -/
theorem norm_marginalCharFun_sq_le_one_sub_two_pairCondExpect_sin_sq
    (P : ProbabilityMeasure ℝ) {𝓔 : Set (ℝ × ℝ)} (_h𝓔 : MeasurableSet 𝓔)
    {α : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔) (t : ℝ) :
    ‖marginalCharFun P t‖ ^ 2 ≤
      1 - 2 * α * pairCondExpect P 𝓔 (fun p => Real.sin (t * |p.1 - p.2| / 2) ^ 2) := by
  have hp𝓔 : 0 < (pairLaw P).real 𝓔 := hα_pos.trans_le hα
  let s : ℝ × ℝ → ℝ := fun p => Real.sin (t * |p.1 - p.2| / 2) ^ 2
  have hs_cont : Continuous s := by unfold s; fun_prop
  have hs_int : Integrable s (pairLaw P) := by
    refine (integrable_const (1 : ℝ)).mono' hs_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    dsimp [s]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  have hcos_eq : (fun p : ℝ × ℝ => Real.cos (t * (p.1 - p.2))) =
      fun p : ℝ × ℝ => 1 - 2 * s p := by
    funext p
    dsimp [s]
    have hdouble : Real.cos (t * (p.1 - p.2)) =
        1 - 2 * Real.sin (t * (p.1 - p.2) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (t * (p.1 - p.2) / 2)
      have hpyth := Real.sin_sq_add_cos_sq (t * (p.1 - p.2) / 2)
      have harg : 2 * (t * (p.1 - p.2) / 2) = t * (p.1 - p.2) := by ring
      rw [harg] at h2
      linarith
    rw [hdouble]
    congr 2
    rcases le_or_gt 0 (p.1 - p.2) with hnn | hneg
    · rw [abs_of_nonneg hnn]
    · rw [abs_of_neg hneg]
      have harg : t * -(p.1 - p.2) / 2 = -(t * (p.1 - p.2) / 2) := by ring
      rw [harg, Real.sin_neg, neg_sq]
  rw [norm_marginalCharFun_sq_eq_pairLaw_cos, hcos_eq,
    integral_sub (integrable_const 1) (hs_int.const_mul 2),
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul]
  have hset_le : (∫ p in 𝓔, s p ∂pairLaw P) ≤ ∫ p, s p ∂pairLaw P := by
    have h1 : (∫ p in 𝓔, s p ∂pairLaw P) ≤ ∫ p in Set.univ, s p ∂pairLaw P := by
      refine setIntegral_mono_set hs_int.integrableOn ?_ ?_
      · exact Filter.Eventually.of_forall fun _ => sq_nonneg _
      · exact Filter.Eventually.of_forall fun _ _ => trivial
    rwa [Measure.restrict_univ] at h1
  have hcond_nn : 0 ≤ pairCondExpect P 𝓔 s :=
    div_nonneg (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _))
      hp𝓔.le
  have hmul_cond : α * pairCondExpect P 𝓔 s ≤ ∫ p in 𝓔, s p ∂pairLaw P := by
    calc
      α * pairCondExpect P 𝓔 s ≤ (pairLaw P).real 𝓔 * pairCondExpect P 𝓔 s :=
        mul_le_mul_of_nonneg_right hα hcond_nn
      _ = ∫ p in 𝓔, s p ∂pairLaw P := by
        unfold pairCondExpect
        exact mul_div_cancel₀ _ hp𝓔.ne'
  change 1 - 2 * ∫ p, s p ∂pairLaw P ≤ 1 - 2 * α * pairCondExpect P 𝓔 s
  linarith

/-- **Conditioned convex Jensen bound (`sections/fourier.tex`, lines 2175–2176):**
for measurable `𝓔 ⊆ ℝ × ℝ` with `0 < α ≤ (pairLaw P).real 𝓔` and any `n : ℕ`,
`‖marginalCharFun P t‖ ^ n ≤ E_{P ⊗ P}[exp(-n α sin^2(t |X - X'| / 2)) | 𝓔]`. -/
theorem norm_marginalCharFun_pow_le_pairCondExpect_exp_sin_sq
    (P : ProbabilityMeasure ℝ) {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔) (n : ℕ) (t : ℝ) :
    ‖marginalCharFun P t‖ ^ n ≤
      pairCondExpect P 𝓔
        (fun p => Real.exp (-(n : ℝ) * α * Real.sin (t * |p.1 - p.2| / 2) ^ 2)) := by
  have hp𝓔 : 0 < (pairLaw P).real 𝓔 := hα_pos.trans_le hα
  let s : ℝ × ℝ → ℝ := fun p => Real.sin (t * |p.1 - p.2| / 2) ^ 2
  set m : ℝ := pairCondExpect P 𝓔 s
  -- Step 1: `‖f(t)‖^n ≤ exp(-n α m)`
  have hsq : ‖marginalCharFun P t‖ ^ 2 ≤ (Real.exp (-(α * m))) ^ 2 := by
    refine (norm_marginalCharFun_sq_le_one_sub_two_pairCondExpect_sin_sq P h𝓔 hα_pos hα t).trans ?_
    have hexp : 1 - 2 * α * m ≤ Real.exp (-2 * α * m) := by
      linarith [Real.add_one_le_exp (-2 * α * m)]
    refine hexp.trans_eq ?_
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hbase : ‖marginalCharFun P t‖ ≤ Real.exp (-(α * m)) := by
    nlinarith [norm_nonneg (marginalCharFun P t), Real.exp_pos (-(α * m))]
  have hpow_le : ‖marginalCharFun P t‖ ^ n ≤ Real.exp (-(n : ℝ) * α * m) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hbase n).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1; ring
  refine hpow_le.trans ?_
  -- Step 2: Tangent-line convexity of `exp` on `(pairLaw P).restrict 𝓔` normalized by `(pairLaw P).real 𝓔`
  set β : ℝ := -(n : ℝ) * α
  have hs_int : IntegrableOn s 𝓔 (pairLaw P) := by
    refine ((integrable_const (1 : ℝ)).mono'
      ((by fun_prop : Continuous s)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)).integrableOn
    dsimp [s]
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Real.sin_sq_le_one _
  have hexp_int : IntegrableOn (fun p : ℝ × ℝ => Real.exp (β * s p)) 𝓔 (pairLaw P) := by
    refine ((integrable_const (1 : ℝ)).mono'
      ((by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (β * s p))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)).integrableOn
    simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hβ_np : β ≤ 0 := by dsimp [β]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hsp_nn : 0 ≤ s p := sq_nonneg _
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hβ_np hsp_nn)
  have hsm_int : IntegrableOn (fun p : ℝ × ℝ => s p - m) 𝓔 (pairLaw P) :=
    hs_int.sub (integrable_const m).integrableOn
  have hlin_int : IntegrableOn
      (fun p : ℝ × ℝ => Real.exp (β * m) * (1 + β * (s p - m))) 𝓔 (pairLaw P) :=
    ((integrable_const (1 : ℝ)).integrableOn.add (hsm_int.const_mul β)).const_mul (Real.exp (β * m))
  have hmono :
      (∫ p in 𝓔, Real.exp (β * m) * (1 + β * (s p - m)) ∂pairLaw P) ≤
        ∫ p in 𝓔, Real.exp (β * s p) ∂pairLaw P := by
    refine setIntegral_mono hlin_int hexp_int fun p => ?_
    have h1 := Real.add_one_le_exp (β * (s p - m))
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (β * m)).le
    refine (le_of_eq_of_le (by ring) hmul).trans_eq ?_
    rw [← Real.exp_add]
    congr 1; ring
  have hlhs_eval :
      (∫ p in 𝓔, Real.exp (β * m) * (1 + β * (s p - m)) ∂pairLaw P) =
        Real.exp (β * m) * (pairLaw P).real 𝓔 := by
    rw [integral_const_mul,
      integral_add (integrable_const (1 : ℝ)).integrableOn (hsm_int.const_mul β),
      integral_const_mul,
      integral_sub hs_int (integrable_const m).integrableOn,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one]
    have hm_def : (∫ p in 𝓔, s p ∂pairLaw P) = (pairLaw P).real 𝓔 * m := by
      dsimp [m]
      unfold pairCondExpect
      exact (mul_div_cancel₀ _ hp𝓔.ne').symm
    rw [hm_def]
    ring
  rw [hlhs_eval] at hmono
  change Real.exp (β * m) ≤ (∫ p in 𝓔, Real.exp (β * s p) ∂pairLaw P) / (pairLaw P).real 𝓔
  exact (le_div_iff₀ hp𝓔).mpr hmono

/-- Joint product integrability on `(highCutoffB, ∞) × 𝓔` justifying Tonelli/Fubini exchange
between the frequency tail integral and conditional expectation on `𝓔`. -/
theorem integrable_exp_neg_sin_sq_div_cube_prod
    (P : ProbabilityMeasure ℝ) (𝓔 : Set (ℝ × ℝ)) {α : ℝ} (hα : 0 ≤ α) (n : ℕ) :
    Integrable
      (fun q : ℝ × (ℝ × ℝ) =>
        Real.exp (-(n : ℝ) * α * Real.sin (q.1 * |q.2.1 - q.2.2| / 2) ^ 2) / q.1 ^ 3)
      ((volume.restrict (Set.Ioi highCutoffB)).prod ((pairLaw P).restrict 𝓔)) := by
  have hb : 0 < highCutoffB := by unfold highCutoffB; norm_num
  have hdom : Integrable (fun q : ℝ × (ℝ × ℝ) => (1 / q.1 ^ 3) * (1 : ℝ))
      ((volume.restrict (Set.Ioi highCutoffB)).prod ((pairLaw P).restrict 𝓔)) :=
    (integrableOn_inv_cube_Ioi hb).mul_prod (integrable_const (1 : ℝ))
  have hm : Measurable
      (fun q : ℝ × (ℝ × ℝ) =>
        Real.exp (-(n : ℝ) * α * Real.sin (q.1 * |q.2.1 - q.2.2| / 2) ^ 2) / q.1 ^ 3) := by
    measurability
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)]
    with q hq
  have hq_pos : 0 < q.1 := hb.trans hq
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (pow_pos hq_pos 3))]
  have hexp_le : Real.exp (-(n : ℝ) * α * Real.sin (q.1 * |q.2.1 - q.2.2| / 2) ^ 2) ≤ 1 := by
    refine Real.exp_le_one_iff.mpr ?_
    have hnn : 0 ≤ (n : ℝ) * α * Real.sin (q.1 * |q.2.1 - q.2.2| / 2) ^ 2 :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hα) (sq_nonneg _)
    linarith
  calc
    Real.exp (-(n : ℝ) * α * Real.sin (q.1 * |q.2.1 - q.2.2| / 2) ^ 2) / q.1 ^ 3 ≤
        1 / q.1 ^ 3 := div_le_div_of_nonneg_right hexp_le (pow_nonneg hq_pos.le 3)
    _ = (1 / q.1 ^ 3) * (1 : ℝ) := (mul_one _).symm

/-- Nonnegativity `0 ≤ pairCondSqDist P 𝓔` for every `P` and `𝓔`. -/
theorem pairCondSqDist_nonneg (P : ProbabilityMeasure ℝ) (𝓔 : Set (ℝ × ℝ)) :
    0 ≤ pairCondSqDist P 𝓔 := by
  unfold pairCondSqDist pairCondExpect
  exact div_nonneg
    (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ => sq_nonneg _))
    measureReal_nonneg

/-- **Refined `(highCutoffB, ∞)` characteristic-power tail bound (`T_2 + T_3 + min(T_4, T_{4,opt}) + T_5`,
`sections/fourier.tex`, lines 2170–2196):**
under measurable `𝓔` with `0 < α ≤ (pairLaw P).real 𝓔`, `0 < d`, `d ≤ |X - X'|` a.e. on `𝓔`,
`0 < r ≤ 1 / 4`, and `pairCondSqDist P 𝓔 ≤ M_E`,
`√n * ∫_{t > highCutoffB} ‖f(t)‖^n / t^3 dt ≤ T_2(n) + T_3(n) + min(T_4(n), T_{4,opt}(n)) + T_5(n)`. -/
theorem StandardizedLaw.sqrt_mul_integral_Ioi_highCutoffB_le_refined
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) *
        (∫ t in Set.Ioi highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
      highTerm2 α r M_E (n : ℝ) + highTerm3 α r M_E (n : ℝ) +
        min (highTerm4 α d (n : ℝ)) (highTerm4Opt α d (n : ℝ)) +
        highTerm5 α (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hp𝓔 : 0 < (pairLaw P).real 𝓔 := hα_pos.trans_le hα
  have hb : 0 < highCutoffB := by unfold highCutoffB; norm_num
  let K : ℝ × (ℝ × ℝ) → ℝ := fun q =>
    Real.exp (-(n : ℝ) * α * Real.sin (q.1 * |q.2.1 - q.2.2| / 2) ^ 2) / q.1 ^ 3
  set μt : Measure ℝ := volume.restrict (Set.Ioi highCutoffB)
  set μp : Measure (ℝ × ℝ) := (pairLaw P).restrict 𝓔
  have hK_int : Integrable K (μt.prod μp) :=
    integrable_exp_neg_sin_sq_div_cube_prod P 𝓔 hα_pos.le n
  -- Step 1: Pointwise bound via Jensen and Tonelli exchange `∫_t ∫_p = ∫_p ∫_t`
  have hint_lhs : IntegrableOn (fun t : ℝ => ‖marginalCharFun P t‖ ^ n / t ^ 3)
      (Set.Ioi highCutoffB) :=
    integrableOn_norm_marginalCharFun_pow_div_cube P n hb
  have hint_rhs_t : Integrable (fun t : ℝ => (∫ p, K (t, p) ∂μp) / (pairLaw P).real 𝓔) μt :=
    hK_int.integral_prod_left.div_const ((pairLaw P).real 𝓔)
  have hstep_jensen :
      (∫ t in Set.Ioi highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
        ∫ t, (∫ p, K (t, p) ∂μp) / (pairLaw P).real 𝓔 ∂μt := by
    refine setIntegral_mono_on hint_lhs hint_rhs_t measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := hb.trans ht
    have hj := norm_marginalCharFun_pow_le_pairCondExpect_exp_sin_sq P h𝓔 hα_pos hα n t
    have hdiv := div_le_div_of_nonneg_right hj (pow_nonneg ht_pos.le 3)
    refine hdiv.trans_eq ?_
    unfold pairCondExpect
    dsimp [K, μp]
    rw [integral_div]
    ring
  have htonelli :
      (∫ t, (∫ p, K (t, p) ∂μp) / (pairLaw P).real 𝓔 ∂μt) =
        (∫ p, (∫ t, K (t, p) ∂μt) ∂μp) / (pairLaw P).real 𝓔 := by
    rw [integral_div, ← integral_prod K hK_int, integral_prod_symm K hK_int]
  -- Step 2: Integrate the fixed-`D` period bound over `p ∈ 𝓔`
  set C₀ : ℝ :=
    (min (highTerm4 α d (n : ℝ)) (highTerm4Opt α d (n : ℝ)) + highTerm5 α (n : ℝ)) /
      Real.sqrt (n : ℝ)
  set C₁ : ℝ := highPeriodCoeff α r (n : ℝ) / Real.sqrt (n : ℝ)
  have hC₁_nn : 0 ≤ C₁ :=
    div_nonneg (highPeriodCoeff_nonneg hn_pos hα_pos hr0 hr) (Real.sqrt_nonneg _)
  have hmaj_p : Integrable (fun p : ℝ × ℝ => C₀ + (p.1 - p.2) ^ 2 * C₁) μp :=
    (integrable_const C₀).add (hP.integrable_pair_sub_sq.restrict.mul_const C₁)
  have hmono_p :
      (∫ p, (∫ t, K (t, p) ∂μt) ∂μp) ≤
        ∫ p, (C₀ + (p.1 - p.2) ^ 2 * C₁) ∂μp := by
    refine integral_mono_ae hK_int.integral_prod_right hmaj_p ?_
    filter_upwards [hd_ae] with p hp
    have hper := integral_Ioi_highCutoffB_sin_sq_refined_le hn_pos hα_pos hd hp hr0 hr
    simpa [K, μt, C₀, C₁, sq_abs] using hper
  have hp_eval :
      (∫ p, (C₀ + (p.1 - p.2) ^ 2 * C₁) ∂μp) / (pairLaw P).real 𝓔 =
        C₀ + pairCondSqDist P 𝓔 * C₁ := by
    rw [integral_add (integrable_const C₀) (hP.integrable_pair_sub_sq.restrict.mul_const C₁),
      integral_mul_const]
    rw [setIntegral_const, smul_eq_mul]
    unfold pairCondSqDist pairCondExpect
    field_simp [hp𝓔.ne']
  have htail_le :
      (∫ t in Set.Ioi highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
        C₀ + M_E * C₁ := by
    calc
      (∫ t in Set.Ioi highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
          (∫ p, (∫ t, K (t, p) ∂μt) ∂μp) / (pairLaw P).real 𝓔 :=
        hstep_jensen.trans_eq htonelli
      _ ≤ (∫ p, (C₀ + (p.1 - p.2) ^ 2 * C₁) ∂μp) / (pairLaw P).real 𝓔 :=
        div_le_div_of_nonneg_right hmono_p hp𝓔.le
      _ = C₀ + pairCondSqDist P 𝓔 * C₁ := hp_eval
      _ ≤ C₀ + M_E * C₁ := by linarith [mul_le_mul_of_nonneg_right hME hC₁_nn]
  have hmul := mul_le_mul_of_nonneg_left htail_le (Real.sqrt_nonneg (n : ℝ))
  refine hmul.trans_eq ?_
  dsimp [C₀, C₁]
  have hsqrt_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
  have hlin :
      Real.sqrt (n : ℝ) *
          ((min (highTerm4 α d (n : ℝ)) (highTerm4Opt α d (n : ℝ)) + highTerm5 α (n : ℝ)) /
              Real.sqrt (n : ℝ) +
            M_E * (highPeriodCoeff α r (n : ℝ) / Real.sqrt (n : ℝ))) =
        min (highTerm4 α d (n : ℝ)) (highTerm4Opt α d (n : ℝ)) + highTerm5 α (n : ℝ) +
          M_E * highPeriodCoeff α r (n : ℝ) := by
    field_simp [hsqrt_ne]
  rw [hlin, mul_highPeriodCoeff_eq]
  ring

/-- Basic `(highCutoffB, ∞)` characteristic-power tail bound (`T_2 + T_3 + T_4 + T_5`). -/
theorem StandardizedLaw.sqrt_mul_integral_Ioi_highCutoffB_le_basic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) *
        (∫ t in Set.Ioi highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) ≤
      highTerm2 α r M_E (n : ℝ) + highTerm3 α r M_E (n : ℝ) +
        highTerm4 α d (n : ℝ) + highTerm5 α (n : ℝ) := by
  refine (hP.sqrt_mul_integral_Ioi_highCutoffB_le_refined
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hn).trans ?_
  gcongr
  exact min_le_left _ _

/-! ## 5. Floor monotonicity and Proposition `j:fourier:high` (basic and refined) -/

/-- Pointwise dominance `highRefinedSum ≤ highBasicSum` for all parameter values. -/
theorem highRefinedSum_le_highBasicSum (M α d r M_E v : ℝ) :
    highRefinedSum M α d r M_E v ≤ highBasicSum M α d r M_E v := by
  unfold highRefinedSum highBasicSum
  have h1 : (if 0 < highChordSlope M then min (highTerm1 M v) (highTerm1Opt M v)
      else highTerm1 M v) ≤ highTerm1 M v := by
    split_ifs
    · exact min_le_left _ _
    · exact le_rfl
  have h4 : min (highTerm4 α d v) (highTerm4Opt α d v) ≤ highTerm4 α d v := min_le_left _ _
  linarith

/-- Antitonicity of `highTerm1 M` on `[N, ∞)` when `0 < N` and `1 ≤ 2 * N * highCStar M`. -/
theorem antitoneOn_highTerm1 {M N : ℝ} (hN : 0 < N) (hgate : 1 ≤ 2 * N * highCStar M) :
    AntitoneOn (highTerm1 M) (Set.Ici N) := by
  intro u hu v hv huv
  unfold highTerm1
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (antitoneOn_sqrt_mul_exp_neg hN hgate hu hv huv) (by norm_num)

/-- Antitonicity of `highTerm1Opt M` on `[N, ∞)` when `0 < N`, `0 < highChordSlope M`, and
`1 ≤ 2 * N * highChordCq M`. -/
theorem antitoneOn_highTerm1Opt {M N : ℝ} (hN : 0 < N) (hs : 0 < highChordSlope M)
    (hgate : 1 ≤ 2 * N * highChordCq M) :
    AntitoneOn (highTerm1Opt M) (Set.Ici N) := by
  intro u hu v hv huv
  have hu_pos : 0 < u := hN.trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  unfold highTerm1Opt
  have h1 : Real.sqrt v * Real.exp (-v * highChordCq M) ≤
      Real.sqrt u * Real.exp (-u * highChordCq M) :=
    antitoneOn_sqrt_mul_exp_neg hN hgate hu hv huv
  have h2 : highTailRationalL (v * highChordSlope M / 4) ≤
      highTailRationalL (u * highChordSlope M / 4) :=
    antitoneOn_highTailRationalL
      (show (0 : ℝ) ≤ u * highChordSlope M / 4 by positivity)
      (show (0 : ℝ) ≤ v * highChordSlope M / 4 by positivity)
      (by nlinarith)
  have hf1_le : 2 * Real.sqrt v * Real.exp (-v * highChordCq M) ≤
      2 * Real.sqrt u * Real.exp (-u * highChordCq M) := by linarith
  exact mul_le_mul hf1_le h2
    (highTailRationalL_pos (by positivity)).le (by positivity)

/-- Antitonicity of `highTerm2 α r M_E` on `[N, ∞)` for `0 < N`, `0 < α`, `0 < r ≤ 1 / 4`,
and `0 ≤ M_E`. -/
theorem antitoneOn_highTerm2 {α r M_E N : ℝ} (hN : 0 < N) (hα : 0 < α)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hME : 0 ≤ M_E) :
    AntitoneOn (highTerm2 α r M_E) (Set.Ici N) := by
  intro u hu v hv huv
  have hh : 0 < highCoreSineSlope r := highCoreSineSlope_pos hr0 hr
  have hS5 : 0 < highSeriesS5 r := highSeriesS5_pos hr
  have h1v := antitoneOn_one_div hN hu hv huv
  unfold highTerm2
  dsimp only
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hrew : ∀ w : ℝ,
      3 * highSeriesS5 r / (w * α * highCoreSineSlope r ^ 2) =
        (3 * highSeriesS5 r / (α * highCoreSineSlope r ^ 2)) * (1 / w) := fun w => by ring
  have hdiv :
      3 * highSeriesS5 r / (v * α * highCoreSineSlope r ^ 2) ≤
        3 * highSeriesS5 r / (u * α * highCoreSineSlope r ^ 2) := by
    rw [hrew v, hrew u]
    exact mul_le_mul_of_nonneg_left h1v (by positivity)
  linarith

/-- Antitonicity of `highTerm3 α r M_E` on `[N, ∞)` when `0 < N`, `0 ≤ M_E`, and
`1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2)`. -/
theorem antitoneOn_highTerm3 {α r M_E N : ℝ} (hN : 0 < N) (hME : 0 ≤ M_E)
    (hgate : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2)) :
    AntitoneOn (highTerm3 α r M_E) (Set.Ici N) := by
  intro u hu v hv huv
  have h1 := antitoneOn_sqrt_mul_exp_neg hN hgate hu hv huv
  have hrew : ∀ w : ℝ,
      highTerm3 α r M_E w =
        (M_E / (2 * Real.pi ^ 2)) *
          (Real.sqrt w * Real.exp (-w * (α * highCoreSineSlope r ^ 2 * r ^ 2))) := by
    intro w
    unfold highTerm3
    dsimp only
    have hexp : -w * α * highCoreSineSlope r ^ 2 * r ^ 2 =
        -w * (α * highCoreSineSlope r ^ 2 * r ^ 2) := by ring
    rw [hexp]
    ring
  rw [hrew v, hrew u]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Antitonicity of `highTerm4 α d` on `[N, ∞)` for `0 < N`, `0 < α`, and `0 < d`. -/
theorem antitoneOn_highTerm4 {α d N : ℝ} (hN : 0 < N) (hα : 0 < α) (hd : 0 < d) :
    AntitoneOn (highTerm4 α d) (Set.Ici N) := by
  intro u hu v hv huv
  have hκ : 0 < highHalfPeriodKappa α d := by unfold highHalfPeriodKappa; positivity
  have hb : 0 < highCutoffB := by unfold highCutoffB; norm_num
  have h1 := antitoneOn_exp_neg_div_sqrt (c' := highHalfPeriodKappa α d * highCutoffB ^ 2)
    hN (by positivity) hu hv huv
  have hrew : ∀ w : ℝ,
      highTerm4 α d w =
        (1 / (2 * highCutoffB ^ 4 * highHalfPeriodKappa α d)) *
          (Real.exp (-w * (highHalfPeriodKappa α d * highCutoffB ^ 2)) / Real.sqrt w) := by
    intro w
    unfold highTerm4
    dsimp only
    have hexp : -w * highHalfPeriodKappa α d * highCutoffB ^ 2 =
        -w * (highHalfPeriodKappa α d * highCutoffB ^ 2) := by ring
    rw [hexp]
    ring
  rw [hrew v, hrew u]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Antitonicity of `highTerm4Opt α d` on `[N, ∞)` via `C20` whenever `0 < N`, `0 < α`, `0 < d`,
and `1 / 4 ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2` (`sections/fourier.tex`,
lines 2125–2126 and 2208–2209). -/
theorem antitoneOn_highTerm4Opt {α d N : ℝ} (hN : 0 < N) (hα : 0 < α) (hd : 0 < d)
    (hgate : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    AntitoneOn (highTerm4Opt α d) (Set.Ici N) := by
  intro u hu v hv huv
  have hu_pos : 0 < u := hN.trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  set c : ℝ := highHalfPeriodKappa α d * highCutoffB ^ 2
  have hc_pos : 0 < c := by
    dsimp [c]
    unfold highHalfPeriodKappa highCutoffB
    positivity
  have huc : (1 / 4 : ℝ) ≤ u * c := by
    have hNc : (1 / 4 : ℝ) ≤ N * c := by dsimp [c]; linarith
    exact hNc.trans (mul_le_mul_of_nonneg_right hu hc_pos.le)
  have hvc : (1 / 4 : ℝ) ≤ v * c := huc.trans (mul_le_mul_of_nonneg_right huv hc_pos.le)
  have hanti := antitoneOn_sqrt_mul_exp_mul_highTailRationalL huc hvc
    (mul_le_mul_of_nonneg_right huv hc_pos.le)
  have hrew : ∀ {w : ℝ}, 0 ≤ w →
      highTerm4Opt α d w =
        (1 / (2 * highCutoffB ^ 2 * Real.sqrt c)) *
          (Real.sqrt (w * c) * Real.exp (-(w * c)) * highTailRationalL (w * c)) := by
    intro w hw
    unfold highTerm4Opt
    dsimp only
    rw [Real.sqrt_mul hw]
    have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    have hb_ne : highCutoffB ≠ 0 := by unfold highCutoffB; norm_num
    have hexp : -w * highHalfPeriodKappa α d * highCutoffB ^ 2 = -(w * c) := by
      dsimp [c]; ring
    have harg : w * highHalfPeriodKappa α d * highCutoffB ^ 2 = w * c := by
      dsimp [c]; ring
    rw [hexp, harg]
    field_simp [hsc_ne, hb_ne]
  rw [hrew hv_pos.le, hrew hu_pos.le]
  exact mul_le_mul_of_nonneg_left hanti (by positivity)

/-- Antitonicity of `highTerm5 α` on `[N, ∞)` when `0 < N` and
`1 ≤ 2 * N * (α * (23 / 48) ^ 2)`. -/
theorem antitoneOn_highTerm5 {α N : ℝ} (hN : 0 < N)
    (hgate : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2)) :
    AntitoneOn (highTerm5 α) (Set.Ici N) := by
  intro u hu v hv huv
  have h1 := antitoneOn_sqrt_mul_exp_neg hN hgate hu hv huv
  have hrew : ∀ w : ℝ,
      highTerm5 α w =
        (1 / (2 * highCutoffB ^ 2)) *
          (Real.sqrt w * Real.exp (-w * (α * (23 / 48 : ℝ) ^ 2))) := by
    intro w
    unfold highTerm5
    have hexp : -w * α * (23 / 48 : ℝ) ^ 2 = -w * (α * (23 / 48 : ℝ) ^ 2) := by ring
    rw [hexp]
    ring
  rw [hrew v, hrew u]
  exact mul_le_mul_of_nonneg_left h1 (by unfold highCutoffB; positivity)

/-- Antitonicity of `highTerm6 M` on `[N, ∞)` when `1 ≤ 2 * N * (1 / 8)`. -/
theorem antitoneOn_highTerm6 {M N : ℝ} (hgate : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    AntitoneOn (highTerm6 M) (Set.Ici N) := by
  have hN : 0 < N := by linarith
  intro u hu v hv huv
  have hu_pos : 0 < u := hN.trans_le hu
  have hv_pos : 0 < v := hu_pos.trans_le huv
  unfold highTerm6
  have h1 := antitoneOn_sqrt_mul_exp_neg hN hgate hu hv huv
  dsimp only at h1
  have hexp_u : -u * (1 / 8 : ℝ) = -u / 8 := by ring
  have hexp_v : -v * (1 / 8 : ℝ) = -v / 8 := by ring
  rw [hexp_u, hexp_v] at h1
  have hL : highTailRationalL (v / 8) ≤ highTailRationalL (u / 8) :=
    antitoneOn_highTailRationalL
      (show (0 : ℝ) ≤ u / 8 by positivity)
      (show (0 : ℝ) ≤ v / 8 by positivity)
      (by linarith)
  have h2 : 2 * highTailRationalL (v / 8) + Real.sqrt (M - 1) / 3 ≤
      2 * highTailRationalL (u / 8) + Real.sqrt (M - 1) / 3 := by linarith
  have h2_nn : 0 ≤ 2 * highTailRationalL (v / 8) + Real.sqrt (M - 1) / 3 := by
    have := highTailRationalL_pos (by positivity : (0 : ℝ) ≤ v / 8)
    positivity
  exact mul_le_mul h1 h2 h2_nn (by positivity)

/-- **Floor antitonicity of `highBasicSum` on `[N, ∞)` (`sections/fourier.tex`, lines 2124–2125):**
valid whenever `1 ≤ 2 * N * c'` (so `1 < 2 * N * c'` suffices) for
`c' ∈ {highCStar M, α * h^2 * r^2, α * (23 / 48)^2, 1 / 8}`. -/
theorem antitoneOn_highBasicSum {M α d r M_E N : ℝ}
    (hα : 0 < α) (hd : 0 < d) (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hME : 0 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    AntitoneOn (highBasicSum M α d r M_E) (Set.Ici N) := by
  have hN : 0 < N := by linarith
  intro u hu v hv huv
  unfold highBasicSum
  have h1 := antitoneOn_highTerm1 hN hg1 hu hv huv
  have h2 := antitoneOn_highTerm2 hN hα hr0 hr hME hu hv huv
  have h3 := antitoneOn_highTerm3 hN hME hg3 hu hv huv
  have h4 := antitoneOn_highTerm4 hN hα hd hu hv huv
  have h5 := antitoneOn_highTerm5 hN hg5 hu hv huv
  have h6 := antitoneOn_highTerm6 (M := M) hg6 hu hv huv
  linarith

/-- **Floor antitonicity of `highRefinedSum` on `[N, ∞)` (`sections/fourier.tex`, lines 2124–2126):**
valid under the four basic gates plus `0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M` and
`1 / 4 ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2`. -/
theorem antitoneOn_highRefinedSum {M α d r M_E N : ℝ}
    (hα : 0 < α) (hd : 0 < d) (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hME : 0 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    AntitoneOn (highRefinedSum M α d r M_E) (Set.Ici N) := by
  have hN : 0 < N := by linarith
  intro u hu v hv huv
  unfold highRefinedSum
  have h1 :
      (if 0 < highChordSlope M then min (highTerm1 M v) (highTerm1Opt M v) else highTerm1 M v) ≤
        if 0 < highChordSlope M then min (highTerm1 M u) (highTerm1Opt M u)
        else highTerm1 M u := by
    split_ifs with hs
    · exact min_le_min
        (antitoneOn_highTerm1 hN hg1 hu hv huv)
        (antitoneOn_highTerm1Opt hN hs (hg1_opt hs) hu hv huv)
    · exact antitoneOn_highTerm1 hN hg1 hu hv huv
  have h2 := antitoneOn_highTerm2 hN hα hr0 hr hME hu hv huv
  have h3 := antitoneOn_highTerm3 hN hME hg3 hu hv huv
  have h4 : min (highTerm4 α d v) (highTerm4Opt α d v) ≤
      min (highTerm4 α d u) (highTerm4Opt α d u) :=
    min_le_min
      (antitoneOn_highTerm4 hN hα hd hu hv huv)
      (antitoneOn_highTerm4Opt hN hα hd hg4_opt hu hv huv)
  have h5 := antitoneOn_highTerm5 hN hg5 hu hv huv
  have h6 := antitoneOn_highTerm6 (M := M) hg6 hu hv huv
  linarith

/-- **Proposition `j:fourier:high` (Refined fixed-`n` bound, `sections/fourier.tex`,
lines 2112–2123):**
for any `StandardizedLaw P` with `fourthMoment P ≤ M`, measurable separation event `𝓔 ⊆ ℝ × ℝ`
satisfying `0 < α ≤ (pairLaw P).real 𝓔`, `0 < d`, `d ≤ |X - X'|` a.e. on `𝓔`,
`pairCondSqDist P 𝓔 ≤ M_E`, `0 < r ≤ 1 / 4`, and `0 < n`,
`√n * fourierHighIntegral P n ≤ highRefinedSum M α d r M_E n`. -/
theorem StandardizedLaw.sqrt_mul_fourierHighIntegral_le_refined
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
      highRefinedSum M α d r M_E (n : ℝ) := by
  have hb0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hbb : (1 / 2 : ℝ) ≤ highCutoffB := by unfold highCutoffB; norm_num
  have hint_diff := integrableOn_norm_compensatedCharDiff_div_cube P hn hb0
  have hint_pow := integrableOn_norm_marginalCharFun_pow_div_cube P n hb0
  have hint_edge := integrableOn_norm_edgeworthCharFun_div_cube P hn hb0
  -- Triangle split `‖f^n - e_n‖ ≤ ‖f‖^n + ‖e_n‖` on `(1 / 2, ∞)`:
  have htri_int :
      fourierHighIntegral P n ≤
        (∫ t in Set.Ioi (1 / 2 : ℝ), ‖marginalCharFun P t‖ ^ n / t ^ 3) +
          (∫ t in Set.Ioi (1 / 2 : ℝ), ‖edgeworthCharFun P n t‖ / t ^ 3) := by
    unfold fourierHighIntegral
    rw [← integral_add hint_pow hint_edge]
    refine setIntegral_mono_on hint_diff (hint_pow.add hint_edge) measurableSet_Ioi fun t ht => ?_
    have ht_pos : 0 < t := hb0.trans ht
    unfold compensatedCharDiff
    have htri := norm_sub_le (marginalCharFun P t ^ n) (edgeworthCharFun P n t)
    rw [norm_pow] at htri
    have hdiv := div_le_div_of_nonneg_right htri (pow_nonneg ht_pos.le 3)
    rwa [add_div] at hdiv
  -- Split `(1 / 2, ∞) = (1 / 2, highCutoffB] ∪ (highCutoffB, ∞)`:
  have hcover : Set.Ioi (1 / 2 : ℝ) =
      Set.Ioc (1 / 2 : ℝ) highCutoffB ∪ Set.Ioi highCutoffB := by
    ext t
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht
      rcases le_or_gt t highCutoffB with hle | hgt
      · exact Or.inl ⟨ht, hle⟩
      · exact Or.inr hgt
    · rintro (⟨ht, _⟩ | hgt)
      · exact ht
      · exact lt_of_le_of_lt hbb hgt
  have hdisj : Disjoint (Set.Ioc (1 / 2 : ℝ) highCutoffB) (Set.Ioi highCutoffB) :=
    Set.disjoint_left.mpr fun _ ht1 ht2 => not_lt_of_ge ht1.2 ht2
  have hsplit_pow :
      (∫ t in Set.Ioi (1 / 2 : ℝ), ‖marginalCharFun P t‖ ^ n / t ^ 3) =
        (∫ t in Set.Ioc (1 / 2 : ℝ) highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) +
          (∫ t in Set.Ioi highCutoffB, ‖marginalCharFun P t‖ ^ n / t ^ 3) := by
    have h := setIntegral_union hdisj measurableSet_Ioi
      (hint_pow.mono_set Set.Ioc_subset_Ioi_self)
      (hint_pow.mono_set (Set.Ioi_subset_Ioi hbb))
    rwa [← hcover] at h
  have hmul := mul_le_mul_of_nonneg_left htri_int (Real.sqrt_nonneg (n : ℝ))
  rw [hsplit_pow, mul_add, mul_add] at hmul
  have hb1 := hP.sqrt_mul_integral_Ioc_highCutoffB_le_refined h4 hM hn
  have hb2 := hP.sqrt_mul_integral_Ioi_highCutoffB_le_refined
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hn
  have hb6 := hP.sqrt_mul_integral_norm_edgeworthCharFun_le_highTerm6 h4 hM hn
  unfold highRefinedSum
  linarith

/-- **Proposition `j:fourier:high` (Basic fixed-`n` bound, `sections/fourier.tex`,
lines 2112–2121):**
`√n * fourierHighIntegral P n ≤ highBasicSum M α d r M_E n`. -/
theorem StandardizedLaw.sqrt_mul_fourierHighIntegral_le_basic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
      highBasicSum M α d r M_E (n : ℝ) :=
  (hP.sqrt_mul_fourierHighIntegral_le_refined
    h4 hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hn).trans
    (highRefinedSum_le_highBasicSum M α d r M_E (n : ℝ))

/-- Alias for `StandardizedLaw.sqrt_mul_fourierHighIntegral_le_refined` matching the canonical
high-frequency target name `sqrt_mul_fourierHighIntegral_le`. -/
theorem sqrt_mul_fourierHighIntegral_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    {n : ℕ} (hn : 0 < n) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
      highRefinedSum M α d r M_E (n : ℝ) :=
  hP.sqrt_mul_fourierHighIntegral_le_refined h4 hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hn

/-- **Proposition `j:fourier:high` (Basic floor-`N` bound, `sections/fourier.tex`,
lines 2113–2125):**
for `N ≤ n` under the four floor gates `1 ≤ 2 * N * c'` (so `1 < 2 * N * c'` suffices) for
`c' ∈ {highCStar M, α * h^2 * r^2, α * (23 / 48)^2, 1 / 8}`,
`√n * fourierHighIntegral P n ≤ highBasicSum M α d r M_E N`. -/
theorem StandardizedLaw.sqrt_mul_fourierHighIntegral_le_basic_floor
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E N : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    {n : ℕ} (hNn : N ≤ (n : ℝ))
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
      highBasicSum M α d r M_E N := by
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by linarith
  have hn : 0 < n := by exact_mod_cast hn_pos_real
  have hME_nn : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact (hP.sqrt_mul_fourierHighIntegral_le_basic
    h4 hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hn).trans
    (antitoneOn_highBasicSum hα_pos hd hr0 hr hME_nn hg1 hg3 hg5 hg6
      (le_rfl : N ∈ Set.Ici N) hNn hNn)

/-- **Proposition `j:fourier:high` (Refined floor-`N` bound, `sections/fourier.tex`,
lines 2122–2126):**
for `N ≤ n` under the four basic gates plus `0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M`
and `1 / 4 ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2`,
`√n * fourierHighIntegral P n ≤ highRefinedSum M α d r M_E N`. -/
theorem StandardizedLaw.sqrt_mul_fourierHighIntegral_le_refined_floor
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E N : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    {n : ℕ} (hNn : N ≤ (n : ℝ))
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
      highRefinedSum M α d r M_E N := by
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := by linarith
  have hn : 0 < n := by exact_mod_cast hn_pos_real
  have hME_nn : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact (hP.sqrt_mul_fourierHighIntegral_le_refined
    h4 hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hn).trans
    (antitoneOn_highRefinedSum hα_pos hd hr0 hr hME_nn hg1 hg3 hg5 hg6 hg1_opt hg4_opt
      (le_rfl : N ∈ Set.Ici N) hNn hNn)

/-! ## 6. Opposite-sign `pairCondSqDist` corollaries (`HankelAndCubicLoss` bridge) -/

/-- Measurability of the strict opposite-sign pair event `{p : ℝ × ℝ | p.1 * p.2 < 0}`. -/
theorem measurableSet_strict_oppSign :
    MeasurableSet {p : ℝ × ℝ | p.1 * p.2 < 0} :=
  (isOpen_lt (continuous_fst.mul continuous_snd) continuous_const).measurableSet

/-- **General strict opposite-sign `pairCondSqDist` identity (zero atoms allowed):**
for every `StandardizedLaw P`, `{p | p.1 * p.2 < 0}` has positive `pairLaw P` probability
`2 * p_+ * p_-` and exact `pairCondSqDist` matching `StandardizedLaw.strict_oppSign_cond_sq`. -/
theorem StandardizedLaw.pairCondSqDist_strict_oppSign {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    let p_pos := (P : Measure ℝ).real (Set.Ioi 0)
    let p_neg := (P : Measure ℝ).real (Set.Iio 0)
    (pairLaw P).real {p : ℝ × ℝ | p.1 * p.2 < 0} = 2 * p_pos * p_neg ∧
      0 < (pairLaw P).real {p : ℝ × ℝ | p.1 * p.2 < 0} ∧
      pairCondSqDist P {p : ℝ × ℝ | p.1 * p.2 < 0} =
        (1 + signedSecondMoment P) / (2 * p_pos) +
          (1 - signedSecondMoment P) / (2 * p_neg) +
          2 * halfAbsMean P ^ 2 / (p_pos * p_neg) := by
  dsimp only
  have hstrict := hP.strict_oppSign_cond_sq
  dsimp only at hstrict
  have hE_eq : {p : ℝ × ℝ | p.1 * p.2 < 0} =
      (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) ∪ (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio,
      mul_neg_iff]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ))
      (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 => lt_asymm hx1.1 hx2.1
  have hm2 : MeasurableSet (Set.Iio (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Iio.prod measurableSet_Ioi
  have hmass : (pairLaw P).real {p : ℝ × ℝ | p.1 * p.2 < 0} =
      2 * (P : Measure ℝ).real (Set.Ioi 0) * (P : Measure ℝ).real (Set.Iio 0) := by
    rw [hE_eq, measureReal_union hdisj hm2]
    unfold pairLaw
    dsimp [Measure.real]
    rw [Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]
    ring
  exact ⟨hmass, hstrict.1, hstrict.2⟩

/-- **Strict opposite-sign `pairCondSqDist` under `(P : Measure ℝ) {0} = 0`
(`j:local:moments`(b), line 379):**
`(pairLaw P).real {p | p.1 * p.2 < 0} = 2 * p * (1 - p) > 0` and
`pairCondSqDist P {p | p.1 * p.2 < 0} = oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p`
where `p = (P : Measure ℝ).real (Set.Ioi 0)`. -/
theorem StandardizedLaw.pairCondSqDist_strict_oppSign_of_no_zero_atom
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0) :
    let p := (P : Measure ℝ).real (Set.Ioi 0)
    (pairLaw P).real {q : ℝ × ℝ | q.1 * q.2 < 0} = 2 * p * (1 - p) ∧
      0 < (pairLaw P).real {q : ℝ × ℝ | q.1 * q.2 < 0} ∧
      pairCondSqDist P {q : ℝ × ℝ | q.1 * q.2 < 0} =
        oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p := by
  dsimp only
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  obtain ⟨hmass, hpos, _⟩ := hP.pairCondSqDist_strict_oppSign
  have hcond := hP.strict_oppSign_cond_sq_of_no_zero_atom h0
  dsimp only at hmass hpos hcond
  have hp_neg : (P : Measure ℝ).real (Set.Iio 0) = 1 - p := by
    have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iio 0 ∪ ({0} : Set ℝ) := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Ioi, Set.mem_union, Set.mem_Iio,
        Set.mem_singleton_iff]
      constructor
      · intro h; exact lt_or_eq_of_le (not_lt.mp h)
      · rintro (h | rfl) <;> linarith
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) ({0} : Set ℝ) :=
      Set.disjoint_singleton_right.mpr (by simp)
    have h0_real : (P : Measure ℝ).real ({0} : Set ℝ) = 0 := by
      rw [measureReal_def, h0, ENNReal.toReal_zero]
    have hq : (P : Measure ℝ).real (Set.Ioi 0)ᶜ = 1 - p := by
      rw [measureReal_compl measurableSet_Ioi, probReal_univ]
    rw [hcompl, measureReal_union hdisj (measurableSet_singleton 0), h0_real, add_zero] at hq
    exact hq
  rw [hp_neg] at hmass
  exact ⟨hmass, hpos, hcond⟩

/-- **Sign-partition opposite-class `pairCondSqDist` (no zero-atom hypothesis required):**
on `E = (Ioi 0 ×ˢ (Ioi 0)ᶜ) ∪ ((Ioi 0)ᶜ ×ˢ Ioi 0)`, for every `StandardizedLaw P`,
`(pairLaw P).real E = 2 * p * (1 - p) > 0` and
`pairCondSqDist P E = oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p`. -/
theorem StandardizedLaw.pairCondSqDist_partition_oppSign {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    let E := (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioi (0 : ℝ))ᶜ) ∪
      ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ))
    let p := (P : Measure ℝ).real (Set.Ioi 0)
    MeasurableSet E ∧
      (pairLaw P).real E = 2 * p * (1 - p) ∧
      0 < (pairLaw P).real E ∧
      pairCondSqDist P E = oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p := by
  dsimp only
  set E := (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioi (0 : ℝ))ᶜ) ∪
    ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ))
  set p := (P : Measure ℝ).real (Set.Ioi 0)
  have hpart := hP.partition_oppSign_cond_sq
  dsimp only at hpart
  have hmeas : MeasurableSet E :=
    (measurableSet_Ioi.prod measurableSet_Ioi.compl).union
      (measurableSet_Ioi.compl.prod measurableSet_Ioi)
  have hdisj : Disjoint (Set.Ioi (0 : ℝ) ×ˢ (Set.Ioi (0 : ℝ))ᶜ)
      ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ)) :=
    Set.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 => hx2.1 hx1.1
  have hm2 : MeasurableSet ((Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.compl.prod measurableSet_Ioi
  have hq_eq : (P : Measure ℝ).real (Set.Ioi (0 : ℝ))ᶜ = 1 - p := by
    rw [measureReal_compl measurableSet_Ioi, probReal_univ]
  have hmass : (pairLaw P).real E = 2 * p * (1 - p) := by
    dsimp [E]
    rw [measureReal_union hdisj hm2]
    unfold pairLaw
    dsimp [Measure.real]
    rw [Measure.prod_prod, Measure.prod_prod, ENNReal.toReal_mul, ENNReal.toReal_mul]
    change p * (P : Measure ℝ).real (Set.Ioi 0)ᶜ +
      (P : Measure ℝ).real (Set.Ioi 0)ᶜ * p = 2 * p * (1 - p)
    rw [hq_eq]; ring
  exact ⟨hmeas, hmass, hpart.1, hpart.2⟩

/-- A strict central support gap `(-A, B)` (`0 < A`, `0 < B`) implies `(P : Measure ℝ) {0} = 0`. -/
theorem no_zero_atom_of_central_gap {P : ProbabilityMeasure ℝ} {A B : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x) :
    (P : Measure ℝ) ({0} : Set ℝ) = 0 := by
  have hsub : ({0} : Set ℝ) ⊆ {x : ℝ | ¬(x ≤ -A ∨ B ≤ x)} := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    simp only [Set.mem_ofPred_eq]
    push Not
    exact ⟨by linarith, by linarith⟩
  exact measure_mono_null hsub (ae_iff.mp hgap)

/-- Under a central support gap `∀ᵐ x ∂P, x ≤ -A ∨ B ≤ x` (`0 ≤ A`, `0 ≤ B`), opposite-sign
pairs `{p | p.1 * p.2 < 0}` satisfy `A + B ≤ |p.1 - p.2|` a.e. -/
theorem ae_dist_ge_of_central_gap_strict_oppSign {P : ProbabilityMeasure ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A ∨ B ≤ x) :
    ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0},
      A + B ≤ |p.1 - p.2| := by
  have h1 : ∀ᵐ p ∂pairLaw P, p.1 ≤ -A ∨ B ≤ p.1 := by
    unfold pairLaw
    exact Measure.quasiMeasurePreserving_fst.ae hgap
  have h2 : ∀ᵐ p ∂pairLaw P, p.2 ≤ -A ∨ B ≤ p.2 := by
    unfold pairLaw
    exact Measure.quasiMeasurePreserving_snd.ae hgap
  rw [ae_restrict_iff' measurableSet_strict_oppSign]
  filter_upwards [h1, h2] with p hp1 hp2 hopp
  have hopp' : 0 < p.1 ∧ p.2 < 0 ∨ p.1 < 0 ∧ 0 < p.2 := mul_neg_iff.mp hopp
  rcases hopp' with ⟨hx_pos, hy_neg⟩ | ⟨hx_neg, hy_pos⟩
  · have hxB : B ≤ p.1 := by
      rcases hp1 with hle | hge
      · linarith
      · exact hge
    have hyA : p.2 ≤ -A := by
      rcases hp2 with hle | hge
      · exact hle
      · linarith
    have hdiff : A + B ≤ p.1 - p.2 := by linarith
    exact hdiff.trans (le_abs_self _)
  · have hxA : p.1 ≤ -A := by
      rcases hp1 with hle | hge
      · exact hle
      · linarith
    have hyB : B ≤ p.2 := by
      rcases hp2 with hle | hge
      · linarith
      · exact hge
    have hdiff : A + B ≤ -(p.1 - p.2) := by linarith
    exact hdiff.trans (neg_le_abs _)

/-- **Convenience HIGH specialization on `{p | p.1 * p.2 < 0}` under `(P : Measure ℝ) {0} = 0`:**
combines Proposition `j:fourier:high` (refined floor-`N` form) directly with
`pairCondSqDist_strict_oppSign_of_no_zero_atom` (`2 p (1 - p) ≥ α` and
`oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P) p ≤ M_E`). -/
theorem StandardizedLaw.sqrt_mul_fourierHighIntegral_le_refined_floor_of_no_zero_atom
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M α d r M_E N : ℝ} (hM : fourthMoment P ≤ M)
    (hα_pos : 0 < α)
    (hα : α ≤ 2 * (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0)))
    (hd : 0 < d)
    (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0}, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P)
      ((P : Measure ℝ).real (Set.Ioi 0)) ≤ M_E)
    {n : ℕ} (hNn : N ≤ (n : ℝ))
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤
      highRefinedSum M α d r M_E N := by
  obtain ⟨hmass, _, hcond⟩ := hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0
  refine hP.sqrt_mul_fourierHighIntegral_le_refined_floor h4 hM
    measurableSet_strict_oppSign hα_pos (by linarith) hd hd_ae hr0 hr (by linarith)
    hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt

end BerryEsseen
