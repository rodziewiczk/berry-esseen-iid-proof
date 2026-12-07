module

public import BerryEsseen.Probability.Finite30To39Entry

/-!
# Entry Bounds and Universal Localization for Finite Indices `20 ≤ n ≤ 29`

Establishes shared mathematical entry lemmas across `20 ≤ n ≤ 29`:
1. Universal positive-half-line probability enclosures `(P : Measure ℝ).real (Ioi 0)`
   under `thirdAbsoluteMoment P ≤ 9 / 8` (`BN` on `20 ≤ n ≤ 24`), retaining arbitrary zero
   atoms `P {0} ≥ 0`:
   - `pos_prob_mem_Ioo_of_rho_le_nine_eighths`: `(90088 / 253125, 163037 / 253125)`,
   - `pos_prob_mem_Ioo_35_65_of_rho_le_nine_eighths`: `(35 / 100, 65 / 100)`, strictly
     excluding `P_0 .. P_34` (including `P_34 = [34 / 100, 35 / 100]`) and `P_65 .. P_99`,
     alongside `pos_prob_mem_Ioo_37_63_of_rho_le_eleven_tenths` on `B0 = [1, 11 / 10]`
     strictly excluding `P_0 .. P_36` (including `P_36 = [36 / 100, 37 / 100]`).
2. Optimizer moment, `R = 3` support, and positive-mass localization
   `finite20_to_24_attainer_rho_supp_and_prob` on `20 ≤ n ≤ 24` combining
   `n20_to_24_thirdAbsoluteMoment_lt_nine_eighths` with Lemma `j:local:sign-mass`(i).
3. Single-predecessor smoothing entry bounds across `26 ≤ n ≤ 29`, `n = 25`, and `20 ≤ n ≤ 24`
   derived from `smoothing_score_cap_from_25` and `scaled_excess_le_of_pred_le_esseenConstant`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Universal Sign-Mass Enclosures on `BN = [11 / 10, 9 / 8]` Retaining Zero Atoms -/

private theorem neg_add_pos_prob_le_one_20_29 (P : ProbabilityMeasure ℝ) :
    (P : Measure ℝ).real (Iio 0) + (P : Measure ℝ).real (Ioi 0) ≤ 1 := by
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => lt_asymm hx1 hx2
  have hunion :
      (P : Measure ℝ).real (Iio 0 ∪ Ioi 0) =
        (P : Measure ℝ).real (Iio 0) + (P : Measure ℝ).real (Ioi 0) :=
    measureReal_union hdisj measurableSet_Ioi
  have hle : (P : Measure ℝ).real (Iio 0 ∪ Ioi 0) ≤ (P : Measure ℝ).real univ :=
    measureReal_mono (subset_univ _)
  rw [probReal_univ] at hle
  linarith only [hunion, hle]

/-- Universal positive-mass localization under `thirdAbsoluteMoment P ≤ 9 / 8` (`BN`),
with no support, gap, or atom-free assumption:
`(P : Measure ℝ).real (Ioi 0) ∈ (90088 / 253125, 163037 / 253125)`. -/
theorem StandardizedLaw.pos_prob_mem_Ioo_of_rho_le_nine_eighths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (9 / 8 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (90088 / 253125 : ℝ) (163037 / 253125) := by
  have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  have hρ_sq : (thirdAbsoluteMoment P) ^ 2 ≤ (81 / 64 : ℝ) := by
    have h1 : (thirdAbsoluteMoment P) ^ 2 ≤ (9 / 8 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hρ_nn hρ 2
    linarith only [h1]
  have hp_nn : 0 ≤ (P : Measure ℝ).real (Ioi 0) := measureReal_nonneg
  have hq_nn : 0 ≤ (P : Measure ℝ).real (Iio 0) := measureReal_nonneg
  have hpos := hP.pos_prob_mul_rho_sq_gt_rational
  have hneg := hP.neg_prob_mul_rho_sq_gt_rational
  have hsum := neg_add_pos_prob_le_one_20_29 P
  have hp_gt : (90088 / 253125 : ℝ) < (P : Measure ℝ).real (Ioi 0) := by
    have hmul : (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Ioi 0) ≤
        (81 / 64 : ℝ) * (P : Measure ℝ).real (Ioi 0) :=
      mul_le_mul_of_nonneg_right hρ_sq hp_nn
    linarith only [hpos, hmul]
  have hq_gt : (90088 / 253125 : ℝ) < (P : Measure ℝ).real (Iio 0) := by
    have hmul : (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Iio 0) ≤
        (81 / 64 : ℝ) * (P : Measure ℝ).real (Iio 0) :=
      mul_le_mul_of_nonneg_right hρ_sq hq_nn
    linarith only [hneg, hmul]
  exact ⟨hp_gt, by linarith only [hq_gt, hsum]⟩

/-- Coarse `(35 / 100, 65 / 100)` positive-mass localization under `ρ ≤ 9 / 8`, strictly
excluding `P_0 .. P_34` (including `P_34 = [34 / 100, 35 / 100]`) and `P_65 .. P_99`. -/
theorem StandardizedLaw.pos_prob_mem_Ioo_35_65_of_rho_le_nine_eighths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (9 / 8 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (35 / 100 : ℝ) (65 / 100) := by
  obtain ⟨hlo, hhi⟩ := hP.pos_prob_mem_Ioo_of_rho_le_nine_eighths hρ
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-! ## 2. Optimizer Moment, `R = 3` Support, and Sign-Mass Localization on `20 ≤ n ≤ 24` -/

/-- Every attaining standardized pair `(P, H)` on `20 ≤ n ≤ 24` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 9 / 8`, `∀ y ∈ supp P, |y| < 3`, `∀ᵐ x ∂P, x ∈ [-3, 3]`, and
`(P : Measure ℝ).real (Ioi 0) ∈ (90088 / 253125, 163037 / 253125)`. -/
theorem finite20_to_24_attainer_rho_supp_and_prob
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn20 : 20 ≤ n) (hn24 : n ≤ 24)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hfail : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (9 / 8 : ℝ) ∧
      (∀ y ∈ (P : Measure ℝ).support, |y| < (3 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-3 : ℝ) 3) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (90088 / 253125 : ℝ) (163037 / 253125) := by
  obtain ⟨hρ, hsupp⟩ :=
    n20_to_24_thirdAbsoluteMoment_lt_nine_eighths hP hn20 hn24 hpred hfail hmax
  have hae : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-3 : ℝ) 3 := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
    exact abs_le.mp (hsupp y hy).le
  exact ⟨hρ, hsupp, hae, hP.pos_prob_mem_Ioo_of_rho_le_nine_eighths hρ.le⟩

/-! ## 3. Single-Predecessor Smoothing Score Caps (`26 ≤ n ≤ 29`, `n = 25`, and `20 ≤ n ≤ 24`) -/

/-- Uniform score cap `optimalConstant n < 52703 / 125000` across `n ≥ 26` under
`optimalConstant (n - 1) ≤ esseenConstant ≤ optimalConstant n`. -/
theorem smoothing_score_cap_from_26
    {n : ℕ} (hn : 26 ≤ n)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hge : esseenConstant ≤ optimalConstant n) :
    optimalConstant n < (52703 / 125000 : ℝ) ∧
      (n : ℝ) * max 0 (esseenConstant - optimalConstant n) = 0 := by
  obtain ⟨_, _, hC_lt, _, _⟩ := smoothing_score_cap_from_25 (by omega) hpred hge
  have hn26 : (26 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hdiv : 4177 / (13824 * (n : ℝ)) ≤ 4177 / (13824 * (26 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hn26 (by norm_num))
  refine ⟨by linarith only [hC_lt, hdiv], ?_⟩
  rw [max_eq_left (by linarith only [hge]), mul_zero]

/-- Sharp score cap `optimalConstant 25 < 145873 / 345600` at `n = 25` under
`optimalConstant 24 ≤ esseenConstant ≤ optimalConstant 25`. -/
theorem smoothing_score_cap_at_25
    (hpred : optimalConstant 24 ≤ esseenConstant)
    (hge : esseenConstant ≤ optimalConstant 25) :
    optimalConstant 25 < (145873 / 345600 : ℝ) ∧
      (25 : ℝ) * max 0 (esseenConstant - optimalConstant 25) = 0 := by
  have hpred' : optimalConstant (25 - 1) ≤ esseenConstant := (show 25 - 1 = 24 from rfl) ▸ hpred
  obtain ⟨_, _, hC_lt, _, _⟩ := smoothing_score_cap_from_25 (le_refl 25) hpred' hge
  norm_num at hC_lt
  refine ⟨hC_lt, ?_⟩
  rw [max_eq_left (by linarith only [hge]), mul_zero]

/-- Tight rational score cap `URat` for each `n ∈ {20, 21, 22, 23, 24}` under
`optimalConstant (n - 1) ≤ esseenConstant ≤ optimalConstant n`. -/
def scoreCapURat20To24 : ℕ → URat
  | 20 => ⟨26561, 62500⟩
  | 21 => ⟨6628, 15625⟩
  | 22 => ⟨6617, 15625⟩
  | 23 => ⟨6607, 15625⟩
  | _  => ⟨26391, 62500⟩

private theorem smoothing_single_pred_lt_aux
    {n : ℕ} (hn2 : 2 ≤ n)
    {sLo sHi vSqrtLo cap : ℝ}
    (hsLo_nn : 0 ≤ sLo) (hsHi_pos : 0 < sHi) (hvSqrt_pos : 0 < vSqrtLo)
    (hsLo_sq : sLo ^ 2 < (n : ℝ) / ((n - 1 : ℕ) : ℝ))
    (hsHi_sq : (n : ℝ) / ((n - 1 : ℕ) : ℝ) < sHi ^ 2)
    (hvSqrt_sq : vSqrtLo ^ 2 < ((n - 1 : ℕ) : ℝ))
    (hrat : (40974 / 100000 : ℝ) +
      ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) *
        ((40974 / 100000 : ℝ) / (sLo + 1) + sHi / 15 + 2 * sHi / (25 * vSqrtLo)) ≤ cap)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant) :
    optimalConstant n < cap := by
  have hexc := scaled_excess_le_of_pred_le_esseenConstant hn2 hpred
  set v : ℝ := ((n - 1 : ℕ) : ℝ)
  set s : ℝ := Real.sqrt ((n : ℝ) / v)
  have hv_pos : 0 < v := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_sq : s ^ 2 = (n : ℝ) / v := Real.sq_sqrt (div_nonneg hn_pos.le hv_pos.le)
  have hs_lo : sLo < s := by nlinarith [Real.sqrt_nonneg ((n : ℝ) / v)]
  have hs_hi : s < sHi := by nlinarith [Real.sqrt_nonneg ((n : ℝ) / v)]
  have hv_sq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv_pos.le
  have hv_sqrt : vSqrtLo < Real.sqrt v := by nlinarith [Real.sqrt_nonneg v]
  have ht1 : esseenConstant / (s + 1) < (40974 / 100000 : ℝ) / (sLo + 1) := by
    calc
      esseenConstant / (s + 1) < (40974 / 100000 : ℝ) / (s + 1) :=
        div_lt_div_of_pos_right certConstCE_upper (by linarith only [hsLo_nn, hs_lo])
      _ < (40974 / 100000 : ℝ) / (sLo + 1) :=
        div_lt_div_of_pos_left (by norm_num) (by linarith only [hsLo_nn]) (by linarith only [hs_lo])
  have ht2 : s / 15 < sHi / 15 := by linarith only [hs_hi]
  have ht3 : 2 * s / (25 * Real.sqrt v) < 2 * sHi / (25 * vSqrtLo) := by
    calc
      2 * s / (25 * Real.sqrt v) < 2 * sHi / (25 * Real.sqrt v) :=
        div_lt_div_of_pos_right (by linarith only [hs_hi]) (by positivity)
      _ < 2 * sHi / (25 * vSqrtLo) :=
        div_lt_div_of_pos_left (by positivity) (by positivity)
          (mul_lt_mul_of_pos_left hv_sqrt (by norm_num))
  have hexc_lt :
      (n : ℝ) * (optimalConstant n - esseenConstant) <
        ((n : ℝ) / v) *
          ((40974 / 100000 : ℝ) / (sLo + 1) + sHi / 15 + 2 * sHi / (25 * vSqrtLo)) :=
    hexc.trans_lt (mul_lt_mul_of_pos_left (by linarith only [ht1, ht2, ht3]) (div_pos hn_pos hv_pos))
  have hdiff_lt :
      optimalConstant n - esseenConstant <
        (1 / v) *
          ((40974 / 100000 : ℝ) / (sLo + 1) + sHi / 15 + 2 * sHi / (25 * vSqrtLo)) := by
    have hmul : (n : ℝ) * (optimalConstant n - esseenConstant) <
        (n : ℝ) * ((1 / v) *
          ((40974 / 100000 : ℝ) / (sLo + 1) + sHi / 15 + 2 * sHi / (25 * vSqrtLo))) := by
      simpa [div_eq_mul_inv, mul_assoc] using hexc_lt
    exact lt_of_mul_lt_mul_left hmul hn_pos.le
  linarith only [hdiff_lt, certConstCE_upper, hrat]

/-- Immediate-predecessor smoothing score caps for `20 ≤ n ≤ 24` assuming only
`optimalConstant (n - 1) ≤ esseenConstant ≤ optimalConstant n`. -/
theorem smoothing_score_cap_20_to_24
    {n : ℕ} (hn20 : 20 ≤ n) (hn24 : n ≤ 24)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hge : esseenConstant ≤ optimalConstant n) :
    optimalConstant n < (scoreCapURat20To24 n).toReal ∧
      (n : ℝ) * max 0 (esseenConstant - optimalConstant n) = 0 := by
  refine ⟨?_, by rw [max_eq_left (by linarith only [hge]), mul_zero]⟩
  interval_cases n
  · exact smoothing_single_pred_lt_aux (by omega)
      (sLo := 10259 / 10000) (sHi := 10260 / 10000) (vSqrtLo := 43588 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [scoreCapURat20To24, URat.toReal]) hpred
  · exact smoothing_single_pred_lt_aux (by omega)
      (sLo := 10246 / 10000) (sHi := 10247 / 10000) (vSqrtLo := 44721 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [scoreCapURat20To24, URat.toReal]) hpred
  · exact smoothing_single_pred_lt_aux (by omega)
      (sLo := 10235 / 10000) (sHi := 10236 / 10000) (vSqrtLo := 45825 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [scoreCapURat20To24, URat.toReal]) hpred
  · exact smoothing_single_pred_lt_aux (by omega)
      (sLo := 10224 / 10000) (sHi := 10225 / 10000) (vSqrtLo := 46904 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [scoreCapURat20To24, URat.toReal]) hpred
  · exact smoothing_single_pred_lt_aux (by omega)
      (sLo := 10215 / 10000) (sHi := 10216 / 10000) (vSqrtLo := 47958 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [scoreCapURat20To24, URat.toReal]) hpred

end BerryEsseen

end
