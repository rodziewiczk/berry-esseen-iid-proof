module

public import BerryEsseen.Probability.Finite20To29Entry
public import BerryEsseen.Certificates.FiveToNineHighCerts
public import BerryEsseen.Certificates.Data.Finite15To19.HighCaps
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapChecks
public import BerryEsseen.Certificates.FiniteAcqInitFast

/-!
# Entry Bounds, `R = 3` Localization, HIGH Caps, and Own-Score Ceilings for `15 ≤ n ≤ 19`

Establishes shared mathematical entry lemmas across `15 ≤ n ≤ 19`:
1. Universal positive-half-line probability enclosures `(P : Measure ℝ).real (Ioi 0)`
   under `thirdAbsoluteMoment P ≤ 23 / 20` (`BN` on `15 ≤ n ≤ 19`), retaining arbitrary zero
   atoms `P {0} ≥ 0`:
   - `pos_prob_mem_Ioo_of_rho_le_23_div_20`: `(22522 / 66125, 43603 / 66125)`,
   - `pos_prob_mem_Ioo_34_66_of_rho_le_23_div_20`: `(34 / 100, 66 / 100)`, strictly excluding
     `P_0 .. P_33` (including `P_33 = [33 / 100, 34 / 100]` at `n = 15, 16, 17`) and
     `P_66 .. P_99` (`n15_to_19_sign_mass_excludes_P33_on_BN`), alongside
     `n15_to_19_sign_mass_excludes_P36_on_B0` strictly excluding `P_0 .. P_36` and `P_63 .. P_99`
     on `B0 = [1, 11 / 10]`.
2. Optimizer moment, `R = 3` support, and positive-mass localization
   `finite15_to_19_attainer_rho_supp_and_prob` wrapping
   `n15_to_19_thirdAbsoluteMoment_lt_23_div_20` (`j:finite:region-table`, row `15--19`),
   supplying the `|y| < 3` (`∀ᵐ x ∂P, |x| ≤ 3`) premise before any support-dependent HIGH or
   own-score Fourier bound is invoked.
3. Certified `R = 3` compensated HIGH caps (`HighCaps.lean` + `checkHighStripRow4_sound_15_to_19`):
   - `hcCapSound_B0_15_to_19`: `FiniteAcq.HcCapSound P n (some ⟨191, 500⟩)` on `B0 = [1, 11 / 10]`,
   - `hcCapSound_BN_15_to_19`: `FiniteAcq.HcCapSound P n (some ⟨409, 1000⟩)` on `BN = [11 / 10, 23 / 20]`.
4. Certified `R = 3` bounded-support Prawitz own-score ceilings (`OwnCapChecks.lean` +
   `normalizedScore_lt_of_checkSupportCoverSpec_constR`):
   - `attainer_optimalConstant_lt_417_div_1000_on_B0`: `optimalConstant n < 417 / 1000` on `B0`,
   - `attainer_optimalConstant_lt_827_div_2000_on_BN`: `optimalConstant n < 827 / 2000` on `BN`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Universal Sign-Mass Enclosures on `B0 = [1, 11 / 10]` and `BN = [11 / 10, 23 / 20]` -/

private theorem neg_add_pos_prob_le_one_15_19 (P : ProbabilityMeasure ℝ) :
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

/-- Universal positive-mass localization under `thirdAbsoluteMoment P ≤ 23 / 20` (`BN`),
with no support, gap, or atom-free assumption (`P {0} ≥ 0` arbitrary):
`(P : Measure ℝ).real (Ioi 0) ∈ (22522 / 66125, 43603 / 66125)`. -/
theorem StandardizedLaw.pos_prob_mem_Ioo_of_rho_le_23_div_20
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (22522 / 66125 : ℝ) (43603 / 66125) := by
  have hρ_nn : 0 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos.le
  have hρ_sq : (thirdAbsoluteMoment P) ^ 2 ≤ (529 / 400 : ℝ) := by
    have h1 : (thirdAbsoluteMoment P) ^ 2 ≤ (23 / 20 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hρ_nn hρ 2
    linarith only [h1]
  have hp_nn : 0 ≤ (P : Measure ℝ).real (Ioi 0) := measureReal_nonneg
  have hq_nn : 0 ≤ (P : Measure ℝ).real (Iio 0) := measureReal_nonneg
  have hpos := hP.pos_prob_mul_rho_sq_gt_rational
  have hneg := hP.neg_prob_mul_rho_sq_gt_rational
  have hsum := neg_add_pos_prob_le_one_15_19 P
  have hp_gt : (22522 / 66125 : ℝ) < (P : Measure ℝ).real (Ioi 0) := by
    have hmul : (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Ioi 0) ≤
        (529 / 400 : ℝ) * (P : Measure ℝ).real (Ioi 0) :=
      mul_le_mul_of_nonneg_right hρ_sq hp_nn
    linarith only [hpos, hmul]
  have hq_gt : (22522 / 66125 : ℝ) < (P : Measure ℝ).real (Iio 0) := by
    have hmul : (thirdAbsoluteMoment P) ^ 2 * (P : Measure ℝ).real (Iio 0) ≤
        (529 / 400 : ℝ) * (P : Measure ℝ).real (Iio 0) :=
      mul_le_mul_of_nonneg_right hρ_sq hq_nn
    linarith only [hneg, hmul]
  exact ⟨hp_gt, by linarith only [hq_gt, hsum]⟩

/-- Coarse `(34 / 100, 66 / 100)` positive-mass localization under `ρ ≤ 23 / 20`, strictly
excluding `P_0 .. P_33` (including `P_33 = [33 / 100, 34 / 100]`) and `P_66 .. P_99`. -/
theorem StandardizedLaw.pos_prob_mem_Ioo_34_66_of_rho_le_23_div_20
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (34 / 100 : ℝ) (66 / 100) := by
  obtain ⟨hlo, hhi⟩ := hP.pos_prob_mem_Ioo_of_rho_le_23_div_20 hρ
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Universal sign-mass exclusion of `P_36 = [36 / 100, 37 / 100]` (and all `p ≤ 37 / 100` or
`p ≥ 63 / 100`) on `B0 = [1, 11 / 10]`, retaining arbitrary zero atoms `P {0} ≥ 0`. -/
theorem n15_to_19_sign_mass_excludes_P36_on_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∉ Icc (36 / 100 : ℝ) (37 / 100) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (37 / 100 : ℝ) (63 / 100) := by
  have hmem := hP.pos_prob_mem_Ioo_37_63_of_rho_le_eleven_tenths hρ
  exact ⟨fun h36 => by linarith only [h36.2, hmem.1], hmem⟩

/-- Universal sign-mass exclusion of `P_33 = [33 / 100, 34 / 100]` (and all `p ≤ 34 / 100` or
`p ≥ 66 / 100`) on `BN = [11 / 10, 23 / 20]`, retaining arbitrary zero atoms `P {0} ≥ 0`. -/
theorem n15_to_19_sign_mass_excludes_P33_on_BN
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∉ Icc (33 / 100 : ℝ) (34 / 100) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (34 / 100 : ℝ) (66 / 100) := by
  have hmem := hP.pos_prob_mem_Ioo_34_66_of_rho_le_23_div_20 hρ
  exact ⟨fun h33 => by linarith only [h33.2, hmem.1], hmem⟩

/-! ## 2. Optimizer Moment, `R = 3` Support, and Sign-Mass Localization on `15 ≤ n ≤ 19` -/

/-- Every attaining standardized pair `(P, H)` on `15 ≤ n ≤ 19` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 23 / 20`, `∀ y ∈ supp P, |y| < 3`, `∀ᵐ x ∂P, |x| ≤ 3`,
`∀ᵐ x ∂P, x ∈ [-3, 3]`, and `(P : Measure ℝ).real (Ioi 0) ∈ (22522 / 66125, 43603 / 66125)`. -/
theorem finite15_to_19_attainer_rho_supp_and_prob
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn15 : 15 ≤ n) (hn19 : n ≤ 19)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hfail : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (23 / 20 : ℝ) ∧
      (∀ y ∈ (P : Measure ℝ).support, |y| < (3 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-3 : ℝ) 3) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (22522 / 66125 : ℝ) (43603 / 66125) := by
  obtain ⟨hρ, hsupp⟩ :=
    n15_to_19_thirdAbsoluteMoment_lt_23_div_20 hP hn15 hn19 hpred hfail hmax
  have hae_abs : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
    exact (hsupp y hy).le
  have hae_icc : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-3 : ℝ) 3 := by
    filter_upwards [hae_abs] with y hy
    exact abs_le.mp hy
  exact ⟨hρ, hsupp, hae_abs, hae_icc, hP.pos_prob_mem_Ioo_of_rho_le_23_div_20 hρ.le⟩

/-! ## 3. Certified `R = 3` Compensated HIGH Caps (`B0` and `BN`) -/

private theorem sqrt_mul_le_of_sq_le {n : ℕ} {x c target : ℝ}
    (hx : x ≤ c) (_hc_nn : 0 ≤ c) (ht_nn : 0 ≤ target)
    (hsq : (n : ℝ) * c ^ 2 ≤ target ^ 2) :
    Real.sqrt (n : ℝ) * x ≤ target := by
  have h1 : Real.sqrt (n : ℝ) * x ≤ Real.sqrt (n : ℝ) * c :=
    mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
  have h2 : Real.sqrt (n : ℝ) * c ≤ target := by
    have hsq' : (Real.sqrt (n : ℝ) * c) ^ 2 ≤ target ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact hsq
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  exact h1.trans h2

/-- Certified `R = 3` compensated HIGH cap on `B0 = [1, 11 / 10]` across `15 ≤ n ≤ 19`:
`Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ 191 / 500`. -/
theorem hcCapSound_B0_15_to_19
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn15 : 15 ≤ n) (hn19 : n ≤ 19)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ_hi : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    FiniteAcq.HcCapSound P n (some ⟨191, 500⟩) := by
  dsimp [FiniteAcq.HcCapSound]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨3, 1⟩ : URat).toReal := by
    simpa [URat.toReal] using hsupp
  have hρ' : thirdAbsoluteMoment P ∈ Icc (⟨1, 1⟩ : URat).toReal (⟨11, 10⟩ : URat).toReal := by
    refine ⟨?_, ?_⟩
    · norm_num [URat.toReal]; exact hP.one_le_thirdAbsoluteMoment
    · norm_num [URat.toReal]; exact hρ_hi
  have htgt : (⟨191, 500⟩ : URat).toReal = (191 / 500 : ℝ) := by norm_num [URat.toReal]
  rw [htgt]
  interval_cases n
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowB0_n15 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowB0_n15, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowB0_n16 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowB0_n16, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowB0_n17 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowB0_n17, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowB0_n18 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowB0_n18, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowB0_n19 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowB0_n19, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)

/-- Certified `R = 3` compensated HIGH cap on `BN = [11 / 10, 23 / 20]` across `15 ≤ n ≤ 19`:
`Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ 409 / 1000`. -/
theorem hcCapSound_BN_15_to_19
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn15 : 15 ≤ n) (hn19 : n ≤ 19)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    FiniteAcq.HcCapSound P n (some ⟨409, 1000⟩) := by
  dsimp [FiniteAcq.HcCapSound]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨3, 1⟩ : URat).toReal := by
    simpa [URat.toReal] using hsupp
  have hρ' : thirdAbsoluteMoment P ∈ Icc (⟨11, 10⟩ : URat).toReal (⟨23, 20⟩ : URat).toReal := by
    refine ⟨?_, ?_⟩
    · norm_num [URat.toReal]; exact hρ.1
    · norm_num [URat.toReal]; exact hρ.2
  have htgt : (⟨409, 1000⟩ : URat).toReal = (409 / 1000 : ℝ) := by norm_num [URat.toReal]
  rw [htgt]
  interval_cases n
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowBN_n15 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowBN_n15, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowBN_n16 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowBN_n16, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowBN_n17 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowBN_n17, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowBN_n18 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowBN_n18, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_15_to_19 ⟨by decide, by decide⟩
      Data.Finite15To19.cert_highRowBN_n19 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le (by simpa [Data.Finite15To19.highRowBN_n19, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)

/-! ## 4. Certified `R = 3` Bounded-Support Own-Score Ceilings (`417 / 1000` and `827 / 2000`) -/

/-- For any standardized law `P` supported in `[-3, 3]` with `thirdAbsoluteMoment P ≤ 11 / 10`,
`normalizedScore P n < 417 / 1000` across `15 ≤ n ≤ 19`. -/
theorem StandardizedLaw.normalizedScore_lt_417_div_1000_on_B0_15_to_19
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn15 : 15 ≤ n) (hn19 : n ≤ 19)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ_hi : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    normalizedScore P n < (417 / 1000 : ℝ) := by
  have hn_mem : n ∈ Data.Finite15To19.supOwnCapB0N15To19Cover.ns := by
    have hc : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [Data.Finite15To19.supOwnCapB0N15To19Cover]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨3, 1⟩ : URat).toReal := by
    simpa [URat.toReal] using hsupp
  have hlo : Data.Finite15To19.supOwnCapB0N15To19Cover.rhoStart.toReal = (1 : ℝ) := by
    change (URat.mk 1 1).toReal = (1 : ℝ); norm_num [URat.toReal]
  have hhi : Data.Finite15To19.supOwnCapB0N15To19Cover.rhoEnd.toReal = (11 / 10 : ℝ) := by
    change (URat.mk 11 10).toReal = (11 / 10 : ℝ); norm_num [URat.toReal]
  have htgt : Data.Finite15To19.supOwnCapB0N15To19Cover.target.toReal = (417 / 1000 : ℝ) := by
    change (URat.mk 417 1000).toReal = (417 / 1000 : ℝ); norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Icc Data.Finite15To19.supOwnCapB0N15To19Cover.rhoStart.toReal
        Data.Finite15To19.supOwnCapB0N15To19Cover.rhoEnd.toReal := by
    rw [hlo, hhi]; exact ⟨hP.one_le_thirdAbsoluteMoment, hρ_hi⟩
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    Data.Finite15To19.supOwnCapB0N15To19Cover_ok
    Data.Finite15To19.supOwnCapB0N15To19_constR
    (by decide) hn_mem hsupp' hρ'

/-- Attaining-law own-score cap `optimalConstant n < 417 / 1000` on `B0 = [1, 11 / 10]`
across `15 ≤ n ≤ 19`. -/
theorem attainer_optimalConstant_lt_417_div_1000_on_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn15 : 15 ≤ n) (hn19 : n ≤ 19) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ_hi : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    optimalConstant n < (417 / 1000 : ℝ) :=
  (optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hatt).trans_lt
    (hP.normalizedScore_lt_417_div_1000_on_B0_15_to_19 hn15 hn19 hsupp hρ_hi)

/-- For any standardized law `P` supported in `[-3, 3]` with
`thirdAbsoluteMoment P ∈ [11 / 10, 23 / 20]`, `normalizedScore P n < 827 / 2000` across `15 ≤ n ≤ 19`. -/
theorem StandardizedLaw.normalizedScore_lt_827_div_2000_on_BN_15_to_19
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn15 : 15 ≤ n) (hn19 : n ≤ 19)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    normalizedScore P n < (827 / 2000 : ℝ) := by
  have hn_mem : n ∈ Data.Finite15To19.supOwnCapBNN15To19Cover.ns := by
    have hc : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp [Data.Finite15To19.supOwnCapBNN15To19Cover]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨3, 1⟩ : URat).toReal := by
    simpa [URat.toReal] using hsupp
  have hlo : Data.Finite15To19.supOwnCapBNN15To19Cover.rhoStart.toReal = (11 / 10 : ℝ) := by
    change (URat.mk 11 10).toReal = (11 / 10 : ℝ); norm_num [URat.toReal]
  have hhi : Data.Finite15To19.supOwnCapBNN15To19Cover.rhoEnd.toReal = (23 / 20 : ℝ) := by
    change (URat.mk 23 20).toReal = (23 / 20 : ℝ); norm_num [URat.toReal]
  have htgt : Data.Finite15To19.supOwnCapBNN15To19Cover.target.toReal = (827 / 2000 : ℝ) := by
    change (URat.mk 827 2000).toReal = (827 / 2000 : ℝ); norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Icc Data.Finite15To19.supOwnCapBNN15To19Cover.rhoStart.toReal
        Data.Finite15To19.supOwnCapBNN15To19Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    Data.Finite15To19.supOwnCapBNN15To19Cover_ok
    Data.Finite15To19.supOwnCapBNN15To19_constR
    (by decide) hn_mem hsupp' hρ'

/-- Attaining-law own-score cap `optimalConstant n < 827 / 2000` on `BN = [11 / 10, 23 / 20]`
across `15 ≤ n ≤ 19`. -/
theorem attainer_optimalConstant_lt_827_div_2000_on_BN
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn15 : 15 ≤ n) (hn19 : n ≤ 19) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (3 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    optimalConstant n < (827 / 2000 : ℝ) :=
  (optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hatt).trans_lt
    (hP.normalizedScore_lt_827_div_2000_on_BN_15_to_19 hn15 hn19 hsupp hρ)

end BerryEsseen

end
