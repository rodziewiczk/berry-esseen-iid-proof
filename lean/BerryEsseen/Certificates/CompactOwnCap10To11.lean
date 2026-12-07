module

public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Checks
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapBNChecks
public import BerryEsseen.Probability.FiniteSupportFourier
public import BerryEsseen.Probability.Finite30To39Entry

/-!
# Bounded-Support Prawitz Own-Cap Bounds and Sign-Mass Exclusions for `n ∈ {10, 11}`

Establishes two shared inputs for the `n = 10` and `n = 11` acquisition and panel-discharge steps:

1. **Bounded-support Prawitz own-score caps (`OwnCapB0` and `OwnCapBN`):**
   - On `B0 = [1, 11 / 10]` under `∀ᵐ x ∂P, |x| ≤ 23 / 10`:
     `normalizedScore P n < 1047 / 2500` (`0.4188`) for `n ∈ {10, 11}`, yielding
     `optimalConstant n < 1047 / 2500` for any attaining pair `(P, H)` on `B0`.
   - On `BN = [11 / 10, 23 / 20]` under `∀ᵐ x ∂P, |x| ≤ 12 / 5`:
     `normalizedScore P n < 519 / 1250` (`0.4152`) for `n ∈ {10, 11}`, yielding
     `optimalConstant n < 519 / 1250` for any attaining pair `(P, H)` on `BN`.

2. **Universal sign-mass localizations retaining arbitrary zero atoms (`P {0} ≥ 0`):**
   - Under `thirdAbsoluteMoment P ≤ 23 / 20`, positive mass satisfies
     `(P : Measure ℝ).real (Ioi 0) ∈ (22522 / 66125, 43603 / 66125) ⊆ (34 / 100, 66 / 100)`,
     analytically excluding `P_32 = [32 / 100, 33 / 100]` and `P_33 = [33 / 100, 34 / 100]`
     without any atom-free, support, or gap hypothesis.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Constant-Radius Verification and Rejection Controls for `OwnCapB0` and `OwnCapBN` -/

/-- Every strip in `ownCap1011B0Cover` has support radius at least `23 / 10`. -/
theorem ownCap1011B0_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨23, 10⟩ s.R)
      ownCap1011B0Cover.strips = true := by
  prawitz_kernel_rfl

/-- Every strip in `ownCap1011BNCover` has support radius at least `12 / 5`. -/
theorem ownCap1011BN_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨12, 5⟩ s.R)
      ownCap1011BNCover.strips = true := by
  prawitz_kernel_rfl

/-- Rejection control: dropping the first strip of `ownCap1011B0Cover` breaks `ρ`-seam coverage. -/
theorem ownCap1011B0_rejects_broken_seam :
    checkSupportCoverHeader
      { ownCap1011B0Cover with strips := ownCap1011B0Cover.strips.tail } = false := by
  prawitz_kernel_eq_rfl

/-- Rejection control: dropping the first strip of `ownCap1011BNCover` breaks `ρ`-seam coverage. -/
theorem ownCap1011BN_rejects_broken_seam :
    checkSupportCoverHeader
      { ownCap1011BNCover with strips := ownCap1011BNCover.strips.tail } = false := by
  prawitz_kernel_eq_rfl

/-! ## 2. Real Score and Attaining-Maximizer Own-Cap Bounds (`n ∈ {10, 11}`) -/

/-- **Supported `B0` Prawitz score bound (`normalizedScore P n < 1047 / 2500` for `n ∈ {10, 11}`):**
retains arbitrary atoms (including `P {0} ≥ 0`) and both signs of thresholds. -/
theorem StandardizedLaw.normalizedScore_lt_ownCap_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n = 10 ∨ n = 11)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ))
    (hρ_hi : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    normalizedScore P n < (1047 / 2500 : ℝ) := by
  have hn_mem : n ∈ ownCap1011B0Cover.ns := by
    rcases hn with rfl | rfl <;> simp [ownCap1011B0Cover]
  have hlo : ownCap1011B0Cover.rhoStart.toReal = (1 : ℝ) := by
    change (URat.mk 1 1).toReal = (1 : ℝ); norm_num [URat.toReal]
  have hhi : ownCap1011B0Cover.rhoEnd.toReal = (11 / 10 : ℝ) := by
    change (URat.mk 11 10).toReal = (11 / 10 : ℝ); norm_num [URat.toReal]
  have htgt : ownCap1011B0Cover.target.toReal = (1047 / 2500 : ℝ) := by
    change (URat.mk 1047 2500).toReal = (1047 / 2500 : ℝ); norm_num [URat.toReal]
  have hR : (⟨23, 10⟩ : URat).toReal = (23 / 10 : ℝ) := by norm_num [URat.toReal]
  have hρ_mem : thirdAbsoluteMoment P ∈
      Icc ownCap1011B0Cover.rhoStart.toReal ownCap1011B0Cover.rhoEnd.toReal := by
    rw [hlo, hhi]
    exact ⟨hP.thirdAbsoluteMoment_ge_one, hρ_hi⟩
  have hsupp_u : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨23, 10⟩ : URat).toReal := by rwa [hR]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    ownCap1011B0Cover_ok ownCap1011B0_constR (by decide) hn_mem hsupp_u hρ_mem

/-- **Unconditional `1047 / 2500` own-score cap for an attaining `n ∈ {10, 11}` maximizer in `B0`:**
carries the exact same `(P, H, n)` from `SupportRows` (`|y| < 23 / 10`) into `OwnCapB0`. -/
theorem attaining_1011_B0_optimalConstant_lt_1047_div_2500
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n = 10 ∨ n = 11)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ_hi : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    optimalConstant n < (1047 / 2500 : ℝ) := by
  have hn6 : 6 ≤ n := by omega
  have hn14 : n ≤ 14 := by omega
  have hn_pos : 0 < n := by omega
  have hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
    exact (support_abs_lt_six_to_fourteen_le_11_10 hP hn6 hn14 hA hC hmax hρ_hi hy).le
  exact (optimalConstant_le_normalizedScore_of_rawRatio hP hn_pos hmax).trans_lt
    (hP.normalizedScore_lt_ownCap_B0 hn hsupp hρ_hi)

/-- **Supported `BN` Prawitz score bound (`normalizedScore P n < 519 / 1250` for `n ∈ {10, 11}`):**
retains arbitrary atoms (including `P {0} ≥ 0`) and both signs of thresholds. -/
theorem StandardizedLaw.normalizedScore_lt_ownCap_BN
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n = 10 ∨ n = 11)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    normalizedScore P n < (519 / 1250 : ℝ) := by
  have hn_mem : n ∈ ownCap1011BNCover.ns := by
    rcases hn with rfl | rfl <;> simp [ownCap1011BNCover]
  have hlo : ownCap1011BNCover.rhoStart.toReal = (11 / 10 : ℝ) := by
    change (URat.mk 11 10).toReal = (11 / 10 : ℝ); norm_num [URat.toReal]
  have hhi : ownCap1011BNCover.rhoEnd.toReal = (23 / 20 : ℝ) := by
    change (URat.mk 23 20).toReal = (23 / 20 : ℝ); norm_num [URat.toReal]
  have htgt : ownCap1011BNCover.target.toReal = (519 / 1250 : ℝ) := by
    change (URat.mk 519 1250).toReal = (519 / 1250 : ℝ); norm_num [URat.toReal]
  have hR : (⟨12, 5⟩ : URat).toReal = (12 / 5 : ℝ) := by norm_num [URat.toReal]
  have hρ_mem : thirdAbsoluteMoment P ∈
      Icc ownCap1011BNCover.rhoStart.toReal ownCap1011BNCover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  have hsupp_u : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨12, 5⟩ : URat).toReal := by rwa [hR]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    ownCap1011BNCover_ok ownCap1011BN_constR (by decide) hn_mem hsupp_u hρ_mem

/-- **Unconditional `519 / 1250` own-score cap for an attaining `n ∈ {10, 11}` maximizer in `BN`:**
carries the exact same `(P, H, n)` from `SupportRows` (`|y| < 12 / 5`) into `OwnCapBN`. -/
theorem attaining_1011_BN_optimalConstant_lt_519_div_1250
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n = 10 ∨ n = 11)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    optimalConstant n < (519 / 1250 : ℝ) := by
  have hn6 : 6 ≤ n := by omega
  have hn14 : n ≤ 14 := by omega
  have hn_pos : 0 < n := by omega
  have hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
    exact (support_abs_lt_six_to_fourteen_le_23_20 hP hn6 hn14 hA hC hmax hρ.2 hy).le
  exact (optimalConstant_le_normalizedScore_of_rawRatio hP hn_pos hmax).trans_lt
    (hP.normalizedScore_lt_ownCap_BN hn hsupp hρ)

/-! ## 3. Universal Sign-Mass Exclusions on `B0` and `BN` Retaining Arbitrary Zero Atoms -/

private theorem neg_add_pos_prob_le_one_1011 (P : ProbabilityMeasure ℝ) :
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
with no support, gap, or atom-free assumption:
`(P : Measure ℝ).real (Ioi 0) ∈ (22522 / 66125, 43603 / 66125)`. -/
theorem StandardizedLaw.pos_prob_mem_Ioo_of_rho_le_23_20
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
  have hsum := neg_add_pos_prob_le_one_1011 P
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

/-- Coarse `(34 / 100, 66 / 100)` positive-mass localization on `BN` (`ρ ≤ 23 / 20`). -/
theorem StandardizedLaw.pos_prob_mem_Ioo_34_66_of_rho_le_23_20
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∈ Ioo (34 / 100 : ℝ) (66 / 100) := by
  obtain ⟨hlo, hhi⟩ := hP.pos_prob_mem_Ioo_of_rho_le_23_20 hρ
  exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- Universal sign-mass exclusion of `P_36 = [36 / 100, 37 / 100]` on `B0 = [1, 11 / 10]`. -/
theorem n1011_sign_mass_excludes_P36_on_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∉ Icc (36 / 100 : ℝ) (37 / 100) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (37 / 100 : ℝ) (63 / 100) := by
  have hmem := hP.pos_prob_mem_Ioo_37_63_of_rho_le_eleven_tenths hρ
  exact ⟨fun h36 => by linarith only [h36.2, hmem.1], hmem⟩

/-- Universal sign-mass exclusion of `P_32 = [32 / 100, 33 / 100]` and
`P_33 = [33 / 100, 34 / 100]` on `BN = [11 / 10, 23 / 20]`, retaining arbitrary zero atoms. -/
theorem n1011_sign_mass_excludes_P32_P33_on_BN
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∉ Icc (32 / 100 : ℝ) (33 / 100) ∧
      (P : Measure ℝ).real (Ioi 0) ∉ Icc (33 / 100 : ℝ) (34 / 100) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (34 / 100 : ℝ) (66 / 100) := by
  have hmem := hP.pos_prob_mem_Ioo_34_66_of_rho_le_23_20 hρ
  exact ⟨fun h32 => by linarith only [h32.2, hmem.1],
         fun h33 => by linarith only [h33.2, hmem.1],
         hmem⟩

end BerryEsseen
