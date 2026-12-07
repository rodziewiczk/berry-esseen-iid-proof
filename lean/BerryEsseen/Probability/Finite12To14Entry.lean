module

public import BerryEsseen.Probability.Finite15To19Entry
public import BerryEsseen.Certificates.Finite12To14HighCerts
public import BerryEsseen.Certificates.Data.Finite12To14.HighCaps
public import BerryEsseen.Certificates.Data.Finite12To14.OwnCapChecks

/-!
# Entry Bounds, Support Localization, HIGH Caps, and Own-Score Ceilings for `12 ≤ n ≤ 14`

Establishes shared mathematical entry lemmas across `12 ≤ n ≤ 14`:
1. Universal positive-half-line probability exclusions retaining arbitrary zero atoms `P {0} ≥ 0`:
   - `n12_to_14_sign_mass_excludes_P36_on_B0`: under `thirdAbsoluteMoment P ≤ 11 / 10`,
     `(P : Measure ℝ).real (Ioi 0) ∈ (37 / 100, 63 / 100)`, strictly excluding `P_0 .. P_36`
     (including `P_36 = [36 / 100, 37 / 100]` at `n = 12, 13`) and `P_63 .. P_99`;
   - `n12_to_14_sign_mass_excludes_P32_P33_on_BN`: under `thirdAbsoluteMoment P ≤ 23 / 20`,
     `(P : Measure ℝ).real (Ioi 0) ∈ (34 / 100, 66 / 100)`, strictly excluding `P_0 .. P_33`
     (including `P_32 = [32 / 100, 33 / 100]` at `n = 12, 13` and `P_33 = [33 / 100, 34 / 100]`
     at `n = 12, 13, 14`) and `P_66 .. P_99`.
2. Optimizer moment, band-specific support, and positive-mass localization before any
   support-dependent Fourier cap is invoked:
   - `finite12_to_14_attainer_rho_supp_and_prob` wrapping
     `n10_to_14_thirdAbsoluteMoment_lt_23_div_20` (`j:finite:region-table`, row `10--14`),
     supplying `thirdAbsoluteMoment P < 23 / 20` and `|y| < 12 / 5` (`∀ᵐ x ∂P, |x| ≤ 12 / 5`);
   - `finite12_to_14_attainer_supp_on_B0` wrapping `support_abs_lt_six_to_fourteen_le_11_10`
     (`j:finite:supportrows`), supplying the stronger radius `|y| < 23 / 10`
     (`∀ᵐ x ∂P, |x| ≤ 23 / 10`) on `B0 = [1, 11 / 10]`.
3. Certified compensated HIGH caps (`HighCaps.lean` + `checkHighStripRow4_sound_12_to_14`):
   - `hcCapSound_B0_12_to_14`: `FiniteAcq.HcCapSound P n (some ⟨69, 200⟩)` on `B0 = [1, 11 / 10]`
     under `|x| ≤ 23 / 10`;
   - `hcCapSound_BN_12_to_14`: `FiniteAcq.HcCapSound P n (some ⟨93, 250⟩)` on
     `BN = [11 / 10, 23 / 20]` under `|x| ≤ 12 / 5`.
4. Certified bounded-support Prawitz own-score ceilings (`OwnCapChecks.lean` +
   `normalizedScore_lt_of_checkSupportCoverSpec_constR`):
   - `attainer_optimalConstant_lt_1047_div_2500_on_B0`: `optimalConstant n < 1047 / 2500` on `B0`;
   - `attainer_optimalConstant_lt_519_div_1250_on_BN`: `optimalConstant n < 519 / 1250` on `BN`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Universal Sign-Mass Exclusions on `B0 = [1, 11 / 10]` and `BN = [11 / 10, 23 / 20]` -/

/-- Universal sign-mass exclusion of `P_36 = [36 / 100, 37 / 100]` (and all `p ≤ 37 / 100` or
`p ≥ 63 / 100`) on `B0 = [1, 11 / 10]`, retaining arbitrary zero atoms `P {0} ≥ 0`. -/
theorem n12_to_14_sign_mass_excludes_P36_on_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∉ Icc (36 / 100 : ℝ) (37 / 100) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (37 / 100 : ℝ) (63 / 100) :=
  n15_to_19_sign_mass_excludes_P36_on_B0 hP hρ

/-- Universal sign-mass exclusion of `P_32 = [32 / 100, 33 / 100]`, `P_33 = [33 / 100, 34 / 100]`,
and all `p ≤ 34 / 100` or `p ≥ 66 / 100` on `BN = [11 / 10, 23 / 20]`, retaining arbitrary zero
atoms `P {0} ≥ 0`. -/
theorem n12_to_14_sign_mass_excludes_P32_P33_on_BN
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ)) :
    (P : Measure ℝ).real (Ioi 0) ∉ Icc (32 / 100 : ℝ) (33 / 100) ∧
      (P : Measure ℝ).real (Ioi 0) ∉ Icc (33 / 100 : ℝ) (34 / 100) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (34 / 100 : ℝ) (66 / 100) := by
  have hmem := hP.pos_prob_mem_Ioo_34_66_of_rho_le_23_div_20 hρ
  exact ⟨fun h32 => by linarith only [h32.2, hmem.1],
         fun h33 => by linarith only [h33.2, hmem.1],
         hmem⟩

/-! ## 2. Optimizer Moment, Band-Specific Support, and Sign-Mass Localization (`12 ≤ n ≤ 14`) -/

/-- Every attaining standardized pair `(P, H)` on `12 ≤ n ≤ 14` under
`optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n` satisfies
`thirdAbsoluteMoment P < 23 / 20`, `∀ y ∈ supp P, |y| < 12 / 5`, `∀ᵐ x ∂P, |x| ≤ 12 / 5`,
`∀ᵐ x ∂P, x ∈ [-12 / 5, 12 / 5]`, and `(P : Measure ℝ).real (Ioi 0) ∈ (22522 / 66125, 43603 / 66125)`. -/
theorem finite12_to_14_attainer_rho_supp_and_prob
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn12 : 12 ≤ n) (hn14 : n ≤ 14)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hfail : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    thirdAbsoluteMoment P < (23 / 20 : ℝ) ∧
      (∀ y ∈ (P : Measure ℝ).support, |y| < (12 / 5 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-12 / 5 : ℝ) (12 / 5)) ∧
      (P : Measure ℝ).real (Ioi 0) ∈ Ioo (22522 / 66125 : ℝ) (43603 / 66125) := by
  obtain ⟨hρ, hsupp⟩ :=
    n10_to_14_thirdAbsoluteMoment_lt_23_div_20 hP (by omega) hn14 hpred hfail hmax
  have hae_abs : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
    exact (hsupp y hy).le
  have hae_icc : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-12 / 5 : ℝ) (12 / 5) := by
    filter_upwards [hae_abs] with y hy
    exact ⟨by linarith only [(abs_le.mp hy).1], (abs_le.mp hy).2⟩
  exact ⟨hρ, hsupp, hae_abs, hae_icc, hP.pos_prob_mem_Ioo_of_rho_le_23_div_20 hρ.le⟩

/-- Stronger `R = 23 / 10` support localization on `B0 = [1, 11 / 10]` across `12 ≤ n ≤ 14`
from `support_abs_lt_six_to_fourteen_le_11_10` (`j:finite:supportrows`). -/
theorem finite12_to_14_attainer_supp_on_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn12 : 12 ≤ n) (hn14 : n ≤ 14)
    (hpred : optimalConstant (n - 1) ≤ esseenConstant)
    (hfail : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hB0 : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    (∀ y ∈ (P : Measure ℝ).support, |y| < (23 / 10 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-23 / 10 : ℝ) (23 / 10)) := by
  have hsupp : ∀ y ∈ (P : Measure ℝ).support, |y| < (23 / 10 : ℝ) := fun y hy =>
    support_abs_lt_six_to_fourteen_le_11_10 hP (by omega) hn14 hpred hfail hmax hB0 hy
  have hae_abs : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
    exact (hsupp y hy).le
  have hae_icc : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-23 / 10 : ℝ) (23 / 10) := by
    filter_upwards [hae_abs] with y hy
    exact ⟨by linarith only [(abs_le.mp hy).1], (abs_le.mp hy).2⟩
  exact ⟨hsupp, hae_abs, hae_icc⟩

/-! ## 3. Certified Compensated HIGH Caps (`69 / 200` on `B0`, `93 / 250` on `BN`) -/

private theorem sqrt_mul_le_of_sq_le_12_14 {n : ℕ} {x c target : ℝ}
    (hx : x ≤ c) (_hc_nn : 0 ≤ c) (_ht_nn : 0 ≤ target)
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

/-- Certified `R = 23 / 10` compensated HIGH cap on `B0 = [1, 11 / 10]` across `12 ≤ n ≤ 14`:
`Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ 69 / 200`. -/
theorem hcCapSound_B0_12_to_14
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn12 : 12 ≤ n) (hn14 : n ≤ 14)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ))
    (hρ_hi : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    FiniteAcq.HcCapSound P n (some ⟨69, 200⟩) := by
  dsimp [FiniteAcq.HcCapSound]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨23, 10⟩ : URat).toReal := by
    simpa [URat.toReal] using hsupp
  have htgt : (⟨69, 200⟩ : URat).toReal = (69 / 200 : ℝ) := by norm_num [URat.toReal]
  rw [htgt]
  rcases le_total (thirdAbsoluteMoment P) (21 / 20 : ℝ) with hLo | hHi
  · have hρ' : thirdAbsoluteMoment P ∈ Icc (⟨1, 1⟩ : URat).toReal (⟨21, 20⟩ : URat).toReal := by
      refine ⟨?_, ?_⟩
      · norm_num [URat.toReal]; exact hP.one_le_thirdAbsoluteMoment
      · norm_num [URat.toReal]; exact hLo
    interval_cases n
    · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
        Data.Finite12To14.cert_highRowB0Lo_n12 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
      exact sqrt_mul_le_of_sq_le_12_14
        (by simpa [Data.Finite12To14.highRowB0Lo_n12, URat.toReal] using hs)
        (by norm_num) (by norm_num) (by norm_num)
    · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
        Data.Finite12To14.cert_highRowB0Lo_n13 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
      exact sqrt_mul_le_of_sq_le_12_14
        (by simpa [Data.Finite12To14.highRowB0Lo_n13, URat.toReal] using hs)
        (by norm_num) (by norm_num) (by norm_num)
    · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
        Data.Finite12To14.cert_highRowB0Lo_n14 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
      exact sqrt_mul_le_of_sq_le_12_14
        (by simpa [Data.Finite12To14.highRowB0Lo_n14, URat.toReal] using hs)
        (by norm_num) (by norm_num) (by norm_num)
  · have hρ' : thirdAbsoluteMoment P ∈ Icc (⟨21, 20⟩ : URat).toReal (⟨11, 10⟩ : URat).toReal := by
      refine ⟨?_, ?_⟩
      · norm_num [URat.toReal]; exact hHi
      · norm_num [URat.toReal]; exact hρ_hi
    interval_cases n
    · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
        Data.Finite12To14.cert_highRowB0Hi_n12 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
      exact sqrt_mul_le_of_sq_le_12_14
        (by simpa [Data.Finite12To14.highRowB0Hi_n12, URat.toReal] using hs)
        (by norm_num) (by norm_num) (by norm_num)
    · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
        Data.Finite12To14.cert_highRowB0Hi_n13 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
      exact sqrt_mul_le_of_sq_le_12_14
        (by simpa [Data.Finite12To14.highRowB0Hi_n13, URat.toReal] using hs)
        (by norm_num) (by norm_num) (by norm_num)
    · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
        Data.Finite12To14.cert_highRowB0Hi_n14 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
      exact sqrt_mul_le_of_sq_le_12_14
        (by simpa [Data.Finite12To14.highRowB0Hi_n14, URat.toReal] using hs)
        (by norm_num) (by norm_num) (by norm_num)

/-- Certified `R = 12 / 5` compensated HIGH cap on `BN = [11 / 10, 23 / 20]` across `12 ≤ n ≤ 14`:
`Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ 93 / 250`. -/
theorem hcCapSound_BN_12_to_14
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn12 : 12 ≤ n) (hn14 : n ≤ 14)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    FiniteAcq.HcCapSound P n (some ⟨93, 250⟩) := by
  dsimp [FiniteAcq.HcCapSound]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨12, 5⟩ : URat).toReal := by
    simpa [URat.toReal] using hsupp
  have hρ' : thirdAbsoluteMoment P ∈ Icc (⟨11, 10⟩ : URat).toReal (⟨23, 20⟩ : URat).toReal := by
    refine ⟨?_, ?_⟩
    · norm_num [URat.toReal]; exact hρ.1
    · norm_num [URat.toReal]; exact hρ.2
  have htgt : (⟨93, 250⟩ : URat).toReal = (93 / 250 : ℝ) := by norm_num [URat.toReal]
  rw [htgt]
  interval_cases n
  · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
      Data.Finite12To14.cert_highRowBN_n12 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le_12_14
      (by simpa [Data.Finite12To14.highRowBN_n12, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
      Data.Finite12To14.cert_highRowBN_n13 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le_12_14
      (by simpa [Data.Finite12To14.highRowBN_n13, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)
  · have hs := (checkHighStripRow4_sound_12_to_14 ⟨by decide, by decide⟩
      Data.Finite12To14.cert_highRowBN_n14 hP hsupp' hρ').2.2.2.2.2.2.2.2.2.1
    exact sqrt_mul_le_of_sq_le_12_14
      (by simpa [Data.Finite12To14.highRowBN_n14, URat.toReal] using hs)
      (by norm_num) (by norm_num) (by norm_num)

/-! ## 4. Certified Bounded-Support Own-Score Ceilings (`1047 / 2500` and `519 / 1250`) -/

/-- For any standardized law `P` supported in `[-23 / 10, 23 / 10]` with
`thirdAbsoluteMoment P ≤ 11 / 10`, `normalizedScore P n < 1047 / 2500` across `12 ≤ n ≤ 14`. -/
theorem StandardizedLaw.normalizedScore_lt_1047_div_2500_on_B0_12_to_14
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn12 : 12 ≤ n) (hn14 : n ≤ 14)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ))
    (hρ_hi : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    normalizedScore P n < (1047 / 2500 : ℝ) := by
  have hn_mem : n ∈ Data.Finite12To14.supOwnCapB0N12To14Cover.ns := by
    have hc : n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases hc with rfl | rfl | rfl <;> simp [Data.Finite12To14.supOwnCapB0N12To14Cover]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨23, 10⟩ : URat).toReal := by
    simpa [URat.toReal] using hsupp
  have hlo : Data.Finite12To14.supOwnCapB0N12To14Cover.rhoStart.toReal = (1 : ℝ) := by
    change (URat.mk 1 1).toReal = (1 : ℝ); norm_num [URat.toReal]
  have hhi : Data.Finite12To14.supOwnCapB0N12To14Cover.rhoEnd.toReal = (11 / 10 : ℝ) := by
    change (URat.mk 11 10).toReal = (11 / 10 : ℝ); norm_num [URat.toReal]
  have htgt : Data.Finite12To14.supOwnCapB0N12To14Cover.target.toReal = (1047 / 2500 : ℝ) := by
    change (URat.mk 1047 2500).toReal = (1047 / 2500 : ℝ); norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Icc Data.Finite12To14.supOwnCapB0N12To14Cover.rhoStart.toReal
        Data.Finite12To14.supOwnCapB0N12To14Cover.rhoEnd.toReal := by
    rw [hlo, hhi]; exact ⟨hP.one_le_thirdAbsoluteMoment, hρ_hi⟩
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    Data.Finite12To14.supOwnCapB0N12To14Cover_ok
    Data.Finite12To14.supOwnCapB0N12To14_constR
    (by decide) hn_mem hsupp' hρ'

/-- Attaining-law own-score cap `optimalConstant n < 1047 / 2500` on `B0 = [1, 11 / 10]`
across `12 ≤ n ≤ 14`. -/
theorem attainer_optimalConstant_lt_1047_div_2500_on_B0
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn12 : 12 ≤ n) (hn14 : n ≤ 14) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ))
    (hρ_hi : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ)) :
    optimalConstant n < (1047 / 2500 : ℝ) :=
  (optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hatt).trans_lt
    (hP.normalizedScore_lt_1047_div_2500_on_B0_12_to_14 hn12 hn14 hsupp hρ_hi)

/-- For any standardized law `P` supported in `[-12 / 5, 12 / 5]` with
`thirdAbsoluteMoment P ∈ [11 / 10, 23 / 20]`, `normalizedScore P n < 519 / 1250` across `12 ≤ n ≤ 14`. -/
theorem StandardizedLaw.normalizedScore_lt_519_div_1250_on_BN_12_to_14
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn12 : 12 ≤ n) (hn14 : n ≤ 14)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    normalizedScore P n < (519 / 1250 : ℝ) := by
  have hn_mem : n ∈ Data.Finite12To14.supOwnCapBNN12To14Cover.ns := by
    have hc : n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases hc with rfl | rfl | rfl <;> simp [Data.Finite12To14.supOwnCapBNN12To14Cover]
  have hsupp' : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (⟨12, 5⟩ : URat).toReal := by
    simpa [URat.toReal] using hsupp
  have hlo : Data.Finite12To14.supOwnCapBNN12To14Cover.rhoStart.toReal = (11 / 10 : ℝ) := by
    change (URat.mk 11 10).toReal = (11 / 10 : ℝ); norm_num [URat.toReal]
  have hhi : Data.Finite12To14.supOwnCapBNN12To14Cover.rhoEnd.toReal = (23 / 20 : ℝ) := by
    change (URat.mk 23 20).toReal = (23 / 20 : ℝ); norm_num [URat.toReal]
  have htgt : Data.Finite12To14.supOwnCapBNN12To14Cover.target.toReal = (519 / 1250 : ℝ) := by
    change (URat.mk 519 1250).toReal = (519 / 1250 : ℝ); norm_num [URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Icc Data.Finite12To14.supOwnCapBNN12To14Cover.rhoStart.toReal
        Data.Finite12To14.supOwnCapBNN12To14Cover.rhoEnd.toReal := by
    rw [hlo, hhi]; exact hρ
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkSupportCoverSpec_constR
    Data.Finite12To14.supOwnCapBNN12To14Cover_ok
    Data.Finite12To14.supOwnCapBNN12To14_constR
    (by decide) hn_mem hsupp' hρ'

/-- Attaining-law own-score cap `optimalConstant n < 519 / 1250` on `BN = [11 / 10, 23 / 20]`
across `12 ≤ n ≤ 14`. -/
theorem attainer_optimalConstant_lt_519_div_1250_on_BN
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn12 : 12 ≤ n) (hn14 : n ≤ 14) {H : ℝ}
    (hatt : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ))
    (hρ : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20)) :
    optimalConstant n < (519 / 1250 : ℝ) :=
  (optimalConstant_le_normalizedScore_of_rawRatio hP (by omega) hatt).trans_lt
    (hP.normalizedScore_lt_519_div_1250_on_BN_12_to_14 hn12 hn14 hsupp hρ)

end BerryEsseen

end
