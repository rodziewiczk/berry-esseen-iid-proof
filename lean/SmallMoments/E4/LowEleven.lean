module

public import SmallMoments.E4.Below
public import BerryEsseen.Certificates.CompactHigh10To11
public import BerryEsseen.Certificates.CompactOwnCap10To11
public import BerryEsseen.Certificates.Data.Compact10To11.N11.AllJobs

/-! The count-panel argument of BerryEsseen.Assembly.Compact11, restricted
to a first violation with third absolute moment below 71/50. -/

public section
open MeasureTheory Set
namespace BerryEsseen

theorem low_moment_11_excluded
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : Sharp.FixedIndex.FirstViolation 11 P H)
    (hpred' : optimalConstant (11-1) ≤ esseenConstant)
    (hfail : esseenConstant < optimalConstant 11)
    (below : thirdAbsoluteMoment P < 71/50) : False := by
  have hP := f.law
  have hatt := f.attains
  have hρ_lt := Sharp.SmallMoments.Compact.below_count_cutoff (by decide) (by decide)
    f hpred' hfail below
  have hsupp_BN : ∀ y ∈ (P : Measure ℝ).support, |y| < (12/5:ℝ) := fun y hy =>
    support_abs_lt_six_to_fourteen_le_23_20 hP (by decide) (by decide) hpred' hfail hatt hρ_lt.le hy
  have hc_ray : (⟨4097, 10000⟩ : URat).toReal ≤ optimalConstant 11 := by
    norm_num [URat.toReal]
    linarith only [certConstCE_lower, hfail]
  have hq_ge : ((11 : ℕ) : ℝ) * max 0 (esseenConstant - optimalConstant 11) ≤
      (⟨0, 1⟩ : URat).toReal := by
    have hle0 : esseenConstant - optimalConstant 11 ≤ 0 := by linarith only [hfail]
    rw [max_eq_left hle0]
    norm_num [URat.toReal]
  rcases le_total (thirdAbsoluteMoment P) (11 / 10 : ℝ) with hB0 | hBN
  · -- Band `B0 = [1, 11 / 10]`: sign-mass gives `p ∈ (37 / 100, 63 / 100)`.
    obtain ⟨_, hp_lo, hp_hi⟩ := n1011_sign_mass_excludes_P36_on_B0 hP hB0
    rw [← probMeasure_coe_eq_measureReal] at hp_lo hp_hi
    have hsupp_B0 : ∀ y ∈ (P : Measure ℝ).support, |y| < (23 / 10 : ℝ) := fun y hy =>
      support_abs_lt_six_to_fourteen_le_11_10 hP (by omega) (by omega) hpred' hfail hatt hB0 hy
    have hsupp_fb : ∀ y ∈ (P : Measure ℝ).support,
        y ∈ Icc (-Data.Compact10To11.Floor11.cfgB0.rFb.toReal)
          Data.Compact10To11.Floor11.cfgB0.rFb.toReal := by
      intro y hy
      have habs := abs_lt.mp (hsupp_B0 y hy)
      change y ∈ Icc (-(URat.mk 23 10).toReal) (URat.mk 23 10).toReal
      norm_num [URat.toReal]
      exact ⟨habs.1.le, habs.2.le⟩
    have hsupp_ae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (23 / 10 : ℝ) := by
      filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
      exact (hsupp_B0 y hy).le
    have hown := attaining_1011_B0_optimalConstant_lt_1047_div_2500
      hP (Or.inr rfl) hpred' hfail hatt hB0
    have hhc := hP.sqrt_eleven_mul_fourierHighIntegral_le_B0 hsupp_ae hB0
    have hroot := FiniteAcq.rootBox1011_B0_mem hP ⟨hP.thirdAbsoluteMoment_ge_one, hB0⟩
    have hc_cap : optimalConstant 11 ≤ Data.Compact10To11.Floor11.cfgB0.cap.toReal := by
      change optimalConstant 11 ≤ (URat.mk 1047 2500).toReal
      norm_num [URat.toReal]; exact hown.le
    have hhc_cap : Real.sqrt ((11 : ℕ) : ℝ) * fourierHighIntegral P 11 ≤
        Data.Compact10To11.Floor11.cfgB0.hcap.toReal := by
      change Real.sqrt ((11 : ℕ) : ℝ) * fourierHighIntegral P 11 ≤ (URat.mk 69 200).toReal
      norm_num [URat.toReal]; exact hhc
    have hp_band : (P (Ioi 0) : ℝ) ∈ Icc (⟨37, 100⟩ : URat).toReal (⟨63, 100⟩ : URat).toReal := by
      norm_num [URat.toReal]
      exact ⟨hp_lo.le, hp_hi.le⟩
    exact FiniteAcq.checkDirectPanelCover1011Discharged_sound
      Data.Compact10To11.Floor11.coverB0_ok hP (le_refl 11) (le_refl 11)
      Data.Compact10To11.Floor11.suppTbl_ok Data.Compact10To11.Floor11.scale_ok
      hpred' hatt hfail.le hc_ray hq_ge
      (by change esseenConstant + (URat.mk 0 1).toReal / ((11 : ℕ) : ℝ) ≤ optimalConstant 11
          norm_num [URat.toReal]; exact hfail.le)
      (by change (URat.mk 0 1).toReal ≤ ((11 : ℕ) : ℝ) * (optimalConstant 11 - esseenConstant)
          norm_num [URat.toReal]; linarith only [hfail])
      hc_cap hroot hsupp_fb hhc_cap hp_band
      Data.Compact10To11.Floor11.specsB0_lt_esseen
  · -- Band `BN = [11 / 10, 23 / 20]`: sign-mass gives `p ∈ (34 / 100, 66 / 100)`.
    obtain ⟨_, _, hp_lo, hp_hi⟩ := n1011_sign_mass_excludes_P32_P33_on_BN hP hρ_lt.le
    rw [← probMeasure_coe_eq_measureReal] at hp_lo hp_hi
    have hρ_mem : thirdAbsoluteMoment P ∈ Icc (11 / 10 : ℝ) (23 / 20) := ⟨hBN, hρ_lt.le⟩
    have hsupp_fb : ∀ y ∈ (P : Measure ℝ).support,
        y ∈ Icc (-Data.Compact10To11.Floor11.cfgBN.rFb.toReal)
          Data.Compact10To11.Floor11.cfgBN.rFb.toReal := by
      intro y hy
      have habs := abs_lt.mp (hsupp_BN y hy)
      change y ∈ Icc (-(URat.mk 12 5).toReal) (URat.mk 12 5).toReal
      norm_num [URat.toReal]
      exact ⟨habs.1.le, habs.2.le⟩
    have hsupp_ae : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12 / 5 : ℝ) := by
      filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with y hy
      exact (hsupp_BN y hy).le
    have hown := attaining_1011_BN_optimalConstant_lt_519_div_1250
      hP (Or.inr rfl) hpred' hfail hatt hρ_mem
    have hhc := hP.sqrt_eleven_mul_fourierHighIntegral_le_BN hsupp_ae hρ_lt.le
    have hroot := FiniteAcq.rootBox1011_BN_mem hP hρ_mem
    have hc_cap : optimalConstant 11 ≤ Data.Compact10To11.Floor11.cfgBN.cap.toReal := by
      change optimalConstant 11 ≤ (URat.mk 519 1250).toReal
      norm_num [URat.toReal]; exact hown.le
    have hhc_cap : Real.sqrt ((11 : ℕ) : ℝ) * fourierHighIntegral P 11 ≤
        Data.Compact10To11.Floor11.cfgBN.hcap.toReal := by
      change Real.sqrt ((11 : ℕ) : ℝ) * fourierHighIntegral P 11 ≤ (URat.mk 93 250).toReal
      norm_num [URat.toReal]; exact hhc
    have hp_band : (P (Ioi 0) : ℝ) ∈ Icc (⟨17, 50⟩ : URat).toReal (⟨33, 50⟩ : URat).toReal := by
      norm_num [URat.toReal]
      exact ⟨by linarith only [hp_lo], by linarith only [hp_hi]⟩
    exact FiniteAcq.checkDirectPanelCover1011Discharged_sound
      Data.Compact10To11.Floor11.coverBN_ok hP (le_refl 11) (le_refl 11)
      Data.Compact10To11.Floor11.suppTbl_ok Data.Compact10To11.Floor11.scale_ok
      hpred' hatt hfail.le hc_ray hq_ge
      (by change esseenConstant + (URat.mk 0 1).toReal / ((11 : ℕ) : ℝ) ≤ optimalConstant 11
          norm_num [URat.toReal]; exact hfail.le)
      (by change (URat.mk 0 1).toReal ≤ ((11 : ℕ) : ℝ) * (optimalConstant 11 - esseenConstant)
          norm_num [URat.toReal]; linarith only [hfail])
      hc_cap hroot hsupp_fb hhc_cap hp_band
      Data.Compact10To11.Floor11.specsBN_lt_esseen

end BerryEsseen
