module

public import SmallMoments.E4.Below
public import BerryEsseen.Probability.Finite12To14Entry
public import BerryEsseen.Certificates.Data.Finite12To14.N12.AllJobs

/-! The count-panel argument of BerryEsseen.Assembly.Finite12, restricted
to a first violation with third absolute moment below 71/50. -/

public section
open MeasureTheory Set
namespace BerryEsseen

theorem low_moment_12_excluded
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : Sharp.FixedIndex.FirstViolation 12 P H)
    (hpred' : optimalConstant (12-1) ≤ esseenConstant)
    (hfail : esseenConstant < optimalConstant 12)
    (below : thirdAbsoluteMoment P < 71/50) : False := by
  have hP := f.law
  have hatt := f.attains
  have hρ_lt := Sharp.SmallMoments.Compact.below_count_cutoff (by decide) (by decide)
    f hpred' hfail below
  have hsupp_BN : ∀ y ∈ (P : Measure ℝ).support, |y| < (12/5:ℝ) := fun y hy =>
    support_abs_lt_six_to_fourteen_le_23_20 hP (by decide) (by decide) hpred' hfail hatt hρ_lt.le hy
  have hae_abs24 : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (12/5:ℝ) := by
    filter_upwards [Measure.support_mem_ae (μ := (P : Measure ℝ))] with x hx
    exact (hsupp_BN x hx).le
  have hae_icc24 : ∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-12/5:ℝ) (12/5) := by
    filter_upwards [hae_abs24] with x hx
    simpa only [Set.mem_Icc, neg_div] using abs_le.mp hx
  have hc_ray : (⟨819, 2000⟩ : URat).toReal ≤ optimalConstant 12 := by
    norm_num [URat.toReal]
    linarith only [esseenConstant_gt_409732183701_div_1000000000000, hfail]
  have hq_zero : ((12 : ℕ) : ℝ) * max 0 (esseenConstant - optimalConstant 12) ≤
      (⟨0, 1⟩ : URat).toReal := by
    rw [max_eq_left (by linarith only [hfail] : esseenConstant - optimalConstant 12 ≤ 0), mul_zero]
    norm_num [URat.toReal]
  rcases le_total (thirdAbsoluteMoment P) (11 / 10 : ℝ) with hB0 | hBN
  · -- Branch `B0 = [1, 11 / 10]`: stronger radius `R = 23 / 10` + sign-mass `(37 / 100, 63 / 100)`.
    obtain ⟨_, hae_abs23, hae_icc23⟩ :=
      finite12_to_14_attainer_supp_on_B0 hP (le_refl 12) (by omega) hpred' hfail hatt hB0
    obtain ⟨_, hp_lo, hp_hi⟩ := n12_to_14_sign_mass_excludes_P36_on_B0 hP hB0
    rw [← probMeasure_coe_eq_measureReal] at hp_lo hp_hi
    have hhc_B0 := hcCapSound_B0_12_to_14 hP (le_refl 12) (by omega) hae_abs23 hB0
    have hc_cap_B0 : optimalConstant 12 ≤ (⟨1047, 2500⟩ : URat).toReal := by
      have hlt := attainer_optimalConstant_lt_1047_div_2500_on_B0 hP (le_refl 12) (by omega)
        hatt hae_abs23 hB0
      norm_num [URat.toReal]
      exact hlt.le
    have hrN : Data.Finite12To14.Floor12.initChainB0.rNeg = ⟨23, 10⟩ := rfl
    have hrP : Data.Finite12To14.Floor12.initChainB0.rPos = ⟨23, 10⟩ := rfl
    have hK : Data.Finite12To14.Floor12.initChainB0.K = ⟨0, 1⟩ := rfl
    have hcapF : Data.Finite12To14.Floor12.initChainB0.cap = ⟨1047, 2500⟩ := rfl
    have hrl : Data.Finite12To14.Floor12.initChainB0.root.rl = ⟨1, 1⟩ := rfl
    have hru : Data.Finite12To14.Floor12.initChainB0.root.ru = ⟨11, 10⟩ := rfl
    have hsupp : ∀ᵐ x ∂(P : Measure ℝ),
        x ∈ Icc (-Data.Finite12To14.Floor12.initChainB0.rNeg.toReal)
          Data.Finite12To14.Floor12.initChainB0.rPos.toReal := by
      rw [hrN, hrP]
      filter_upwards [hae_icc23] with x hx
      exact ⟨by norm_num [URat.toReal]; linarith [hx.1], by norm_num [URat.toReal]; linarith [hx.2]⟩
    exact FiniteAcq.checkSharpPanelCoverDischarged15To19_sound
      Data.Finite12To14.Floor12.initChainB0_ok Data.Finite12To14.Floor12.initExtraB0_ok
      Data.Finite12To14.N12.dischargedB0_ok hP
      (by decide) (le_refl 12) (le_refl 12)
      Data.Finite12To14.Floor12.suppTbl_ok Data.Finite12To14.Floor12.scale_ok
      hpred' hatt hfail.le hc_ray hq_zero
      (by rw [hK]; simp [URat.toReal]; exact hfail.le)
      (by rw [hK]; simp [URat.toReal]; exact hfail.le)
      (by rwa [hcapF])
      hhc_B0
      ⟨by rw [hrl]; norm_num [URat.toReal]; exact hP.one_le_thirdAbsoluteMoment,
       by rw [hru]; norm_num [URat.toReal]; exact hB0⟩
      hsupp ⟨by push_cast; exact hp_lo.le, by push_cast; exact hp_hi.le⟩
      Data.Finite12To14.N12.specsB0_lt_esseen
  · -- Branch `BN = [11 / 10, 23 / 20]`: radius `R = 12 / 5` + sign-mass `(34 / 100, 66 / 100)`.
    obtain ⟨_, _, hp_lo, hp_hi⟩ := n12_to_14_sign_mass_excludes_P32_P33_on_BN hP hρ_lt.le
    rw [← probMeasure_coe_eq_measureReal] at hp_lo hp_hi
    have hhc_BN := hcCapSound_BN_12_to_14 hP (le_refl 12) (by omega) hae_abs24 ⟨hBN, hρ_lt.le⟩
    have hc_cap_BN : optimalConstant 12 ≤ (⟨519, 1250⟩ : URat).toReal := by
      have hlt := attainer_optimalConstant_lt_519_div_1250_on_BN hP (le_refl 12) (by omega)
        hatt hae_abs24 ⟨hBN, hρ_lt.le⟩
      norm_num [URat.toReal]
      exact hlt.le
    have hrN : Data.Finite12To14.Floor12.initChainBN.rNeg = ⟨12, 5⟩ := rfl
    have hrP : Data.Finite12To14.Floor12.initChainBN.rPos = ⟨12, 5⟩ := rfl
    have hK : Data.Finite12To14.Floor12.initChainBN.K = ⟨0, 1⟩ := rfl
    have hcapF : Data.Finite12To14.Floor12.initChainBN.cap = ⟨519, 1250⟩ := rfl
    have hrl : Data.Finite12To14.Floor12.initChainBN.root.rl = ⟨11, 10⟩ := rfl
    have hru : Data.Finite12To14.Floor12.initChainBN.root.ru = ⟨23, 20⟩ := rfl
    have hsupp : ∀ᵐ x ∂(P : Measure ℝ),
        x ∈ Icc (-Data.Finite12To14.Floor12.initChainBN.rNeg.toReal)
          Data.Finite12To14.Floor12.initChainBN.rPos.toReal := by
      rw [hrN, hrP]
      filter_upwards [hae_icc24] with x hx
      exact ⟨by norm_num [URat.toReal]; linarith [hx.1], by norm_num [URat.toReal]; linarith [hx.2]⟩
    exact FiniteAcq.checkSharpPanelCoverDischarged15To19_sound
      Data.Finite12To14.Floor12.initChainBN_ok Data.Finite12To14.Floor12.initExtraBN_ok
      Data.Finite12To14.N12.dischargedBN_ok hP
      (by decide) (le_refl 12) (le_refl 12)
      Data.Finite12To14.Floor12.suppTbl_ok Data.Finite12To14.Floor12.scale_ok
      hpred' hatt hfail.le hc_ray hq_zero
      (by rw [hK]; simp [URat.toReal]; exact hfail.le)
      (by rw [hK]; simp [URat.toReal]; exact hfail.le)
      (by rwa [hcapF])
      hhc_BN
      ⟨by rw [hrl]; norm_num [URat.toReal]; exact hBN,
       by rw [hru]; norm_num [URat.toReal]; exact hρ_lt.le⟩
      hsupp ⟨by push_cast; exact hp_lo.le, by push_cast; exact hp_hi.le⟩
      Data.Finite12To14.N12.specsBN_lt_esseen

end BerryEsseen
