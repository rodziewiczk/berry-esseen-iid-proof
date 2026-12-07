module

public import BerryEsseen.Probability.Finite12To14Entry
public import BerryEsseen.Certificates.Data.Finite12To14.N14.AllJobs

/-!
# Sharp Upper Bound Step at `n = 14`

Establishes `optimalConstant_14_le_of_pred` (`optimalConstant 13 ≤ esseenConstant →
optimalConstant 14 ≤ esseenConstant`) over all standardized Borel probability laws
(`StandardizedLaw P`), retaining closed CDF events, arbitrary atoms at `0` and `H`, both threshold
signs, shared closed endpoints, and identical `(P, H, 14)` across acquisition and comparison:

1. **Exploiting the explicit predecessor hypothesis `optimalConstant 13 ≤ esseenConstant`**:
   - Under `optimalConstant 13 ≤ esseenConstant < optimalConstant 14`,
     `finite12_to_14_attainer_rho_supp_and_prob` (`n10_to_14_thirdAbsoluteMoment_lt_23_div_20`,
     `j:finite:region-table` row `10--14`) supplies both `thirdAbsoluteMoment P < 23 / 20` and
     `∀ y ∈ (P : Measure ℝ).support, |y| < 12 / 5` (`∀ᵐ x ∂P, |x| ≤ 12 / 5`) before any
     support-dependent HIGH or own-score Fourier estimate is invoked;
   - On `B0 = [1, 11 / 10]`, `finite12_to_14_attainer_supp_on_B0`
     (`support_abs_lt_six_to_fourteen_le_11_10`) supplies the stronger support radius
     `∀ y ∈ (P : Measure ℝ).support, |y| < 23 / 10` (`∀ᵐ x ∂P, |x| ≤ 23 / 10`);
   - Furthermore, `(14 : ℝ) * max 0 (esseenConstant - optimalConstant 14) = 0`, giving zero
     contact loss (`q = ⟨0, 1⟩`) at the contrary witness.
2. **Representative panel bridge (`P_37 = [37 / 100, 38 / 100]` on `B0`)**:
   - `n14_B0_panel37_attainer_satisfies_count_hyp` proves that any attaining standardized law
     `(P, H)` at `n = 14` on `B0` with `(P (Ioi 0) : ℝ) ∈ [37 / 100, 38 / 100]` under
     `optimalConstant 13 ≤ esseenConstant < optimalConstant 14` satisfies
     `FiniteCountHyp Data.Finite12To14.N14.spec_b0_p37 P H`, which paired with
     `Data.Finite12To14.N14.b0_p37_lt_esseen` yields the `< esseenConstant` contradiction.
3. **Full `B0 = [1, 11 / 10]` and `BN = [11 / 10, 23 / 20]` covers**:
   - `B0`: sign-mass excludes `P_0 .. P_36` and `P_63 .. P_99`; certified `R = 23 / 10` HIGH cap
     (`69 / 200`) and own-score ceiling (`1047 / 2500`), `Floor14` initialization + panel
     contraction across `[37 / 100, 63 / 100]` (`15` count jobs `37..51` + `11` conservation/resource
     exclusions `52..62`, including published count panels `52..56`).
   - `BN`: sign-mass excludes `P_0 .. P_33` (including published count panel `33`) and
     `P_66 .. P_99`; certified `R = 12 / 5` HIGH cap (`93 / 250`) and own-score ceiling
     (`519 / 1250`), `Floor14` initialization + panel contraction across `[34 / 100, 66 / 100]`
     (`11` count jobs `34..44` + `21` resource exclusions `45..65`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-- Representative-panel bridge at `n = 14` (`B0`, `P_37 = [37 / 100, 38 / 100]`): under
`optimalConstant 13 ≤ esseenConstant < optimalConstant 14`, any attaining standardized law `(P, H)`
on `B0` with `(P (Ioi 0) : ℝ) ∈ [37 / 100, 38 / 100]` satisfies all hypotheses of the compact count
contract `Data.Finite12To14.N14.spec_b0_p37` (and hence has score `< esseenConstant` by
`Data.Finite12To14.N14.b0_p37_lt_esseen`). -/
theorem n14_B0_panel37_attainer_satisfies_count_hyp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hpred : optimalConstant 13 ≤ esseenConstant)
    (hfail : esseenConstant < optimalConstant 14)
    {H : ℝ}
    (hatt : Real.sqrt (14 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 14 H - gaussianCDF (H / Real.sqrt (14 : ℝ))) = optimalConstant 14)
    (hB0 : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ))
    (hp37 : (P (Ioi 0) : ℝ) ∈ Icc (37 / 100 : ℝ) (38 / 100)) :
    FiniteCountHyp Data.Finite12To14.N14.spec_b0_p37 P H := by
  by_contra hnot
  have hpred' : optimalConstant (14 - 1) ≤ esseenConstant := (show 14 - 1 = 13 from rfl) ▸ hpred
  obtain ⟨_, hae_abs23, hae_icc23⟩ :=
    finite12_to_14_attainer_supp_on_B0 hP (by omega) (le_refl 14) hpred' hfail hatt hB0
  have hc_ray : (⟨819, 2000⟩ : URat).toReal ≤ optimalConstant 14 := by
    norm_num [URat.toReal]
    linarith only [esseenConstant_gt_409732183701_div_1000000000000, hfail]
  have hq_zero : ((14 : ℕ) : ℝ) * max 0 (esseenConstant - optimalConstant 14) ≤
      (⟨0, 1⟩ : URat).toReal := by
    rw [max_eq_left (by linarith only [hfail] : esseenConstant - optimalConstant 14 ≤ 0), mul_zero]
    norm_num [URat.toReal]
  have hhc_B0 := hcCapSound_B0_12_to_14 hP (by omega) (le_refl 14) hae_abs23 hB0
  have hc_cap_B0 : optimalConstant 14 ≤ (⟨1047, 2500⟩ : URat).toReal := by
    have hlt := attainer_optimalConstant_lt_1047_div_2500_on_B0 hP (by omega) (le_refl 14)
      hatt hae_abs23 hB0
    norm_num [URat.toReal]
    exact hlt.le
  have hrN : Data.Finite12To14.Floor14.initChainB0.rNeg = ⟨23, 10⟩ := rfl
  have hrP : Data.Finite12To14.Floor14.initChainB0.rPos = ⟨23, 10⟩ := rfl
  have hK : Data.Finite12To14.Floor14.initChainB0.K = ⟨0, 1⟩ := rfl
  have hcapF : Data.Finite12To14.Floor14.initChainB0.cap = ⟨1047, 2500⟩ := rfl
  have hrl : Data.Finite12To14.Floor14.initChainB0.root.rl = ⟨1, 1⟩ := rfl
  have hru : Data.Finite12To14.Floor14.initChainB0.root.ru = ⟨11, 10⟩ := rfl
  have hsupp : ∀ᵐ x ∂(P : Measure ℝ),
      x ∈ Icc (-Data.Finite12To14.Floor14.initChainB0.rNeg.toReal)
        Data.Finite12To14.Floor14.initChainB0.rPos.toReal := by
    rw [hrN, hrP]
    filter_upwards [hae_icc23] with x hx
    exact ⟨by norm_num [URat.toReal]; linarith [hx.1], by norm_num [URat.toReal]; linarith [hx.2]⟩
  exact FiniteAcq.checkSharpPanelCoverDischarged15To19_sound
    Data.Finite12To14.Floor14.initChainB0_ok Data.Finite12To14.Floor14.initExtraB0_ok
    Data.Finite12To14.N14.dischargedB0_p37_single_ok hP
    (by decide) (le_refl 14) (le_refl 14)
    Data.Finite12To14.Floor14.suppTbl_ok Data.Finite12To14.Floor14.scale_ok
    hpred' hatt hfail.le hc_ray hq_zero
    (by rw [hK]; simp [URat.toReal]; exact hfail.le)
    (by rw [hK]; simp [URat.toReal]; exact hfail.le)
    (by rwa [hcapF])
    hhc_B0
    ⟨by rw [hrl]; norm_num [URat.toReal]; exact hP.one_le_thirdAbsoluteMoment,
     by rw [hru]; norm_num [URat.toReal]; exact hB0⟩
    hsupp ⟨by push_cast; exact hp37.1, by push_cast; exact hp37.2⟩
    (fun sp hmem hhyp => False.elim (hnot ((List.mem_singleton.mp hmem) ▸ hhyp)))

/-- Immediate-predecessor sharp upper bound step at `n = 14`. -/
theorem optimalConstant_14_le_of_pred (hpred : optimalConstant 13 ≤ esseenConstant) :
    optimalConstant 14 ≤ esseenConstant := by
  by_contra! hfail
  have hpred' : optimalConstant (14 - 1) ≤ esseenConstant := (show 14 - 1 = 13 from rfl) ▸ hpred
  obtain ⟨P, hP, H, hatt⟩ := exists_rawRatio_eq_optimalConstant 14 (by omega)
  -- Step 1: Establish `thirdAbsoluteMoment P < 23 / 20` and `|y| < 12 / 5` on `supp P` before any
  -- support-dependent HIGH or own-score Fourier estimate is invoked.
  obtain ⟨hρ_lt, hsupp_R24, hae_abs24, hae_icc24, _⟩ :=
    finite12_to_14_attainer_rho_supp_and_prob hP (by omega) (le_refl 14) hpred' hfail hatt
  have _ : (∀ y ∈ (P : Measure ℝ).support, |y| < (12 / 5 : ℝ)) ∧
      (∀ᵐ x ∂(P : Measure ℝ), x ∈ Icc (-12 / 5 : ℝ) (12 / 5)) := ⟨hsupp_R24, hae_icc24⟩
  have hc_ray : (⟨819, 2000⟩ : URat).toReal ≤ optimalConstant 14 := by
    norm_num [URat.toReal]
    linarith only [esseenConstant_gt_409732183701_div_1000000000000, hfail]
  have hq_zero : ((14 : ℕ) : ℝ) * max 0 (esseenConstant - optimalConstant 14) ≤
      (⟨0, 1⟩ : URat).toReal := by
    rw [max_eq_left (by linarith only [hfail] : esseenConstant - optimalConstant 14 ≤ 0), mul_zero]
    norm_num [URat.toReal]
  rcases le_total (thirdAbsoluteMoment P) (11 / 10 : ℝ) with hB0 | hBN
  · -- Branch `B0 = [1, 11 / 10]`: stronger radius `R = 23 / 10` + sign-mass `(37 / 100, 63 / 100)`.
    obtain ⟨_, hae_abs23, hae_icc23⟩ :=
      finite12_to_14_attainer_supp_on_B0 hP (by omega) (le_refl 14) hpred' hfail hatt hB0
    obtain ⟨_, hp_lo, hp_hi⟩ := n12_to_14_sign_mass_excludes_P36_on_B0 hP hB0
    rw [← probMeasure_coe_eq_measureReal] at hp_lo hp_hi
    have hhc_B0 := hcCapSound_B0_12_to_14 hP (by omega) (le_refl 14) hae_abs23 hB0
    have hc_cap_B0 : optimalConstant 14 ≤ (⟨1047, 2500⟩ : URat).toReal := by
      have hlt := attainer_optimalConstant_lt_1047_div_2500_on_B0 hP (by omega) (le_refl 14)
        hatt hae_abs23 hB0
      norm_num [URat.toReal]
      exact hlt.le
    have hrN : Data.Finite12To14.Floor14.initChainB0.rNeg = ⟨23, 10⟩ := rfl
    have hrP : Data.Finite12To14.Floor14.initChainB0.rPos = ⟨23, 10⟩ := rfl
    have hK : Data.Finite12To14.Floor14.initChainB0.K = ⟨0, 1⟩ := rfl
    have hcapF : Data.Finite12To14.Floor14.initChainB0.cap = ⟨1047, 2500⟩ := rfl
    have hrl : Data.Finite12To14.Floor14.initChainB0.root.rl = ⟨1, 1⟩ := rfl
    have hru : Data.Finite12To14.Floor14.initChainB0.root.ru = ⟨11, 10⟩ := rfl
    have hsupp : ∀ᵐ x ∂(P : Measure ℝ),
        x ∈ Icc (-Data.Finite12To14.Floor14.initChainB0.rNeg.toReal)
          Data.Finite12To14.Floor14.initChainB0.rPos.toReal := by
      rw [hrN, hrP]
      filter_upwards [hae_icc23] with x hx
      exact ⟨by norm_num [URat.toReal]; linarith [hx.1], by norm_num [URat.toReal]; linarith [hx.2]⟩
    exact FiniteAcq.checkSharpPanelCoverDischarged15To19_sound
      Data.Finite12To14.Floor14.initChainB0_ok Data.Finite12To14.Floor14.initExtraB0_ok
      Data.Finite12To14.N14.dischargedB0_ok hP
      (by decide) (le_refl 14) (le_refl 14)
      Data.Finite12To14.Floor14.suppTbl_ok Data.Finite12To14.Floor14.scale_ok
      hpred' hatt hfail.le hc_ray hq_zero
      (by rw [hK]; simp [URat.toReal]; exact hfail.le)
      (by rw [hK]; simp [URat.toReal]; exact hfail.le)
      (by rwa [hcapF])
      hhc_B0
      ⟨by rw [hrl]; norm_num [URat.toReal]; exact hP.one_le_thirdAbsoluteMoment,
       by rw [hru]; norm_num [URat.toReal]; exact hB0⟩
      hsupp ⟨by push_cast; exact hp_lo.le, by push_cast; exact hp_hi.le⟩
      Data.Finite12To14.N14.specsB0_lt_esseen
  · -- Branch `BN = [11 / 10, 23 / 20]`: radius `R = 12 / 5` + sign-mass `(34 / 100, 66 / 100)`.
    obtain ⟨_, _, hp_lo, hp_hi⟩ := n12_to_14_sign_mass_excludes_P32_P33_on_BN hP hρ_lt.le
    rw [← probMeasure_coe_eq_measureReal] at hp_lo hp_hi
    have hhc_BN := hcCapSound_BN_12_to_14 hP (by omega) (le_refl 14) hae_abs24 ⟨hBN, hρ_lt.le⟩
    have hc_cap_BN : optimalConstant 14 ≤ (⟨519, 1250⟩ : URat).toReal := by
      have hlt := attainer_optimalConstant_lt_519_div_1250_on_BN hP (by omega) (le_refl 14)
        hatt hae_abs24 ⟨hBN, hρ_lt.le⟩
      norm_num [URat.toReal]
      exact hlt.le
    have hrN : Data.Finite12To14.Floor14.initChainBN.rNeg = ⟨12, 5⟩ := rfl
    have hrP : Data.Finite12To14.Floor14.initChainBN.rPos = ⟨12, 5⟩ := rfl
    have hK : Data.Finite12To14.Floor14.initChainBN.K = ⟨0, 1⟩ := rfl
    have hcapF : Data.Finite12To14.Floor14.initChainBN.cap = ⟨519, 1250⟩ := rfl
    have hrl : Data.Finite12To14.Floor14.initChainBN.root.rl = ⟨11, 10⟩ := rfl
    have hru : Data.Finite12To14.Floor14.initChainBN.root.ru = ⟨23, 20⟩ := rfl
    have hsupp : ∀ᵐ x ∂(P : Measure ℝ),
        x ∈ Icc (-Data.Finite12To14.Floor14.initChainBN.rNeg.toReal)
          Data.Finite12To14.Floor14.initChainBN.rPos.toReal := by
      rw [hrN, hrP]
      filter_upwards [hae_icc24] with x hx
      exact ⟨by norm_num [URat.toReal]; linarith [hx.1], by norm_num [URat.toReal]; linarith [hx.2]⟩
    exact FiniteAcq.checkSharpPanelCoverDischarged15To19_sound
      Data.Finite12To14.Floor14.initChainBN_ok Data.Finite12To14.Floor14.initExtraBN_ok
      Data.Finite12To14.N14.dischargedBN_ok hP
      (by decide) (le_refl 14) (le_refl 14)
      Data.Finite12To14.Floor14.suppTbl_ok Data.Finite12To14.Floor14.scale_ok
      hpred' hatt hfail.le hc_ray hq_zero
      (by rw [hK]; simp [URat.toReal]; exact hfail.le)
      (by rw [hK]; simp [URat.toReal]; exact hfail.le)
      (by rwa [hcapF])
      hhc_BN
      ⟨by rw [hrl]; norm_num [URat.toReal]; exact hBN,
       by rw [hru]; norm_num [URat.toReal]; exact hρ_lt.le⟩
      hsupp ⟨by push_cast; exact hp_lo.le, by push_cast; exact hp_hi.le⟩
      Data.Finite12To14.N14.specsBN_lt_esseen

end BerryEsseen

end
