module

public import BerryEsseen.Probability.FiveComplete
public import BerryEsseen.Probability.SixLocalization
public import BerryEsseen.Certificates.Data.FiveToNine.N6.N6PanelsChain
public import BerryEsseen.Certificates.Data.FiveToNine.N7.N7PanelsChain
public import BerryEsseen.Certificates.Data.FiveToNine.N8.N8PanelsChain
public import BerryEsseen.Certificates.Data.FiveToNine.N9.N9PanelsChain

/-!
# Complete Unconditional Sharp Berry–Esseen Bounds Across `n = 6, 7, 8, 9` (`j:finite:numerical539`)

Proves sequentially for `n = 6, 7, 8, 9`:
- `optimalConstant_{six,seven,eight,nine}_lt_4097_div_10000`,
- `optimalConstant_{six,seven,eight,nine}_lt_esseenConstant`,
- `optimalConstant_{six,seven,eight,nine}_le_esseenConstant`,
- `fixedIndexUpperBound_{six,seven,eight,nine}_esseenConstant`, and
- `starting_cases_n1_to_9` (unconditional sharp bounds across all `1 ≤ n ≤ 9`),

over all standardized laws `P` (retaining closed CDF events `{S_n ≤ H}` and arbitrary zero atoms
`P {0} ≥ 0`), with zero `sorry`, zero custom axioms, zero `native_decide`, and zero `ofReduceBool`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

private theorem root_box_237_200 {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ_lt : thirdAbsoluteMoment P < (237 / 200 : ℝ)) :
    (P (Ioi (0 : ℝ)) : ℝ) ∈ Icc (⟨90088, 280845⟩ : URat).toReal (⟨190757, 280845⟩ : URat).toReal ∧
      (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) ∈ Icc (0 : ℝ) (1 / 2) ∧
      (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) ∈ Icc (0 : ℝ) (1 / 2) := by
  obtain ⟨hp_root, hs0_root, hs1_root⟩ :=
    hP.signMass_and_noiseVariance_root_bounds (r_cap := 237 / 200) (by norm_num) hρ_lt.le (by norm_num)
  refine ⟨?_, hs0_root, hs1_root⟩
  norm_num [URat.toReal] at hp_root ⊢
  exact hp_root

/-! ## 1. `n = 6` (`optimalConstant 6 < 4097 / 10000 < esseenConstant`) -/

/-- **Unconditional strict `n = 6` supremum bound (`Proposition j:finite:numerical539`, `n = 6`):**
`C_6 = optimalConstant 6 < 4097 / 10000`. -/
theorem optimalConstant_six_lt_4097_div_10000 :
    optimalConstant 6 < (4097 / 10000 : ℝ) := by
  by_contra hnot_lt
  have hge : (4097 / 10000 : ℝ) ≤ optimalConstant 6 := le_of_not_gt hnot_lt
  obtain ⟨P, hP, _hs, H, hmax, _⟩ := exists_compact_attaining_contact 6 (by decide)
  obtain ⟨hρ_lt, hc_hi, hs1, hs2, hs3⟩ :=
    n6_optimizer_localization_of_pred_esseen hP optimalConstant_five_le_esseenConstant hge hmax
  have hc : optimalConstant 6 ∈ Icc (4097 / 10000 : ℝ) (501 / 1000) := ⟨hge, hc_hi⟩
  have hsupp_step : StepSupportAtN P 6 := by
    unfold StepSupportAtN; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact ⟨hs1, hs2, hs3⟩
  have hrcap_top : (⟨237, 200⟩ : URat).toReal ≤ if 6 = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ) := by
    norm_num [URat.toReal]
  have hρ_le : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by
    norm_num [URat.toReal]; exact hρ_lt.le
  have hrmin_ok : ∀ rmU : URat, (none : Option URat) = some rmU → rmU.toReal < thirdAbsoluteMoment P := by
    intro _ h; cases h
  have hno_corner : 6 = 5 → ¬ ((477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧ (17 / 50 : ℝ) ≤ signedSecondMoment P) := by
    intro h; omega
  obtain ⟨hp_u, hs0_root, hs1_root⟩ := root_box_237_200 hP hρ_lt
  obtain ⟨b, hb_mem, hp_b, hs0_b, hs1_b⟩ :=
    checkPanelBoxesCover5To9_sound (by decide) hp_u hs0_root hs1_root n6PanelBoxes_cover_ok
  simp only [n6PanelBoxes, List.mem_cons, List.not_mem_nil, or_false] at hb_mem
  rcases hb_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel00_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel01_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel02_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel03_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel04_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel05_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel06_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel07_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel08_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel09_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel10_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel11_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel12_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel13_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel14_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n6Panel15_ok

theorem optimalConstant_six_le_4097_div_10000 :
    optimalConstant 6 ≤ (4097 / 10000 : ℝ) :=
  optimalConstant_six_lt_4097_div_10000.le

theorem optimalConstant_six_lt_esseenConstant :
    optimalConstant 6 < esseenConstant :=
  optimalConstant_six_lt_4097_div_10000.trans certConstCE_lower

theorem optimalConstant_six_le_esseenConstant :
    optimalConstant 6 ≤ esseenConstant :=
  optimalConstant_six_lt_esseenConstant.le

theorem fixedIndexUpperBound_six_esseenConstant :
    FixedIndexUpperBound 6 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 6 (by decide) esseenConstant).mpr
    optimalConstant_six_le_esseenConstant

/-! ## 2. `n = 7` (`optimalConstant 7 < 4097 / 10000 < esseenConstant`) -/

/-- **Unconditional strict `n = 7` supremum bound (`Proposition j:finite:numerical539`, `n = 7`):**
`C_7 = optimalConstant 7 < 4097 / 10000`. -/
theorem optimalConstant_seven_lt_4097_div_10000 :
    optimalConstant 7 < (4097 / 10000 : ℝ) := by
  by_contra hnot_lt
  have hge : (4097 / 10000 : ℝ) ≤ optimalConstant 7 := le_of_not_gt hnot_lt
  obtain ⟨P, hP, _hs, H, hmax, _⟩ := exists_compact_attaining_contact 7 (by decide)
  obtain ⟨hρ_lt, hc_hi, hs1, hs2, hs3⟩ :=
    n6_to_9_optimizer_localization_of_ge_4097 (n := 7) hP (by decide) (by decide)
      optimalConstant_six_le_4097_div_10000 hge hmax
  have hc : optimalConstant 7 ∈ Icc (4097 / 10000 : ℝ) (501 / 1000) := ⟨hge, hc_hi⟩
  have hsupp_step : StepSupportAtN P 7 := by
    unfold StepSupportAtN; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact ⟨hs1, hs2, hs3⟩
  have hrcap_top : (⟨237, 200⟩ : URat).toReal ≤ if 7 = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ) := by
    norm_num [URat.toReal]
  have hρ_le : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by
    norm_num [URat.toReal]; exact hρ_lt.le
  have hrmin_ok : ∀ rmU : URat, (none : Option URat) = some rmU → rmU.toReal < thirdAbsoluteMoment P := by
    intro _ h; cases h
  have hno_corner : 7 = 5 → ¬ ((477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧ (17 / 50 : ℝ) ≤ signedSecondMoment P) := by
    intro h; omega
  obtain ⟨hp_u, hs0_root, hs1_root⟩ := root_box_237_200 hP hρ_lt
  obtain ⟨b, hb_mem, hp_b, hs0_b, hs1_b⟩ :=
    checkPanelBoxesCover5To9_sound (by decide) hp_u hs0_root hs1_root n7PanelBoxes_cover_ok
  simp only [n7PanelBoxes, List.mem_cons, List.not_mem_nil, or_false] at hb_mem
  rcases hb_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel00_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel01_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel02_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel03_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel04_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel05_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel06_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel07_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel08_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel09_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel10_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel11_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel12_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel13_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel14_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n7Panel15_ok

theorem optimalConstant_seven_le_4097_div_10000 :
    optimalConstant 7 ≤ (4097 / 10000 : ℝ) :=
  optimalConstant_seven_lt_4097_div_10000.le

theorem optimalConstant_seven_lt_esseenConstant :
    optimalConstant 7 < esseenConstant :=
  optimalConstant_seven_lt_4097_div_10000.trans certConstCE_lower

theorem optimalConstant_seven_le_esseenConstant :
    optimalConstant 7 ≤ esseenConstant :=
  optimalConstant_seven_lt_esseenConstant.le

theorem fixedIndexUpperBound_seven_esseenConstant :
    FixedIndexUpperBound 7 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 7 (by decide) esseenConstant).mpr
    optimalConstant_seven_le_esseenConstant

/-! ## 3. `n = 8` (`optimalConstant 8 < 4097 / 10000 < esseenConstant`) -/

/-- **Unconditional strict `n = 8` supremum bound (`Proposition j:finite:numerical539`, `n = 8`):**
`C_8 = optimalConstant 8 < 4097 / 10000`. -/
theorem optimalConstant_eight_lt_4097_div_10000 :
    optimalConstant 8 < (4097 / 10000 : ℝ) := by
  by_contra hnot_lt
  have hge : (4097 / 10000 : ℝ) ≤ optimalConstant 8 := le_of_not_gt hnot_lt
  obtain ⟨P, hP, _hs, H, hmax, _⟩ := exists_compact_attaining_contact 8 (by decide)
  obtain ⟨hρ_lt, hc_hi, hs1, hs2, hs3⟩ :=
    n6_to_9_optimizer_localization_of_ge_4097 (n := 8) hP (by decide) (by decide)
      optimalConstant_seven_le_4097_div_10000 hge hmax
  have hc : optimalConstant 8 ∈ Icc (4097 / 10000 : ℝ) (501 / 1000) := ⟨hge, hc_hi⟩
  have hsupp_step : StepSupportAtN P 8 := by
    unfold StepSupportAtN; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact ⟨hs1, hs2, hs3⟩
  have hrcap_top : (⟨237, 200⟩ : URat).toReal ≤ if 8 = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ) := by
    norm_num [URat.toReal]
  have hρ_le : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by
    norm_num [URat.toReal]; exact hρ_lt.le
  have hrmin_ok : ∀ rmU : URat, (none : Option URat) = some rmU → rmU.toReal < thirdAbsoluteMoment P := by
    intro _ h; cases h
  have hno_corner : 8 = 5 → ¬ ((477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧ (17 / 50 : ℝ) ≤ signedSecondMoment P) := by
    intro h; omega
  obtain ⟨hp_u, hs0_root, hs1_root⟩ := root_box_237_200 hP hρ_lt
  obtain ⟨b, hb_mem, hp_b, hs0_b, hs1_b⟩ :=
    checkPanelBoxesCover5To9_sound (by decide) hp_u hs0_root hs1_root n8PanelBoxes_cover_ok
  simp only [n8PanelBoxes, List.mem_cons, List.not_mem_nil, or_false] at hb_mem
  rcases hb_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel00_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel01_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel02_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel03_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel04_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel05_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel06_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel07_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel08_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel09_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel10_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel11_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel12_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel13_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel14_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n8Panel15_ok

theorem optimalConstant_eight_le_4097_div_10000 :
    optimalConstant 8 ≤ (4097 / 10000 : ℝ) :=
  optimalConstant_eight_lt_4097_div_10000.le

theorem optimalConstant_eight_lt_esseenConstant :
    optimalConstant 8 < esseenConstant :=
  optimalConstant_eight_lt_4097_div_10000.trans certConstCE_lower

theorem optimalConstant_eight_le_esseenConstant :
    optimalConstant 8 ≤ esseenConstant :=
  optimalConstant_eight_lt_esseenConstant.le

theorem fixedIndexUpperBound_eight_esseenConstant :
    FixedIndexUpperBound 8 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 8 (by decide) esseenConstant).mpr
    optimalConstant_eight_le_esseenConstant

/-! ## 4. `n = 9` (`optimalConstant 9 < 4097 / 10000 < esseenConstant`) -/

/-- **Unconditional strict `n = 9` supremum bound (`Proposition j:finite:numerical539`, `n = 9`):**
`C_9 = optimalConstant 9 < 4097 / 10000`. -/
theorem optimalConstant_nine_lt_4097_div_10000 :
    optimalConstant 9 < (4097 / 10000 : ℝ) := by
  by_contra hnot_lt
  have hge : (4097 / 10000 : ℝ) ≤ optimalConstant 9 := le_of_not_gt hnot_lt
  obtain ⟨P, hP, _hs, H, hmax, _⟩ := exists_compact_attaining_contact 9 (by decide)
  obtain ⟨hρ_lt, hc_hi, hs1, hs2, hs3⟩ :=
    n6_to_9_optimizer_localization_of_ge_4097 (n := 9) hP (by decide) (by decide)
      optimalConstant_eight_le_4097_div_10000 hge hmax
  have hc : optimalConstant 9 ∈ Icc (4097 / 10000 : ℝ) (501 / 1000) := ⟨hge, hc_hi⟩
  have hsupp_step : StepSupportAtN P 9 := by
    unfold StepSupportAtN; simp only [Nat.reduceEqDiff, ↓reduceIte]; exact ⟨hs1, hs2, hs3⟩
  have hrcap_top : (⟨237, 200⟩ : URat).toReal ≤ if 9 = 5 then (6 / 5 : ℝ) else (237 / 200 : ℝ) := by
    norm_num [URat.toReal]
  have hρ_le : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by
    norm_num [URat.toReal]; exact hρ_lt.le
  have hrmin_ok : ∀ rmU : URat, (none : Option URat) = some rmU → rmU.toReal < thirdAbsoluteMoment P := by
    intro _ h; cases h
  have hno_corner : 9 = 5 → ¬ ((477 / 400 : ℝ) ≤ thirdAbsoluteMoment P ∧ (17 / 50 : ℝ) ≤ signedSecondMoment P) := by
    intro h; omega
  obtain ⟨hp_u, hs0_root, hs1_root⟩ := root_box_237_200 hP hρ_lt
  obtain ⟨b, hb_mem, hp_b, hs0_b, hs1_b⟩ :=
    checkPanelBoxesCover5To9_sound (by decide) hp_u hs0_root hs1_root n9PanelBoxes_cover_ok
  simp only [n9PanelBoxes, List.mem_cons, List.not_mem_nil, or_false] at hb_mem
  rcases hb_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel00_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel01_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel02_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel03_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel04_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel05_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel06_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel07_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel08_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel09_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel10_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel11_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel12_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel13_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel14_ok
  · exact checkCellTree5To9_sound hP (by decide) (by decide) hmax hc hsupp_step hrcap_top hρ_le hrmin_ok hno_corner hp_b hs0_b hs1_b n9Panel15_ok

theorem optimalConstant_nine_le_4097_div_10000 :
    optimalConstant 9 ≤ (4097 / 10000 : ℝ) :=
  optimalConstant_nine_lt_4097_div_10000.le

theorem optimalConstant_nine_lt_esseenConstant :
    optimalConstant 9 < esseenConstant :=
  optimalConstant_nine_lt_4097_div_10000.trans certConstCE_lower

theorem optimalConstant_nine_le_esseenConstant :
    optimalConstant 9 ≤ esseenConstant :=
  optimalConstant_nine_lt_esseenConstant.le

theorem fixedIndexUpperBound_nine_esseenConstant :
    FixedIndexUpperBound 9 esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le 9 (by decide) esseenConstant).mpr
    optimalConstant_nine_le_esseenConstant

/-! ## 5. Combined Unconditional Starting Cases `1 ≤ n ≤ 9` -/

/-- **Unconditional sharp Berry–Esseen bounds across `1 ≤ n ≤ 9`
(`Theorem j:finite:n123` + `Proposition j:finite:n4numerical` + `Proposition j:finite:numerical539`):**
every index `n ∈ {1, ..., 9}` satisfies `optimalConstant n ≤ esseenConstant` and
`FixedIndexUpperBound n esseenConstant`. -/
theorem starting_cases_n1_to_9 :
    optimalConstant 1 ≤ (2 / 5 : ℝ) ∧
    optimalConstant 2 ≤ finiteConstK2 ∧
    optimalConstant 3 ≤ finiteConstK3 ∧
    optimalConstant 4 < (4097 / 10000 : ℝ) ∧
    optimalConstant 5 ≤ esseenConstant ∧
    optimalConstant 6 < (4097 / 10000 : ℝ) ∧
    optimalConstant 7 < (4097 / 10000 : ℝ) ∧
    optimalConstant 8 < (4097 / 10000 : ℝ) ∧
    optimalConstant 9 < (4097 / 10000 : ℝ) ∧
    (∀ n ∈ Set.Icc 1 9, optimalConstant n ≤ esseenConstant) ∧
    (∀ n ∈ Set.Icc 1 9, FixedIndexUpperBound n esseenConstant) := by
  refine ⟨optimalConstant_one_le_two_fifths,
    optimalConstant_two_le_finiteConstK2,
    optimalConstant_three_le_finiteConstK3,
    optimalConstant_four_lt_4097_div_10000,
    optimalConstant_five_le_esseenConstant,
    optimalConstant_six_lt_4097_div_10000,
    optimalConstant_seven_lt_4097_div_10000,
    optimalConstant_eight_lt_4097_div_10000,
    optimalConstant_nine_lt_4097_div_10000, ?_, ?_⟩
  · rintro n ⟨hn1, hn9⟩
    have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact optimalConstant_one_lt_esseenConstant.le
    · exact optimalConstant_two_lt_esseenConstant.le
    · exact optimalConstant_three_lt_esseenConstant.le
    · exact optimalConstant_four_lt_esseenConstant.le
    · exact optimalConstant_five_le_esseenConstant
    · exact optimalConstant_six_le_esseenConstant
    · exact optimalConstant_seven_le_esseenConstant
    · exact optimalConstant_eight_le_esseenConstant
    · exact optimalConstant_nine_le_esseenConstant
  · rintro n ⟨hn1, hn9⟩
    have hc : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fixedIndexUpperBound_one_esseenConstant
    · exact fixedIndexUpperBound_two_esseenConstant
    · exact fixedIndexUpperBound_three_esseenConstant
    · exact fixedIndexUpperBound_four_esseenConstant
    · exact fixedIndexUpperBound_five_esseenConstant
    · exact fixedIndexUpperBound_six_esseenConstant
    · exact fixedIndexUpperBound_seven_esseenConstant
    · exact fixedIndexUpperBound_eight_esseenConstant
    · exact fixedIndexUpperBound_nine_esseenConstant

/-! ## 6. Concrete Corrupted-Certificate Rejection Controls on `n = 6..9` Panel Data -/

/-- Dropping the first panel from `n6PanelBoxes` leaves an uncovered gap at `90088 / 280845` and is
rejected by `checkPanelBoxesCover5To9`. -/
theorem n6PanelBoxes_corrupted_drop_first_false :
    checkPanelBoxesCover5To9 ⟨90088, 280845⟩ ⟨190757, 280845⟩ (n6PanelBoxes.drop 1) = false := by
  prawitz_kernel_eq_rfl

/-- Claiming an unsplit root `.pruneTangent []` exit on `n9Panel00Box` is rejected by
`checkCellTree5To9`. -/
theorem n9Panel00_corrupted_unsplit_tangent_false :
    checkCellTree5To9 9 none ⟨237, 200⟩ 12 n9Panel00Box (.pruneTangent []) = false := by
  prawitz_kernel_eq_rfl

end BerryEsseen

end
