module

public import BerryEsseen.Certificates.Data.SupportRowsExtraChecks0
public import BerryEsseen.Certificates.Data.SupportRowsExtraChecks1

/-!
# Extra Actual-Index Support Contraction Rows (`15 ≤ n ≤ 24` and `5 ≤ n ≤ 9` Tails)

Instantiates `checkDirectSupportRowMesh_sound` for the `15 ≤ n ≤ 19` (`R = 3` on `ρ ≤ 33 / 25`)
and `20 ≤ n ≤ 24` (`R = 3` on `ρ ≤ 6 / 5`) support rows of Table `j:finite:region-table` Column 3,
together with refined `5 ≤ n ≤ 9` support contractions up to the Cantelli threshold `ρ = 4`
(replacing all external Shevtsova tail inputs).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Table `j:finite:region-table` (`15 ≤ n ≤ 19`, `ρ ≤ 33 / 25`, `R = 3`). -/
theorem support_abs_lt_fifteen_to_nineteen_le_33_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 15 ≤ n) (hn_hi : n ≤ 19)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (33 / 25 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (3 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨33, 25⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((120 : Nat) : ℝ) / 40 = (3 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n15_19_33_25_n15_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n15_19_33_25_n16_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n15_19_33_25_n17_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n15_19_33_25_n18_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n15_19_33_25_n19_ok hA hC hmax hρ_u hy

/-- Table `j:finite:region-table` (`20 ≤ n ≤ 24`, `ρ ≤ 6 / 5`, `R = 3`). -/
theorem support_abs_lt_twenty_to_twenty_four_le_6_5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 20 ≤ n) (hn_hi : n ≤ 24)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (6 / 5 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (3 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨6, 5⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((120 : Nat) : ℝ) / 40 = (3 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n20_24_6_5_n20_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n20_24_6_5_n21_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n20_24_6_5_n22_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n20_24_6_5_n23_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n20_24_6_5_n24_ok hA hC hmax hρ_u hy

/-- Upper-tail support contraction (`5 ≤ n ≤ 9`, `ρ ≤ 2`, `R = 41 / 10`). -/
theorem support_abs_lt_five_to_nine_le_2
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 5 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (2 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (41 / 10 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨2, 1⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((164 : Nat) : ℝ) / 40 = (41 / 10 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_2_1_n5_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_2_1_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_2_1_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_2_1_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_2_1_n9_ok hA hC hmax hρ_u hy

/-- Upper-tail support contraction (`5 ≤ n ≤ 9`, `ρ ≤ 9 / 4`, `R = 9 / 2`). -/
theorem support_abs_lt_five_to_nine_le_9_4
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 5 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (9 / 4 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (9 / 2 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨9, 4⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((180 : Nat) : ℝ) / 40 = (9 / 2 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_9_4_n5_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_9_4_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_9_4_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_9_4_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_9_4_n9_ok hA hC hmax hρ_u hy

/-- Upper-tail support contraction (`5 ≤ n ≤ 9`, `ρ ≤ 5 / 2`, `R = 49 / 10`). -/
theorem support_abs_lt_five_to_nine_le_5_2
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 5 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (5 / 2 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (49 / 10 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨5, 2⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((196 : Nat) : ℝ) / 40 = (49 / 10 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_5_2_n5_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_5_2_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_5_2_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_5_2_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_5_2_n9_ok hA hC hmax hρ_u hy

/-- Upper-tail support contraction (`5 ≤ n ≤ 9`, `ρ ≤ 3`, `R = 57 / 10`). -/
theorem support_abs_lt_five_to_nine_le_3
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 5 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (3 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (57 / 10 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨3, 1⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((228 : Nat) : ℝ) / 40 = (57 / 10 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_3_1_n5_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_3_1_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_3_1_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_3_1_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n5_9_3_1_n9_ok hA hC hmax hρ_u hy

/-- Upper-tail support contraction (`6 ≤ n ≤ 9`, `ρ ≤ 33 / 10`, `R = 31 / 5`). -/
theorem support_abs_lt_six_to_nine_le_33_10
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (33 / 10 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (31 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨33, 10⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((248 : Nat) : ℝ) / 40 = (31 / 5 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n6_9_33_10_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n6_9_33_10_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n6_9_33_10_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n6_9_33_10_n9_ok hA hC hmax hρ_u hy

/-- Upper-tail support contraction (`7 ≤ n ≤ 9`, `ρ ≤ 71 / 20`, `R = 33 / 5`). -/
theorem support_abs_lt_seven_to_nine_le_71_20
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 7 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (71 / 20 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (33 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨71, 20⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((264 : Nat) : ℝ) / 40 = (33 / 5 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n7_9_71_20_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n7_9_71_20_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n7_9_71_20_n9_ok hA hC hmax hρ_u hy

/-- Upper-tail support contraction (`8 ≤ n ≤ 9`, `ρ ≤ 19 / 5`, `R = 7`). -/
theorem support_abs_lt_eight_to_nine_le_19_5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 8 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (19 / 5 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (7 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨19, 5⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((280 : Nat) : ℝ) / 40 = (7 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n8_9_19_5_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRowExtra_n8_9_19_5_n9_ok hA hC hmax hρ_u hy

/-- Upper-tail support contraction (`n = 9`, `ρ ≤ 4`, `R = 73 / 10`). -/
theorem support_abs_lt_nine_le_4
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 8 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 9)
    {H : ℝ}
    (hmax : Real.sqrt (9 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 9 H - gaussianCDF (H / Real.sqrt (9 : ℝ))) = optimalConstant 9)
    (hρ : thirdAbsoluteMoment P ≤ (4 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (73 / 10 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨4, 1⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRowExtra_n9_4_1_n9_ok hA hC hmax hρ_u hy
  have hR_eq : ((292 : Nat) : ℝ) / 40 = (73 / 10 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

end BerryEsseen

end
