module

public import BerryEsseen.Certificates.Data.SupportRowsChecks0
public import BerryEsseen.Certificates.Data.SupportRowsChecks1
public import BerryEsseen.Certificates.Data.SupportRowsChecks2

/-!
# Actual-Index Support Rows (`j:finite:supportrows`)

Instantiates `checkDirectSupportRowMesh_sound` across all 61 `(n, row)` pairs of
Proposition `j:finite:supportrows` (`main.tex`, lines 2799–2824), proving
`|y| < R` for every `y ∈ (P : Measure ℝ).support` of any attained positive
closed-event ratio maximizer `(P, H)` under `optimalConstant (n - 1) ≤ esseenConstant < optimalConstant n`
(with zero external-literature or `Shevtsova 2013` input).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [1, 11 / 10]`, `R = 11 / 5`). -/
theorem support_abs_lt_five_le_11_10
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (11 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨11, 10⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_11_10_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((88 : Nat) : ℝ) / 40 = (11 / 5 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [11 / 10, 23 / 20]`, `R = 47 / 20`). -/
theorem support_abs_lt_five_le_23_20
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (47 / 20 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨23, 20⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_23_20_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((94 : Nat) : ℝ) / 40 = (47 / 20 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [23 / 20, 237 / 200]`, `R = 49 / 20`). -/
theorem support_abs_lt_five_le_237_200
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (237 / 200 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (49 / 20 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_237_200_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((98 : Nat) : ℝ) / 40 = (49 / 20 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [237 / 200, 6 / 5]`, `R = 99 / 40`). -/
theorem support_abs_lt_five_le_6_5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (6 / 5 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (99 / 40 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨6, 5⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_6_5_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((99 : Nat) : ℝ) / 40 = (99 / 40 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [6 / 5, 5 / 4]`, `R = 13 / 5`). -/
theorem support_abs_lt_five_le_5_4
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (5 / 4 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (13 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨5, 4⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_5_4_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((104 : Nat) : ℝ) / 40 = (13 / 5 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [5 / 4, 7 / 5]`, `R = 117 / 40`). -/
theorem support_abs_lt_five_le_7_5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (7 / 5 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (117 / 40 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨7, 5⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_7_5_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((117 : Nat) : ℝ) / 40 = (117 / 40 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [7 / 5, 3 / 2]`, `R = 25 / 8`). -/
theorem support_abs_lt_five_le_3_2
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (3 / 2 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (25 / 8 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨3, 2⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_3_2_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((125 : Nat) : ℝ) / 40 = (25 / 8 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [3 / 2, 8 / 5]`, `R = 133 / 40`). -/
theorem support_abs_lt_five_le_8_5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (8 / 5 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (133 / 40 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨8, 5⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_8_5_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((133 : Nat) : ℝ) / 40 = (133 / 40 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [8 / 5, 17 / 10]`, `R = 7 / 2`). -/
theorem support_abs_lt_five_le_17_10
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (17 / 10 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (7 / 2 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨17, 10⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_17_10_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((140 : Nat) : ℝ) / 40 = (7 / 2 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`n = 5`, `ρ ∈ [17 / 10, 7361 / 4000]`, `R = 15 / 4`). -/
theorem support_abs_lt_five_le_7361_4000
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hA : optimalConstant 4 ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant 5)
    {H : ℝ}
    (hmax : Real.sqrt (5 : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P 5 H - gaussianCDF (H / Real.sqrt (5 : ℝ))) = optimalConstant 5)
    (hρ : thirdAbsoluteMoment P ≤ (7361 / 4000 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (15 / 4 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨7361, 4000⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hlt := checkDirectSupportRowMesh_sound hP directSupportRow_n5_7361_4000_n5_ok hA hC hmax hρ_u hy
  have hR_eq : ((150 : Nat) : ℝ) / 40 = (15 / 4 : ℝ) := by push_cast; norm_num
  rwa [hR_eq] at hlt

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 14`, `ρ ∈ [1, 11 / 10]`, `R = 23 / 10`). -/
theorem support_abs_lt_six_to_fourteen_le_11_10
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 14)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (11 / 10 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (23 / 10 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨11, 10⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((92 : Nat) : ℝ) / 40 = (23 / 10 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n9_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n10_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n11_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n12_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n13_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_11_10_n14_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 14`, `ρ ∈ [11 / 10, 23 / 20]`, `R = 12 / 5`). -/
theorem support_abs_lt_six_to_fourteen_le_23_20
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 14)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (23 / 20 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (12 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨23, 20⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((96 : Nat) : ℝ) / 40 = (12 / 5 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n9_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n10_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n11_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n12_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n13_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_14_23_20_n14_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 9`, `ρ ∈ [23 / 20, 237 / 200]`, `R = 5 / 2`). -/
theorem support_abs_lt_six_to_nine_le_237_200
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (237 / 200 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (5 / 2 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨237, 200⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((100 : Nat) : ℝ) / 40 = (5 / 2 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_237_200_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_237_200_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_237_200_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_237_200_n9_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 9`, `ρ ∈ [23 / 20, 6 / 5]`, `R = 13 / 5`). -/
theorem support_abs_lt_six_to_nine_le_6_5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (6 / 5 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (13 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨6, 5⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((104 : Nat) : ℝ) / 40 = (13 / 5 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_6_5_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_6_5_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_6_5_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_6_5_n9_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 9`, `ρ ∈ [6 / 5, 7 / 5]`, `R = 3`). -/
theorem support_abs_lt_six_to_nine_le_7_5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (7 / 5 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (3 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨7, 5⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((120 : Nat) : ℝ) / 40 = (3 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_7_5_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_7_5_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_7_5_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_7_5_n9_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 9`, `ρ ∈ [7 / 5, 3 / 2]`, `R = 16 / 5`). -/
theorem support_abs_lt_six_to_nine_le_3_2
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (3 / 2 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (16 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨3, 2⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((128 : Nat) : ℝ) / 40 = (16 / 5 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_3_2_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_3_2_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_3_2_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_3_2_n9_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 9`, `ρ ∈ [3 / 2, 8 / 5]`, `R = 17 / 5`). -/
theorem support_abs_lt_six_to_nine_le_8_5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (8 / 5 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (17 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨8, 5⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((136 : Nat) : ℝ) / 40 = (17 / 5 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_8_5_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_8_5_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_8_5_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_8_5_n9_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 9`, `ρ ∈ [8 / 5, 17 / 10]`, `R = 18 / 5`). -/
theorem support_abs_lt_six_to_nine_le_17_10
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (17 / 10 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (18 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨17, 10⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((144 : Nat) : ℝ) / 40 = (18 / 5 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_17_10_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_17_10_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_17_10_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_17_10_n9_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`6 ≤ n ≤ 9`, `ρ ∈ [17 / 10, 7361 / 4000]`, `R = 19 / 5`). -/
theorem support_abs_lt_six_to_nine_le_7361_4000
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 6 ≤ n) (hn_hi : n ≤ 9)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (7361 / 4000 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (19 / 5 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨7361, 4000⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((152 : Nat) : ℝ) / 40 = (19 / 5 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_7361_4000_n6_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_7361_4000_n7_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_7361_4000_n8_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n6_9_7361_4000_n9_ok hA hC hmax hρ_u hy

/-- Proposition `j:finite:supportrows` (`10 ≤ n ≤ 14`, `ρ ∈ [23 / 20, 71 / 50]`, `R = 3`). -/
theorem support_abs_lt_ten_to_fourteen_le_71_50
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn_lo : 10 ≤ n) (hn_hi : n ≤ 14)
    (hA : optimalConstant (n - 1) ≤ esseenConstant)
    (hC : esseenConstant < optimalConstant n)
    {H : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hρ : thirdAbsoluteMoment P ≤ (71 / 50 : ℝ))
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < (3 : ℝ) := by
  have hρ_u : thirdAbsoluteMoment P ≤ (⟨71, 50⟩ : URat).toReal := by
    unfold URat.toReal; push_cast; linarith
  have hR_eq : ((120 : Nat) : ℝ) / 40 = (3 : ℝ) := by push_cast; norm_num
  rw [← hR_eq]
  interval_cases n
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n10_14_71_50_n10_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n10_14_71_50_n11_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n10_14_71_50_n12_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n10_14_71_50_n13_ok hA hC hmax hρ_u hy
  · exact checkDirectSupportRowMesh_sound hP directSupportRow_n10_14_71_50_n14_ok hA hC hmax hρ_u hy

end BerryEsseen
