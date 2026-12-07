module

public import BerryEsseen.Analysis.Floor42FourierArithmetic

/-! # Six-piece high-frequency price on a floor-42 cell -/

@[expose] public section
noncomputable section
namespace BerryEsseen.Floor42Fourier

private theorem cast_rate (M : ℚ) : (rate M:ℝ) = highChordSlope M := by
  simp [rate,highChordSlope]
private theorem cast_chord (M : ℚ) : (chord M:ℝ) = highChordCq M := by
  simp [chord,highChordCq]
private theorem cast_cStar (M : ℚ) : (cStar M:ℝ) = highCStar M := by
  simp [cStar,highCStar,highQuadC]
private theorem cast_sine (r : ℚ) : (sineSlope r:ℝ) = highCoreSineSlope r := by
  simp [sineSlope,highCoreSineSlope]
private theorem cast_kappa (a d : ℚ) : (kappa a d:ℝ) = highHalfPeriodKappa a d := by
  simp [kappa,highHalfPeriodKappa]
private theorem cast_tail (x : ℚ) : (rationalTail x:ℝ) = highTailRationalL x := by
  simp [rationalTail,highTailRationalL]
private theorem cast_S3 : (S3:ℝ) = highSeriesS3 := by simp [S3,highSeriesS3]
private theorem cast_S5 (r : ℚ) : (S5 r:ℝ) = highSeriesS5 r := by simp [S5,highSeriesS5]

/-- Parameter tests give all monotonicity and denominator signs required by
the analytic high-frequency theorem at 42 and above. -/
theorem guards_real {M a d r : ℚ} (h : guards M a d r) :
    0 < (a:ℝ) ∧ 0 < (d:ℝ) ∧ 0 < (r:ℝ) ∧ (r:ℝ) ≤ 1/4 ∧
    1 ≤ 2*42*highCStar M ∧ 1 ≤ 2*42*((a:ℝ)*highCoreSineSlope r^2*(r:ℝ)^2) ∧
    1 ≤ 2*42*((a:ℝ)*(23/48:ℝ)^2) ∧
    (0 < highChordSlope M → 1 ≤ 2*42*highChordCq M) ∧
    1/4 ≤ 42*highHalfPeriodKappa a d*highCutoffB^2 := by
  obtain ⟨_,hM,_,ha,hd,hr,hr',h1,h3,h5,h4⟩ := h
  refine ⟨by exact_mod_cast ha,by exact_mod_cast hd,by exact_mod_cast hr,
    by simpa using (Rat.cast_le (K:=ℝ)).2 hr',?_,?_,?_,?_,?_⟩
  · simpa [show (2:ℝ)*42=84 by norm_num,←cast_cStar] using (Rat.cast_le (K:=ℝ)).2 h1
  · simpa [show (2:ℝ)*42=84 by norm_num,←cast_sine] using (Rat.cast_le (K:=ℝ)).2 h3
  · simpa [show (2:ℝ)*42=84 by norm_num] using (Rat.cast_le (K:=ℝ)).2 h5
  · intro _
    unfold highChordCq
    have hM' : (M:ℝ) ≤ 6 := by exact_mod_cast hM
    linarith
  · simpa [←cast_kappa,highCutoffB] using (Rat.cast_le (K:=ℝ)).2 h4

/-- Full rational bound for the high-frequency integral. Each exponential
is paid by its own positive Taylor sum, and both available half-period
bounds are kept. -/
theorem high_le_at {N M a d r m : ℚ} (h : guards M a d r) (hm : 0 ≤ m)
    (hN : 0 < N) (hrootN : 0 < rootLo N) :
    highRefinedSum M a d r m N ≤ (highPriceAt N M a d r m:ℝ) := by
  obtain ⟨h1,h6,hlo,ha,hd,hr,hr',hcs,_,_,_⟩ := h
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have hm' : (0:ℝ) ≤ m := by exact_mod_cast hm
  have hroot : 0 < (rootLo a:ℝ) := by exact_mod_cast hlo
  obtain ⟨_,hsl,_⟩ := root_bounds ha.le
  obtain ⟨_,hslo,hshi⟩ := root_bounds hN.le
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hNlo : 0 < (rootLo N:ℝ) := by exact_mod_cast hrootN
  have hNhi : 0 ≤ (rootHi N:ℝ) := (Real.sqrt_nonneg _).trans hshi
  have hS := highCoreSineSlope_pos (by exact_mod_cast hr : (0:ℝ)<r)
    (by simpa using (Rat.cast_le (K:=ℝ)).2 hr')
  have hSq : 0 < sineSlope r := by exact_mod_cast (cast_sine r ▸ hS)
  have h6' : (M:ℝ) ≤ 6 := by exact_mod_cast h6
  have hrq : 0 < rate M := by unfold rate; linarith
  have hsr : 0 < highChordSlope M := by rw [←cast_rate]; exact_mod_cast hrq
  have hcq : 0 ≤ chord M := by unfold chord; linarith
  have hca : 0 ≤ cStar M := by linarith only [hcs]
  have hk : 0 < kappa a d := by unfold kappa; positivity
  have hkr : 0 < highHalfPeriodKappa a d := by rw [←cast_kappa]; exact_mod_cast hk
  have exp1 := exp_bound (x:=N*cStar M) (by positivity)
  have exp1' := exp_bound (x:=N*chord M) (by positivity)
  have exp3 := exp_bound (x:=N*a*sineSlope r^2*r^2) (by positivity)
  have exp4 := exp_bound (x:=N*kappa a d*(9/10)^2) (by positivity)
  have exp5 := exp_bound (x:=N*a*(23/48)^2) (by positivity)
  have exp6 := exp_bound (x:=N/8) (by positivity)
  push_cast at exp1 exp1' exp3 exp4 exp5 exp6
  simp only [cast_cStar,cast_chord,cast_sine,cast_kappa] at exp1 exp1' exp3 exp4
  have hπsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 333/106) certConstPi_lower.le 2
  have hπ : (333/106:ℝ)*(4431/2500) ≤ Real.pi^((3:ℝ)/2) := by
    rw [pi_rpow_three_halves]
    exact mul_le_mul certConstPi_lower.le certFourierConstSqrtPi_lower.le (by norm_num) Real.pi_pos.le
  have hrootM := (root_bounds (x:=M-1) (by linarith)).2.2
  push_cast at hrootM
  unfold highPriceAt
  push_cast
  simp only [cast_sine,cast_kappa,cast_S3,cast_S5,cast_tail]
  push_cast
  simp only [cast_rate,cast_kappa]
  unfold highRefinedSum
  rw [show (if 0 < highChordSlope M then min (highTerm1 M N) (highTerm1Opt M N) else highTerm1 M N) = _ from ite_eq_left hsr]
  have hp : 0 ≤ highTailRationalL (N*highChordSlope M/4) := (highTailRationalL_pos (by positivity)).le
  have h4p : 0 ≤ highTailRationalL (N*highHalfPeriodKappa a d*(9/10:ℝ)^2) :=
    (highTailRationalL_pos (by positivity)).le
  have h5p := highSeriesS5_pos (by simpa using (Rat.cast_le (K:=ℝ)).2 hr')
  have h6p : 0 ≤ highTailRationalL ((N:ℝ)/8) := (highTailRationalL_pos (by positivity)).le
  have hterm2 : highTerm2 a r m N ≤ (m:ℝ)/(4*(333/106)*(4431/2500)*highCoreSineSlope r*(rootLo a:ℝ))*
      (highSeriesS3+3*highSeriesS5 r/(N*(a:ℝ)*highCoreSineSlope r^2)) := by
    unfold highTerm2
    apply mul_le_mul_of_nonneg_right _ (by positivity [highSeriesS3_pos])
    apply div_le_div_of_nonneg_left hm' (by positivity)
    rw [mul_assoc (4:ℝ) (333/106)]
    gcongr
  apply add_le_add
  · apply add_le_add
    · apply add_le_add
      · apply add_le_add
        · apply add_le_add
          · apply min_le_min
            · unfold highTerm1
              rw [neg_mul]
              gcongr
            · unfold highTerm1Opt
              rw [neg_mul]
              exact mul_le_mul_of_nonneg_right (mul_le_mul (by gcongr) exp1' (Real.exp_pos _).le (by positivity)) hp
          · exact hterm2
        · unfold highTerm3
          dsimp only
          simp only [neg_mul]
          apply mul_le_mul _ exp3 (Real.exp_pos _).le (by positivity)
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hshi hm') (by norm_num)
            (mul_le_mul_of_nonneg_left hπsq (by norm_num))
      · apply min_le_min
        · unfold highTerm4 highCutoffB
          dsimp only
          simp only [neg_mul]
          exact div_le_div₀ ((Real.exp_pos _).le.trans exp4) exp4 (by positivity)
            (mul_le_mul_of_nonneg_left hslo (by positivity))
        · unfold highTerm4Opt highCutoffB
          simp only [neg_mul]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (mul_le_mul hshi exp4 (Real.exp_pos _).le hNhi) h4p
    · unfold highTerm5 highCutoffB
      simp only [neg_mul]
      exact mul_le_mul (div_le_div_of_nonneg_right hshi (by positivity)) exp5 (Real.exp_pos _).le (by positivity)
  · unfold highTerm6
    rw [neg_div]
    apply mul_le_mul (mul_le_mul hshi exp6 (Real.exp_pos _).le hNhi) _ (by positivity) (mul_nonneg hNhi ((Real.exp_pos _).le.trans exp6))
    gcongr

theorem high_le {M a d r m : ℚ} (h : guards M a d r) (hm : 0 ≤ m) :
    highRefinedSum M a d r m 42 ≤ (highPrice M a d r m:ℝ) :=
  high_le_at h hm (by decide) (by decide +kernel)

end BerryEsseen.Floor42Fourier
