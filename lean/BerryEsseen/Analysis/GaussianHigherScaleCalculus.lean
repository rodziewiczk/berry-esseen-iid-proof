module

public import BerryEsseen.Analysis.GaussianScaleCalculus
public import BerryEsseen.Analysis.GaussianHigherDerivatives

/-!
# Higher spatial and variance derivatives of the Gaussian CDF

All variance differentiations below take place at strictly positive variance.
The explicit formulas continue the existing derivative chain and provide the
actual derivatives needed by the fifth-order support-envelope remainders.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

def gaussianScaledD5 (w x : ℝ) : ℝ :=
  gaussianDensityD4 (x / Real.sqrt w) / (w ^ 2 * Real.sqrt w)
def gaussianScaledD6 (w x : ℝ) : ℝ := gaussianDensityD5 (x / Real.sqrt w) / w ^ 3
def gaussianScaledD7 (w x : ℝ) : ℝ :=
  gaussianDensityD6 (x / Real.sqrt w) / (w ^ 3 * Real.sqrt w)

theorem hasDerivAt_gaussianScaledD4_x (w x : ℝ) :
    HasDerivAt (gaussianScaledD4 w) (gaussianScaledD5 w x) x := by
  have hd := ((hasDerivAt_gaussianDensityD3 (x / Real.sqrt w)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt w))).div_const (w ^ 2)
  convert hd using 1
  · rfl
  · dsimp only [gaussianScaledD5]
    ring

theorem hasDerivAt_gaussianScaledD5_x {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (gaussianScaledD5 w) (gaussianScaledD6 w x) x := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hd := ((hasDerivAt_gaussianDensityD4 (x / Real.sqrt w)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt w))).div_const (w ^ 2 * Real.sqrt w)
  convert hd using 1
  · rfl
  · dsimp only [gaussianScaledD6]
    field_simp [hw.ne', hs.ne']
    rw [hsq]
    ring

theorem hasDerivAt_gaussianScaledD6_x (w x : ℝ) :
    HasDerivAt (gaussianScaledD6 w) (gaussianScaledD7 w x) x := by
  have hd := ((hasDerivAt_gaussianDensityD5 (x / Real.sqrt w)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt w))).div_const (w ^ 3)
  convert hd using 1
  · rfl
  · dsimp only [gaussianScaledD7]
    ring

theorem hasDerivAt_gaussianScaledD1_variance {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun v => gaussianScaledD1 v x) (gaussianScaledD3 w x / 2) w := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hz := (hasDerivAt_const w x).div (Real.hasDerivAt_sqrt hw.ne') hs.ne'
  have hd := ((hasDerivAt_gaussianPDFReal_std (x / Real.sqrt w)).comp w hz).div
    (Real.hasDerivAt_sqrt hw.ne') hs.ne'
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    dsimp only [gaussianScaledD3, gaussianDensityD1, gaussianDensityD2]
    field_simp [hw.ne', hs.ne']
    generalize hroot : Real.sqrt w = q at *
    rw [← hsq]
    ring

theorem hasDerivAt_gaussianScaledD3_variance {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun v => gaussianScaledD3 v x) (gaussianScaledD5 w x / 2) w := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hz := (hasDerivAt_const w x).div (Real.hasDerivAt_sqrt hw.ne') hs.ne'
  have hd := ((hasDerivAt_gaussianDensityD2 (x / Real.sqrt w)).comp w hz).div
    ((hasDerivAt_id w).mul (Real.hasDerivAt_sqrt hw.ne')) (mul_pos hw hs).ne'
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    dsimp only [gaussianScaledD5, gaussianDensityD2, gaussianDensityD3, gaussianDensityD4]
    field_simp [hw.ne', hs.ne']
    generalize hroot : Real.sqrt w = q at *
    rw [← hsq]
    ring

theorem hasDerivAt_gaussianScaledD4_variance {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun v => gaussianScaledD4 v x) (gaussianScaledD6 w x / 2) w := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hz := (hasDerivAt_const w x).div (Real.hasDerivAt_sqrt hw.ne') hs.ne'
  have hd := ((hasDerivAt_gaussianDensityD3 (x / Real.sqrt w)).comp w hz).div
    ((hasDerivAt_id w).pow 2) (pow_pos hw 2).ne'
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    dsimp only [gaussianScaledD6, gaussianDensityD3, gaussianDensityD4, gaussianDensityD5]
    field_simp [hw.ne', hs.ne']
    generalize hroot : Real.sqrt w = q at *
    rw [← hsq]
    ring

theorem hasDerivAt_gaussianScaledD5_variance {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun v => gaussianScaledD5 v x) (gaussianScaledD7 w x / 2) w := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hz := (hasDerivAt_const w x).div (Real.hasDerivAt_sqrt hw.ne') hs.ne'
  have hd := ((hasDerivAt_gaussianDensityD4 (x / Real.sqrt w)).comp w hz).div
    (((hasDerivAt_id w).pow 2).mul (Real.hasDerivAt_sqrt hw.ne'))
    (mul_pos (pow_pos hw 2) hs).ne'
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, Pi.pow_apply, id_eq]
    dsimp only [gaussianScaledD7, gaussianDensityD4, gaussianDensityD5, gaussianDensityD6]
    field_simp [hw.ne', hs.ne']
    generalize hroot : Real.sqrt w = q at *
    rw [← hsq]
    ring

theorem abs_gaussianScaledD6_le {w : ℝ} (hw : 0 < w) (x : ℝ) :
    |gaussianScaledD6 w x| ≤ (51 / 20 : ℝ) / w ^ 3 := by
  rw [gaussianScaledD6, abs_div, abs_of_pos (pow_pos hw 3)]
  exact div_le_div_of_nonneg_right
    (abs_gaussianDensityD5_lt_fifty_one_twentieths _).le (by positivity)

theorem abs_gaussianScaledD7_le {w : ℝ} (hw : 0 < w) (x : ℝ) :
    |gaussianScaledD7 w x| ≤ 6 / (w ^ 3 * Real.sqrt w) := by
  rw [gaussianScaledD7, abs_div, abs_of_pos (by positivity : 0 < w ^ 3 * Real.sqrt w)]
  exact div_le_div_of_nonneg_right (abs_gaussianDensityD6_lt_six _).le (by positivity)

end BerryEsseen
