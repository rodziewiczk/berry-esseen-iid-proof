module

public import BerryEsseen.Analysis.GaussianDensityDerivatives
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.FieldSimp

/-!
# Spatial and variance derivatives of the Gaussian CDF

The variance parameter is strictly positive throughout. The heat equation
and its second spatial derivative are derived from the actual CDF and density,
so the later variance Taylor remainder has no derivative oracle as an input.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

def gaussianScaledCDF (w x : ℝ) : ℝ := gaussianCDF (x / Real.sqrt w)
def gaussianScaledD1 (w x : ℝ) : ℝ := gaussianPDFReal 0 1 (x / Real.sqrt w) / Real.sqrt w
def gaussianScaledD2 (w x : ℝ) : ℝ := gaussianDensityD1 (x / Real.sqrt w) / w
def gaussianScaledD3 (w x : ℝ) : ℝ := gaussianDensityD2 (x / Real.sqrt w) / (w * Real.sqrt w)
def gaussianScaledD4 (w x : ℝ) : ℝ := gaussianDensityD3 (x / Real.sqrt w) / w ^ 2

theorem hasDerivAt_gaussianScaledCDF_x (w x : ℝ) :
    HasDerivAt (gaussianScaledCDF w) (gaussianScaledD1 w x) x := by
  convert (hasDerivAt_gaussianCDF (x / Real.sqrt w)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt w)) using 1
  · rfl
  · dsimp only [gaussianScaledD1]
    ring

theorem hasDerivAt_gaussianScaledD1_x {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (gaussianScaledD1 w) (gaussianScaledD2 w x) x := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hd := ((hasDerivAt_gaussianPDFReal_std (x / Real.sqrt w)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt w))).div_const (Real.sqrt w)
  convert hd using 1
  · rfl
  · dsimp only [gaussianScaledD2]
    field_simp
    rw [hsq]
    ring

theorem hasDerivAt_gaussianScaledD2_x {w : ℝ} (_hw : 0 < w) (x : ℝ) :
    HasDerivAt (gaussianScaledD2 w) (gaussianScaledD3 w x) x := by
  have hd := ((hasDerivAt_gaussianDensityD1 (x / Real.sqrt w)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt w))).div_const w
  convert hd using 1
  · rfl
  · dsimp only [gaussianScaledD3]
    ring

theorem hasDerivAt_gaussianScaledD3_x {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (gaussianScaledD3 w) (gaussianScaledD4 w x) x := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hd := ((hasDerivAt_gaussianDensityD2 (x / Real.sqrt w)).comp x
    ((hasDerivAt_id x).div_const (Real.sqrt w))).div_const (w * Real.sqrt w)
  convert hd using 1
  · rfl
  · dsimp only [gaussianScaledD4]
    field_simp
    rw [hsq]
    ring

/-- The heat equation in the variance parameter. -/
theorem hasDerivAt_gaussianScaledCDF_variance {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun v => gaussianScaledCDF v x) (gaussianScaledD2 w x / 2) w := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hz := (hasDerivAt_const w x).div (Real.hasDerivAt_sqrt hw.ne') hs.ne'
  have hd := (hasDerivAt_gaussianCDF (x / Real.sqrt w)).comp w hz
  convert hd using 1
  · rfl
  · dsimp only [gaussianScaledD2, gaussianDensityD1]
    field_simp [hw.ne', hs.ne']
    rw [hsq]
    ring

/-- A second variance derivative is one quarter of the fourth spatial
CDF derivative. Only positive variances occur in the application. -/
theorem hasDerivAt_gaussianScaledD2_variance {w : ℝ} (hw : 0 < w) (x : ℝ) :
    HasDerivAt (fun v => gaussianScaledD2 v x) (gaussianScaledD4 w x / 2) w := by
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw
  have hsq := Real.sq_sqrt hw.le
  have hz := (hasDerivAt_const w x).div (Real.hasDerivAt_sqrt hw.ne') hs.ne'
  have hd := ((hasDerivAt_gaussianDensityD1 (x / Real.sqrt w)).comp w hz).div
    (hasDerivAt_id w) hw.ne'
  convert hd using 1
  · rfl
  · dsimp only [Function.comp_apply, Pi.div_apply, id_eq]
    dsimp only [gaussianScaledD4, gaussianDensityD1, gaussianDensityD2, gaussianDensityD3]
    field_simp [hw.ne', hs.ne']
    generalize hroot : Real.sqrt w = q at *
    rw [← hsq]
    ring

/-- Uniform spatial third-derivative bound, with the variance scale retained. -/
theorem abs_gaussianScaledD3_le {w : ℝ} (hw : 0 < w) (x : ℝ) :
    |gaussianScaledD3 w x| ≤ (2 / 5 : ℝ) / (w * Real.sqrt w) := by
  rw [gaussianScaledD3, abs_div, abs_of_pos (mul_pos hw (Real.sqrt_pos.mpr hw))]
  exact div_le_div_of_nonneg_right (abs_gaussianDensityD2_lt_two_fifths _).le (by positivity)

theorem abs_gaussianScaledD4_le {w : ℝ} (_hw : 0 < w) (x : ℝ) :
    |gaussianScaledD4 w x| ≤ (2 / 3 : ℝ) / w ^ 2 := by
  rw [gaussianScaledD4, abs_div, abs_of_nonneg (sq_nonneg w)]
  exact div_le_div_of_nonneg_right (abs_gaussianDensityD3_lt_two_thirds _).le (sq_nonneg w)

end BerryEsseen
