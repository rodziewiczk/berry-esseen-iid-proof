module

public import BerryEsseen.Analysis.GaussianHigherScaleCalculus
public import BerryEsseen.Analysis.HigherTaylorRemainders

/-!
# Four remainders for the fifth-order Gaussian envelope

The spatial expansion is based at raw H and evaluated at H-t, for either
sign of t. All three variance expansions are based at the left endpoint v
of [v,v+1]; their derivatives and uniform bounds are proved Gaussian facts.
-/

@[expose] public section
noncomputable section
open Set

namespace BerryEsseen

theorem gaussianScaled_spatial_fifth_remainder {v : ℝ} (hv : 0 < v) (H t : ℝ) :
    |gaussianScaledCDF v (H-t) - gaussianScaledCDF v H + t*gaussianScaledD1 v H -
      t^2/2*gaussianScaledD2 v H + t^3/6*gaussianScaledD3 v H -
      t^4/24*gaussianScaledD4 v H + t^5/120*gaussianScaledD5 v H| ≤
      51*|t|^6/(14400*v^3) := by
  have h := abs_fifth_order_remainder_le H (H-t) ((51/20:ℝ)/v^3)
    (fun x _ => hasDerivAt_gaussianScaledCDF_x v x)
    (fun x _ => hasDerivAt_gaussianScaledD1_x hv x)
    (fun x _ => hasDerivAt_gaussianScaledD2_x hv x)
    (fun x _ => hasDerivAt_gaussianScaledD3_x hv x)
    (fun x _ => hasDerivAt_gaussianScaledD4_x v x)
    (fun x _ => hasDerivAt_gaussianScaledD5_x hv x)
    (fun x _ => abs_gaussianScaledD6_le hv x)
  simp only [sub_sub_cancel_left, abs_neg] at h
  convert h using 1
  · congr 1
    ring
  · field_simp
    ring

/-- Second-order variance expansion of the CDF. -/
theorem gaussianScaled_variance_second_remainder {v : ℝ} (hv : 0 < v) (x : ℝ) :
    |gaussianScaledCDF (v+1) x - gaussianScaledCDF v x -
      gaussianScaledD2 v x/2 - gaussianScaledD4 v x/8| ≤ 51/(960*v^3) := by
  have h1 (w : ℝ) (hw : w ∈ Icc v (v+1)) :=
    hasDerivAt_gaussianScaledCDF_variance (hv.trans_le hw.1) x
  have h2 (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      HasDerivAt (fun q => gaussianScaledD2 q x/2) (gaussianScaledD4 w x/4) w := by
    convert (hasDerivAt_gaussianScaledD2_variance (hv.trans_le hw.1) x).div_const 2 using 1
    ring
  have h3 (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      HasDerivAt (fun q => gaussianScaledD4 q x/4) (gaussianScaledD6 w x/8) w := by
    convert (hasDerivAt_gaussianScaledD4_variance (hv.trans_le hw.1) x).div_const 4 using 1
    ring
  have hb (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      |gaussianScaledD6 w x/8| ≤ 51/(160*v^3) := by
    rw [abs_div, show |(8:ℝ)| = 8 by norm_num]
    calc
      _ ≤ ((51/20:ℝ)/w^3)/8 := by
        exact div_le_div_of_nonneg_right (abs_gaussianScaledD6_le (hv.trans_le hw.1) x)
          (by norm_num)
      _ = (51/160:ℝ)/w^3 := by ring
      _ ≤ (51/160:ℝ)/v^3 := by gcongr; exact hw.1
      _ = 51/(160*v^3) := by field_simp
  have h := abs_second_order_remainder_le_of_le (show v ≤ v+1 by linarith) h1 h2 h3 hb
  convert h using 1
  · congr 1
    ring
  · field_simp
    ring

/-- Second-order variance expansion of the first spatial derivative. -/
theorem gaussianScaled_D1_variance_second_remainder {v : ℝ} (hv : 0 < v) (x : ℝ) :
    |gaussianScaledD1 (v+1) x - gaussianScaledD1 v x -
      gaussianScaledD3 v x/2 - gaussianScaledD5 v x/8| ≤
      1/(8*v^3*Real.sqrt v) := by
  have h1 (w : ℝ) (hw : w ∈ Icc v (v+1)) :=
    hasDerivAt_gaussianScaledD1_variance (hv.trans_le hw.1) x
  have h2 (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      HasDerivAt (fun q => gaussianScaledD3 q x/2) (gaussianScaledD5 w x/4) w := by
    convert (hasDerivAt_gaussianScaledD3_variance (hv.trans_le hw.1) x).div_const 2 using 1
    ring
  have h3 (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      HasDerivAt (fun q => gaussianScaledD5 q x/4) (gaussianScaledD7 w x/8) w := by
    convert (hasDerivAt_gaussianScaledD5_variance (hv.trans_le hw.1) x).div_const 4 using 1
    ring
  have hb (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      |gaussianScaledD7 w x/8| ≤ 3/(4*(v^3*Real.sqrt v)) := by
    have hw0 : 0 < w := hv.trans_le hw.1
    rw [abs_div, show |(8:ℝ)| = 8 by norm_num]
    calc
      _ ≤ (6/(w^3*Real.sqrt w))/8 := by
        exact div_le_div_of_nonneg_right (abs_gaussianScaledD7_le (hv.trans_le hw.1) x)
          (by norm_num)
      _ = (3/4:ℝ)/(w^3*Real.sqrt w) := by ring
      _ ≤ (3/4:ℝ)/(v^3*Real.sqrt v) := by gcongr <;> exact hw.1
      _ = 3/(4*(v^3*Real.sqrt v)) := by field_simp
  have h := abs_second_order_remainder_le_of_le (show v ≤ v+1 by linarith) h1 h2 h3 hb
  convert h using 1
  · congr 1
    ring
  · field_simp
    ring

/-- First-order variance expansion of the second spatial derivative. -/
theorem gaussianScaled_D2_variance_first_remainder {v : ℝ} (hv : 0 < v) (x : ℝ) :
    |gaussianScaledD2 (v+1) x - gaussianScaledD2 v x - gaussianScaledD4 v x/2| ≤
      51/(160*v^3) := by
  have h1 (w : ℝ) (hw : w ∈ Icc v (v+1)) :=
    hasDerivAt_gaussianScaledD2_variance (hv.trans_le hw.1) x
  have h2 (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      HasDerivAt (fun q => gaussianScaledD4 q x/2) (gaussianScaledD6 w x/4) w := by
    convert (hasDerivAt_gaussianScaledD4_variance (hv.trans_le hw.1) x).div_const 2 using 1
    ring
  have hb (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      |gaussianScaledD6 w x/4| ≤ 51/(80*v^3) := by
    rw [abs_div, show |(4:ℝ)| = 4 by norm_num]
    calc
      _ ≤ ((51/20:ℝ)/w^3)/4 := by
        exact div_le_div_of_nonneg_right (abs_gaussianScaledD6_le (hv.trans_le hw.1) x)
          (by norm_num)
      _ = (51/80:ℝ)/w^3 := by ring
      _ ≤ (51/80:ℝ)/v^3 := by gcongr; exact hw.1
      _ = 51/(80*v^3) := by field_simp
  have h := abs_first_order_remainder_le (show v ≤ v+1 by linarith) h1 h2 hb
  convert h using 1
  · congr 1
    ring
  · field_simp
    ring

end BerryEsseen
