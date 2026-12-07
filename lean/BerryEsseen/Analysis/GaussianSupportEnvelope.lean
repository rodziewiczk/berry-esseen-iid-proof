module

public import BerryEsseen.Analysis.GaussianScaleCalculus
public import BerryEsseen.Analysis.TaylorRemainderBounds
public import BerryEsseen.Probability.PredecessorContact

/-!
# Uniform Gaussian envelope for support acquisition

The proof uses spatial Taylor expansion and a right-endpoint Taylor expansion
in the variance. Elementary bounds on the second and third density derivatives
suffice; no Fourier formula or numerical sampling is used in the proof.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory Set

namespace BerryEsseen

/-- Spatial Taylor remainder, with either sign of the raw displacement. -/
theorem gaussianScaled_spatial_remainder {w : ℝ} (hw : 0 < w) (H t : ℝ) :
    |gaussianScaledCDF w (H-t) - gaussianScaledCDF w H + t * gaussianScaledD1 w H -
      t ^ 2 / 2 * gaussianScaledD2 w H| ≤
      ((2 / 5 : ℝ) / (w * Real.sqrt w)) * |t| ^ 3 / 6 := by
  have h := abs_second_order_remainder_le H (H-t) ((2 / 5 : ℝ) / (w * Real.sqrt w))
    (fun x _ => hasDerivAt_gaussianScaledCDF_x w x)
    (fun x _ => hasDerivAt_gaussianScaledD1_x hw x)
    (fun x _ => hasDerivAt_gaussianScaledD2_x hw x)
    (fun x _ => abs_gaussianScaledD3_le hw x)
  simpa only [sub_sub_cancel_left, neg_mul, sub_neg_eq_add, neg_sq, abs_neg] using h

/-- The second spatial derivative is uniformly Lipschitz. -/
theorem gaussianScaled_D2_difference {w : ℝ} (hw : 0 < w) (H t : ℝ) :
    |gaussianScaledD2 w H - gaussianScaledD2 w (H-t)| ≤
      ((2 / 5 : ℝ) / (w * Real.sqrt w)) * |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x (_ : x ∈ (univ : Set ℝ)) =>
      (hasDerivAt_gaussianScaledD2_x hw x).hasDerivWithinAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using abs_gaussianScaledD3_le hw x)
    (convex_univ : Convex ℝ (univ : Set ℝ))
    (mem_univ (H-t)) (mem_univ H)
  simpa only [Real.norm_eq_abs, sub_sub_cancel] using h

/-- The variance Taylor remainder uses only positive variances in [w-1,w]. -/
theorem gaussianScaled_variance_remainder {w : ℝ} (hw : 1 < w) (x : ℝ) :
    |gaussianScaledCDF (w-1) x - gaussianScaledCDF w x + gaussianScaledD2 w x / 2| ≤
      1 / (12 * (w-1)^2) := by
  have hv : 0 < w-1 := by linarith
  have hfirst (v : ℝ) (hvm : v ∈ Icc (w-1) w) :
      HasDerivAt (fun q => gaussianScaledCDF q x) (gaussianScaledD2 v x / 2) v :=
    hasDerivAt_gaussianScaledCDF_variance (hv.trans_le hvm.1) x
  have hsecond (v : ℝ) (hvm : v ∈ Icc (w-1) w) :
      HasDerivAt (fun q => gaussianScaledD2 q x / 2) (gaussianScaledD4 v x / 4) v := by
    convert (hasDerivAt_gaussianScaledD2_variance (hv.trans_le hvm.1) x).div_const 2 using 1
    ring
  have hb (v : ℝ) (hvm : v ∈ Icc (w-1) w) :
      |gaussianScaledD4 v x / 4| ≤ 1 / (6 * (w-1)^2) := by
    rw [abs_div, show |(4 : ℝ)| = 4 by norm_num]
    have hp := abs_gaussianScaledD4_le (hv.trans_le hvm.1) x
    calc
      |gaussianScaledD4 v x| / 4 ≤ ((2 / 3 : ℝ) / v^2) / 4 := by linarith
      _ = (1 / 6 : ℝ) / v^2 := by ring
      _ ≤ (1 / 6 : ℝ) / (w-1)^2 := by gcongr; exact hvm.1
      _ = 1 / (6 * (w-1)^2) := by field_simp
  have h := abs_first_order_remainder_right_le (show w-1 ≤ w by linarith)
    hfirst hsecond hb
  have he : gaussianScaledCDF (w-1) x - gaussianScaledCDF w x + gaussianScaledD2 w x / 2 =
      -(gaussianScaledCDF w x - gaussianScaledCDF (w-1) x -
        (w-(w-1)) * (gaussianScaledD2 w x / 2)) := by ring
  rw [he, abs_neg]
  convert h using 1
  field_simp
  ring

/-- The remaining scale factor is strictly below 1/4 even at n=2.
Squaring proves the estimate without differentiating an index function. -/
theorem gaussian_variance_scale_lt_one_quarter {w : ℝ} (hw : 2 ≤ w) :
    w * Real.sqrt w / (12 * (w-1)^2) < 1 / 4 := by
  have hv : 1 ≤ w-1 := by linarith
  have hw0 : 0 < w := by linarith
  have hs := Real.sq_sqrt hw0.le
  have h3 : w^3 ≤ (2*(w-1))^3 := pow_le_pow_left₀ hw0.le (by linarith) 3
  have hp : 0 < (w-1)^4 := by positivity
  have hinc : (w-1)^3 ≤ (w-1)^4 := by
    nlinarith [mul_nonneg (show 0 ≤ w-2 by linarith)
      (show 0 ≤ (w-1)^3 by positivity)]
  have hsq : (w * Real.sqrt w)^2 = w^3 := by rw [mul_pow, hs]; ring
  have hlt : w * Real.sqrt w < 3*(w-1)^2 := by
    nlinarith [sq_nonneg (w-1)]
  apply (div_lt_iff₀ (show 0 < 12*(w-1)^2 by positivity)).mpr
  nlinarith

/-- Real-variance form of the Gaussian term in the predecessor inequality. -/
def gaussianScaledContactTerm (w H t : ℝ) : ℝ :=
  w * Real.sqrt w * (gaussianScaledCDF (w-1) (H-t) - gaussianScaledCDF w H +
    t * gaussianScaledD1 w H - (t^2-1) / 2 * gaussianScaledD2 w H)

/-- Separate the spatial remainder, the derivative difference, and the
variance remainder. The constant term in `t²-1` is essential to this identity. -/
theorem gaussianScaledContactTerm_decomposition (w H t : ℝ) :
    gaussianScaledContactTerm w H t = w * Real.sqrt w *
      ((gaussianScaledCDF w (H-t) - gaussianScaledCDF w H +
          t * gaussianScaledD1 w H - t^2 / 2 * gaussianScaledD2 w H) +
        (gaussianScaledD2 w H - gaussianScaledD2 w (H-t)) / 2 +
        (gaussianScaledCDF (w-1) (H-t) - gaussianScaledCDF w (H-t) +
          gaussianScaledD2 w (H-t) / 2)) := by
  unfold gaussianScaledContactTerm
  ring

/-- The uniform envelope holds for every real variance at least two. -/
theorem abs_gaussianScaledContactTerm_lt {w : ℝ} (hw : 2 ≤ w) (H t : ℝ) :
    |gaussianScaledContactTerm w H t| < |t|^3 / 15 + |t| / 5 + 1 / 4 := by
  have hw0 : 0 < w := by linarith
  have hs : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw0
  have hsp := gaussianScaled_spatial_remainder hw0 H t
  have hdiff := gaussianScaled_D2_difference hw0 H t
  have hvar := gaussianScaled_variance_remainder (show 1 < w by linarith) (H-t)
  rw [gaussianScaledContactTerm_decomposition, abs_mul,
    abs_of_pos (mul_pos hw0 hs)]
  calc
    _ ≤ w * Real.sqrt w *
        (|gaussianScaledCDF w (H-t) - gaussianScaledCDF w H +
            t * gaussianScaledD1 w H - t^2 / 2 * gaussianScaledD2 w H| +
          |(gaussianScaledD2 w H - gaussianScaledD2 w (H-t)) / 2| +
          |gaussianScaledCDF (w-1) (H-t) - gaussianScaledCDF w (H-t) +
            gaussianScaledD2 w (H-t) / 2|) := by
      gcongr
      exact (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
    _ ≤ w * Real.sqrt w * (((2/5:ℝ)/(w*Real.sqrt w))*|t|^3/6 +
        ((2/5:ℝ)/(w*Real.sqrt w))*|t|/2 + 1/(12*(w-1)^2)) := by
      rw [abs_div, show |(2:ℝ)| = 2 by norm_num]
      gcongr
    _ = |t|^3/15 + |t|/5 + w*Real.sqrt w/(12*(w-1)^2) := by
      field_simp [hw0.ne', hs.ne']
      ring
    _ < |t|^3/15 + |t|/5 + 1/4 :=
      add_lt_add_right (gaussian_variance_scale_lt_one_quarter hw) _

/-- Identify the real-variance expression with the manuscript's natural-index
term, including the predecessor variance n-1 and the raw thresholds H,t. -/
theorem predecessorGaussianTerm_eq_scaled (n : ℕ) (hn : 2 ≤ n) (H t : ℝ) :
    predecessorGaussianTerm n H t = gaussianScaledContactTerm (n : ℝ) H t := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn0
  unfold predecessorGaussianTerm gaussianScaledContactTerm gaussianScaledCDF
    gaussianScaledD1 gaussianScaledD2 gaussianDensityD1
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp [hn0.ne', hs.ne']
  ring

/-- `j:local:support:envelope(ii)`: uniform in n, raw threshold H, and both
signs of the raw displacement t. No law, support, or numerical input is needed. -/
theorem abs_predecessorGaussianTerm_lt (n : ℕ) (hn : 2 ≤ n) (H t : ℝ) :
    |predecessorGaussianTerm n H t| < |t|^3 / 15 + |t| / 5 + 1 / 4 := by
  rw [predecessorGaussianTerm_eq_scaled n hn H t]
  exact abs_gaussianScaledContactTerm_lt (by exact_mod_cast hn) H t

end BerryEsseen
