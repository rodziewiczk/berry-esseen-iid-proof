module

public import Sharp.RayTaylor
public import BerryEsseen.Analysis.GaussianFifthRemainders
public import BerryEsseen.Analysis.GaussianSupportEnvelope

/-! Expand the Gaussian contact functional through degree four in the
displacement and degrees two, one and one in the variance. All remainders
are uniform in the raw threshold. -/

@[expose] public section
noncomputable section
open BerryEsseen ProbabilityTheory Set
namespace Sharp.GaussianContact

private theorem d5_bound {v : ℝ} (hv : 0 < v) (x : ℝ) :
    |gaussianScaledD5 v x| ≤ (6/5)/(v^2*Real.sqrt v) := by
  have h := abs_gaussianDensityD4_le (x/Real.sqrt v)
  rw [gaussianScaledD5,abs_div,abs_of_pos (by positivity : 0 < v^2*Real.sqrt v)]
  exact div_le_div_of_nonneg_right (by linarith only [h,gaussianPDFReal_zero_lt_two_fifths])
    (by positivity)

private theorem spatial {v : ℝ} (hv : 0 < v) (H t : ℝ) :
    |gaussianScaledCDF v (H-t)-gaussianScaledCDF v H+t*gaussianScaledD1 v H
      - t^2/2*gaussianScaledD2 v H+t^3/6*gaussianScaledD3 v H
      - t^4/24*gaussianScaledD4 v H| ≤ ((6/5)/(v^2*Real.sqrt v))*|t|^5/120 := by
  have h := Sharp.abs_fourth_order_remainder_le H (H-t) ((6/5)/(v^2*Real.sqrt v))
    (fun x _ => hasDerivAt_gaussianScaledCDF_x v x)
    (fun x _ => hasDerivAt_gaussianScaledD1_x hv x)
    (fun x _ => hasDerivAt_gaussianScaledD2_x hv x)
    (fun x _ => hasDerivAt_gaussianScaledD3_x hv x)
    (fun x _ => hasDerivAt_gaussianScaledD4_x v x) (fun x _ => d5_bound hv x)
  simp only [sub_sub_cancel_left,abs_neg] at h
  convert h using 1
  congr 1
  ring

private theorem variance_first {v : ℝ} (hv : 0 < v) (x : ℝ) :
    |gaussianScaledD1 (v+1) x-gaussianScaledD1 v x-gaussianScaledD3 v x/2|
      ≤ (6/5)/(8*v^2*Real.sqrt v) := by
  have h1 (w : ℝ) (hw : w ∈ Icc v (v+1)) :=
    hasDerivAt_gaussianScaledD1_variance (hv.trans_le hw.1) x
  have h2 (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      HasDerivAt (fun q => gaussianScaledD3 q x/2) (gaussianScaledD5 w x/4) w := by
    convert (hasDerivAt_gaussianScaledD3_variance (hv.trans_le hw.1) x).div_const 2 using 1
    ring
  have hb (w : ℝ) (hw : w ∈ Icc v (v+1)) :
      |gaussianScaledD5 w x/4| ≤ ((6/5)/(v^2*Real.sqrt v))/4 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply (d5_bound (hv.trans_le hw.1) x).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    gcongr <;> exact hw.1
  have h := abs_first_order_remainder_le (show v ≤ v+1 by linarith) h1 h2 hb
  convert h using 1
  · congr 1; ring
  · ring

def normalized (v H t : ℝ) : ℝ :=
  v*Real.sqrt v*(gaussianScaledCDF v (H-t)-gaussianScaledCDF (v+1) H+
    t*gaussianScaledD1 (v+1) H-(t^2-1)/2*gaussianScaledD2 (v+1) H)

def mainTerm (v H t : ℝ) : ℝ :=
  -(t^3-3*t)/6*gaussianDensityD2 (H/Real.sqrt v) +
    (t^4-6*t^2+3)/(24*Real.sqrt v)*gaussianDensityD3 (H/Real.sqrt v)

def errorBound (v u : ℝ) : ℝ :=
  (6/5)*(u^5+15*u)/(120*v) + (51/20)*(3*u^2-2)/(48*v*Real.sqrt v)

theorem remainder {v : ℝ} (hv : 0 < v) (H t : ℝ) (ht : 1 ≤ t^2) :
    |normalized v H t-mainTerm v H t| ≤ errorBound v |t| := by
  let r := gaussianScaledCDF v (H-t)-gaussianScaledCDF v H+t*gaussianScaledD1 v H-
    t^2/2*gaussianScaledD2 v H+t^3/6*gaussianScaledD3 v H-t^4/24*gaussianScaledD4 v H
  let r₀ := gaussianScaledCDF (v+1) H-gaussianScaledCDF v H-
    gaussianScaledD2 v H/2-gaussianScaledD4 v H/8
  let r₁ := gaussianScaledD1 (v+1) H-gaussianScaledD1 v H-gaussianScaledD3 v H/2
  let r₂ := gaussianScaledD2 (v+1) H-gaussianScaledD2 v H-gaussianScaledD4 v H/2
  have hr : |r| ≤ _ := spatial hv H t
  have h₀ : |r₀| ≤ _ := gaussianScaled_variance_second_remainder hv H
  have h₁ : |r₁| ≤ _ := variance_first hv H
  have h₂ : |r₂| ≤ _ := gaussianScaled_D2_variance_first_remainder hv H
  have hs := Real.sqrt_pos.mpr hv
  have hsquare := Real.sq_sqrt hv.le
  have main : mainTerm v H t = v*Real.sqrt v *
      (-(t^3-3*t)/6*gaussianScaledD3 v H+(t^4-6*t^2+3)/24*gaussianScaledD4 v H) := by
    unfold mainTerm gaussianScaledD3 gaussianScaledD4
    field_simp [hv.ne',hs.ne']
    generalize hroot : Real.sqrt v = w at *
    rw [← hsquare]; ring
  have expand : normalized v H t-mainTerm v H t =
      v*Real.sqrt v*(r-r₀+t*r₁-(t^2-1)/2*r₂) := by
    rw [main]
    dsimp only [normalized,r,r₀,r₁,r₂]
    ring
  have sub (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)
  have tri : |r-r₀+t*r₁-(t^2-1)/2*r₂| ≤ |r| + |r₀| + |t| * |r₁| + (t^2-1)/2 * |r₂| := by
    calc
      _ ≤ |r-r₀+t*r₁| + |(t^2-1)/2*r₂| := sub _ _
      _ ≤ |r-r₀|+|t*r₁| + |(t^2-1)/2*r₂| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by
        rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t^2-1)/2)]
        linarith only [sub r r₀]
  rw [expand,abs_mul,abs_of_pos (mul_pos hv hs)]
  calc
    _ ≤ v*Real.sqrt v*(|r| + |r₀| + |t| * |r₁| + (t^2-1)/2 * |r₂|) := by gcongr
    _ ≤ v*Real.sqrt v*(((6/5)/(v^2*Real.sqrt v))*|t|^5/120+51/(960*v^3)+
        |t| *((6/5)/(8*v^2*Real.sqrt v))+(t^2-1)/2*(51/(160*v^3))) := by gcongr
    _ = _ := by
      unfold errorBound
      rw [sq_abs]
      field_simp [hv.ne',hs.ne']
      generalize hroot : Real.sqrt v = w at *
      rw [← hsquare]; ring

end Sharp.GaussianContact
