module

public import BerryEsseen.Analysis.GaussianFifthRemainders

/-!
# Exact fifth-order cancellation and its error budget

The predecessor variance v is positive and H,t remain raw coordinates.
The error budget retains the manuscript constants. The assumption |t|>√3
will enter later; here the weaker t²≥1 suffices for the error estimate.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

def gaussianFifthA (t : ℝ) : ℝ := (t^3-3*t)/6
def gaussianFifthB (v t : ℝ) : ℝ := (t^4-6*t^2+3)/(24*Real.sqrt v)
def gaussianFifthD (v t : ℝ) : ℝ := (t^5-15*t)/(120*v)

/-- The manuscript's E⁽⁵⁾, writing v^(3/2) as v√v for positive v. -/
def gaussianFifthError (v u : ℝ) : ℝ :=
  51*u^6/(14400*(v*Real.sqrt v)) +
  51*(3*u^2-2)/(960*(v*Real.sqrt v)) + u/(8*v^2)

/-- The Gaussian term normalized by the predecessor factor v√v. -/
def gaussianFifthNormalized (v H t : ℝ) : ℝ :=
  v*Real.sqrt v*(gaussianScaledCDF v (H-t)-gaussianScaledCDF (v+1) H +
    t*gaussianScaledD1 (v+1) H-(t^2-1)/2*gaussianScaledD2 (v+1) H)

def gaussianFifthMain (v H t : ℝ) : ℝ :=
  -gaussianFifthA t * gaussianDensityD2 (H/Real.sqrt v) +
    gaussianFifthB v t * gaussianDensityD3 (H/Real.sqrt v) -
    gaussianFifthD v t * gaussianDensityD4 (H/Real.sqrt v)

/-- Conversion from spatial derivatives to the dimensionless Hermite terms. -/
theorem gaussianFifthMain_eq_scaled {v : ℝ} (hv : 0 < v) (H t : ℝ) :
    gaussianFifthMain v H t = v*Real.sqrt v *
      (-(t^3-3*t)/6*gaussianScaledD3 v H +
        (t^4-6*t^2+3)/24*gaussianScaledD4 v H -
        (t^5-15*t)/120*gaussianScaledD5 v H) := by
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsq := Real.sq_sqrt hv.le
  unfold gaussianFifthMain gaussianFifthA gaussianFifthB gaussianFifthD
    gaussianScaledD3 gaussianScaledD4 gaussianScaledD5
  field_simp [hv.ne', hs.ne']
  generalize hroot : Real.sqrt v = q at *
  rw [← hsq]
  ring

/-- The four separate Taylor remainders combine into the stated E⁽⁵⁾ budget.
The coefficient t²-1 is nonnegative under the displayed hypothesis. -/
theorem abs_gaussianFifthNormalized_sub_main_le {v : ℝ} (hv : 0 < v)
    (H t : ℝ) (ht : 1 ≤ t^2) :
    |gaussianFifthNormalized v H t-gaussianFifthMain v H t| ≤
      gaussianFifthError v |t| := by
  let r := gaussianScaledCDF v (H-t)-gaussianScaledCDF v H+t*gaussianScaledD1 v H -
    t^2/2*gaussianScaledD2 v H+t^3/6*gaussianScaledD3 v H -
    t^4/24*gaussianScaledD4 v H+t^5/120*gaussianScaledD5 v H
  let r0 := gaussianScaledCDF (v+1) H-gaussianScaledCDF v H -
    gaussianScaledD2 v H/2-gaussianScaledD4 v H/8
  let r1 := gaussianScaledD1 (v+1) H-gaussianScaledD1 v H -
    gaussianScaledD3 v H/2-gaussianScaledD5 v H/8
  let r2 := gaussianScaledD2 (v+1) H-gaussianScaledD2 v H-gaussianScaledD4 v H/2
  have hr : |r| ≤ 51*|t|^6/(14400*v^3) := gaussianScaled_spatial_fifth_remainder hv H t
  have h0 : |r0| ≤ 51/(960*v^3) := gaussianScaled_variance_second_remainder hv H
  have h1 : |r1| ≤ 1/(8*v^3*Real.sqrt v) := gaussianScaled_D1_variance_second_remainder hv H
  have h2 : |r2| ≤ 51/(160*v^3) := gaussianScaled_D2_variance_first_remainder hv H
  have he : gaussianFifthNormalized v H t-gaussianFifthMain v H t =
      v*Real.sqrt v*(r-r0+t*r1-(t^2-1)/2*r2) := by
    rw [gaussianFifthMain_eq_scaled hv H t]
    dsimp only [gaussianFifthNormalized, r, r0, r1, r2]
    ring
  have hsub (a b : ℝ) : |a-b| ≤ |a|+|b| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
  have htri : |r-r0+t*r1-(t^2-1)/2*r2| ≤
      |r| +|r0| +|t| *|r1| +(t^2-1)/2*|r2| := by
    calc
      _ ≤ |r-r0+t*r1| +|(t^2-1)/2*r2| := hsub _ _
      _ ≤ |r-r0| +|t*r1| +|(t^2-1)/2*r2| := by gcongr; exact abs_add_le _ _
      _ ≤ |r| +|r0| +|t*r1| +|(t^2-1)/2*r2| := by gcongr; exact hsub _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t^2-1)/2)]
  have hs : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hsq := Real.sq_sqrt hv.le
  rw [he, abs_mul, abs_of_pos (mul_pos hv hs)]
  calc
    _ ≤ v*Real.sqrt v*(|r| +|r0| +|t| *|r1| +(t^2-1)/2*|r2|) :=
      mul_le_mul_of_nonneg_left htri (by positivity)
    _ ≤ v*Real.sqrt v*(51*|t|^6/(14400*v^3)+51/(960*v^3) +
        |t| *(1/(8*v^3*Real.sqrt v))+(t^2-1)/2*(51/(160*v^3))) := by
      gcongr
    _ = gaussianFifthError v |t| := by
      unfold gaussianFifthError
      rw [sq_abs]
      field_simp [hv.ne', hs.ne']
      generalize hroot : Real.sqrt v = q at *
      rw [← hsq]
      ring

end BerryEsseen
