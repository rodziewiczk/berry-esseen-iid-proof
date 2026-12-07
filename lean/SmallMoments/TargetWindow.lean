module

public import SmallMoments.Target
public import SmallMoments.Partition
public import BerryEsseen.Probability.PositiveReduction

/-! A terminal comparison between the staircase and the Gaussian CDF.
The three elementary exits are a large absolute moment, a left Cantelli
tail and a right Gaussian tail. -/

@[expose] public section
noncomputable section
open MeasureTheory
namespace Sharp.SmallMoments.Target
open BerryEsseen

theorem outside (q : Target) (v : q.valid = true)
    {P : ProbabilityMeasure ℝ} (hp : StandardizedLaw P) {t : ℝ}
    (out : (q.cap:ℝ) ≤ thirdAbsoluteMoment P ∨ t ≤ (q.L:ℝ) ∨ (q.H:ℝ) ≤ t) :
    rawSumCDF P q.n t - gaussianCDF (t / Real.sqrt q.n) ≤ (q.k:ℝ) * thirdAbsoluteMoment P := by
  obtain ⟨hn,hk,_,_,_,_,hL,_,hCap,hLeft,hRight⟩ := of_decide_eq_true v
  have kr : (0:ℝ) < q.k := by exact_mod_cast hk
  have nr : (0:ℝ) < q.n := by exact_mod_cast hn
  have one := hp.thirdAbsoluteMoment_ge_one
  have pay : (q.k:ℝ) ≤ q.k * thirdAbsoluteMoment P := by
    simpa using mul_le_mul_of_nonneg_left one kr.le
  have mass := rawSumCDF_le_one P q.n t
  have normal := gaussianCDF_nonneg (t/Real.sqrt q.n)
  rcases out with large|left|right
  · have H : (1:ℝ) ≤ q.k * q.cap := by exact_mod_cast hCap
    exact (sub_le_self _ normal).trans (mass.trans (H.trans (mul_le_mul_of_nonneg_left large kr.le)))
  · have lr : (q.L:ℝ) < 0 := by exact_mod_cast hL
    have T : t ≤ 0 := left.trans lr.le
    have cantelli := hp.rawSumCDF_le_cantelli_neg hn T
    have sq : (q.L:ℝ)^2 ≤ t^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr left) (show 0 ≤ -t-q.L by linarith)]
    have den : (0:ℝ) < q.n + (q.L:ℝ)^2 := by positivity
    have L : (q.n:ℝ)/(q.n+(q.L:ℝ)^2) ≤ (q.k:ℝ) := by exact_mod_cast hLeft
    exact (sub_le_self _ normal).trans (cantelli.trans ((div_le_div_of_nonneg_left nr.le den
      (add_le_add (le_refl _) sq)).trans (L.trans pay)))
  · have anchor : (1:ℝ) - (gaussianCDFRatLower 6 (q.arg q.H):ℚ) ≤ q.k := by exact_mod_cast hRight
    have rightR : ((q.H:ℚ):ℝ) ≤ t := by exact_mod_cast right
    have comp := (q.arg_lower v (q.H:ℚ)).trans
      (div_le_div_of_nonneg_right rightR (Real.sqrt_nonneg _))
    have low := (gaussianCDFRatLower_le 6 (q.arg q.H)).trans (gaussianCDF_mono comp)
    linarith only [mass,anchor,low,pay]

end Sharp.SmallMoments.Target
