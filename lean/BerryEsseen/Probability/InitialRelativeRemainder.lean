module

public import BerryEsseen.Probability.HighMomentInitialization
public import BerryEsseen.Analysis.InitialBoxFourierBounds
public import BerryEsseen.Probability.SupportSensitiveK1
public import BerryEsseen.Probability.UnlicensedRemainderCell
public import BerryEsseen.Analysis.RadialFourthMoment

/-!
# A relative remainder estimate throughout weak induction

On each interval of third absolute moments of width 1/20 we retain the
support radius 96/25 in the fourth-moment and K₁ bounds. The table gives
outward thousandth bounds for the absolute signed second and third moments.
The first comes from the rho-beta inequality. The second uses the smaller
of the third-moment ceiling and the Pearson bound from the fourth moment.

The checker below verifies the inequalities licensing both table entries
and compares the four conservation corners with 88/5 times the left
endpoint. The floor of twenty times the actual third moment selects a row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

private def relativeRadius : ℝ := 96/25
private def relativeFourth (r : ℝ) : ℝ :=
  1 + ((relativeRadius+1)^2 / (relativeRadius+1/2))*(r-1)

private def relativeMomentTicks : ℕ → ℕ × ℕ
  | 20 => (181,520)
  | 21 => (254,735)
  | 22 => (308,900)
  | 23 => (352,1039)
  | 24 => (390,1162)
  | 25 => (423,1273)
  | 26 => (452,1350)
  | 27 => (479,1400)
  | 28 => (504,1450)
  | 29 => (526,1500)
  | 30 => (547,1550)
  | 31 => (566,1600)
  | 32 => (584,1650)
  | 33 => (601,1700)
  | 34 => (616,1750)
  | 35 => (631,1800)
  | 36 => (645,1850)
  | _ => (0,0)

private def relativeCap (l r b g : ℝ) : ℝ :=
  unlicensedCellCap b (-g) (relativeFourth r)
    (-3*signedRhoBetaUpper l r b - supportK1Radius relativeRadius r)
    (-3*signedRhoBetaLower l r (-b) + supportK1Radius relativeRadius r)
    12 (1/4) (4097/10000) (167/400) l r

private def relativeRowValid (l r b g : ℝ) : Prop :=
  b ∈ Ico 0 1 ∧ r^2*(1-b^2) < (1+b^2)^2 ∧ 0 ≤ g ∧
    (r ≤ g ∨ relativeFourth r - 1 ≤ g^2) ∧ relativeCap l r b g < (88/5)*l

set_option maxHeartbeats 800000 in
private theorem relativeRows_checked (i : ℕ) (hl : 20 ≤ i) (hu : i ≤ 36) :
    relativeRowValid ((i : ℝ)/20) (((i : ℝ)+1)/20)
      (((relativeMomentTicks i).1 : ℝ)/1000) (((relativeMomentTicks i).2 : ℝ)/1000) := by
  interval_cases i <;>
    norm_num [relativeRowValid, relativeMomentTicks, relativeFourth, relativeCap,
      relativeRadius, unlicensedCellCap, remainderFourCornerCap, remainderCornerCap,
      unlicensedRemainderA, fourCornerB, signedRhoBetaUpper, signedRhoBetaLower,
      supportK1Radius, max_def, min_def, Set.mem_Ico]

private theorem relativeRow_sound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (n : ℕ) (H c : ℝ)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ relativeRadius)
    (hc : 4097/10000 ≤ c) (hc' : c ≤ 167/400)
    (hF : |fourierRemainderE P n H| ≤ 12+(1/4)*|H|)
    {l r b g : ℝ} (hrow : relativeRowValid l r b g)
    (hl : 0 < l) (hrho : thirdAbsoluteMoment P ∈ Icc l r) (hr : r ≤ 37/20) :
    conservationRemainder P n H c < (88/5)*thirdAbsoluteMoment P := by
  obtain ⟨hb0,hb1,hg0,hgBound,hcap⟩ := hrow
  have hb := (hP.abs_signedSecondMoment_lt_of_rho_le hrho.2 hb0 hb1).le
  have hM : fourthMoment P ≤ relativeFourth r := by
    apply (hP.fourthMoment_le_radial hS).trans
    unfold relativeFourth
    gcongr
    · norm_num [relativeRadius]
    · exact hrho.2
  have hgamma : |thirdSignedMoment P| ≤ g := by
    rcases hgBound with h | h
    · exact (abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans (hrho.2.trans h)
    · exact (hP.abs_thirdSignedMoment_le_sqrt_sub_one (integrable_fourth_of_ae_abs_le hS) hM).2.trans
        (Real.sqrt_le_iff.mpr ⟨hg0,h⟩)
  have hg := (abs_le.mp hgamma).1
  have hk := hP.k1Moment_mem_Icc_of_support_signed_cell hS (by norm_num [relativeRadius])
    hl.le hrho.1 hrho.2 hr (abs_le.mp hb).1 (abs_le.mp hb).2
  have hR := hP.conservationRemainder_le_unlicensedCell n H c hS (by norm_num [relativeRadius])
    hb hg hM hk.1 hk.2 (by norm_num) hc hc' hl hrho.1 hrho.2 hF
  exact (hR.trans_lt hcap).trans_le (mul_le_mul_of_nonneg_left hrho.1 (by norm_num))

/-- The relative estimate is uniform for every attaining law at every index
of the weak induction, including n = 43. -/
theorem initialOptimizer_remainder_lt_relative {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant)
    (hC : esseenConstant ≤ optimalConstant n) :
    conservationRemainder P n H (optimalConstant n) < (88/5)*thirdAbsoluteMoment P := by
  obtain ⟨hr,hs,_,hm,_,_,hc,_⟩ := initial_optimizer_bounds hP n hn H hmax hpred hC
  have hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ relativeRadius := by
    have hae : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
      rw [ae_iff]
      exact Measure.measure_compl_support
    filter_upwards [hae] with x hx
    exact (abs_lt.mpr (hs hx)).le
  have hs4 : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 4 := hS.mono fun _ hx =>
    hx.trans (by norm_num [relativeRadius])
  have hF := hP.initialBox_fourierRemainder_le_rational hn H hs4 (hm.trans (by norm_num)) hr.le
  let i := ⌊20*thirdAbsoluteMoment P⌋₊
  have h0 := hP.thirdAbsoluteMoment_ge_one
  have hlo : (i : ℝ) ≤ 20*thirdAbsoluteMoment P := Nat.floor_le (by linarith)
  have hhi : 20*thirdAbsoluteMoment P < (i : ℝ)+1 := Nat.lt_floor_add_one _
  have hlow : 20 ≤ i := by
    by_contra! h
    have hi : (i : ℝ) ≤ 19 := by exact_mod_cast (by omega : i ≤ 19)
    linarith
  have hupp : i ≤ 36 := by
    by_contra! h
    have hi : 37 ≤ (i : ℝ) := by exact_mod_cast (by omega : 37 ≤ i)
    linarith
  have hi₁ : 20 ≤ (i:ℝ) := by exact_mod_cast hlow
  have hi₂ : (i:ℝ) ≤ 36 := by exact_mod_cast hupp
  exact relativeRow_sound hP n H _ hS (certConstCE_lower.le.trans hC) hc.le hF
    (relativeRows_checked i hlow hupp) (by linarith) ⟨by linarith,by linarith⟩ (by linarith)

end BerryEsseen
