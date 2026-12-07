module

public import Sharp.CountMomentSegment
public import Sharp.ProfileGeometry

/-! One fixed-jump comparison for all four polynomial families. The two
conditional laws determine the cubic and quartic moments. What remains for
an enclosing box is to verify separation, the variance triangle, and the
Gaussian allowance at its actual threshold. -/

@[expose] public section
noncomputable section
namespace Sharp

theorem exists_weighted_interpolation {a lo hi v : ℝ} (hl : a*lo ≤ v) (hu : v ≤ a*hi) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, v = a*interpolate t lo hi := by
  have hn : 0 ≤ a*(hi-lo) := by linarith only [hl,hu]
  obtain hz | hp := hn.eq_or_lt
  · refine ⟨0,⟨by norm_num,by norm_num⟩,?_⟩
    simp only [interpolate,sub_zero,one_mul,zero_mul,add_zero]
    linarith only [hl,hu,hz]
  let t := (v-a*lo)/(a*(hi-lo))
  have he : t*(a*(hi-lo)) = v-a*lo := div_mul_cancel₀ _ hp.ne'
  exact ⟨t,⟨div_nonneg (sub_nonneg.mpr hl) hn,(div_le_one hp).mpr (by linarith only [hu])⟩,
    by dsimp only [interpolate]; linarith only [he]⟩

namespace IidCounts
open BerryEsseen MeasureTheory

/-- Convert a checked phase and checked step profile to a CDF bound.
The same physical conditional skew is used in each sign's noise and price.
The normalization premise bounds only the binomial and Gaussian reference,
the measured third moment, and the price. It contains no iid-sum CDF. -/
theorem fixed_jump_discrepancy {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {H u c a b A h : ℝ} (hc : 0 < c) (hp : 0 < p P) (hph : p P ≤ h) (hh : h < 1)
    (coord : (k:ℝ)+u = n*p P + H/gap P)
    (h₀ : ∀ᵐ x ∂lowerNoise P (gap P), x ≤ a) (h₁ : ∀ᵐ x ∂upperNoise P (gap P), -b ≤ x)
    (hsep : c ≤ 1-(a+b)) (hl : ∀ᵐ x ∂lowerNoise P (gap P), |x| ≤ A)
    (hr : ∀ᵐ x ∂upperNoise P (gap P), |x| ≤ A)
    {s : Phase} (checked : s.check = true) (hy : -u/c ∈ Set.Icc (s.left:ℝ) s.right)
    {R : ℚ} {cuts : ProfileCuts} (tested : staircaseCheck s.majorant R cuts = true)
    (ratios : ∀ j, k < j → j ≤ n → binomialMass n j h ≤ R*binomialMass n k h)
    (ll : s.lowerCluster.skewLo ≤ s.lowerCluster.skewHi) (uu : s.upperCluster.skewLo ≤ s.upperCluster.skewHi)
    (sl : ∀ᵐ x ∂lowerNoise P (gap P), x/c ∈ Set.Icc (s.lowerCluster.skewLo:ℝ) s.lowerCluster.skewHi)
    (su : ∀ᵐ x ∂upperNoise P (gap P), x/c ∈ Set.Icc (s.upperCluster.skewLo:ℝ) s.upperCluster.skewHi)
    {wl wu : ℝ} (wl₀ : 0 ≤ wl) (wu₀ : 0 ≤ wu) (budget : wl+wu ≤ 1) :
    let m₀ := conditionalMoment (lowerNoise P (gap P)) c
    let m₁ := conditionalMoment (upperNoise P (gap P)) c
    let π := binomialMass n k (p P)
    let F := ∑ j ∈ Finset.range (k+1), binomialMass n j (p P)
    let limit := gaussianCDF (H/Real.sqrt n) + esseenConstant*thirdAbsoluteMoment P/Real.sqrt n
    ((n-k:ℕ):ℝ)*m₀ 2 ∈ Set.Icc (wl*s.lowerCluster.varianceLo) (wl*s.lowerCluster.varianceHi) →
    (k:ℝ)*m₁ 2 ∈ Set.Icc (wu*s.upperCluster.varianceLo) (wu*s.upperCluster.varianceHi) →
    (∀ tl ∈ Set.Icc (0:ℝ) 1, ∀ tu ∈ Set.Icc (0:ℝ) 1,
      m₀ 3 = m₀ 2*s.lowerCluster.skewAt tl → m₁ 3 = m₁ 2*s.upperCluster.skewAt tu →
      F+π*(s.allowance (-u/c) -
        (wl*s.lowerCluster.amount*s.lowerCluster.priceAt tl + wu*s.upperCluster.amount*s.upperCluster.priceAt tu)) ≤ limit) →
    closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) - gaussianCDF (H/Real.sqrt n) ≤
      esseenConstant*thirdAbsoluteMoment P/Real.sqrt n := by
  intro m₀ m₁ π F limit lv uv normalization
  obtain ⟨tl,htl,tu,htu,skl,sku,ms,mt,mf⟩ :=
    actual_moment_segments hP hk hc s.lowerCluster s.upperCluster hl hr ll uu sl su
  obtain ⟨vl,hvl,el⟩ := exists_weighted_interpolation lv.1 lv.2
  obtain ⟨vu,hvu,eu⟩ := exists_weighted_interpolation uv.1 uv.2
  change ((n-k:ℕ):ℝ)*conditionalMoment _ _ 2 = wl*s.lowerCluster.varianceAt vl at el
  change (k:ℝ)*conditionalMoment _ _ 2 = wu*s.upperCluster.varianceAt vu at eu
  rw [el,eu] at ms mt mf
  have cost := Phase.two_cluster_bound checked hy wl₀ wu₀ budget hvl hvu htl htu ms mt mf le_rfl
  have baseline := normalization tl htl tu htu skl sku
  have upper := profile_cdf hP hn hk hc hp hph hh coord h₀ h₁ hsep hl hr tested ratios
  have hq : 0 ≤ 1-p P := by linarith
  have mass : 0 ≤ π := by unfold π binomialMass; positivity
  obtain ⟨_,positiveL,positiveU⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp checked).1
  have hl' : 0 ≤ (s.lowerCluster.amount:ℝ) := by exact_mod_cast positiveL.le
  have hu' : 0 ≤ (s.upperCluster.amount:ℝ) := by exact_mod_cast positiveU.le
  have cost' : Phase.momentCost s.majorant.real (-u/c) (scaledMoment P n k c 2)
      (scaledMoment P n k c 3) (scaledMoment P n k c 4) ≤ s.allowance (-u/c) -
      (wl*s.lowerCluster.amount*s.lowerCluster.priceAt tl+wu*s.upperCluster.amount*s.upperCluster.priceAt tu) := by
    linarith only [cost,mul_nonneg wl₀ hl',mul_nonneg wu₀ hu']
  have total := upper.trans (mul_le_mul_of_nonneg_left cost' mass)
  dsimp only [limit,F,π] at baseline total
  linarith only [baseline,total]

end IidCounts
end Sharp
