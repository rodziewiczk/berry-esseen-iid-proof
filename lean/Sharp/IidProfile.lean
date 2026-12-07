module

public import Sharp.SignMoments
public import Sharp.CenteredMoments
public import Sharp.ClosedEvents
public import Sharp.StaircaseProfile
public import Sharp.CountFourthMoment

/-! Apply a certified staircase polynomial to the original iid distribution.
Only the right endpoint of the probability strip enters the incoming-mass
tests. The polynomial is integrated on the coupled fixed-count space. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.IidCounts

def scaledMoment (P : ProbabilityMeasure ℝ) (n k : ℕ) (c : ℝ) (j : ℕ) : ℝ :=
  ∫ ω, (noise k ω/c)^j ∂law P (gap P) n

theorem profile_cdf {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    {H u c a b A h : ℝ} (hc : 0 < c) (hp : 0 < p P) (hph : p P ≤ h) (hh : h < 1)
    (coord : (k:ℝ)+u = n*p P + H/gap P)
    (h₀ : ∀ᵐ x ∂lowerNoise P (gap P), x ≤ a) (h₁ : ∀ᵐ x ∂upperNoise P (gap P), -b ≤ x)
    (hsep : c ≤ 1-(a+b)) (hl : ∀ᵐ x ∂lowerNoise P (gap P), |x| ≤ A)
    (hr : ∀ᵐ x ∂upperNoise P (gap P), |x| ≤ A)
    {poly : Quartic ℚ} {R : ℚ} {cuts : ProfileCuts} (tested : staircaseCheck poly R cuts = true)
    (ratios : ∀ j, k < j → j ≤ n → binomialMass n j h ≤ R*binomialMass n k h) :
    closedCDF (normalizedSumLaw P n) (H/Real.sqrt n) - ∑ j ∈ Finset.range (k+1), binomialMass n j (p P) ≤
      binomialMass n k (p P) * Phase.momentCost poly.real (-u/c)
        (scaledMoment P n k c 2) (scaledMoment P n k c 3) (scaledMoment P n k c 4) := by
  let μ := law P (gap P) n
  let w (j : ℕ) := binomialMass n j (p P)
  let X := fun ω : Fin n → ℝ × ℝ => noise k ω/c
  obtain ⟨hm₀,hm₁⟩ := noise_means hP
  obtain ⟨hi,hmean,_,_,_⟩ := commonNoiseSum_moments_up_to_four _ _ hl hr hm₀ hm₁ n k hk
  have intX (j : ℕ) : Integrable (fun ω => X ω^j) μ := by
    simp only [X,div_pow]; exact (hi j).div_const _
  have meanX : ∫ ω, X ω ∂μ = 0 := by
    dsimp only [X]; rw [integral_div]; change _/c = 0; rw [show ∫ ω, noise k ω ∂μ = 0 from hmean, zero_div]
  obtain ⟨hiP,hcost⟩ := Phase.centered_moments poly.real (-u/c) X (fun j _ _ => intX j) meanX
  have hq : 0 < 1-p P := by linarith
  have nonneg (j : ℕ) : 0 ≤ w j := by unfold w binomialMass; positivity
  have choosePos : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have pos : 0 < w k := by unfold w binomialMass; positivity
  have hR : 0 ≤ (R:ℝ) := by
    have t := tested
    simp only [staircaseCheck,Bool.and_eq_true_iff,decide_eq_true_eq] at t
    exact_mod_cast t.1.1.1.1
  have hstep := spacing P (gap P) n h₀ h₁ hsep
  have bound := integral_mono_ae
    (integrable_weightedCountDiscrepancy (μ := μ) n k w position measurable_position (k+u))
    (hiP.const_mul (w k)) (by
      filter_upwards [hstep] with ω hs
      apply (countDiscrepancy_le_staircase n k w (fun j => position j ω) c R (k+u) hk hc
        (fun j _ => nonneg j) pos hR (fun j hj hjn => binomial_incoming_from_endpoint hj.le hjn hp.le hph hh
          (hp.trans_le hph) (ratios j hj hjn)) hs).trans
      apply mul_le_mul_of_nonneg_left _ pos.le
      let v := position k ω - (k+u)
      have e : v/c = -u/c + X ω := by
        dsimp only [v,position,noise,BerryEsseen.commonCountPosition,X]; ring
      have h := staircaseCheck_sound tested (v/c)
      rw [← e]
      simpa only [incomingFloorReward,neg_div,div_pos_iff_of_pos_right hc,v] using h)
  rw [integral_weightedCountDiscrepancy n k hk w position measurable_position (k+u),
    integral_const_mul, hcost] at bound
  rw [cdf_at_phase P hn (gap_pos hP) k coord]
  exact bound

end Sharp.IidCounts
