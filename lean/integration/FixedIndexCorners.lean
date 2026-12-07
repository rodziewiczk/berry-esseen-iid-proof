module

public import integration.RoundedMoments
public import integration.FixedIndexBudget

/-! The four score–moment corners in the conservation checker. We keep
the law, rounded moments, Fourier error and raw threshold fixed while
moving the score and the test moment to the ends of their intervals. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory ProbabilityTheory
namespace Sharp.ConservationBudget

private theorem affine_endpoint {l x h : ℝ} (inside : x ∈ Set.Icc l h) (s : ℝ) :
    ∃ e, (e = l ∨ e = h) ∧ s*x ≤ s*e := by
  rcases le_total 0 s with pos | neg
  · exact ⟨h, Or.inr rfl, mul_le_mul_of_nonneg_left inside.2 pos⟩
  · exact ⟨l, Or.inl rfl, mul_le_mul_of_nonpos_left inside.1 neg⟩

/-- At the actual moment one of the two slopes realizes the feedback
charge. At each endpoint the checker uses the smaller charge. -/
private theorem feedback_slope {eta : ℝ} (h : eta ≤ 1) (r d : ℝ) :
    ∃ k, feedback eta r d = k*(4095/10000*r-d/15) ∧
      ∀ t, feedback eta t d ≤ k*(4095/10000*t-d/15) := by
  have branches (t : ℝ) : feedback eta t d =
      min (eta*(4095/10000*t-d/15)) (4095/10000*t-d/15) := by
    dsimp only [feedback]
    split_ifs with pos
    · exact (min_eq_left (by nlinarith only [mul_nonneg (sub_nonneg.mpr h) pos])).symm
    · exact (min_eq_right (by nlinarith only
        [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) (le_of_not_ge pos)])).symm
  by_cases pos : 0 ≤ 4095/10000*r-d/15
  · exact ⟨eta, by simp [feedback,pos], fun t => (branches t).le.trans (min_le_left _ _)⟩
  · exact ⟨1, by simp [feedback,pos], fun t => by
      rw [one_mul]; exact (branches t).le.trans (min_le_right _ _)⟩

/-- Evaluate the actual remainder with a variable test moment and score.
At the law's third absolute moment this recovers its conservation
remainder, including the original signed Fourier error. -/
def atMomentAt (n : ℕ) (P : ProbabilityMeasure ℝ) (H c r : ℝ) : ℝ :=
  let phi := gaussianPDFReal 0 1 (H/Real.sqrt n)
  c*(RoundedSupport.expectation P (ContactCubic.payoff r (signedSecondMoment P))-r/2) +
    H*(c*k1Moment P+phi*supportGapOmega P) -
    H^2*(c*r+thirdSignedMoment P*phi/2) + fourierRemainderE P n H

/-- On the first pass set the charge weight to zero. On later passes
set it to H²/2. One of the four original corners always dominates, even
when the sign of the curvature correction changes inside the cell. -/
theorem exists_corner_at (n : ℕ) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {C H c₀ c₁ r₀ r₁ eta d weight : ℝ}
    (score : C ∈ Set.Icc c₀ c₁) (moment : thirdAbsoluteMoment P ∈ Set.Icc r₀ r₁)
    (density : eta ≤ 1) (hw : 0 ≤ weight) :
    ∃ c r, (c = c₀ ∨ c = c₁) ∧ (r = r₀ ∨ r = r₁) ∧
      conservationRemainder P n H C - weight*feedback eta (thirdAbsoluteMoment P) d ≤
      atMomentAt n P H c r - weight*feedback eta r d := by
  let rho := thirdAbsoluteMoment P
  let a := 3*signedSecondMoment P*RoundedSupport.expectation P id -
    RoundedSupport.expectation P (fun t => |t|^3) + H*k1Moment P
  let b := 3*RoundedSupport.expectation P (fun t => t^2)/2 - 1/2 - H^2
  let phi := gaussianPDFReal 0 1 (H/Real.sqrt n)
  let other := H*phi*supportGapOmega P-H^2*thirdSignedMoment P*phi/2+fourierRemainderE P n H
  have form (c r : ℝ) : atMomentAt n P H c r = c*(a+b*r)+other := by
    unfold atMomentAt
    rw [RoundedSupport.payoff_expectation law compact]
    dsimp only [a,b,other,phi]
    ring
  have actual : atMomentAt n P H C rho = conservationRemainder P n H C := by
    unfold atMomentAt conservationRemainder
    rw [show rho = thirdAbsoluteMoment P from rfl, RoundedSupport.conservation_constant law compact]
  obtain ⟨c,hc,gainC⟩ := affine_endpoint score (a+b*rho)
  obtain ⟨k,atRho,atEnd⟩ := feedback_slope density rho d
  obtain ⟨r,hr,gainR⟩ := affine_endpoint moment (c*b-weight*k*(4095/10000))
  refine ⟨c,r,hc,hr,?_⟩
  rw [←actual,form,form]
  change _ - weight*feedback eta rho d ≤ _
  rw [atRho]
  change (c*b-weight*k*(4095/10000))*rho ≤ _ at gainR
  nlinarith only [gainC,gainR,mul_le_mul_of_nonneg_left (atEnd r) hw]

/-- On every feedback pass at least one corner retains enough budget
for the actual defect at the original threshold. The other coordinates
of the law have not been independently reselected at that corner. -/
theorem refined_corner_at {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FixedIndex.FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) {c₀ c₁ r₀ r₁ radius d : ℝ}
    (score : optimalConstant n ∈ Set.Icc c₀ c₁)
    (moment : thirdAbsoluteMoment P ∈ Set.Icc r₀ r₁)
    (threshold : |H| ≤ radius) (paid : supportGapDefect P ≤ d) :
    ∃ c r, (c = c₀ ∨ c = c₁) ∧ (r = r₀ ∨ r = r₁) ∧
      (997/15000)*(n:ℝ)*supportGapDefect P ≤
      atMomentAt n P H c r - H^2/2*feedback (densityFloorAt n radius) r d := by
  have density : densityFloorAt n radius ≤ 1 :=
    (density_floor_at (Nat.cast_pos.mpr hn) threshold).2.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  obtain ⟨c,r,hc,hr,corner⟩ := exists_corner_at n (H:=H) (d:=d) (weight:=H^2/2)
    f.law f.compact score moment density (by positivity)
  have charge := (f.conservation hn bad).refine threshold paid
  exact ⟨c,r,hc,hr,by linarith only [charge,corner]⟩

end Sharp.ConservationBudget
