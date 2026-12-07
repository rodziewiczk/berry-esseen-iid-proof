module

public import BerryEsseen.Analysis.SupportGapIntegration

/-! The rounded zero-bias point used by the manuscript. On each open
bounded gap it takes the right endpoint, including when that endpoint
is an atom. Support points keep their own value. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.RoundedSupport

def point (P : ProbabilityMeasure ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ g : BoundedSupportGap P, t ∈ Ioo g.left g.right then h.choose.right else t

theorem in_gap {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P)
    {t : ℝ} (h : t ∈ Ioo g.left g.right) : point P t = g.right := by
  classical
  have ex : ∃ g : BoundedSupportGap P, t ∈ Ioo g.left g.right := ⟨g,h⟩
  simpa only [point,dite_eq_left ex] using congrArg BoundedSupportGap.right
    (ex.choose.eq_of_mem g ex.choose_spec h)

theorem on_support {P : ProbabilityMeasure ℝ} {t : ℝ}
    (h : t ∈ (P:Measure ℝ).support) : point P t = t := by
  classical
  exact dite_eq_right (fun ⟨g,hg⟩ => g.not_mem_support hg h)

theorem monotone (P : ProbabilityMeasure ℝ) : Monotone (point P) := by
  intro t u hu
  have above (x : ℝ) : x ≤ point P x := by
    unfold point
    split_ifs with ex
    · exact ex.choose_spec.2.le
    · exact le_rfl
  by_cases ex : ∃ g : BoundedSupportGap P, t ∈ Ioo g.left g.right
  · obtain ⟨g,ht⟩ := ex
    rw [in_gap g ht]
    rcases le_or_gt g.right u with done | inside
    · exact done.trans (above u)
    · rw [in_gap g ⟨ht.1.trans_le hu,inside⟩]
  · simpa only [point,dite_eq_right ex] using hu.trans (above u)

theorem in_support_of_weight {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {t : ℝ} (weight : zeroBiasDensity P t ≠ 0) : point P t ∈ (P:Measure ℝ).support := by
  by_cases member : t ∈ (P:Measure ℝ).support
  · rwa [on_support member]
  by_cases ex : ∃ g : BoundedSupportGap P, t ∈ Ioo g.left g.right
  · obtain ⟨g,h⟩ := ex
    rw [in_gap g h]
    exact g.right_mem
  exact (weight (law.zeroBiasDensity_eq_zero_outside_support_and_gaps member
    (fun g hg => ex ⟨g,hg⟩))).elim

def expectation (P : ProbabilityMeasure ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t : ℝ, zeroBiasDensity P t * f (point P t)

theorem integrable {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t => zeroBiasDensity P t*f (point P t)) := by
  obtain ⟨M, bound⟩ := compact.exists_bound_of_continuousOn hf.continuousOn
  have density := law.integral_zeroBiasDensity.1
  apply (density.mul_const M).mono' (density.aestronglyMeasurable.mul
    (hf.measurable.comp (monotone P).measurable).aestronglyMeasurable)
  filter_upwards with t
  by_cases zero : zeroBiasDensity P t = 0
  · simp [zero]
  · change ‖zeroBiasDensity P t*f (point P t)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (law.zeroBiasDensity_nonneg t)]
    exact mul_le_mul_of_nonneg_left (bound _ (in_support_of_weight law zero)) (law.zeroBiasDensity_nonneg t)

theorem unit_mass {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) :
    expectation P (fun _ => 1) = 1 := by
  simpa [expectation] using law.integral_zeroBiasDensity.2.2.2

/-- Every smooth-payoff correction is an integral on the actual gaps,
including for laws with infinitely many gaps or support of positive length. -/
theorem correction {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) {f : ℝ → ℝ} (hf : Continuous f)
    (base : Integrable (fun t => zeroBiasDensity P t*f t)) :
    HasSum (fun g : BoundedSupportGap P =>
      zeroBiasDensity P g.right * ∫ t in g.left..g.right, f g.right-f t)
      (expectation P f - ∫ t, zeroBiasDensity P t*f t) := by
  let delta := fun t => f (point P t)-f t
  have sub : (fun t => zeroBiasDensity P t*delta t) =
      (fun t => zeroBiasDensity P t*f (point P t)) - fun t => zeroBiasDensity P t*f t := by
    funext t
    exact mul_sub _ _ _
  have sum := law.hasSum_integral_zeroBias_mul_supportGaps (f:=delta)
    (by rw [sub]; exact (integrable law compact hf).sub base)
    (fun t ht => by simp [delta,on_support ht])
  rw [sub,integral_sub' (integrable law compact hf) base] at sum
  unfold expectation
  convert sum using 1
  funext g
  congr 1
  rw [intervalIntegral.integral_of_le g.left_lt_right.le,intervalIntegral.integral_of_le g.left_lt_right.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t ht
  simp [delta,in_gap g ht]

end Sharp.RoundedSupport
