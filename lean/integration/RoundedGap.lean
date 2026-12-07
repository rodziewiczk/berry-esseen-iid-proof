module

public import integration.RoundedMoments

/-! Once conservation opens a central support gap, its entire zero-bias
mass rounds to one point. Keeping this contribution separate sharpens
both ends of the interval for the rounded second moment. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.RoundedSupport

theorem central_weight {P : ProbabilityMeasure ℝ} (g : BoundedSupportGap P)
    (hl : g.left < 0) (hr : 0 < g.right) :
    (∫ t in Ioo g.left g.right, zeroBiasDensity P t) = halfAbsMean P*(-g.left+g.right) := by
  have size := g.integral_zeroBias_mul (fun _ => 1)
  have density := (zeroBiasDensity_eq_halfAbsMean_on_central_gap (neg_nonneg.mpr hl.le) hr.le
    (by simpa only [neg_neg] using g.measure_gap)).1
  simpa only [mul_one,intervalIntegral.integral_const,smul_eq_mul,density,sub_eq_neg_add] using size

/-- In the seed projection `weight` is the lower bound on m(A+B);
`left` and `right` are the inward root radii, while `top` bounds the
positive endpoint. All refer to the same actual gap. -/
theorem central_second {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (compact : IsCompact (P:Measure ℝ).support) (g : BoundedSupportGap P)
    (hl : g.left < 0) (hr : 0 < g.right) {left right top R weight : ℝ}
    (l₀ : 0 ≤ left) (r₀ : 0 ≤ right) (l : left ≤ -g.left) (r : right ≤ g.right)
    (b : g.right ≤ top) (outer : top ≤ R)
    (supp : ∀ y ∈ (P:Measure ℝ).support, |y| ≤ R)
    (w : weight ≤ halfAbsMean P*(-g.left+g.right)) :
    weight ≤ 1 ∧ weight*right^2+(1-weight)*(min left right)^2 ≤ expectation P (fun t => t^2) ∧
      expectation P (fun t => t^2) ≤ weight*top^2+(1-weight)*R^2 := by
  let S := Ioo g.left g.right
  let mass := ∫ t in S, zeroBiasDensity P t
  let massOut := ∫ t in Sᶜ, zeroBiasDensity P t
  let f := fun t => zeroBiasDensity P t*(point P t)^2
  let floor := min left right
  have f₀ : 0 ≤ floor := le_min l₀ r₀
  have density := law.integral_zeroBiasDensity.1
  have integr : Integrable f := integrable law compact (continuous_id.pow 2)
  have m₀ : 0 ≤ mass := setIntegral_nonneg measurableSet_Ioo (fun t _ => law.zeroBiasDensity_nonneg t)
  have m₁ : 0 ≤ massOut := setIntegral_nonneg measurableSet_Ioo.compl (fun t _ => law.zeroBiasDensity_nonneg t)
  have total : mass+massOut = 1 :=
    (integral_add_compl (s:=S) measurableSet_Ioo density).trans law.integral_zeroBiasDensity.2.2.2
  have w' : weight ≤ mass := w.trans_eq (central_weight g hl hr).symm
  have event : (∫ t in S, f t) = mass*g.right^2 := by
    change (∫ t in S, f t) = (∫ t in S, zeroBiasDensity P t)*g.right^2
    rw [←integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro t ht
    simp only [f,in_gap g ht]
  have split := integral_add_compl (s:=S) measurableSet_Ioo integr
  rw [event] at split
  change mass*g.right^2+(∫ t in Sᶜ, f t) = expectation P (fun t => t^2) at split
  have pointwise (t : ℝ) : zeroBiasDensity P t*floor^2 ≤ f t ∧ f t ≤ zeroBiasDensity P t*R^2 := by
    by_cases zero : zeroBiasDensity P t = 0
    · simp [f,zero]
    have mem := in_support_of_weight law zero
    have lower : floor ≤ |point P t| := by
      rcases g.no_crossing_of_mem_support mem with neg | pos
      · exact (min_le_left _ _).trans (l.trans ((neg_le_neg neg).trans (neg_le_abs _)))
      · exact (min_le_right _ _).trans (r.trans (pos.trans (le_abs_self _)))
    have low := pow_le_pow_left₀ f₀ lower 2
    have high := pow_le_pow_left₀ (abs_nonneg _) (supp _ mem) 2
    rw [sq_abs] at low high
    exact ⟨mul_le_mul_of_nonneg_left low (law.zeroBiasDensity_nonneg t),
      mul_le_mul_of_nonneg_left high (law.zeroBiasDensity_nonneg t)⟩
  have low := integral_mono (μ:=volume.restrict Sᶜ) (density.integrableOn.mul_const (floor^2))
    integr.integrableOn (fun t => (pointwise t).1)
  have high := integral_mono (μ:=volume.restrict Sᶜ) integr.integrableOn
    (density.integrableOn.mul_const (R^2)) (fun t => (pointwise t).2)
  rw [integral_mul_const] at low high
  change massOut*floor^2 ≤ _ at low
  change _ ≤ massOut*R^2 at high
  have loGap := sub_nonneg.mpr (pow_le_pow_left₀ f₀ (min_le_right left right) 2)
  have hiGap := sub_nonneg.mpr (pow_le_pow_left₀ (hr.le.trans b) outer 2)
  refine ⟨by linarith only [w',total,m₁],?_,?_⟩
  · change weight*right^2+(1-weight)*floor^2 ≤ _
    nlinarith only [split,low,mul_le_mul_of_nonneg_right w' loGap,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r₀ r 2) m₀,
      congrArg (fun z : ℝ => z*floor^2) total]
  · nlinarith only [split,high,mul_le_mul_of_nonneg_right w' hiGap,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le b 2) m₀,
      congrArg (fun z : ℝ => z*R^2) total]

end Sharp.RoundedSupport
