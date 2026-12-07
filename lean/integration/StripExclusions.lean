module

public import integration.StripIteration

/-! Early exits from a strip replay need evidence of a contradiction.
A failed numerical precondition alone cannot discard an optimizer. -/

@[expose] public section
open BerryEsseen MeasureTheory Set Sharp.Fifteen Sharp.ConservationBudget
namespace Sharp.ClusterSide

private theorem ordered {r : RationalRange} {x : ℝ} (h : r.Contains x) : r.lo ≤ r.hi := by
  exact_mod_cast h.1.trans h.2

def StripMomentBounds.feasible (b : StripMomentBounds) : Bool :=
  let m := b.moments
  decide (m.rho.lo ≤ m.rho.hi ∧ m.beta.lo ≤ m.beta.hi ∧ m.gamma.lo ≤ m.gamma.hi ∧
    b.linear.lo ≤ b.linear.hi ∧ 1 ≤ b.fourth ∧ 0 ≤ m.residualA b.fourth ∧ 0 ≤ m.residualD b.fourth)

theorem StripMomentBounds.Contains.possible {b : StripMomentBounds} {P : ProbabilityMeasure ℝ}
    (h : b.Contains P) : b.feasible :=
  decide_eq_true ⟨ordered h.moments.1,ordered h.moments.2.1,ordered h.moments.2.2,ordered h.linear,h.feasible⟩

/-- At any valid step an endpoint is bounded by the conditional mean
on its side. Conservation also bounds the conditional first moment
and imposes the chord lower bound on the defect. -/
def StripData.geometryPossible (s : StripData) (a : Geometry) (rho gamma : ℚ) : Bool :=
  let first := firstMoment s.p s.mean a.theta
  decide (a.left ≤ (signMean s.p a.theta).hi ∧ a.right ≤ (signMean (complement s.p) a.theta).hi ∧
    first.lo ≤ first.hi ∧ sigmaLower*rho-gamma-6*first.hi ≤ s.defect)

theorem StripData.geometryPossible_sound {s : StripData} {a : Geometry} {P : ProbabilityMeasure ℝ}
    (law : StandardizedLaw P) {g : BoundedSupportGap P} (gl : g.left < 0) (gr : 0 < g.right)
    (data : s.Contains P) (prior : a.Contains g) (l : 0 < s.p.lo) (r : s.p.hi < 1) (cap : a.theta ≤ 1)
    {rho gamma : ℚ} (lower : (rho:ℝ) ≤ thirdAbsoluteMoment P) (upper : thirdSignedMoment P ≤ (gamma:ℝ)) :
    s.geometryPossible a rho gamma := by
  obtain ⟨first,neg,pos⟩ := means_sound law l r cap data.mass prior.variance data.mean
  obtain ⟨dn,dp,_⟩ := law.supportGapDefect_ge_joint_and_simultaneous g gl gr
  apply decide_eq_true
  refine ⟨?_,?_,ordered first,?_⟩
  · exact_mod_cast prior.left.trans ((sub_nonneg.mp dn).trans neg.2)
  · exact_mod_cast prior.right.trans ((sub_nonneg.mp dp).trans pos.2)
  · have chord := law.supportGapJ_bounds.2.1
    have defect := data.defect
    unfold supportGapDefect GapFamily.defect at defect
    change (3+Real.sqrt 10)*thirdAbsoluteMoment P-thirdSignedMoment P-3*supportGapJ P ≤ _ at defect
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    linarith only [chord,defect,upper,first.2,mul_le_mul_of_nonneg_right sigma_bounds.1 law.thirdAbsoluteMoment_pos.le,
      mul_le_mul_of_nonneg_left lower (by norm_num [sigmaLower] : 0 ≤ (sigmaLower:ℝ))]

theorem RoundBounds.binary_le_defect {s : StripData} {a : Geometry} {P : ProbabilityMeasure ℝ}
    {g : BoundedSupportGap P} (h : RoundBounds s a g) (guard : s.roundGuard a) :
    ((s.prices a).base:ℝ) ≤ supportGapDefect P := by
  simp only [StripData.roundGuard,Bool.and_eq_true,decide_eq_true_eq] at guard
  have pos := guard.2.2.2.2.2.2.2
  have left : 0 ≤ (s.prices a).negative := pos.le.trans (min_le_left _ _)
  have right : 0 ≤ (s.prices a).positive := pos.le.trans (min_le_right _ _)
  linarith only [h.paid.variances,
    mul_nonneg ((Rat.cast_nonneg (K:=ℝ)).mpr left) (negCondVariance_nonneg P),
    mul_nonneg ((Rat.cast_nonneg (K:=ℝ)).mpr right) (posCondVariance_nonneg P)]

/-- The first failing inner iteration (including a check after the
ninth update) may discard the law without computing the later ones. -/
structure GeometryExit where
  intermediate : List Geometry
  last : Geometry

def GeometryExit.check (w : GeometryExit) (s : StripData) (first : Geometry) (rho gamma : ℚ) : Bool :=
  s.trace first w.intermediate w.last && decide (w.last.theta ≤ 1) &&
    (!s.geometryPossible w.last rho gamma ||
     (s.roundGuard w.last && decide (s.defect < (s.prices w.last).base)))

theorem GeometryExit.impossible {s : StripData} {first : Geometry} {rho gamma : ℚ}
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {g : BoundedSupportGap P} (gl : g.left < 0)
    (gr : 0 < g.right) (data : s.Contains P) (start : first.Contains g) (l : 0 < s.p.lo) (r : s.p.hi < 1)
    (lower : (rho:ℝ) ≤ thirdAbsoluteMoment P) (upper : thirdSignedMoment P ≤ (gamma:ℝ))
    {w : GeometryExit} (verified : w.check s first rho gamma) : False := by
  simp only [check,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq] at verified
  obtain ⟨⟨trace,cap⟩,stop⟩ := verified
  have last := s.trace_sound law gl gr data start trace
  rcases stop with out | ⟨guard,cheap⟩
  · have ok := s.geometryPossible_sound law gl gr data last l r cap lower upper
    simp [ok] at out
  · exact (not_lt.mpr (sub_nonneg.mp (s.round_sound law gl gr data last guard).remaining)) cheap

end Sharp.ClusterSide
