module

public import integration.FixedIndexMoment
import all integration.FixedIndexMoment

/-! A support quadrature takes over at third moment 19/10.
Cantelli bounds the opposite endpoint using only the top sample size
in the finite batch. Both estimates refer to the same attaining law. -/

@[expose] public section
open Real MeasureTheory BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

def linearRadius (s : SupportStripSpec) : Bool :=
  s.rhoHi.valid && s.R.valid &&
    decide (s.R.den*(4*s.rhoHi.num+5*s.rhoHi.den) ≤ 2*s.rhoHi.den*s.R.num)

theorem finite_support_exclusion {n top : ℕ} (hn : 15 ≤ n) (nt : n ≤ top)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) (cover : SupportCoverSpec)
    (checked : checkSupportCoverSpec cover = true) (member : n ∈ cover.ns)
    (radii : cover.strips.all linearRadius = true)
    (target : cover.target.toReal = 4097/10000)
    (lower : cover.rhoStart.toReal ≤ thirdAbsoluteMoment P) {root : ℝ}
    (rootPos : 0 ≤ root) (rootSq : (top:ℝ) ≤ root^2)
    (endCap : (271/500)*root ≤ (40972/100000)*cover.rhoEnd.toReal) : False := by
  have positive : 0 < n := by omega
  have cantelli := closedCDF_sub_gaussianCDF_lt_271_div_500 (normalizedSumLaw P n)
    (integrable_id_normalizedSumLaw f.law _) (integrable_sq_normalizedSumLaw f.law _)
    (integral_id_normalizedSumLaw f.law _) (integral_sq_normalizedSumLaw f.law n positive).le (H/Real.sqrt n)
  have tail := (div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr positive))).mp (f.violates.trans cantelli)
  have rootBound : Real.sqrt n ≤ root := (Real.sqrt_le_iff.mpr ⟨rootPos,(by exact_mod_cast nt : (n:ℝ) ≤ top).trans rootSq⟩)
  have upper : thirdAbsoluteMoment P ≤ cover.rhoEnd.toReal := by
    linarith only [tail,rootBound,endCap,mul_le_mul_of_nonneg_right esseen_enclosure.1 f.law.thirdAbsoluteMoment_pos.le]
  have support : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  have score := f.law.normalizedScore_lt_of_checkSupportCoverSpec checked member ⟨lower,upper⟩ (by
    intro s hs hρ
    have rb := physical_radius (List.all_eq_true.mp radii s hs)
    filter_upwards [support] with x hx
    linarith only [hρ.2,rb,f.linear_support_radius hn bad x hx])
  rw [target] at score
  linarith only [bad,esseen_enclosure.1,f.score_le_normalized positive,score]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.finite_support_exclusion
