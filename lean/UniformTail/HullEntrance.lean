module

public import UniformTail.RefinementReplay
public import integration.ThresholdCuts
public import Sharp.FixedIndexSupport

/-! A projected row can enter a coarser parameter hull after intersecting
its threshold with a subinterval. The hull keeps the original bound on nD
at the same floor. The central support gap is selected once at entry. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.Fifteen Sharp.FixedIndex
namespace Sharp.UniformTail

def hullWindowCheck (seed : StripHull) (strip window : RationalRange) (row : ProjectedCell) : Bool :=
  coversWindow seed strip window row && decide (row.row.bounds.defect ≤ seed.bounds.defect)

theorem hull_window {N n : ℕ} {P : ProbabilityMeasure ℝ} {H : ℝ} {a : ProjectedCell}
    (law : StandardizedLaw P) (physical : a.Contains P H)
    (charged : (n:ℝ)*supportGapDefect P ≤ (N:ℝ)*(a.row.bounds.defect:ℝ))
    {strip window : RationalRange} (mass : strip.Contains ((P:Measure ℝ).real (Ioi 0)))
    (threshold : window.Contains H) {seed : StripHull} (cover : hullWindowCheck seed strip window a) :
    seed.Contains P H ∧ (n:ℝ)*supportGapDefect P ≤ (N:ℝ)*(seed.bounds.defect:ℝ) := by
  obtain ⟨fields,defect⟩ := Bool.and_eq_true_iff.mp cover
  exact ⟨coversWindow_sound law physical mass threshold fields,
    charged.trans (mul_le_mul_of_nonneg_left ((Rat.cast_le (K:=ℝ)).mpr (of_decide_eq_true defect)) (Nat.cast_nonneg N))⟩

theorem enter_strip {idx : StripIndex} {t : StripProblem idx} {n : ℕ} (hn : idx.n ≤ n) (large : 15 ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H) (bad : esseenConstant < optimalConstant n)
    (upper : optimalConstant n ≤ (idx.cap:ℝ)) (localCap : ∀ {l : ℚ}, 0 < l → (l:ℝ) ≤ thirdAbsoluteMoment P →
      optimalConstant n ≤ (idx.ceiling l:ℝ))
    (mass : t.p.Contains ((P:Measure ℝ).real (Ioi 0))) (hull : t.seed.Contains P H)
    (scaled : (n:ℝ)*supportGapDefect P ≤ (idx.n:ℝ)*(t.seed.bounds.defect:ℝ))
    (moment : thirdAbsoluteMoment P ≤ (7361/4000:ℝ)) (interior : 0 < t.p.lo ∧ t.p.hi < 1)
    (positive : 0 < t.seed.moments.rho.lo) (binary : ∀ k : MomentKind, k.valid t.p (t.base k)) :
    ∃ g : BoundedSupportGap P, UniformStrip t n H g ∧ RefinementAt idx.n n t.start g H := by
  have onSupport : ∀ᵐ x ∂(P:Measure ℝ), x ∈ (P:Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  have radius : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ ((13/3:ℚ):ℝ) := by
    push_cast
    exact onSupport.mono fun x hx => (f.support_radius large bad moment x hx).le
  have rays : SignRadii P (13/3) (13/3) :=
    ⟨by norm_num,by norm_num,radius.mono fun _ hx _ => hx,radius.mono fun _ hx _ => hx⟩
  obtain ⟨g,l,r,start⟩ := StripProblem.start_sound (t:=t) f.law hull rays
  exact ⟨g,⟨f,upper,bad,l,r,mass,interior,hull,positive,binary,localCap⟩,
    start,(scaled_iff ((Nat.zero_lt_succ idx.ray.previous).trans_le hn) _ _ _).mpr ⟨scaled,hull.budget.2⟩⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.enter_strip
