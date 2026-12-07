module

public import UniformTail.HullEntrance
public import UniformTail.EntranceFile

/-! Final contact cuts use the common radius on both sides. The rational
threshold and moment bounds then come directly from the last enclosure. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide
namespace Sharp.UniformTail

theorem final_support {idx : StripIndex} {t : StripProblem idx} {n : ℕ} (hn : idx.n ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P} (problem : UniformStrip t n H g)
    {v : RefinementState} (physical : v.Contains g H) {r : RefinementRadii} (tested : v.finalRays idx r) :
    SignRadii P r.left r.right := by
  let R := max v.leftRadius v.rightRadius
  have zero : 0 ≤ R := physical.radii.left_nonneg.trans (le_max_left _ _)
  have bounded := physical.radii.global
  have common : SignRadii P R R := ⟨zero,zero,bounded.mono (fun _ hx _ => hx),bounded.mono (fun _ hx _ => hx)⟩
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp tested
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ hn)
  | succ m =>
    exact refine_support_at_floor (Nat.le_of_succ_le_succ hn) problem.first idx.valid problem.upper problem.failure
      common (v.bounds.abs_le physical.bounds) physical.moments.1.2 physical.moments.2.1 left right

def finalCheck (idx : StripIndex) (v : RefinementState) (e : Entrance) (group : Group) : Bool :=
  v.finalRays idx ⟨e.leftRadius,e.rightRadius⟩ &&
    decide ((idx.n:ℚ)*v.bounds.defect ≤ e.allowance ∧ group.domain.threshold.lo ≤ -v.bounds.minus ∧
      v.bounds.plus ≤ group.domain.threshold.hi ∧ group.domain.momentFloor ≤ v.moments.rho.lo)

theorem final_bounds {idx : StripIndex} {t : StripProblem idx} {n : ℕ} (hn : idx.n ≤ n)
    {P : ProbabilityMeasure ℝ} {H : ℝ} {g : BoundedSupportGap P} (problem : UniformStrip t n H g)
    {v : RefinementState} (result : RefinementAt idx.n n v g H) {e : Entrance} {group : Group}
    (checked : finalCheck idx v e group) :
    (n:ℝ)*supportGapDefect P ≤ (e.allowance:ℝ) ∧ SignRadii P e.leftRadius e.rightRadius ∧
    group.domain.threshold.Contains H ∧ (group.domain.momentFloor:ℝ) ≤ thirdAbsoluteMoment P := by
  obtain ⟨cuts,raw⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨charge,lo,hi,rho⟩ := of_decide_eq_true raw
  have scaled := ((scaled_iff ((Nat.zero_lt_succ idx.ray.previous).trans_le hn) _ _ _).mp result.2).1
  have left := (Rat.cast_le (K:=ℝ)).mpr lo
  rw [Rat.cast_neg] at left
  exact ⟨scaled.trans (by exact_mod_cast charge),final_support hn problem result.1 cuts,
    ⟨left.trans result.1.bounds.2.1,result.1.bounds.2.2.trans ((Rat.cast_le (K:=ℝ)).mpr hi)⟩,
    ((Rat.cast_le (K:=ℝ)).mpr rho).trans result.1.moments.1.1⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.final_bounds
