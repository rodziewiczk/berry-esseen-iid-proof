module

public import UniformTail.QuietWindow
public import UniformTail.WindowBudget
public import UniformTail.MomentEntry
public import integration.BinaryMomentBand

/-! Convert a table of rational exclusions into a statement about one actual
two-point optimizer. When its mass window gives a third absolute moment at
most 1.1, the projected threshold lies in the central binomial range too. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex Sharp.ClusterSide
namespace Sharp.UniformTail.QuietWindow

def allRows (N : ℕ) (target : RationalRange) : Bool :=
  Windows.allWindows.all (fun w => checks N target w.val.cell)

theorem rectangle_of_checks {N : ℕ} (minIndex : 19 ≤ N) {q : RationalRange}
    (interior : 0 < q.lo ∧ q.hi < 1) (moment : MomentKind.rho.valid q ⟨0,11/10⟩)
    (test : allRows N q) (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : N ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) : q.Contains (P (Ioi 0):ℝ) ∧ |H| ≤ 63/50 := by
  obtain ⟨_,a,within,actual,paid,_⟩ := first_violation_placement roots (minIndex.trans hn) f previous bad
  have member := (List.mem_filter.mp within).1
  rw [same] at member
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
  have passed := List.all_eq_true.mp test w hw
  have mass := mass_of_check hn (by omega) f.law quiet actual paid passed
  have found := MomentKind.reference_sound .rho interior.1 interior.2 mass moment
  let p : ℝ := P (Ioi 0)
  have hp := f.law.real_positive_weight_mem_Ioo
  have ref : P = standardizedBernoulli p hp := binary_of_nonpositive_noise (by omega) f.law quiet
  have low : thirdAbsoluteMoment P ≤ 11/10 := by
    rw [(congrArg thirdAbsoluteMoment ref).trans (thirdAbsoluteMoment_standardizedBernoulli p hp)]
    simpa [p,MomentKind.reference] using found.2
  exact ⟨mass, Windows.low_moment_threshold (List.mem_map.mpr ⟨w,hw,rfl⟩) actual low⟩

end Sharp.UniformTail.QuietWindow
#print axioms Sharp.UniformTail.QuietWindow.rectangle_of_checks
