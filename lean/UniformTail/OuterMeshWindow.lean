module
public import UniformTail.OuterWindowChecks
public import UniformTail.OuterMeshRows

/-! The projected moment rows bound the mass and the threshold of the
same counterexample. In the central strip the Bernoulli third moment
gives the sharper threshold needed for the signed mesh. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex Sharp.ClusterSide
namespace Sharp.UniformTail.QuietWindow

theorem finite_location (roots : RootCatalog)
    (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    {n : ℕ} (hn : 51 ≤ n) {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (previous : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (quiet : lowerAmountAt n P+upperAmountAt n P ≤ 0) :
    (P (Ioi 0):ℝ) ∈ Icc ((outerLow n:ℝ)/10000) ((outerHigh n:ℝ)/10000) ∧ |H| ≤ 2 ∧
    ((P (Ioi 0):ℝ) ∈ Icc (38/100:ℝ) (47/100) → |H| ≤ 63/50) := by
  obtain ⟨_,a,within,actual,paid,_⟩ := first_violation_placement roots (by omega) f previous bad
  have member := (List.mem_filter.mp within).1
  rw [same] at member
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
  have masses {N : ℕ} {q : RationalRange} (lower : N ≤ n) (verified : allRows N q) :
      q.Contains (P (Ioi 0):ℝ) :=
    mass_of_check lower (by omega) f.law quiet actual paid (List.all_eq_true.mp verified w hw)
  constructor
  · by_cases high : 170 ≤ n
    · simpa [RationalRange.Contains,outerLow,outerHigh,high] using masses high from170
    by_cases mid : 100 ≤ n
    · simpa [RationalRange.Contains,outerLow,outerHigh,high,mid] using masses mid from100
    · simpa [RationalRange.Contains,outerLow,outerHigh,high,mid] using masses hn from51
  constructor
  · have bound := of_decide_eq_true (List.all_eq_true.mp thresholds w hw)
    have left : (w.val.cell.row.bounds.minus:ℝ) ≤ 2 := by exact_mod_cast bound.1
    have right : (w.val.cell.row.bounds.plus:ℝ) ≤ 2 := by exact_mod_cast bound.2
    exact abs_le.mpr ⟨by linarith only [actual.2.budget.2.1,left],actual.2.budget.2.2.trans right⟩
  · intro prob
    let p : ℝ := P (Ioi 0)
    have hp := f.law.real_positive_weight_mem_Ioo
    have mass : (⟨38/100,47/100⟩ : RationalRange).Contains p := by
      simpa [p,RationalRange.Contains] using prob
    have found := MomentKind.reference_sound .rho (by norm_num : 0 < (38/100:ℚ))
      (by norm_num : (47/100:ℚ)<1) mass (show MomentKind.rho.valid ⟨38/100,47/100⟩ ⟨0,11/10⟩ by decide +kernel)
    have ref : P = standardizedBernoulli p hp := binary_of_nonpositive_noise (by omega) f.law quiet
    have low : thirdAbsoluteMoment P ≤ 11/10 := by
      rw [(congrArg thirdAbsoluteMoment ref).trans (thirdAbsoluteMoment_standardizedBernoulli p hp)]
      simpa [p,MomentKind.reference] using found.2
    exact Windows.low_moment_threshold (List.mem_map.mpr ⟨w,hw,rfl⟩) actual low

end Sharp.UniformTail.QuietWindow
#print axioms Sharp.UniformTail.QuietWindow.finite_location
