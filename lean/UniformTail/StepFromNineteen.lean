module
public import UniformTail.FirstViolationBinary
public import UniformTail.QuietFinite
public import UniformTail.QuietFiniteOuter
public import UniformTail.OuterRows.Complete
public import UniformTail.QuietFrom275

/-! Any first violation in the tail has zero conditional noise. The
resulting Bernoulli contact falls under one of three exhaustive bounds:
the all-count endpoint check at 19–50, the inner and outer meshes at
51–274, and the localized stationary comparison from 275 onward. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.FixedIndex
namespace Sharp.UniformTail

theorem step_from_nineteen {n : ℕ} (hn : 19 ≤ n)
    (previous : optimalConstant (n-1) ≤ esseenConstant) : optimalConstant n ≤ esseenConstant := by
  by_contra! bad
  obtain ⟨P,H,f⟩ := exists_first_violation (by omega) previous bad
  have quiet := first_noise_nonpositive RootBands.catalog Windows.catalog_rows
    Joined.Range191To407.checked hn f previous bad
  by_cases small : n ≤ 50
  · exact quiet_finite_excluded hn small f bad quiet
  by_cases finite : n ≤ 274
  · exact quiet_excluded_51_to_274 RootBands.catalog Windows.catalog_rows (by omega) finite
      (OuterRows.checked (by omega) finite) f previous bad quiet
  exact quiet_excluded_from_275 RootBands.catalog Windows.catalog_rows (by omega) f previous bad quiet

end Sharp.UniformTail
#print axioms Sharp.UniformTail.step_from_nineteen
