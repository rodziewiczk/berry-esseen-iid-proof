module

public import UniformTail.WindowLimits
public import UniformTail.Wings.Complete

/-! The projected moment table permits 252 mass strips. Three larger
hulls discharge the 35 outer strips. Only the successive strips from
191 to 407 need an interior comparison. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.UniformTail

theorem step_of_middle_strips (roots : RootCatalog) (same : roots.rows = Windows.allWindows.map (fun w => w.val.cell))
    (middle : ∀ i : Fin 840, 191 ≤ i.val → i.val ≤ 407 →
      ∀ a ∈ stripRows Windows.allWindows i, RowExcluded i a)
    {n : ℕ} (hn : 19 ≤ n) (previous : optimalConstant (n-1) ≤ esseenConstant) :
    optimalConstant n ≤ esseenConstant := by
  apply step_of_checked_windows roots Windows.allWindows same _ hn previous
  intro i a member
  obtain ⟨low,high⟩ := Windows.strip_range member
  by_cases left : i.val ≤ 190
  · exact Wings.excluded (Or.inl ⟨low,left⟩) member
  by_cases right : 408 ≤ i.val
  · exact Wings.excluded (Or.inr ⟨right,high⟩) member
  exact middle i (by omega) (by omega) a member

end Sharp.UniformTail
#print axioms Sharp.UniformTail.step_of_middle_strips
