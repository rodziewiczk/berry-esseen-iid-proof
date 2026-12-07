module

public import UniformTail.StepFromRows
public import integration.ProjectedWindow

/-! Each row comes with a certified interval of probability-strip indices.
Two endpoint tests rule out every strip outside it. All later strip
lookups therefore compare natural numbers, even when the row itself
contains large rational bounds. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex Sharp.Fifteen
namespace Sharp.UniformTail

abbrev CertifiedWindow := {w : WindowRow // w.check}

def stripRows (table : List CertifiedWindow) (i : Fin 840) : List ProjectedCell :=
  (table.filter (fun w => w.val.admits i)).map (fun w => w.val.cell)

theorem step_of_checked_windows (roots : RootCatalog) (windows : List CertifiedWindow)
    (same : roots.rows = windows.map (fun w => w.val.cell))
    (covered : ∀ i : Fin 840, ∀ a ∈ stripRows windows i, RowExcluded i a)
    {n : ℕ} (hn : 19 ≤ n) (previous : optimalConstant (n-1) ≤ esseenConstant) :
    optimalConstant n ≤ esseenConstant := by
  apply step_of_checked_rows roots _ hn previous
  intro i a inStrip n hn P H f previous bad actual scaled mass
  have member := (List.mem_filter.mp inStrip).1
  rw [same] at member
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp member
  have admits := w.val.admits_of_contains w.property f.law actual mass
  have inWindow : w.val.cell ∈ stripRows windows i :=
    List.mem_map.mpr ⟨w,List.mem_filter.mpr ⟨hw,admits⟩,rfl⟩
  exact covered i w.val.cell inWindow hn f previous bad actual scaled mass

end Sharp.UniformTail
#print axioms Sharp.UniformTail.step_of_checked_windows
