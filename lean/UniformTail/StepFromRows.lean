module

public import UniformTail.MomentEntry
public import UniformTail.RowRoutes
public import UniformTail.DisjointMoments

/-! A complete table assigns each surviving projected row to its closed
probability strips. Within a strip, a row is covered by one or more
threshold windows. These two coverage statements suffice for the
induction step, including laws with vanishing conditional noise. -/

@[expose] public section
open Real MeasureTheory Set BerryEsseen Sharp.ConservationBudget Sharp.ClusterSide Sharp.FixedIndex
namespace Sharp.UniformTail

def RowExcluded (i : Fin 840) (a : ProjectedCell) : Prop :=
  ∀ {n : ℕ}, 19 ≤ n → ∀ {P : ProbabilityMeasure ℝ} {H : ℝ}, FirstViolation n P H →
    optimalConstant (n-1) ≤ esseenConstant → esseenConstant < optimalConstant n →
    a.Contains P H → (n:ℝ)*supportGapDefect P ≤ 19*(a.row.bounds.defect:ℝ) →
    (probabilityStrip i).Contains ((P:Measure ℝ).real (Ioi 0)) → False

theorem excluded_of_routes {i : Fin 840} {a : ProjectedCell} {branches : List (StripProblem index19)}
    (cover : routesRow (probabilityStrip i) a branches) (exclude : ∀ t ∈ branches, HullExcluded t) :
    RowExcluded i a := by
  intro n hn P H f previous bad row scaled mass
  obtain ⟨t,member,same,hull,account⟩ := routed_member cover f.law row scaled mass
  exact exclude t member hn f previous bad same hull account

theorem step_of_checked_rows (table : RootCatalog)
    (covered : ∀ i : Fin 840, ∀ a ∈ table.rows.filter (fun r => r.meets (probabilityStrip i)), RowExcluded i a)
    {n : ℕ} (hn : 19 ≤ n) (previous : optimalConstant (n-1) ≤ esseenConstant) :
    optimalConstant n ≤ esseenConstant := by
  by_contra! bad
  obtain ⟨P,H,f⟩ := exists_first_violation (by omega) previous bad
  obtain ⟨i,a,mem,row,scaled,mass⟩ := first_violation_placement table hn f previous bad
  exact covered i a mem hn f previous bad row scaled mass

end Sharp.UniformTail
#print axioms Sharp.UniformTail.step_of_checked_rows
