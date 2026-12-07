module

public import SmallMoments.E4.HighMoment
public import SmallMoments.E4.Coverage
public import SmallMoments.E4.Table
public import SmallMoments.CompactSupport

/-! Every E.4 table supplies the same three CDF comparisons. The proof uses
the rectangle containing the *actual* law of a first violation. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.SmallMoments.Compact

private theorem rate_square {n : ℕ} (idx : n=10 ∨ n=11 ∨ n=12) :
    (rawRate n)^2 * (n:ℚ) ≤ (4097/10000:ℚ)^2 := by
  rcases idx with rfl|rfl|rfl <;> decide +kernel

theorem step_of_tables {n : ℕ} (idx : n=10 ∨ n=11 ∨ n=12)
    (tables : ∀ i : Fin 29, TableBounds (Catalog.box i))
    (pred : optimalConstant (n-1) ≤ esseenConstant)
    (lower : ∀ {P H}, FixedIndex.FirstViolation n P H → esseenConstant < optimalConstant n →
      thirdAbsoluteMoment P < 71/50 → False) : optimalConstant n ≤ esseenConstant := by
  by_contra! bad
  obtain ⟨P,H,f⟩ := FixedIndex.exists_first_violation (n:=n) (by omega) pred bad
  have ceiling := first_violation_moment_ceiling idx f pred bad
  rcases lt_or_ge (thirdAbsoluteMoment P) (71/50) with low | inBand
  · exact lower f bad low
  obtain ⟨i,inside⟩ := Catalog.covers_law f.law inBand ceiling.le
  have support := first_violation_ae_box (by omega : 10 ≤ n) f bad ceiling.le
  obtain ⟨ten,eleven,twelve⟩ := tables i f.law support inside.1 inside.2 H
  have bound : RawBound P H n := by
    rcases idx with rfl|rfl|rfl
    · exact ten
    · exact eleven
    · exact twelve
  exact bad.not_ge (score_le_of_raw_bound f (rawRate n) bound (rate_square idx))

end Sharp.SmallMoments.Compact
#print axioms Sharp.SmallMoments.Compact.step_of_tables
