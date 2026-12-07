module

public import integration.FixedIndexWindow

/-! The sign probability of a fixed projected cell can occupy a consecutive
range of strips. Two interval tests suffice to exclude *all* strips to
either side of that range, including their common endpoints. -/

@[expose] public section
open BerryEsseen MeasureTheory Set
namespace Sharp.Fifteen

open Sharp.FixedIndex

deriving instance DecidableEq for MomentCell
deriving instance DecidableEq for ProjectedCell

structure WindowRow where
  cell : ProjectedCell
  first : Nat
  last : Nat

def WindowRow.check (r : WindowRow) : Bool :=
  (decide (r.first = 0) || !r.cell.meets ⟨0, (r.first:ℚ)/840⟩) &&
  (decide (839 ≤ r.last) || !r.cell.meets ⟨((r.last:ℚ)+1)/840, 1⟩)

def WindowRow.admits (r : WindowRow) (i : Fin 840) : Bool :=
  decide (r.first ≤ i.val ∧ i.val ≤ r.last)

theorem WindowRow.admits_of_contains {r : WindowRow} (checked : r.check)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (law : StandardizedLaw P) (actual : r.cell.Contains P H)
    {i : Fin 840} (mass : (probabilityStrip i).Contains ((P:Measure ℝ).real (Ioi 0))) : r.admits i := by
  let p := (P:Measure ℝ).real (Ioi 0)
  change (((i.val:ℚ)/840:ℚ):ℝ) ≤ p ∧ p ≤ ((((i.val:ℚ)+1)/840:ℚ):ℝ) at mass
  push_cast at mass
  have hl := Bool.and_eq_true_iff.mp checked
  apply decide_eq_true
  constructor
  · by_contra! before
    have pos : r.first ≠ 0 := by omega
    have impossible : r.cell.meets ⟨0, (r.first:ℚ)/840⟩ = false := by simpa [pos] using hl.1
    have le : (i.val:ℝ)+1 ≤ r.first := by exact_mod_cast before
    have take : (RationalRange.mk 0 ((r.first:ℚ)/840)).Contains p := by
      constructor
      · simpa only [Rat.cast_zero] using (show 0 ≤ p from measureReal_nonneg)
      · change p ≤ (((r.first:ℚ)/840:ℚ):ℝ)
        push_cast
        exact mass.2.trans (by linarith only [le])
    exact Bool.noConfusion (impossible.symm.trans (r.cell.strip_sound law actual take).1)
  · by_contra! after
    have small : ¬839 ≤ r.last := by have hi := i.isLt; omega
    have impossible : r.cell.meets ⟨((r.last:ℚ)+1)/840, 1⟩ = false := by simpa [small] using hl.2
    have le : (r.last:ℝ)+1 ≤ i.val := by exact_mod_cast after
    have take : (RationalRange.mk (((r.last:ℚ)+1)/840) 1).Contains p := by
      constructor
      · change (((((r.last:ℚ)+1)/840):ℚ):ℝ) ≤ p
        push_cast
        exact (show ((r.last:ℝ)+1)/840 ≤ i.val/840 by linarith only [le]).trans mass.1
      · simpa only [Rat.cast_one] using (show p ≤ 1 from measureReal_le_one)
    exact Bool.noConfusion (impossible.symm.trans (r.cell.strip_sound law actual take).1)

end Sharp.Fifteen
