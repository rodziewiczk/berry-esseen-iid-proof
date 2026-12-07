module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Data.Rat.Cast.Order

/-! Closed covers by rational intervals, used on each coordinate of the grid. -/

@[expose] public section
namespace Sharp

structure RationalRange where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def RationalRange.Contains (r : RationalRange) (x : ℝ) : Prop :=
  x ∈ Set.Icc (r.lo:ℝ) r.hi

/-- Every consecutive interval reaches the current point. Shared
endpoints count on both sides, including degenerate intervals. -/
def coversRange {α : Type} (range : α → RationalRange) (start stop : ℚ) : List α → Bool
  | [] => false
  | x :: xs => decide ((range x).lo ≤ start ∧ start ≤ (range x).hi) &&
      (decide (stop ≤ (range x).hi) || coversRange range (range x).hi stop xs)

theorem coversRange_sound {α : Type} (range : α → RationalRange) {start stop : ℚ}
    {xs : List α} {v : ℝ} (checked : coversRange range start stop xs = true)
    (hv : v ∈ Set.Icc (start:ℝ) stop) : ∃ x ∈ xs, (range x).Contains v := by
  induction xs generalizing start with
  | nil => simp [coversRange] at checked
  | cons x xs ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨left,_⟩ := of_decide_eq_true step
    by_cases h : v ≤ ((range x).hi:ℝ)
    · exact ⟨x,List.mem_cons_self,((Rat.cast_le (K := ℝ)).mpr left).trans hv.1,h⟩
    · rcases Bool.or_eq_true_iff.mp rest with finish | next
      · exact (h (hv.2.trans ((Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true finish)))).elim
      · obtain ⟨r,hr,hv'⟩ := ih next ⟨(lt_of_not_ge h).le,hv.2⟩
        exact ⟨r,List.mem_cons_of_mem _ hr,hv'⟩

end Sharp
