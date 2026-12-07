module

public import Sharp.RationalRange
public import Mathlib.Tactic.Linarith

/-! Enclosures used in the uniform binomial window. The denominator
may grow with the sample size, so zero is included at the near end
of each quotient bound. -/

@[expose] public section
open Set
namespace Sharp.UniformTail

theorem variable_denominator {a b x lo hi : ℝ} (positive : 0 < a) (order : a ≤ b)
    (low : lo ≤ x) (high : x ≤ hi) :
    x/b ∈ Icc (min 0 lo/a) (max 0 hi/a) := by
  have bpos := positive.trans_le order
  constructor
  · have opposite := div_le_div_of_nonneg_left (neg_nonneg.mpr (min_le_left 0 lo)) positive order
    have swap : min 0 lo/a ≤ min 0 lo/b := by
      simpa only [neg_div,neg_le_neg_iff] using opposite
    exact swap.trans (div_le_div_of_nonneg_right ((min_le_right _ _).trans low) bpos.le)
  · exact (div_le_div_of_nonneg_right (high.trans (le_max_right _ _)) bpos.le).trans
      (div_le_div_of_nonneg_left (le_max_left _ _) positive order)

/-- Endpoints of the product of two intervals, with unrestricted signs. -/
def intervalProduct (a b : RationalRange) : RationalRange :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

private theorem scale_mem {x l h : ℝ} (hx : x ∈ Icc l h) (s : ℝ) :
    s*x ∈ Icc (min (s*l) (s*h)) (max (s*l) (s*h)) := by
  rcases le_total 0 s with pos | neg
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hx.1 pos),
      (mul_le_mul_of_nonneg_left hx.2 pos).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hx.2 neg),
      (mul_le_mul_of_nonpos_left hx.1 neg).trans (le_max_left _ _)⟩

theorem intervalProduct_mem {a b : RationalRange} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (intervalProduct a b).Contains (x*y) := by
  have ends := scale_mem hx y
  have l := scale_mem hy (a.lo:ℝ)
  have h := scale_mem hy (a.hi:ℝ)
  change (((min _ _):ℚ):ℝ) ≤ _ ∧ _ ≤ (((max _ _):ℚ):ℝ)
  push_cast
  rw [mul_comm y x, mul_comm y (a.lo:ℝ), mul_comm y (a.hi:ℝ)] at ends
  exact ⟨(min_le_min l.1 h.1).trans ends.1,ends.2.trans (max_le_max l.2 h.2)⟩

end Sharp.UniformTail
