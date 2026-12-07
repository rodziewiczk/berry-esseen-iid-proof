module

public import Sharp.RationalRange
public import Mathlib.Tactic.Linarith

/-! The two extrema of the Bernoulli variance on a closed probability interval. -/

@[expose] public section
namespace Sharp

/-- Evaluate the concave Bernoulli variance at the point nearest 1/2. -/
def varianceMax (l h : ℚ) : ℚ :=
  if h ≤ 1/2 then h*(1-h) else if 1/2 ≤ l then l*(1-l) else 1/4

theorem varianceMax_sound {l h : ℚ} {p : ℝ} (hp : p ∈ Set.Icc (l:ℝ) h) :
    p*(1-p) ≤ (varianceMax l h:ℝ) := by
  unfold varianceMax
  split
  · rename_i hh
    have H : (h:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hh
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ 1-h-p by linarith [hp.2])]
  split
  · rename_i hl
    have H : 1/2 ≤ (l:ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr hl
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ l+p-1 by linarith [hp.1])]
  push_cast
  nlinarith only [sq_nonneg (p-1/2)]

def varianceMin (l h : ℚ) : ℚ := min (l*(1-l)) (h*(1-h))

theorem varianceMin_sound {l h : ℚ} {p : ℝ} (hp : p ∈ Set.Icc (l:ℝ) h) :
    (varianceMin l h:ℝ) ≤ p*(1-p) := by
  unfold varianceMin
  push_cast
  by_cases small : (l:ℝ)+h ≤ 1
  · apply (min_le_left _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (show 0 ≤ 1-l-p by linarith only [small,hp.2])]
  · apply (min_le_right _ _).trans
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp.2) (show 0 ≤ h+p-1 by linarith only [small,hp.1])]

end Sharp
