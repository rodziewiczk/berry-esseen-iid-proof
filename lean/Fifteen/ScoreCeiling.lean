module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-! Upper endpoint for the score in each fifteen-summand conservation
rectangle. The smoothing and two affine bounds use the lower endpoint
of the same law's third absolute moment. -/

@[expose] public section
namespace Sharp.Fifteen

def scoreCeiling (rhoLo : ℚ) : ℚ :=
  min (861767/2000000) (min (3031/10000*(1+(646/1000)/rhoLo))
    (3322/10000*(1+(429/1000)/rhoLo)))

theorem scoreCeiling_of_small {l : ℚ} (hl : 0 < l) (hu : l ≤ 179/125) :
    scoreCeiling l = 861767/2000000 := by
  have a := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 646/1000) hl hu
  have b := div_le_div_of_nonneg_left (by norm_num : (0:ℚ) ≤ 429/1000) hl hu
  unfold scoreCeiling
  exact min_eq_left (le_min (by linarith only [a]) (by linarith only [b]))

end Sharp.Fifteen
