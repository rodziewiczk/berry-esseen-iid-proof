module

public import UniformTail.Predecessor

/-! The affine constants are part of the certificate format. On a
physical row whose lower moment endpoint is at most 3/2, the minimum is
the predecessor smoothing constant. This uses only rational monotonicity. -/

@[expose] public section
open Real BerryEsseen
namespace Sharp.UniformTail

def manuscriptCeiling (rho : ℚ) : ℚ :=
  min (66563/156250) (min ((3031/10000)*(1+(646/1000)/rho))
                          ((3322/10000)*(1+(429/1000)/rho)))

theorem ceiling_on_low_moments {rho : ℚ} (positive : 0 < rho) (small : rho ≤ 3/2) :
    manuscriptCeiling rho = 66563/156250 := by
  have affine (a b : ℚ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a*(1+b/(3/2)) ≤ a*(1+b/rho) :=
    mul_le_mul_of_nonneg_left (add_le_add_right (div_le_div_of_nonneg_left hb positive small) _) ha
  have one := affine (3031/10000) (646/1000) (by norm_num) (by norm_num)
  have two := affine (3322/10000) (429/1000) (by norm_num) (by norm_num)
  unfold manuscriptCeiling
  exact min_eq_left (le_min ((by norm_num : (66563/156250:ℚ) ≤ (3031/10000)*(1+(646/1000)/(3/2))).trans one)
    ((by norm_num : (66563/156250:ℚ) ≤ (3322/10000)*(1+(429/1000)/(3/2))).trans two))

theorem score_on_low_moments {n : ℕ} (hn : 19 ≤ n)
    (previous : optimalConstant (n-1) ≤ esseenConstant)
    {rho : ℚ} (positive : 0 < rho) (small : rho ≤ 3/2) :
    optimalConstant n ≤ (manuscriptCeiling rho:ℝ) := by
  rw [ceiling_on_low_moments positive small]
  exact (smoothing_upper (N:=19) (by decide) hn (by decide +kernel) previous).trans
    ((Rat.cast_le (K:=ℝ)).mpr (by decide +kernel : smoothingUpper 19 ≤ 66563/156250))

end Sharp.UniformTail
#print axioms Sharp.UniformTail.score_on_low_moments
