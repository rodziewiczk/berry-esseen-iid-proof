module

public import BerryEsseen.Probability.BernoulliSum

/-! Express a jump of the normalized Bernoulli sum in count coordinates. -/

@[expose] public section
open Real BerryEsseen Set
namespace Sharp.UniformTail

theorem jump_displacement {n k : ℕ} (hn : 0 < n) {p H : ℝ} (hp : p ∈ Ioo (0:ℝ) 1)
    (jump : H / Real.sqrt n = bernoulliSumAtom p n k) :
    (k:ℝ) - (n:ℝ)*p = H * Real.sqrt (p*(1-p)) := by
  have v := Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))
  have s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  unfold bernoulliSumAtom at jump
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at jump
  have eq := (div_eq_div_iff s.ne' (mul_pos s v).ne').mp jump
  apply (mul_left_cancel₀ s.ne')
  linear_combination -eq

end Sharp.UniformTail
