module

public import UniformTail.DensityEnvelope
public import UniformTail.VarianceRatio

/-! Rounding the exponential bounds uniformly for n ≥ N. The lower
exponent is rounded down to a nonpositive number and the upper up to
a nonnegative one before replacing n by N. -/

@[expose] public section
open Real Set
namespace Sharp.UniformTail

theorem rounded_density {n N : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {A factor lower upper L U factorLo factorHi : ℝ}
    (exactBand : A ∈ Icc (factor*exp (lower/n)) (factor*exp (upper/n)))
    (factors : factor ∈ Icc factorLo factorHi) (positive : 0 ≤ factorLo)
    (low : L ≤ lower) (Lneg : L ≤ 0) (high : upper ≤ U) (Upos : 0 ≤ U)
    (cap : U < N) (floorPositive : 0 ≤ 1+L/N) :
    A ∈ Icc (factorLo*(1+L/N)) (factorHi/(1-U/N)) := by
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have order : (N:ℝ) ≤ n := by exact_mod_cast hn
  have q := variable_denominator Npos order low le_rfl
  have exponentLo : L/N ≤ lower/n := by simpa only [min_eq_right Lneg] using q.1
  have lin : 1+L/N ≤ exp (lower/n) := by
    linarith only [exponentLo,add_one_le_exp (lower/n)]
  have exponentHi : upper/n ≤ U/N :=
    (div_le_div_of_nonneg_right high npos.le).trans (div_le_div_of_nonneg_left Upos Npos order)
  have denom : 0 < 1-U/N := sub_pos.mpr ((div_lt_one Npos).mpr cap)
  have inv : 1-U/N ≤ (exp (U/N))⁻¹ := by
    rw [← exp_neg]
    linarith only [add_one_le_exp (-(U/N))]
  have expHi : exp (upper/n) ≤ 1/(1-U/N) := calc
    _ ≤ exp (U/N) := exp_le_exp.mpr exponentHi
    _ ≤ _ := (le_div_iff₀ denom).mpr (by
      have prod := mul_le_mul_of_nonneg_left inv (exp_pos (U/N)).le
      simpa only [mul_inv_cancel₀ (exp_pos (U/N)).ne'] using prod)
  have fpos := positive.trans factors.1
  constructor
  · exact (mul_le_mul factors.1 lin floorPositive fpos).trans exactBand.1
  · rw [div_eq_mul_inv]
    exact exactBand.2.trans (mul_le_mul factors.2 (by simpa only [one_div] using expHi)
      (exp_pos _).le (fpos.trans factors.2))

end Sharp.UniformTail
#print axioms Sharp.UniformTail.rounded_density
