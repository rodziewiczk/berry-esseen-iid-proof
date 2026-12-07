module

public import BerryEsseen.Analysis.PrawitzSmoothing

/-!
# Uniform exponential tails down to Lyapunov ratio zero

No positive lower bound on a is needed: one Taylor monomial of the exponential
proves the tail estimate for every 0<a<=1/100. The exponent comes from the last
of the three high-frequency profile intervals.
-/

@[expose] public section
noncomputable section
namespace BerryEsseen

theorem smallRatio_exp_tail {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1/100) :
    Real.exp (-(81/43750)/a^2) ≤ a/10000 := by
  have hx : 0 < (81/43750 : ℝ)/a^2 := by positivity
  have hp := Real.pow_div_factorial_le_exp ((81/43750 : ℝ)/a^2) hx.le 10
  have hinv : Real.exp (-((81/43750 : ℝ)/a^2)) ≤
      (Nat.factorial 10 : ℝ)/((81/43750)/a^2)^10 := by
    rw [Real.exp_neg]
    have h := one_div_le_one_div_of_le
      (show 0 < (((81/43750 : ℝ)/a^2)^10)/(Nat.factorial 10 : ℝ) by positivity) hp
    simpa only [one_div, inv_div] using h
  have hpow := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le ha1 19) ha.le
  have hrat : (Nat.factorial 10 : ℝ)/((81/43750)/a^2)^10 ≤ a/10000 := by
    have hid : (Nat.factorial 10 : ℝ)/((81/43750)/a^2)^10 =
        (Nat.factorial 10 : ℝ)*(43750/81)^10*a^20 := by
      field_simp [ha.ne']
    rw [hid]
    norm_num [Nat.factorial] at hpow ⊢
    nlinarith only [hpow, ha]
  simpa only [neg_div] using hinv.trans hrat

theorem smallRatio_exp_tail_of_exponent {a x : ℝ} (ha : 0 < a) (ha1 : a ≤ 1/100)
    (hx : (81/43750 : ℝ)/a^2 ≤ x) : Real.exp (-x) ≤ a/10000 :=
  (Real.exp_le_exp.mpr (neg_le_neg hx)).trans (by
    simpa only [neg_div] using smallRatio_exp_tail ha ha1)

/-- The E1-eliminated fourth Prawitz term is tiny throughout the small-a range. -/
theorem smallRatio_prawitz_tail {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1/100) :
    ((Real.exp (-(1/50)/a^2)/((1/50)/a^2))/(2*Real.pi))/a ≤ 1/10000 := by
  have ha2 : 0 < a^2 := sq_pos_of_pos ha
  have hx : (1 : ℝ) ≤ (1/50)/a^2 := by
    apply (le_div_iff₀ ha2).mpr
    nlinarith [sq_nonneg (a-1/100)]
  have he := smallRatio_exp_tail_of_exponent ha ha1
    (show (81/43750 : ℝ)/a^2 ≤ (1/50)/a^2 from
      div_le_div_of_nonneg_right (by norm_num) ha2.le)
  have hpi : (1 : ℝ) ≤ 2*Real.pi := by linarith [Real.two_le_pi]
  apply (div_le_iff₀ ha).mpr
  calc
    (Real.exp (-(1/50)/a^2)/((1/50)/a^2))/(2*Real.pi) ≤
        Real.exp (-(1/50)/a^2)/((1/50)/a^2) :=
      div_le_self (by positivity) hpi
    _ ≤ Real.exp (-(1/50)/a^2) := div_le_self (Real.exp_pos _).le hx
    _ ≤ a/10000 := by simpa only [neg_div] using he
    _ = (1/10000)*a := by ring

end BerryEsseen
