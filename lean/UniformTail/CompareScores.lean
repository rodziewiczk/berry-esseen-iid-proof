module

public import Sharp.CountNormalization

/-! Add the three differences at the same binomial jump. Keeping the last
term gives a strict loss as soon as the conditional noise has positive
variance. All variables here are real numbers, in the unnormalized CDF units. -/

@[expose] public section
namespace Sharp.UniformTail

theorem compare_scores {n t M B T ρ Δ F φv φw G noise price : ℝ}
    (hn : 0 < n) (ht : 0 ≤ t)
    (jump : Δ+M*(price+noise/10000) ≤ F-φw)
    (binary : t*(F-φv) ≤ T*B)
    (transport : t*(φv-φw) ≤ G*(noise/n))
    (payment : G*noise ≤ n*T*(ρ-B)+n*(t*M)*price) :
    t*Δ+t*M*noise/10000 ≤ T*ρ := by
  have per : G*(noise/n) ≤ T*(ρ-B)+(t*M)*price := by
    apply (mul_le_mul_iff_right₀ hn).mp
    calc
      n*(G*(noise/n)) = G*noise := by field_simp [hn.ne']
      _ ≤ n*T*(ρ-B)+n*(t*M)*price := payment
      _ = n*(T*(ρ-B)+(t*M)*price) := by ring
  linarith only [mul_le_mul_of_nonneg_left jump ht,binary,transport,per]

end Sharp.UniformTail
