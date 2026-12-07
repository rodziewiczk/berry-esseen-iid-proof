module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Final scalar calculation for a binomial rectangle. The transport bound
is per observation and the moment payment is for the whole sum. Dividing the
payment by the sample size puts the three inequalities on the same scale. -/

@[expose] public section
namespace Sharp

theorem count_normalization {n t π A credit CE B ρ F φb φ G L U l u : ℝ}
    (npos : 0 < n) (tpos : 0 < t)
    (base : (A-credit)*π ≤ CE*B/t-F+φb)
    (transport : t*(φb-φ) ≤ G*((L+U)/n))
    (payment : G*(L+U)+n*(t*π)*credit ≤ n*CE*(ρ-B)+n*(t*π)*(L*l+U*u)) :
    F+π*(A-(L*l+U*u)) ≤ φ+CE*ρ/t := by
  have per_observation : G*((L+U)/n)+(t*π)*credit ≤ CE*(ρ-B)+(t*π)*(L*l+U*u) := by
    apply (mul_le_mul_iff_right₀ npos).mp
    calc
      n * (G*((L+U)/n)+(t*π)*credit) = G*(L+U)+n*(t*π)*credit := by
        field_simp [npos.ne']
      _ ≤ _ := payment
      _ = _ := by ring
  have reference := mul_le_mul_of_nonneg_right base tpos.le
  simp only [add_mul,sub_mul,div_mul_cancel₀ _ tpos.ne'] at reference
  apply (mul_le_mul_iff_left₀ tpos).mp
  rw [add_mul φ,div_mul_cancel₀ _ tpos.ne']
  linarith only [reference,transport,per_observation]

end Sharp
