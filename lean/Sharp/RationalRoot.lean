module

public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! The manuscript evaluates square roots by integer square root at
scale 10^10. The next lattice point is a strict upper bound, even for
an input with an exact square root. -/

@[expose] public section
namespace Sharp.RationalRoot

def scale : ℕ := 10^10

def ticks (x : ℚ) : ℕ := Nat.sqrt ⌊x * (scale : ℚ)^2⌋₊

def lower (x : ℚ) : ℚ := ticks x / (scale : ℚ)

def upper (x : ℚ) : ℚ := lower x + 1 / (scale : ℚ)

theorem brackets {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ lower x ∧ lower x ^ 2 ≤ x ∧ 0 < upper x ∧ x < upper x ^ 2 := by
  have hs : (0 : ℚ) < scale := by norm_num [scale]
  let t := ⌊x * (scale : ℚ)^2⌋₊
  have lo : (ticks x : ℚ)^2 ≤ t := by exact_mod_cast Nat.sqrt_le' t
  have next : (t:ℚ)+1 ≤ ((ticks x:ℚ)+1)^2 := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_succ_sqrt' t)
  have first : (t:ℚ) ≤ x*(scale:ℚ)^2 := Nat.floor_le (by positivity)
  have last : x*(scale:ℚ)^2 < (t:ℚ)+1 := Nat.lt_floor_add_one _
  have form : upper x = ((ticks x:ℚ)+1)/scale := by unfold upper lower; rw [add_div]
  rw [form]
  unfold lower
  refine ⟨by positivity,?_,by positivity,?_⟩
  · rw [div_pow,div_le_iff₀ (sq_pos_of_pos hs)]
    exact lo.trans first
  · rw [div_pow,lt_div_iff₀ (sq_pos_of_pos hs)]
    exact last.trans_le next

end Sharp.RationalRoot
