module

public import Mathlib.Algebra.Order.Round
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Geometry of the integer counts in the fixed-jump checker. If the distance
between cluster means is g, the actual raw threshold H has count coordinate
n p + H/g. Rounding this number places it on one of the checked phase intervals. -/

public section
namespace Sharp

/-- Every actual count coordinate is covered, including a half-integer at
which two closed phase cells meet. The bounds on k are the Python loop bounds. -/
theorem exists_count_phase {n : ℕ} {p pLo pHi d dLo dHi : ℝ}
    (hp : p ∈ Set.Icc pLo pHi) (hd : d ∈ Set.Icc dLo dHi) :
    ∃ (k : ℤ) (u : ℝ),
      ⌈(n : ℝ) * pLo + dLo - 1/2⌉ ≤ k ∧ k ≤ ⌊(n : ℝ) * pHi + dHi + 1/2⌋ ∧
      u ∈ Set.Icc (-(1/2 : ℝ)) (1/2) ∧ (k : ℝ) + u = n*p + d := by
  let z := (n : ℝ)*p + d
  let k := round z
  let u := z - (k : ℝ)
  have hu : u ∈ Set.Icc (-(1/2 : ℝ)) (1/2) := abs_le.mp (abs_sub_round z)
  have hc : (k : ℝ) + u = n*p + d := by dsimp [u, z]; ring
  refine ⟨k, u, Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_, hu, hc⟩
  · linarith only [hc, hu.2, hd.1, mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg (α := ℝ) n)]
  · linarith only [hc, hu.1, hd.2, mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg (α := ℝ) n)]

/-- Intersecting the probability strip with the phase constraint in
`fixed_jump.cover` always retains the actual probability. -/
theorem count_phase_probability {n : ℕ} (hn : 0 < n) {k : ℤ}
    {p pLo pHi d dLo dHi u a b : ℝ} (hc : (k : ℝ) + u = n*p + d)
    (hp : p ∈ Set.Icc pLo pHi) (hd : d ∈ Set.Icc dLo dHi) (hu : u ∈ Set.Icc a b) :
    p ∈ Set.Icc (max pLo ((k+a-dHi)/n)) (min pHi ((k+b-dLo)/n)) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  refine ⟨max_le hp.1 ((div_le_iff₀ hn').2 ?_), le_min hp.2 ((le_div_iff₀ hn').2 ?_)⟩
  · linarith only [hc, hd.2, hu.1]
  · linarith only [hc, hd.1, hu.2]

/-- Both intervals intersected by `fixed_jump.check_cell` contain the same
deviation k - np. Rejection of an empty intersection is therefore sound. -/
theorem count_phase_deviation {n : ℕ} {k : ℤ} {p pLo pHi d dLo dHi u a b : ℝ}
    (hc : (k : ℝ) + u = n*p + d) (hp : p ∈ Set.Icc pLo pHi)
    (hd : d ∈ Set.Icc dLo dHi) (hu : u ∈ Set.Icc a b) :
    (k : ℝ)-n*p ∈ Set.Icc (max (k-n*pHi) (dLo-b)) (min (k-n*pLo) (dHi-a)) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hp.2 hn]
  · linarith only [hc, hd.1, hu.2]
  · linarith only [mul_le_mul_of_nonneg_left hp.1 hn]
  · linarith only [hc, hd.2, hu.1]

/-- Re-anchoring at a neighboring jump leaves the physical threshold unchanged. -/
theorem shift_count_phase (k step : ℤ) (u : ℝ) :
    ((k+step : ℤ) : ℝ) + (u-step) = k+u := by push_cast; ring

end Sharp
