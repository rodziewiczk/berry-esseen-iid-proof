module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Ring

/-! Lower bounds on a real cubic on a closed interval and a half-line. -/

@[expose] public section
namespace Sharp.SmallMoments

/-- The nonconstant part of a cubic, in increasing order of degree. -/
def poly (a b k x : ℝ) : ℝ := a*x + b*x^2 + k*x^3

def slope (a b k x : ℝ) : ℝ := a + 2*b*x + 3*k*x^2

/-- The Bernstein ordinates of the cubic on [l,r] bound all of its values.
The middle two tests are written after multiplication by three. -/
theorem on_segment {a b k l r v x : ℝ}
    (hx : x ∈ Set.Icc l r)
    (hl : v ≤ poly a b k l)
    (hl' : 3*v ≤ 3*poly a b k l + (r-l)*slope a b k l)
    (hr' : 3*v ≤ 3*poly a b k r - (r-l)*slope a b k r)
    (hr : v ≤ poly a b k r) : v ≤ poly a b k x := by
  obtain ⟨hlx, hxr⟩ := hx
  rcases eq_or_lt_of_le (hlx.trans hxr) with eq | pos
  · have := le_antisymm hlx (eq ▸ hxr)
    simpa [← this] using hl
  have positive : 0 < (r-l)^3 := pow_pos (sub_pos.mpr pos) 3
  have t₀ := mul_nonneg (pow_nonneg (sub_nonneg.mpr hxr) 3) (sub_nonneg.mpr hl)
  have t₁ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hlx) (sq_nonneg (r-x))) (sub_nonneg.mpr hl')
  have t₂ := mul_nonneg (mul_nonneg (sq_nonneg (x-l)) (sub_nonneg.mpr hxr)) (sub_nonneg.mpr hr')
  have t₃ := mul_nonneg (pow_nonneg (sub_nonneg.mpr hlx) 3) (sub_nonneg.mpr hr)
  have identity : (r-l)^3 * (poly a b k x-v) =
      (r-x)^3 * (poly a b k l-v) +
      (x-l)*(r-x)^2 * (3*poly a b k l+(r-l)*slope a b k l-3*v) +
      (x-l)^2*(r-x) * (3*poly a b k r-(r-l)*slope a b k r-3*v) +
      (x-l)^3 * (poly a b k r-v) := by
    unfold poly slope
    ring
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left positive).mp
    (identity ▸ add_nonneg (add_nonneg (add_nonneg t₀ t₁) t₂) t₃))

/-- On x=l+s with s nonnegative, the three nonconstant Taylor
coefficients suffice to bound the whole ray by the value at l. -/
theorem on_ray {a b k l x : ℝ} (hx : l ≤ x)
    (h₁ : 0 ≤ slope a b k l) (h₂ : 0 ≤ b+3*k*l) (h₃ : 0 ≤ k) :
    poly a b k l ≤ poly a b k x := by
  have hs : 0 ≤ x-l := sub_nonneg.mpr hx
  have identity : poly a b k x - poly a b k l =
      slope a b k l*(x-l) + (b+3*k*l)*(x-l)^2 + k*(x-l)^3 := by
    unfold poly slope
    ring
  exact sub_nonneg.mp (identity ▸ add_nonneg
    (add_nonneg (mul_nonneg h₁ hs) (mul_nonneg h₂ (sq_nonneg _)))
    (mul_nonneg h₃ (pow_nonneg hs 3)))

end Sharp.SmallMoments
