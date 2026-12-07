module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Cubic bounds on a ray

Taylor expansion of a cubic at the left endpoint is an exact polynomial
identity. Nonpositive shifted coefficients give a bound on the entire closed
ray, including its left endpoint; no sampling or limiting argument is used.
-/

@[expose] public section
namespace BerryEsseen

/-- Nonpositive first, second and third shifted coefficients make a cubic
no larger than its endpoint value on the whole closed ray. -/
theorem cubic_le_at_left_of_shifted_nonpos (a b c d R u : ℝ)
    (hu : R ≤ u) (h3 : a ≤ 0) (h2 : 3*a*R+b ≤ 0)
    (h1 : 3*a*R^2+2*b*R+c ≤ 0) :
    a*u^3+b*u^2+c*u+d ≤ a*R^3+b*R^2+c*R+d := by
  have hx : 0 ≤ u-R := sub_nonneg.mpr hu
  have hthird := mul_nonpos_of_nonpos_of_nonneg h3 (pow_nonneg hx 3)
  have hsecond := mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg (u-R))
  have hfirst := mul_nonpos_of_nonpos_of_nonneg h1 hx
  have hid : a*u^3+b*u^2+c*u+d - (a*R^3+b*R^2+c*R+d) =
      a*(u-R)^3+(3*a*R+b)*(u-R)^2+(3*a*R^2+2*b*R+c)*(u-R) := by ring
  linarith only [hthird, hsecond, hfirst, hid]

/-- The endpoint test and three coefficient tests imply nonpositivity on
the complete ray. Equalities in any test are allowed. -/
theorem cubic_nonpos_on_ray (a b c d R : ℝ)
    (h0 : a*R^3+b*R^2+c*R+d ≤ 0)
    (h1 : 3*a*R^2+2*b*R+c ≤ 0)
    (h2 : 3*a*R+b ≤ 0) (h3 : a ≤ 0) :
    ∀ u : ℝ, R ≤ u → a*u^3+b*u^2+c*u+d ≤ 0 := by
  intro u hu
  exact (cubic_le_at_left_of_shifted_nonpos a b c d R u hu h3 h2 h1).trans h0

end BerryEsseen
