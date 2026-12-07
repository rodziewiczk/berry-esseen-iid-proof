module

public import Sharp.RationalRoot
public import Sharp.RationalRange
public import Mathlib.Tactic.Linarith

/-! The maximum of the cubic contact payoff. Rounding the positive
stationary point outwards is equivalent to enlarging the linear
coefficient. The resulting gap to the maximum factors as a square. -/

@[expose] public section
namespace Sharp.ContactCubic

def stationary (rho betaAbs : ℚ) : ℚ :=
  (rho+RationalRoot.upper (rho^2+4*betaAbs))/2

def price (rho betaAbs : ℚ) : ℚ :=
  let x := stationary rho betaAbs
  x^2*(2*x-3*rho/2)-rho/2

noncomputable def payoff (rho beta y : ℝ) : ℝ :=
  3*beta*y + 3*rho*y^2/2 - |y|^3

/-- Every rounded point is charged by one common rational number.
The statement holds also at zero skew and on the stationary point. -/
theorem upper {r b : ℚ} (r₀ : 0 ≤ r) (b₀ : 0 ≤ b) {beta : ℝ}
    (hb : |beta| ≤ (b:ℝ)) (y : ℝ) : payoff r beta y - r/2 ≤ (price r b:ℝ) := by
  let root := RationalRoot.upper (r^2+4*b)
  let x := stationary r b
  have rootSpec := RationalRoot.brackets (x:=r^2+4*b) (by positivity)
  have root₀ : 0 < root := rootSpec.2.2.1
  have rr : r ≤ root := by
    by_contra! h
    nlinarith only [rootSpec.2.2.2,b₀,mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos r₀ root₀)]
  have rx : r ≤ x := by dsimp [x,stationary]; linarith only [rr]
  have linear : b ≤ x^2-r*x := by
    dsimp [x,stationary]
    nlinarith only [rootSpec.2.2.2]
  have lx : (b:ℝ) ≤ (x:ℝ)^2-r*x := by exact_mod_cast linear
  have rx' : (r:ℝ) ≤ x := by exact_mod_cast rx
  have r' : (0:ℝ) ≤ r := by exact_mod_cast r₀
  have betaY : beta*y ≤ (b:ℝ)*|y| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg y)
  have payment := mul_le_mul_of_nonneg_right lx (abs_nonneg y)
  have factor : 0 ≤ (2*(x:ℝ)+|y|-3*r/2) := by linarith only [rx',r',abs_nonneg y]
  have square := mul_nonneg (sq_nonneg ((x:ℝ)-|y|)) factor
  unfold payoff price
  push_cast
  change _ ≤ (x:ℝ)^2*(2*x-3*r/2)-r/2
  rw [←sq_abs y]
  nlinarith only [betaY,payment,square]

end Sharp.ContactCubic
