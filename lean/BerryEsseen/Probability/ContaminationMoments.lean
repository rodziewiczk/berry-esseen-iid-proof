module

public import BerryEsseen.Analysis.RadialPricingAndKBounds
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.NormPow

/-!
# Centered third moment under contamination

The raw contamination `(1-epsilon)P + epsilon*delta_y` has mean `epsilon*y`.
Its centered third moment is the scalar expression below on `[0,1]`. We
extend that expression to real epsilon to differentiate at zero. The
derivative under the integral uses only a finite third moment: its uniform
majorant for `|epsilon| < 1` is the integrable quadratic
`3*|y|*(|x|+|y|)^2`. In particular, an atom at zero creates no derivative gap.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace BerryEsseen

/-- Scalar extension of the centered third moment of the contaminated law. -/
def contaminationThirdMoment (P : ProbabilityMeasure ℝ) (y ε : ℝ) : ℝ :=
  (1 - ε) * (∫ x : ℝ, |x - ε * y| ^ 3 ∂(P : Measure ℝ)) +
    ε * |(1 - ε) * y| ^ 3

theorem StandardizedLaw.integrable_shift_abs_cube {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (a : ℝ) :
    Integrable (fun x : ℝ => |x - a| ^ 3) (P : Measure ℝ) := by
  have hi : Integrable (fun x : ℝ => (x - a) ^ 3) (P : Measure ℝ) := by
    convert (((hP.integrable_cube.sub (hP.integrable_sq.const_mul (3 * a))).add
      (hP.integrable_id.const_mul (3 * a ^ 2))).sub (integrable_const (a ^ 3))) using 1
    funext x
    dsimp
    ring
  simpa only [Real.norm_eq_abs, abs_pow] using hi.norm

/-- The absolute cube is differentiable at every point, including zero. -/
theorem hasDerivAt_abs_cube (x : ℝ) :
    HasDerivAt (fun t : ℝ => |t| ^ 3) (3 * x * |x|) x := by
  have h := hasDerivAt_abs_rpow x (by norm_num : (1 : ℝ) < 3)
  norm_num at h
  convert h using 1
  ring

theorem hasDerivAt_shift_abs_cube (x y ε : ℝ) :
    HasDerivAt (fun t : ℝ => |x - t * y| ^ 3)
      (-3 * y * (x - ε * y) * |x - ε * y|) ε := by
  have h := (hasDerivAt_abs_cube (x - ε * y)).comp ε
    (((hasDerivAt_id ε).mul_const y).const_sub x)
  convert h using 1
  · funext t
    rfl
  · ring

private theorem derivative_bound (x y ε : ℝ) (hε : |ε| < 1) :
    ‖-3 * y * (x - ε * y) * |x - ε * y|‖ ≤ 3 * |y| * (|x| + |y|) ^ 2 := by
  have hb : |x - ε * y| ≤ |x| + |y| := by
    calc
      |x - ε * y| ≤ |x| + |ε * y| := abs_sub _ _
      _ = |x| + |ε| * |y| := by rw [abs_mul]
      _ ≤ |x| + |y| := by nlinarith [abs_nonneg y]
  have hs := pow_le_pow_left₀ (abs_nonneg (x - ε * y)) hb 2
  calc
    ‖-3 * y * (x - ε * y) * |x - ε * y|‖ = 3 * |y| * |x - ε * y| ^ 2 := by
      simp only [Real.norm_eq_abs, abs_mul, abs_abs]
      rw [show |(-3 : ℝ)| = 3 by norm_num]
      ring
    _ ≤ 3 * |y| * (|x| + |y|) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)

private theorem integrable_derivative_bound {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y : ℝ) :
    Integrable (fun x : ℝ => 3 * |y| * (|x| + |y|) ^ 2) (P : Measure ℝ) := by
  have hi := ((hP.integrable_sq.add (hP.integrable_id.norm.const_mul (2 * |y|))).add
    (integrable_const (|y| ^ 2))).const_mul (3 * |y|)
  convert hi using 1
  funext x
  dsimp
  congr 1
  nlinarith [sq_abs x]

/-- Dominated differentiation of the shifted cubic uses a quadratic majorant,
so no fourth or higher moment is assumed. -/
theorem hasDerivAt_integral_shift_abs_cube {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y : ℝ) :
    HasDerivAt (fun ε : ℝ => ∫ x : ℝ, |x - ε * y| ^ 3 ∂(P : Measure ℝ))
      (-3 * y * signedSecondMoment P) 0 := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := (P : Measure ℝ)) (F := fun ε x : ℝ => |x - ε * y| ^ 3)
    (F' := fun ε x : ℝ => -3 * y * (x - ε * y) * |x - ε * y|)
    (bound := fun x : ℝ => 3 * |y| * (|x| + |y|) ^ 2)
    (s := Metric.ball (0 : ℝ) 1) (Metric.ball_mem_nhds 0 (by norm_num))
    (Eventually.of_forall fun ε => by fun_prop)
    (by simpa using hP.integrable_abs_cube)
    (by fun_prop)
    (Eventually.of_forall fun x ε hε => derivative_bound x y ε (by simpa using hε))
    (integrable_derivative_bound hP y)
    (Eventually.of_forall fun x ε _ => hasDerivAt_shift_abs_cube x y ε)
  convert h.2 using 1
  simp only [zero_mul, sub_zero]
  rw [show (fun x : ℝ => -3 * y * x * |x|) =
    (fun x : ℝ => (-3 * y) * (x * |x|)) by funext x; ring,
    integral_const_mul]
  rfl

theorem contaminationThirdMoment_zero (P : ProbabilityMeasure ℝ) (y : ℝ) :
    contaminationThirdMoment P y 0 = thirdAbsoluteMoment P := by
  simp [contaminationThirdMoment, thirdAbsoluteMoment]

/-- The centered cubic derivative retains the signed second moment beta. -/
theorem hasDerivAt_contaminationThirdMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (y : ℝ) :
    HasDerivAt (contaminationThirdMoment P y)
      (|y| ^ 3 - thirdAbsoluteMoment P - 3 * y * signedSecondMoment P) 0 := by
  have h1 := ((hasDerivAt_id (0 : ℝ)).const_sub 1).mul
    (hasDerivAt_integral_shift_abs_cube hP y)
  have hi := (hasDerivAt_abs_cube ((1 - (0 : ℝ)) * y)).comp 0
    (((hasDerivAt_id (0 : ℝ)).const_sub 1).mul_const y)
  have h2 := (hasDerivAt_id (0 : ℝ)).mul hi
  convert h1.add h2 using 1
  · funext ε
    rfl
  · simp only [id_eq, Function.comp_apply, zero_mul, sub_zero, one_mul, add_zero,
      thirdAbsoluteMoment]
    ring

end BerryEsseen
