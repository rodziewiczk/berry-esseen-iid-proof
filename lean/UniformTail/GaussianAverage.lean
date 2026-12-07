module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The average of the unnormalized normal density along one phase.
The exponential of the average exponent is a lower bound. On a
segment inside one standard deviation the midpoint is an upper bound. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set
namespace Sharp.UniformTail

def exponent (T d u t : ℝ) : ℝ := -(d+t*u)^2/(2*T)
def kernelMean (T d u : ℝ) : ℝ := ∫ t in (0:ℝ)..1, Real.exp (exponent T d u t)

private theorem average_exponent (T d u : ℝ) :
    (∫ t in (0:ℝ)..1, exponent T d u t) = -(d^2+d*u+u^2/3)/(2*T) := by
  let primitive (t : ℝ) := -(d^2*t+d*u*t^2+u^2*t^3/3)/(2*T)
  have antiderivative (t : ℝ) : HasDerivAt primitive (exponent T d u t) t := by
    have lin := (hasDerivAt_id t).const_mul (d^2)
    have quad := (hasDerivAt_pow 2 t).const_mul (d*u)
    have cub := ((hasDerivAt_pow 3 t).const_mul (u^2)).div_const 3
    apply (((lin.add quad).add cub).neg.div_const (2*T)).congr_deriv
    dsimp [exponent]; ring
  have continuousExponent : Continuous (exponent T d u) := by unfold exponent; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => antiderivative t)
    (continuousExponent.intervalIntegrable _ _)]
  simp [primitive]

private abbrev unitMeasure : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
private instance : IsProbabilityMeasure unitMeasure :=
  ⟨by simp [unitMeasure, Real.volume_Ioc]⟩

private theorem unit_integrable {f : ℝ → ℝ} (h : Continuous f) : Integrable f unitMeasure :=
  (h.integrableOn_Icc (a:=0) (b:=1)).mono_set Ioc_subset_Icc_self

/-- Jensen applied to the quadratic exponent. -/
theorem kernelMean_lower (T d u : ℝ) :
    Real.exp (-(d^2+d*u+u^2/3)/(2*T)) ≤ kernelMean T d u := by
  have hc : Continuous (exponent T d u) := by unfold exponent; fun_prop
  have bound := convexOn_exp.map_integral_le (μ:=unitMeasure) (f:=exponent T d u)
    continuous_exp.continuousOn isClosed_univ (Filter.Eventually.of_forall (fun _ => mem_univ _))
    (unit_integrable hc) (unit_integrable (continuous_exp.comp hc))
  rw [← average_exponent]
  simpa only [kernelMean, intervalIntegral.integral_of_le zero_le_one] using bound

private theorem density_concave {T d u : ℝ} (hT : 0 < T)
    (central : ∀ t ∈ Icc (0:ℝ) 1, (d+t*u)^2 ≤ T) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (fun t => Real.exp (exponent T d u t)) := by
  let g (t : ℝ) := Real.exp (exponent T d u t)
  let a (t : ℝ) := -(d+t*u)*u/T
  have dg (t : ℝ) : HasDerivAt g (a t*g t) t := by
    have de := (((((hasDerivAt_id t).mul_const u).const_add d).pow 2).neg.div_const (2*T)).exp
    apply de.congr_deriv
    dsimp [g,a,exponent]
    ring
  have da (t : ℝ) : HasDerivAt a (-(u^2)/T) t := by
    apply (((((hasDerivAt_id t).mul_const u).const_add d).neg.mul_const u).div_const T).congr_deriv
    ring
  have dd (t : ℝ) : HasDerivAt (fun s => a s*g s)
      ((-(u^2)/T+(a t)^2)*g t) t := by
    apply ((da t).mul (dg t)).congr_deriv
    ring
  have slope : deriv g = fun s => a s*g s := funext (fun t => (dg t).deriv)
  apply concaveOn_of_deriv2_nonpos' (convex_Icc 0 1) (fun t _ => (dg t).differentiableAt.differentiableWithinAt)
  · rw [slope]; exact fun t _ => (dd t).differentiableAt.differentiableWithinAt
  · intro t ht
    change deriv (deriv g) t ≤ 0
    rw [slope,(dd t).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (exp_pos _).le
    have sign := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (central t ht)) (sq_nonneg u)
    dsimp [a]
    field_simp [hT.ne']
    linarith only [sign]

/-- Jensen for the concave density evaluated at the mean t=1/2. -/
theorem kernelMean_upper {T d u : ℝ} (hT : 0 < T)
    (central : ∀ t ∈ Icc (0:ℝ) 1, (d+t*u)^2 ≤ T) :
    kernelMean T d u ≤ Real.exp (-(d+u/2)^2/(2*T)) := by
  let f (t : ℝ) := Real.exp (exponent T d u t)
  have hc : Continuous f := by unfold f exponent; fun_prop
  have member : ∀ᵐ t ∂unitMeasure, t ∈ Icc (0:ℝ) 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono (fun _ h => Ioc_subset_Icc_self h)
  have bound := (density_concave hT central).le_map_integral (μ:=unitMeasure) (f:=id)
    hc.continuousOn isClosed_Icc member (unit_integrable continuous_id) (unit_integrable hc)
  have mean : (∫ t : ℝ, t ∂unitMeasure) = 1/2 := by
    rw [show (∫ t : ℝ, t ∂unitMeasure) = ∫ t in (0:ℝ)..1, t from
      (intervalIntegral.integral_of_le zero_le_one).symm, integral_id]
    norm_num
  change (∫ t : ℝ, f t ∂unitMeasure) ≤ f (∫ t : ℝ, t ∂unitMeasure) at bound
  rw [mean] at bound
  change (∫ t in (0:ℝ)..1, f t) ≤ _
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ ≤ f (1/2) := bound
    _ = _ := by unfold f exponent; rw [show (1/2:ℝ)*u = u/2 by ring]

end Sharp.UniformTail
#print axioms Sharp.UniformTail.kernelMean_lower
#print axioms Sharp.UniformTail.kernelMean_upper
