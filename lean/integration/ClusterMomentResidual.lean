module

public import integration.ClusterMomentPrice

/-! Conditional centering cancels the linear term in the polynomial
expansion on each sign. Bound the remaining divided difference on the
actual support before multiplying by the sign's variance. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def Degree.nat : Degree → ℕ
  | .two => 2 | .three => 3 | .four => 4

def Degree.kernel : Degree → ℚ → ℚ → ℚ
  | .two, _, _ => 1
  | .three, a, x => x+2*a
  | .four, a, x => x^2+2*a*x+3*a^2

theorem Degree.kernel_eq (j : Degree) (a x : ℚ) : (j.kernel a x:ℝ) = conditionalPricingKernel j.nat a x := by
  cases j <;> simp [nat,kernel,conditionalPricingKernel_two,conditionalPricingKernel_three,conditionalPricingKernel_four]

def sideMoment (P : ProbabilityMeasure ℝ) (b : Bool) (j : Degree) :=
  ∫ x, |x|^j.nat ∂(μ P b)

def meanMoment (P : ProbabilityMeasure ℝ) (b : Bool) (j : Degree) :=
  (μ P b).real univ * (center P b)^j.nat

def Degree.kernelBand (j : Degree) (mean : RationalRange) (edge radius : ℚ) : RationalRange :=
  ⟨j.kernel mean.lo edge, j.kernel mean.hi radius⟩

theorem sideMoment_residual {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (b : Bool) (j : Degree)
    {mean : RationalRange} {edge radius : ℚ} (m : mean.Contains (center P b)) (m0 : 0 ≤ mean.lo)
    (e0 : 0 ≤ edge) (support : ∀ᵐ x ∂(μ P b), (edge:ℝ) ≤ |x| ∧ |x| ≤ (radius:ℝ)) :
    let c := j.kernelBand mean edge radius
    (c.lo:ℝ)*variance P b ≤ sideMoment P b j-meanMoment P b j ∧
      sideMoment P b j-meanMoment P b j ≤ (c.hi:ℝ)*variance P b := by
  let a := center P b
  let W := residual P b
  let f := fun x : ℝ => |x|^j.nat
  let slope := (j.nat:ℝ)*a^(j.nat-1)
  let poly := fun k x : ℝ => a^j.nat+slope*W x+k*(W x)^2
  have i1 : Integrable W (μ P b) := by
    cases b
    · exact law.integrable_signResidual.restrict.neg
    · exact law.integrable_signResidual.restrict
  have i2 : Integrable (fun x => (W x)^2) (μ P b) := by
    dsimp only [W]; simp_rw [residual_square]; exact law.integrable_signResidual_sq.restrict
  have ip (k : ℝ) : Integrable (poly k) (μ P b) :=
    ((integrable_const _).add (i1.const_mul slope)).add (i2.const_mul k)
  have lin : Integrable (fun x => a^j.nat+slope*W x) (μ P b) := (integrable_const _).add (i1.const_mul _)
  have value (k : ℝ) : ∫ x, poly k x ∂(μ P b) = meanMoment P b j+k*variance P b := by
    change (∫ x, (a^j.nat+slope*W x)+k*(W x)^2 ∂(μ P b)) = _
    rw [integral_add lin (i2.const_mul k),
      integral_add (integrable_const (a^j.nat)) (i1.const_mul slope),integral_const_mul,integral_const_mul,
      residual_zero law b,variance_eq,integral_const]
    simp only [meanMoment,a,smul_eq_mul,mul_zero,add_zero]
  have fi : Integrable f (μ P b) := by
    apply (integrable_const ((radius:ℝ)^j.nat)).mono' (continuous_abs.pow _).aestronglyMeasurable
    filter_upwards [support] with x hx
    change ‖|x|^j.nat‖ ≤ (radius:ℝ)^j.nat
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (abs_nonneg x) _)]
    exact pow_le_pow_left₀ (abs_nonneg x) hx.2 _
  let L := (j.kernel mean.lo edge:ℝ)
  let U := (j.kernel mean.hi radius:ℝ)
  have enclose : ∀ᵐ x ∂(μ P b), poly L x ≤ f x ∧ f x ≤ poly U x := by
    filter_upwards [support,residual_eq law b] with x hx hw
    have a0 := (by exact_mod_cast m0 : (0:ℝ) ≤ mean.lo).trans m.1
    have kl := conditionalPricingKernel_mono j.nat (by exact_mod_cast m0) m.1 (by exact_mod_cast e0) hx.1
    have ku := conditionalPricingKernel_mono j.nat a0 m.2 (abs_nonneg x) hx.2
    have id := pow_sub_pow_sub_linear_eq_sq_mul_sum (j:=j.nat) (by cases j <;> decide) |x| a
    dsimp only [poly,L,U,f,W,slope]
    rw [hw,j.kernel_eq,j.kernel_eq]
    exact ⟨by linarith only [id,mul_le_mul_of_nonneg_left kl (sq_nonneg (|x|-a))],
      by linarith only [id,mul_le_mul_of_nonneg_left ku (sq_nonneg (|x|-a))]⟩
  have lower := integral_mono_ae (ip L) fi (enclose.mono fun _ hx => hx.1)
  have upper := integral_mono_ae fi (ip U) (enclose.mono fun _ hx => hx.2)
  change (∫ x, poly L x ∂(μ P b)) ≤ sideMoment P b j at lower
  change sideMoment P b j ≤ ∫ x, poly U x ∂(μ P b) at upper
  rw [value] at lower upper
  change L*variance P b ≤ sideMoment P b j-meanMoment P b j ∧ sideMoment P b j-meanMoment P b j ≤ U*variance P b
  exact ⟨by linarith only [lower],by linarith only [upper]⟩

end Sharp.ClusterSide
