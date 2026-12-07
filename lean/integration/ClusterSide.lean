module

public import integration.DisplacementPrice
public import BerryEsseen.Probability.TwoPointDefectClassification

/-! Conditional magnitudes on the two signs of the original marginal.
The negative class includes zero. A central gap later gives zero mass
there. The variances and cubic residuals are unnormalized sign integrals. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def region (positive : Bool) : Set ℝ := if positive then Ioi 0 else (Ioi 0)ᶜ
def μ (P : ProbabilityMeasure ℝ) (positive : Bool) := (P:Measure ℝ).restrict (region positive)
instance (P : ProbabilityMeasure ℝ) (b : Bool) : IsFiniteMeasure (μ P b) := by
  unfold μ; infer_instance
def center (P : ProbabilityMeasure ℝ) (b : Bool) := if b then posSignMeanMag P else negSignMeanMag P
def variance (P : ProbabilityMeasure ℝ) (b : Bool) := if b then posCondVariance P else negCondVariance P
def residual (P : ProbabilityMeasure ℝ) (b : Bool) (x : ℝ) :=
  if b then signResidual P x else -signResidual P x
def cubic (P : ProbabilityMeasure ℝ) (b : Bool) (edge : ℝ) :=
  ∫ x, (|x|-edge)*(signResidual P x)^2 ∂(μ P b)

theorem residual_eq {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (b : Bool) :
    ∀ᵐ x ∂(μ P b), residual P b x = |x|-center P b := by
  cases b
  · simp only [μ,region,Bool.false_eq_true,ite_false,ae_restrict_iff' measurableSet_Ioi.compl]
    filter_upwards with x hx
    change ¬0<x at hx
    simp only [residual,center,Bool.false_eq_true,ite_false,signResidual,signMean,ite_eq_right hx,
      abs_of_nonpos (not_lt.mp hx),negSignMeanMag,Mixture.signCenter_eq_neg_gap_mul_prob law]
    ring
  · simp only [μ,region,ite_true,ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    change 0<x at hx
    simp only [residual,center,ite_true,signResidual,signMean,ite_eq_left hx,abs_of_pos hx,
      posSignMeanMag,Mixture.signCenter_eq_neg_gap_mul_prob law]
    ring

theorem residual_square (P : ProbabilityMeasure ℝ) (b : Bool) (x : ℝ) :
    residual P b x^2 = signResidual P x^2 := by cases b <;> simp [residual]

theorem variance_eq (P : ProbabilityMeasure ℝ) (b : Bool) :
    (∫ x, residual P b x^2 ∂(μ P b)) = variance P b := by
  simp_rw [residual_square]
  cases b <;> rfl

theorem residual_zero {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (b : Bool) :
    ∫ x, residual P b x ∂(μ P b) = 0 := by
  cases b
  · simpa only [residual,μ,region,Bool.false_eq_true,ite_false,integral_neg,neg_eq_zero]
      using law.setIntegral_signResidual_compl_Ioi
  · exact law.setIntegral_signResidual_Ioi

private theorem integrable_tail {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {b : Bool} {edge top : ℝ} (bounds : ∀ᵐ x ∂(μ P b), edge ≤ |x| ∧ |x| ≤ top) :
    Integrable (fun x => (|x|-edge)*(signResidual P x)^2) (μ P b) := by
  have sq : Integrable (fun x => (signResidual P x)^2) (μ P b) := law.integrable_signResidual_sq.restrict
  have meas : Measurable (fun x : ℝ => (|x|-edge)*(signResidual P x)^2) :=
    ((continuous_abs.measurable.sub measurable_const).mul ((measurable_signResidual P).pow_const 2))
  apply (sq.const_mul (top-edge)).mono' meas.aestronglyMeasurable
  filter_upwards [bounds] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 _) (sq_nonneg _)

theorem side {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (b : Bool)
    {edge top u : ℝ} (inward : edge ≤ center P b) (outward : top-center P b ≤ u)
    (bounds : ∀ᵐ x ∂(μ P b), edge ≤ |x| ∧ |x| ≤ top) :
    Displacement.Side ((μ P b).real univ) (center P b-edge) u (variance P b) (cubic P b edge) := by
  have centered := residual_eq law b
  have supp : ∀ᵐ x ∂(μ P b), -(center P b-edge) ≤ residual P b x ∧ residual P b x ≤ u := by
    filter_upwards [bounds,centered] with x hx hw
    rw [hw]; exact ⟨by linarith only [hx.1],by linarith only [hx.2,outward]⟩
  have tilted : (fun x => (residual P b x+(center P b-edge))*(residual P b x)^2) =ᵐ[μ P b]
      (fun x => (|x|-edge)*(signResidual P x)^2) := by
    filter_upwards [centered] with x hw
    rw [residual_square,hw]; ring
  have i1 : Integrable (residual P b) (μ P b) := by
    cases b
    · exact law.integrable_signResidual.restrict.neg
    · exact law.integrable_signResidual.restrict
  have i2 : Integrable (fun x => residual P b x^2) (μ P b) := by
    simp_rw [residual_square]; exact law.integrable_signResidual_sq.restrict
  have physical := Displacement.Side.of_centered (sub_nonneg.mpr inward) supp (residual_zero law b) i1 i2
    ((integrable_tail law bounds).congr tilted.symm)
  rwa [variance_eq,integral_congr_ae tilted] at physical

theorem weighted_integral {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (b : Bool)
    {edge top : ℝ} (bounds : ∀ᵐ x ∂(μ P b), edge ≤ |x| ∧ |x| ≤ top) (d : ℝ) :
    (∫ x, (d*(|x|+2*center P b)+6*edge)*(signResidual P x)^2 ∂(μ P b)) =
    (d*(edge+2*center P b)+6*edge)*variance P b+d*cubic P b edge := by
  let c := d*(edge+2*center P b)+6*edge
  have sq : Integrable (fun x => (signResidual P x)^2) (μ P b) := law.integrable_signResidual_sq.restrict
  have eq : (fun x => (d*(|x|+2*center P b)+6*edge)*(signResidual P x)^2) =
      (fun x => c*(signResidual P x)^2+d*((|x|-edge)*(signResidual P x)^2)) := by
    funext x; dsimp [c]; ring
  rw [eq,integral_add (sq.const_mul c) ((integrable_tail law bounds).const_mul d),
    integral_const_mul,integral_const_mul]
  have same := variance_eq P b
  simp_rw [residual_square] at same
  rw [same]; rfl

end Sharp.ClusterSide
