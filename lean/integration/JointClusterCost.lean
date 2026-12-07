module

public import integration.ClusterSide
public import BerryEsseen.Probability.ConditionalVarianceFeasibility

/-! The central gap pays once for the inward displacements, both sign
variances, and both cubic residuals. Retaining those residuals is what
allows the stronger variance prices used in the fixed-index comparison. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.ClusterSide

def binaryPart (P : ProbabilityMeasure ℝ) :=
  (1-totalCondVariance P)*Real.sqrt (1-totalCondVariance P)*bernoulliDefectProfile (P (Ioi 0):ℝ)

theorem binaryPart_eq {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) :
    binaryPart P = Mixture.signGap P*(1-totalCondVariance P)*(6+2*Real.sqrt 10)*((P (Ioi 0):ℝ)-pstar)^2 := by
  let p := (P (Ioi 0):ℝ)
  let v := p*(1-p)
  have hp : p ∈ Ioo (0:ℝ) 1 := by simpa only [p,probMeasure_coe_eq_measureReal] using law.real_positive_weight_mem_Ioo
  have vpos : 0 < v := mul_pos hp.1 (sub_pos.mpr hp.2)
  have id : (Mixture.signGap P*Real.sqrt v)^2 = 1-totalCondVariance P := by
    rw [mul_pow,Real.sq_sqrt vpos.le,law.one_sub_totalCondVariance_eq]
    dsimp only [v,p]; ring
  have root := congrArg Real.sqrt id
  rw [Real.sqrt_sq (mul_nonneg (Mixture.signGap_pos law).le (Real.sqrt_nonneg _))] at root
  unfold binaryPart bernoulliDefectProfile
  rw [← root]
  change _ * (_ * Real.sqrt v) * ((6+2*Real.sqrt 10)*(p-pstar)^2/Real.sqrt v) = _
  field_simp [(Real.sqrt_pos.mpr vpos).ne']; rfl

private theorem movement_eq {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (A B : ℝ) :
    let dn := negCentralInward P A
    let dp := posCentralInward P B
    6*Mixture.signGap P*(1-totalCondVariance P)*
      ((negNormInward P A+posNormInward P B)*(1-(negNormInward P A+posNormInward P B))+
        negNormInward P A*posNormInward P B) =
    6*halfAbsMean P*((A+B)*(dn+dp)+dn*dp) := by
  dsimp only
  unfold negNormInward posNormInward negCentralInward posCentralInward negSignMeanMag posSignMeanMag
  rw [law.one_sub_totalCondVariance_eq,law.halfAbsMean_eq_signGap_mul_prob]
  field_simp [(Mixture.signGap_pos law).ne']; ring

def coefficient (P : ProbabilityMeasure ℝ) (b : Bool) (edge d : ℝ) := d*(edge+2*center P b)+6*edge

theorem common_cost {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (g : BoundedSupportGap P)
    (hl : g.left < 0) (hr : 0 < g.right) {L R : ℝ}
    (left : ∀ᵐ x ∂(μ P false), -g.left ≤ |x| ∧ |x| ≤ L)
    (right : ∀ᵐ x ∂(μ P true), g.right ≤ |x| ∧ |x| ≤ R) :
    let A := -g.left
    let B := g.right
    let dn := negCentralInward P A
    let dp := posCentralInward P B
    let σ := Real.sqrt 10
    binaryPart P+6*halfAbsMean P*(A+B)*(dn+dp)+
      coefficient P true B (σ-1)*posCondVariance P+(σ-1)*cubic P true B+
      coefficient P false A (σ+1)*negCondVariance P+(σ+1)*cubic P false A ≤ supportGapDefect P := by
  obtain ⟨dn,dp,_,_,_,_,_,joint,_⟩ := law.supportGapDefect_ge_joint_and_simultaneous g hl hr
  have zero : (P:Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by simpa only [neg_neg] using g.measure_gap
  have gap := measure_Ioo_eq_zero_iff_ae_le_or_ge.mp zero
  simp only [neg_neg] at gap
  have same : Iio (0:ℝ) =ᵐ[(P:Measure ℝ)] (Ioi 0)ᶜ := by
    filter_upwards [gap] with x hx
    apply propext; change (x < 0) ↔ ¬0<x
    rcases hx with l | r
    · exact iff_of_true (l.trans_lt hl) (not_lt.mpr (l.trans_lt hl).le)
    · exact iff_of_false (not_lt.mpr (hr.trans_le r).le) (not_not.mpr (hr.trans_le r))
  have pos := weighted_integral law true right (Real.sqrt 10-1)
  have neg := weighted_integral law false left (Real.sqrt 10+1)
  have pos_eq : (∫ x in Ioi (0:ℝ), ((Real.sqrt 10-1)*(x+2*posSignMeanMag P)+6*g.right)*
      signResidual P x^2 ∂(P:Measure ℝ)) = coefficient P true g.right (Real.sqrt 10-1)*posCondVariance P+
        (Real.sqrt 10-1)*cubic P true g.right := by
    refine Eq.trans (integral_congr_ae ?_) pos
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioi]; filter_upwards with x hx
    simp only [abs_of_pos (mem_Ioi.mp hx),center,ite_true]
  have neg_eq : (∫ x in Iio (0:ℝ), ((Real.sqrt 10+1)*(-x+2*negSignMeanMag P)+6*(-g.left))*
      signResidual P x^2 ∂(P:Measure ℝ)) = coefficient P false (-g.left) (Real.sqrt 10+1)*negCondVariance P+
        (Real.sqrt 10+1)*cubic P false (-g.left) := by
    rw [setIntegral_congr_set (f:=fun x : ℝ => ((Real.sqrt 10+1)*(-x+2*negSignMeanMag P)+6*(-g.left))*
      signResidual P x^2) same]
    refine Eq.trans (integral_congr_ae ?_) neg
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioi.compl]; filter_upwards with x hx
    simp only [abs_of_nonpos (not_lt.mp hx),center,Bool.false_eq_true,ite_false]
  rw [← binaryPart_eq law,movement_eq law,pos_eq,neg_eq] at joint
  dsimp only at joint ⊢
  have prod := mul_nonneg (law.halfAbsMean_pos.le) (mul_nonneg dn dp)
  nlinarith only [joint,prod]

end Sharp.ClusterSide
