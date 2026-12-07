module

public import Sharp.SignMoments
public import integration.StripReplay

/-! Passage to the count coordinate at the actual conditional mean gap.
The variances priced by the physical acquisition are unnormalized. Each
weighted second moment in the count comparison is that same one-sided
variance divided by the square of the mean gap. -/

@[expose] public section
noncomputable section
open BerryEsseen BerryEsseen.Mixture MeasureTheory Set
namespace Sharp.IidCounts

private theorem component_second (P : ProbabilityMeasure ℝ) (S : Set ℝ) (a d : ℝ) :
    (P S:ℝ)*second (partitionNoise P S a d) =
      (∫ x in S, (x-a)^2 ∂(P:Measure ℝ))/d^2 := by
  rw [second,partitionNoise,integral_map (f:=fun x : ℝ => x^2) (by fun_prop) (by fun_prop)]
  simp_rw [div_pow]
  rw [integral_div,setIntegral_eq_prob_mul_partitionComponent]
  ring

theorem sign_second {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) :
    (1-p P)*second (lowerNoise P (gap P)) = negCondVariance P/(gap P)^2 ∧
      p P*second (upperNoise P (gap P)) = posCondVariance P/(gap P)^2 := by
  have centre : -(p P)*gap P = signCenter P := (centers law).1
  have mass : (P (Ioi 0)ᶜ:ℝ) = 1-p P := by
    have total : (P (Ioi 0)ᶜ:ℝ)+p P = 1 := by
      unfold p
      exact_mod_cast partition_masses_add P (Ioi 0) measurableSet_Ioi
    linarith only [total]
  constructor
  · rw [← mass,lowerNoise,component_second,centre,negCondVariance]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi.compl
    intro x hx
    simp only [signResidual,signMean,ite_eq_right (show ¬ 0 < x from hx)]
  · change (P (Ioi 0):ℝ)*second (partitionNoise P (Ioi 0) (-(p P)*gap P+gap P) (gap P)) = _
    rw [component_second,centre,posCondVariance]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [signResidual,signMean,ite_eq_left (mem_Ioi.mp hx)]
    rfl

/-- Closed outer support radii suffice, including when a support atom
occurs exactly on the last verified contact radius. -/
theorem sign_noise_intervals {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {L R : ℚ} (radii : SignRadii P L R) (g : BoundedSupportGap P) (hl : g.left < 0) (hr : 0 < g.right) :
    (∀ᵐ u ∂lowerNoise P (gap P), u ∈ Icc (-((L:ℝ)/gap P-p P)) (negNormInward P (-g.left))) ∧
    (∀ᵐ u ∂upperNoise P (gap P), u ∈ Icc (-(posNormInward P g.right)) ((R:ℝ)/gap P-(1-p P))) := by
  let d := gap P
  have hd : 0 < d := gap_pos law
  have gap0 : (P:Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by simpa only [neg_neg] using g.measure_gap
  have outside := measure_Ioo_eq_zero_iff_ae_le_or_ge.mp gap0
  simp only [neg_neg] at outside
  have cond {S : Set ℝ} (nonzero : P S ≠ 0) {f : ℝ → Prop}
      (ae : ∀ᵐ x ∂(P:Measure ℝ).restrict S, f x) : ∀ᵐ x ∂(partitionComponent P S:Measure ℝ), f x := by
    rw [partitionComponent_eq_inv_mass_smul P S nonzero]
    exact Measure.ae_smul_measure ae _
  constructor
  · unfold lowerNoise partitionNoise
    apply (ae_map_iff (by fun_prop) measurableSet_Icc).2
    apply cond law.sign_partition_masses_ne_zero.2
    rw [ae_restrict_iff' measurableSet_Ioi.compl]
    filter_upwards [outside,radii.negative] with x side radius nonpositive
    have x0 : x ≤ 0 := not_lt.mp nonpositive
    have xL := side.resolve_right (not_le.mpr (x0.trans_lt hr))
    have bound := radius (xL.trans_lt hl)
    rw [abs_of_nonpos x0] at bound
    change (x-(-(p P)*d))/d ∈ Icc (-((L:ℝ)/d-p P)) ((d*p P-(-g.left))/d)
    constructor
    · rw [le_div_iff₀ hd]; field_simp [hd.ne']; linarith only [bound]
    · exact div_le_div_of_nonneg_right (by linarith only [xL]) hd.le
  · unfold upperNoise partitionNoise
    apply (ae_map_iff (by fun_prop) measurableSet_Icc).2
    apply cond law.sign_partition_masses_ne_zero.1
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [outside,radii.positive] with x side radius pos
    have x0 := mem_Ioi.mp pos
    have xR := side.resolve_left (not_le.mpr (hl.trans x0))
    have bound := radius x0
    rw [abs_of_pos x0] at bound
    change (x-(-(p P)*d+d))/d ∈ Icc (-((d*(1-p P)-g.right)/d)) ((R:ℝ)/d-(1-p P))
    constructor
    · rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith only [xR]) hd.le
    · rw [div_le_iff₀ hd]; field_simp [hd.ne']; linarith only [bound]

end Sharp.IidCounts
