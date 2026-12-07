module

public import BerryEsseen.Probability.ConditionalVariance

/-!
# The actual sign classes constrain their conditional noises

Normalizing a nonnull restriction preserves its support. For the canonical
positive/nonpositive partition this gives `U₀ ≤ p` and `U₁ > -q` almost
surely, where `p=P(X>0)` and `q=P(X≤0)`. The nonpositive side includes any
atom at zero, so its inequality is deliberately non-strict.

These bounds come from the sign split alone. Their inward widths sum to one;
they do not establish the stronger positive support gap used in the count
comparison, nor any absolute support bound.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace BerryEsseen.Mixture

/-- A normalized nonnull restriction is concentrated on the restricted set.
The nonzero-mass premise avoids claiming support for an arbitrary normalized
null component. -/
theorem ae_mem_partitionComponent (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (hS : MeasurableSet S) (hMass : P S ≠ 0) :
    ∀ᵐ x ∂(partitionComponent P S : Measure ℝ), x ∈ S := by
  rw [partitionComponent_eq_inv_mass_smul P S hMass]
  exact Measure.ae_smul_measure (ae_restrict_mem hS) _

/-- Zero belongs to the nonpositive component, hence the weak endpoint. -/
theorem negativeSignNoise_le_prob {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    ∀ᵐ x ∂negativeSignNoise P, x ≤ (P (Set.Ioi 0) : ℝ) := by
  unfold negativeSignNoise partitionNoise
  apply (ae_map_iff (by fun_prop) measurableSet_Iic).2
  filter_upwards [ae_mem_partitionComponent P (Set.Ioi 0)ᶜ
    measurableSet_Ioi.compl hP.sign_partition_masses_ne_zero.2] with x hx
  have hx0 : x ≤ 0 := not_lt.mp hx
  rw [div_le_iff₀ (signGap_pos hP), signCenter_eq_neg_gap_mul_prob hP]
  nlinarith

/-- The positive component is supported strictly above zero before centering,
so its noise is strictly above `-q`. -/
theorem positiveSignNoise_gt_neg_compl_prob {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    ∀ᵐ x ∂positiveSignNoise P, -(P (Set.Ioi 0)ᶜ : ℝ) < x := by
  have hmass : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hq : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith
  have hcenter : signCenter P + signGap P = signGap P * (P (Set.Ioi 0)ᶜ : ℝ) := by
    rw [signCenter_eq_neg_gap_mul_prob hP, hq]
    ring
  unfold positiveSignNoise partitionNoise
  apply (ae_map_iff (by fun_prop) measurableSet_Ioi).2
  filter_upwards [ae_mem_partitionComponent P (Set.Ioi 0)
    measurableSet_Ioi hP.sign_partition_masses_ne_zero.1] with x hx
  have hx0 : 0 < x := hx
  rw [lt_div_iff₀ (signGap_pos hP), hcenter]
  nlinarith

/-- Weak form convenient for absolute-value and polynomial identities. -/
theorem positiveSignNoise_ge_neg_compl_prob {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    ∀ᵐ x ∂positiveSignNoise P, -(P (Set.Ioi 0)ᶜ : ℝ) ≤ x := by
  filter_upwards [positiveSignNoise_gt_neg_compl_prob hP] with x hx
  exact hx.le

end BerryEsseen.Mixture
