module

public import BerryEsseen.Analysis.QuarticIntegration
public import BerryEsseen.Analysis.CountStaircase
public import Lean.Elab.Tactic.Omega

/-!
# Integrating the coupled-count staircase

This file concerns actual measurable positions on one probability space,
with nonnegative deterministic weights. It turns pointwise spacing into a
weighted closed-event comparison. Only the reference position needs a finite
first moment; this suffices to integrate the incoming floor.

Identifying the weighted probabilities with the CDF of the manuscript's
original iid sum is a separate mixture/conditioning obligation. No such
identification is assumed implicitly here.
-/

public section

noncomputable section

open MeasureTheory

namespace BerryEsseen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A closed-event indicator is integrable on the probability space. -/
theorem integrable_closedIndicator {X : Ω → ℝ} (hX : Measurable X) (H : ℝ) :
    Integrable (fun ω => if X ω ≤ H then (1 : ℝ) else 0) μ := by
  have hs : MeasurableSet {ω | X ω ≤ H} := measurableSet_le hX measurable_const
  convert (integrable_const (μ := μ) (1 : ℝ)).indicator hs using 1
  funext ω
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

omit [IsProbabilityMeasure μ] in
/-- Closed indicators retain all mass on the event boundary. -/
theorem integral_closedIndicator {X : Ω → ℝ} (hX : Measurable X) (H : ℝ) :
    (∫ ω, (if X ω ≤ H then (1 : ℝ) else 0) ∂μ) = μ.real {ω | X ω ≤ H} := by
  have hs : MeasurableSet {ω | X ω ≤ H} := measurableSet_le hX measurable_const
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply] using
    (integral_indicator_one (μ := μ) hs)

/-- The deterministic baseline sums exactly the legal counts through `k`. -/
theorem sum_countBaseline (n k : ℕ) (hkn : k ≤ n) (w : ℕ → ℝ) :
    (∑ j ∈ Finset.range (n + 1), w j * (if j ≤ k then (1 : ℝ) else 0)) =
      ∑ j ∈ Finset.range (k + 1), w j := by
  classical
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Finite weighted event discrepancies are integrable, irrespective of
whether the individual positions have finite moments. -/
theorem integrable_weightedCountDiscrepancy (n k : ℕ) (w : ℕ → ℝ)
    (Z : ℕ → Ω → ℝ) (hZ : ∀ j, Measurable (Z j)) (H : ℝ) :
    Integrable (fun ω => ∑ j ∈ Finset.range (n + 1),
      w j * ((if Z j ω ≤ H then (1 : ℝ) else 0) - (if j ≤ k then 1 else 0))) μ := by
  apply integrable_finsetSum
  intro j _
  exact ((integrable_closedIndicator (hZ j) H).sub
    (integrable_const (if j ≤ k then (1 : ℝ) else 0))).const_mul (w j)

/-- The expectation of the finite weighted discrepancy is the corresponding
weighted sum of actual closed-event probabilities minus its deterministic baseline. -/
theorem integral_weightedCountDiscrepancy (n k : ℕ) (hkn : k ≤ n) (w : ℕ → ℝ)
    (Z : ℕ → Ω → ℝ) (hZ : ∀ j, Measurable (Z j)) (H : ℝ) :
    (∫ ω, (∑ j ∈ Finset.range (n + 1),
      w j * ((if Z j ω ≤ H then (1 : ℝ) else 0) - (if j ≤ k then 1 else 0))) ∂μ) =
      (∑ j ∈ Finset.range (n + 1), w j * μ.real {ω | Z j ω ≤ H}) -
        ∑ j ∈ Finset.range (k + 1), w j := by
  rw [integral_finsetSum (μ := μ) (f := fun j ω =>
    w j * ((if Z j ω ≤ H then (1 : ℝ) else 0) - (if j ≤ k then 1 else 0)))
    (Finset.range (n + 1)) (fun j _ =>
    ((integrable_closedIndicator (hZ j) H).sub
      (integrable_const (if j ≤ k then (1 : ℝ) else 0))).const_mul (w j))]
  simp_rw [integral_const_mul]
  have hi (j : ℕ) :
      (∫ ω, ((if Z j ω ≤ H then (1 : ℝ) else 0) - (if j ≤ k then 1 else 0)) ∂μ) =
        μ.real {ω | Z j ω ≤ H} - (if j ≤ k then 1 else 0) := by
    rw [integral_sub (integrable_closedIndicator (hZ j) H) (integrable_const _),
      integral_closedIndicator (hZ j) H]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  simp_rw [hi, mul_sub]
  rw [Finset.sum_sub_distrib, sum_countBaseline n k hkn w]

/-- The integrated staircase is finite because its floor has linear growth
and the reference position has a finite first moment. -/
theorem integrable_countStaircase {X : Ω → ℝ} (hX : Measurable X)
    (hInt : Integrable X μ) {c : ℝ} (hc : 0 < c) (R H : ℝ) :
    Integrable (fun ω => -(if 0 < X ω - H then (1 : ℝ) else 0) +
      incomingFloorReward c R (X ω - H)) μ := by
  exact (integrable_strictOutgoing hX H).neg.add
    (integrable_incomingFloorReward (hInt.sub (integrable_const H)) hc R)

/-- Integration of all-pair count spacing. All probabilities are actual
closed events on the common probability space, and the floor integrability
is derived from the first moment of the reference position. -/
theorem weighted_closedProbability_sub_le_staircase_of_spacing
    (n k : ℕ) (w : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (c R H : ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hw : ∀ j, j ≤ n → 0 ≤ w j)
    (hwk : 0 < w k) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hZ : ∀ j, Measurable (Z j)) (hRef : Integrable (Z k) μ)
    (hspace : ∀ᵐ ω ∂μ, ∀ i j, i ≤ j → j ≤ n →
      c * ((j : ℝ) - (i : ℝ)) ≤ Z j ω - Z i ω) :
    ((∑ j ∈ Finset.range (n + 1), w j * μ.real {ω | Z j ω ≤ H}) -
      ∑ j ∈ Finset.range (k + 1), w j) / w k ≤
    ∫ ω, -(if 0 < Z k ω - H then (1 : ℝ) else 0) +
      incomingFloorReward c R (Z k ω - H) ∂μ := by
  have hp : ∀ᵐ ω ∂μ,
      (∑ j ∈ Finset.range (n + 1),
        w j * ((if Z j ω ≤ H then (1 : ℝ) else 0) - (if j ≤ k then 1 else 0))) ≤
      w k * (-(if 0 < Z k ω - H then (1 : ℝ) else 0) +
        incomingFloorReward c R (Z k ω - H)) := by
    filter_upwards [hspace] with ω hω
    exact countDiscrepancy_le_staircase_of_spacing n k w (fun j => Z j ω) c R H
      hkn hc hw hwk hR hratio hω
  have hi := integral_mono_ae
    (integrable_weightedCountDiscrepancy n k w Z hZ H)
    ((integrable_countStaircase (hZ k) hRef hc R H).const_mul (w k)) hp
  rw [integral_weightedCountDiscrepancy n k hkn w Z hZ H, integral_const_mul] at hi
  apply (div_le_iff₀ hwk).mpr
  simpa only [mul_comm] using hi

/-- The normalized weighted closed-event comparison from successor gaps.
The spacing need hold only almost surely; threshold atoms are retained. -/
theorem weighted_closedProbability_sub_le_staircase
    (n k : ℕ) (w : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (c R H : ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hw : ∀ j, j ≤ n → 0 ≤ w j)
    (hwk : 0 < w k) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hZ : ∀ j, Measurable (Z j)) (hRef : Integrable (Z k) μ)
    (hstep : ∀ᵐ ω ∂μ, ∀ j, j < n → c ≤ Z (j + 1) ω - Z j ω) :
    ((∑ j ∈ Finset.range (n + 1), w j * μ.real {ω | Z j ω ≤ H}) -
      ∑ j ∈ Finset.range (k + 1), w j) / w k ≤
    ∫ ω, -(if 0 < Z k ω - H then (1 : ℝ) else 0) +
      incomingFloorReward c R (Z k ω - H) ∂μ := by
  apply weighted_closedProbability_sub_le_staircase_of_spacing n k w Z c R H
    hkn hc hw hwk hR hratio hZ hRef
  filter_upwards [hstep] with ω hω
  exact countSpacing_of_successor n (fun j => Z j ω) c hω

end BerryEsseen
