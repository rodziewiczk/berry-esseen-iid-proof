module

public import Sharp.CountStaircase
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integrating the finite count discrepancy. The indicator and finite-sum
identities below are from Berry-Esseen_Lean, revision 7be87bb, Probability/CountCoupling.lean. -/

public section
noncomputable section
open MeasureTheory
namespace Sharp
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

end Sharp
