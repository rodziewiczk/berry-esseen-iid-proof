module

public import BerryEsseen.Analysis.QuarticMajorant
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Integrating the matched-slope majorant

The pointwise quartic comparison implies an expectation inequality for an
actual random variable. Finite fourth absolute moment supplies integrability
of every shifted polynomial term. The incoming floor is integrable because
its positive part grows at most linearly. The outgoing event is strictly
`X > u`, including when the distribution has an atom at `u`.

These statements apply only under the displayed fourth-moment assumption.
They do not assert that an arbitrary standardized law has a fourth moment;
the manuscript must acquire that hypothesis for the relevant noise variable.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace BerryEsseen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- Every shifted power up to degree four is integrable under a finite fourth
absolute moment. Measurability of `X` is a separate, explicit hypothesis. -/
theorem integrable_shift_pow (hXm : AEStronglyMeasurable X μ)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ) (u : ℝ) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun ω => (X ω - u) ^ k) μ := by
  have hp4 : MemLp X (4 : ℝ≥0∞) μ := by
    apply (integrable_norm_rpow_iff hXm (by norm_num) (by norm_num)).mp
    simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs] using hX4
  have hs4 : MemLp (fun ω => X ω - u) (4 : ℝ≥0∞) μ := hp4.sub (memLp_const u)
  have hsk : MemLp (fun ω => X ω - u) (k : ℝ≥0∞) μ :=
    hs4.mono_exponent (by exact_mod_cast hk)
  have hsm : AEStronglyMeasurable (fun ω => (X ω - u) ^ k) μ := by fun_prop
  apply (integrable_norm_iff hsm).mp
  simpa only [norm_pow] using hsk.integrable_norm_pow'

/-- Unshifted lower moments, as a convenience for moment expansions. -/
theorem integrable_pow_of_abs_fourth (hXm : AEStronglyMeasurable X μ)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun ω => X ω ^ k) μ := by
  simpa only [sub_zero] using integrable_shift_pow hXm hX4 0 k hk

/-- The shifted quartic is integrable without any sign restriction on its
parameters; sign restrictions are needed only for the majorant inequality. -/
theorem integrable_matchedSlopeMajorant (hXm : AEStronglyMeasurable X μ)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ) (a c R₀ u : ℝ) :
    Integrable (fun ω => matchedSlopeMajorant a c R₀ (X ω - u)) μ := by
  have h1 : Integrable (fun ω => a * (X ω - u)) μ := by
    simpa only [pow_one] using (integrable_shift_pow hXm hX4 u 1 (by norm_num)).const_mul a
  have h2 : Integrable (fun ω => (a * (X ω - u)) ^ 2) μ := by
    simpa only [mul_pow] using (integrable_shift_pow hXm hX4 u 2 (by norm_num)).const_mul (a ^ 2)
  have h4 : Integrable (fun ω => (a * (X ω - u)) ^ 4) μ := by
    simpa only [mul_pow] using (integrable_shift_pow hXm hX4 u 4 (by norm_num)).const_mul (a ^ 4)
  exact ((h1.neg.sub (h2.div_const 2)).add (h4.div_const 2)).add
    (h2.const_mul (matchedSlopeEta a c R₀))

/-- The incoming floor has at most linear growth, including every floor knot. -/
theorem positiveFloor_le_abs_div {c : ℝ} (hc : 0 < c) (z : ℝ) :
    max 0 (Int.floor (-z / c) : ℝ) ≤ |z| / c := by
  apply max_le (div_nonneg (abs_nonneg z) hc.le)
  exact (Int.floor_le _).trans (div_le_div_of_nonneg_right (neg_le_abs z) hc.le)

theorem incomingFloorReward_abs_le {c : ℝ} (hc : 0 < c) (R₀ z : ℝ) :
    |incomingFloorReward c R₀ z| ≤ |R₀| * (|z| / c) := by
  rw [incomingFloorReward, abs_mul,
    abs_of_nonneg (le_max_left (0 : ℝ) (Int.floor (-z / c) : ℝ))]
  exact mul_le_mul_of_nonneg_left (positiveFloor_le_abs_div hc z) (abs_nonneg R₀)

@[fun_prop]
theorem measurable_incomingFloorReward (c R₀ : ℝ) : Measurable (incomingFloorReward c R₀) := by
  unfold incomingFloorReward
  fun_prop

omit [IsProbabilityMeasure μ] in
/-- Only a first absolute moment is needed to integrate the floor reward. -/
theorem integrable_incomingFloorReward (hX : Integrable X μ) {c : ℝ}
    (hc : 0 < c) (R₀ : ℝ) : Integrable (fun ω => incomingFloorReward c R₀ (X ω)) μ := by
  apply ((hX.abs.div_const c).const_mul |R₀|).mono'
    ((measurable_incomingFloorReward c R₀).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun ω => by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using incomingFloorReward_abs_le hc R₀ (X ω)

/-- Integrability of the strict outgoing indicator, without atomlessness. -/
theorem integrable_strictOutgoing (hXm : Measurable X) (u : ℝ) :
    Integrable (fun ω => if 0 < X ω - u then (1 : ℝ) else 0) μ := by
  have hs : MeasurableSet {ω | u < X ω} := measurableSet_lt measurable_const hXm
  convert (integrable_const (μ := μ) (1 : ℝ)).indicator hs using 1
  funext ω
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, sub_pos]

omit [IsProbabilityMeasure μ] in
/-- The outgoing probability is strictly above the phase. An atom at `u` is
excluded, exactly as in the pointwise staircase majorant. -/
theorem integral_strictOutgoing (hXm : Measurable X) (u : ℝ) :
    (∫ ω, (if 0 < X ω - u then (1 : ℝ) else 0) ∂μ) = μ.real {ω | u < X ω} := by
  have hs : MeasurableSet {ω | u < X ω} := measurableSet_lt measurable_const hXm
  simpa only [Set.indicator_apply, Set.mem_ofPred_eq, sub_pos, Pi.one_apply] using
    (integral_indicator_one (μ := μ) hs)

/-- The full integrated pointwise majorant: both integrands are integrable,
including the unbounded incoming floor. -/
theorem integrated_matchedSlopeMajorant (hXm : Measurable X)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ) {a c R₀ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hR₀ : 0 ≤ R₀) (u : ℝ) :
    (∫ ω, -(if 0 < X ω - u then (1 : ℝ) else 0) +
      incomingFloorReward c R₀ (X ω - u) ∂μ) ≤
    ∫ ω, matchedSlopeMajorant a c R₀ (X ω - u) ∂μ := by
  have hshift : Integrable (fun ω => X ω - u) μ := by
    simpa only [pow_one] using integrable_shift_pow hXm.aestronglyMeasurable hX4 u 1 (by norm_num)
  apply integral_mono
    ((integrable_strictOutgoing hXm u).neg.add (integrable_incomingFloorReward hshift hc R₀))
    (integrable_matchedSlopeMajorant hXm.aestronglyMeasurable hX4 a c R₀ u)
  exact fun ω => matchedSlopeMajorant_bound ha hc hR₀ (X ω - u)

/-- The same expectation bound written with the actual strict-event
probability. This is the probabilistic interpretation of the staircase. -/
theorem strictProbability_floor_le_quartic (hXm : Measurable X)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ) {a c R₀ : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hR₀ : 0 ≤ R₀) (u : ℝ) :
    -μ.real {ω | u < X ω} + (∫ ω, incomingFloorReward c R₀ (X ω - u) ∂μ) ≤
      ∫ ω, matchedSlopeMajorant a c R₀ (X ω - u) ∂μ := by
  have hshift : Integrable (fun ω => X ω - u) μ := by
    simpa only [pow_one] using integrable_shift_pow hXm.aestronglyMeasurable hX4 u 1 (by norm_num)
  have hi := integrated_matchedSlopeMajorant hXm hX4 ha hc hR₀ u
  rw [integral_add (f := fun ω => -(if 0 < X ω - u then (1 : ℝ) else 0))
    (integrable_strictOutgoing hXm u).neg
    (integrable_incomingFloorReward hshift hc R₀), integral_neg, integral_strictOutgoing hXm u] at hi
  exact hi

end BerryEsseen
