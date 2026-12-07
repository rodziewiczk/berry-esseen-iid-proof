module

public import BerryEsseen.Probability.WeakSum
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Closed probabilities at moving thresholds

Apply Portmanteau to the joint law of the random value and the deterministic
threshold, on the fixed closed set `{(y,t) | y ≤ t}`. This proves the required
upper bound even when the limiting law has an atom at the limiting threshold.
It does not assert convergence of the closed probabilities at such an atom.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace BerryEsseen

/-- A deterministic real value as a probability measure. -/
def pointLaw (x : ℝ) : ProbabilityMeasure ℝ := ⟨Measure.dirac x, inferInstance⟩

theorem tendsto_pointLaw {ι : Type*} {L : Filter ι} {xs : ι → ℝ} {x : ℝ}
    (hx : Tendsto xs L (𝓝 x)) : Tendsto (fun j => pointLaw (xs j)) L (𝓝 (pointLaw x)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simpa [pointLaw, Function.comp_def] using f.continuous.continuousAt.tendsto.comp hx

private theorem prod_pointLaw_closed (P : ProbabilityMeasure ℝ) (x : ℝ) :
    (P.prod (pointLaw x) : Measure (ℝ × ℝ)) {z | z.1 ≤ z.2} =
      (P : Measure ℝ) (Set.Iic x) := by
  change ((P : Measure ℝ).prod (Measure.dirac x)) {z | z.1 ≤ z.2} = _
  rw [Measure.prod_dirac, Measure.map_apply measurable_prodMk_right
    (isClosed_le continuous_fst continuous_snd).measurableSet]
  rfl

/-- Portmanteau for a moving closed threshold. The limiting atom is included. -/
theorem limsup_measure_Iic_moving_le {ι : Type*} {L : Filter ι}
    {Ps : ι → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    {xs : ι → ℝ} {x : ℝ} (hP : Tendsto Ps L (𝓝 P))
    (hx : Tendsto xs L (𝓝 x)) :
    L.limsup (fun j => (Ps j : Measure ℝ) (Set.Iic (xs j))) ≤
      (P : Measure ℝ) (Set.Iic x) := by
  have hjoint := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hP.prodMk_nhds (tendsto_pointLaw hx))
  have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hjoint
    (isClosed_le (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ)) continuous_snd)
  simpa only [Function.comp_apply, prod_pointLaw_closed] using h

theorem limsup_closedCDF_moving_le {ι : Type*} {L : Filter ι} [L.NeBot]
    {Ps : ι → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    {xs : ι → ℝ} {x : ℝ} (hP : Tendsto Ps L (𝓝 P))
    (hx : Tendsto xs L (𝓝 x)) :
    L.limsup (fun j => closedCDF (Ps j : Measure ℝ) (xs j)) ≤
      closedCDF (P : Measure ℝ) x := by
  unfold closedCDF Measure.real
  rw [ENNReal.limsup_toReal_eq (b := 1) (by simp)
    (Eventually.of_forall fun j => prob_le_one)]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (limsup_measure_Iic_moving_le hP hx)

/-- The moving-threshold bound for the actual finite iid sums. -/
theorem limsup_closedCDF_normalizedSum_moving_le {ι : Type*} {L : Filter ι} [L.NeBot]
    {Ps : ι → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    {xs : ι → ℝ} {x : ℝ} (hP : Tendsto Ps L (𝓝 P))
    (hx : Tendsto xs L (𝓝 x)) (n : ℕ) :
    L.limsup (fun j => closedCDF (normalizedSumLaw (Ps j) n) (xs j)) ≤
      closedCDF (normalizedSumLaw P n) x := by
  simpa only [coe_normalizedSumProbabilityLaw] using
    limsup_closedCDF_moving_le (tendsto_normalizedSumProbabilityLaw hP n) hx

end BerryEsseen
