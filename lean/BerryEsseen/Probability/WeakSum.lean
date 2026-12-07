module

public import BerryEsseen.Probability.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi

/-!
# Weak continuity of the actual iid sum law

Taking a finite product of one common marginal and pushing it forward by the
continuous normalized-sum map preserves weak convergence. No moment or
atomlessness hypothesis is needed for this step of ratio attainment.
-/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace BerryEsseen

/-- The existing normalized iid sum, regarded as a probability measure so
that its weak topology is available. -/
def normalizedSumProbabilityLaw (P : ProbabilityMeasure ℝ) (n : ℕ) :
    ProbabilityMeasure ℝ :=
  (ProbabilityMeasure.pi (fun _ : Fin n => P)).map (normalizedSum n)

theorem coe_normalizedSumProbabilityLaw (P : ProbabilityMeasure ℝ) (n : ℕ) :
    (normalizedSumProbabilityLaw P n : Measure ℝ) = normalizedSumLaw P n := rfl

theorem continuous_normalizedSum (n : ℕ) : Continuous (normalizedSum n) := by
  unfold normalizedSum
  fun_prop

/-- Continuity here means weak convergence of probability measures. -/
theorem continuous_normalizedSumProbabilityLaw (n : ℕ) :
    Continuous (fun P : ProbabilityMeasure ℝ => normalizedSumProbabilityLaw P n) := by
  exact (ProbabilityMeasure.continuous_map (continuous_normalizedSum n)).comp
    (ProbabilityMeasure.continuous_pi.comp (continuous_pi fun _ => continuous_id))

theorem tendsto_normalizedSumProbabilityLaw {ι : Type*} {L : Filter ι}
    {Ps : ι → ProbabilityMeasure ℝ} {P : ProbabilityMeasure ℝ}
    (h : Tendsto Ps L (𝓝 P)) (n : ℕ) :
    Tendsto (fun j => normalizedSumProbabilityLaw (Ps j) n) L
      (𝓝 (normalizedSumProbabilityLaw P n)) :=
  (continuous_normalizedSumProbabilityLaw n).continuousAt.tendsto.comp h

end BerryEsseen
