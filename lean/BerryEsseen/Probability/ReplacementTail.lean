module

public import BerryEsseen.Analysis.FourierRemainderDefinitions
public import BerryEsseen.Analysis.HalfOpenTailIntegral
public import BerryEsseen.Probability.ContaminationEvent

/-!
# The actual reflected predecessor-sum measure

The replacement probability is a closed upper tail of the law of
`H - S_(n-1)`. Subtracting two such tails gives the half-open interval
`[t,v)`, including when the predecessor sum has atoms or is the empty sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace BerryEsseen

/-- Distribution of the raw reflected predecessor sum, also defined at `n=1`. -/
def replacementTailMeasure (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) : Measure ℝ :=
  (rawSumLaw P (n - 1)).map (fun s : ℝ => H - s)

instance replacementTailMeasure_isProbability (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    IsProbabilityMeasure (replacementTailMeasure P n H) := by
  unfold replacementTailMeasure
  infer_instance

/-- The closed replacement CDF is the closed upper tail of the actual measure. -/
theorem replacementCDF_eq_tail (P : ProbabilityMeasure ℝ) (n : ℕ) (H t : ℝ) :
    rawSumCDF P (n - 1) (H - t) = (replacementTailMeasure P n H).real (Ici t) := by
  unfold replacementTailMeasure rawSumLaw
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici,
    map_measureReal_apply (measurable_rawSum _) (measurableSet_Ici.preimage (by fun_prop))]
  unfold rawSumCDF
  congr 1
  ext x
  simp only [mem_preimage, mem_Ici, mem_ofPred_eq, rawSum]
  constructor <;> intro hx <;> linarith

/-- Atoms at the upper endpoint belong to both closed tails and cancel. -/
theorem replacementCDF_sub_eq_Ico (P : ProbabilityMeasure ℝ) (n : ℕ)
    (H : ℝ) {t v : ℝ} (htv : t ≤ v) :
    rawSumCDF P (n - 1) (H - t) - rawSumCDF P (n - 1) (H - v) =
      (replacementTailMeasure P n H).real (Ico t v) := by
  rw [replacementCDF_eq_tail, replacementCDF_eq_tail]
  have hs : Ici v ⊆ Ici t := Ici_subset_Ici.mpr htv
  have hset : Ici t \ Ici v = Ico t v := by ext x; simp
  rw [← hset, measureReal_sdiff hs measurableSet_Ici]

theorem measurable_replacementCDF (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    Measurable (fun t : ℝ => rawSumCDF P (n - 1) (H - t)) :=
  (measurable_rawSumCDF P (n - 1)).comp (by fun_prop)

theorem antitone_replacementCDF (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    Antitone (fun t : ℝ => rawSumCDF P (n - 1) (H - t)) := by
  intro t v htv
  exact monotone_rawSumCDF P (n - 1) (sub_le_sub_left htv H)

/-- No integrability assumption on the original law is needed on finite intervals. -/
theorem intervalIntegrable_replacementCDF (P : ProbabilityMeasure ℝ) (n : ℕ)
    (H u v : ℝ) :
    IntervalIntegrable (fun t : ℝ => rawSumCDF P (n - 1) (H - t)) volume u v :=
  (antitone_replacementCDF P n H).intervalIntegrable

/-- Integrating the actual replacement-CDF difference gives precisely the
half-open gap charge. In particular, atoms at `v` cancel rather than enter it. -/
theorem integral_replacementCDF_sub_endpoint (P : ProbabilityMeasure ℝ) (n : ℕ)
    (H : ℝ) {u v : ℝ} (huv : u ≤ v) :
    (∫ t in u..v, rawSumCDF P (n - 1) (H - t) - rawSumCDF P (n - 1) (H - v)) =
      ∫ s in Ico u v, s - u ∂replacementTailMeasure P n H := by
  calc
    _ = ∫ t in u..v, (replacementTailMeasure P n H).real (Ico t v) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huv] at ht
      exact replacementCDF_sub_eq_Ico P n H ht.2
    _ = _ := integral_measureReal_Ico_right _ huv

end BerryEsseen
