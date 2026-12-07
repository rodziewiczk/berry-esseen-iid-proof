module

public import BerryEsseen.Probability.ContaminationLaw
public import BerryEsseen.Probability.BinomialMixture
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Contamination of a fixed raw closed event

The finite product mixture is a polynomial in the contamination weight.
The raw threshold is fixed throughout; no derivative of a moving CDF is
taken. Thus the probability derivative remains valid at atom collisions.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace BerryEsseen

/-- Closed probability for the actual unnormalized iid sum. -/
def rawSumCDF (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  (Measure.pi (fun _ : Fin n => (P : Measure ℝ))).real
    {x | (∑ i : Fin n, x i) ≤ H}

/-- Probability when the first `k` coordinates are replaced by a fixed atom. -/
def contaminationCountCDF (P : ProbabilityMeasure ℝ) (y : ℝ) (n k : ℕ) (H : ℝ) : ℝ :=
  (Measure.pi (fun i : Fin n => if i.val < k then Measure.dirac y else (P : Measure ℝ))).real
    {x | (∑ i : Fin n, x i) ≤ H}

/-- Scalar polynomial extending the actual contaminated probability off [0,1]. -/
def contaminationEventPolynomial (P : ProbabilityMeasure ℝ) (y : ℝ)
    (n : ℕ) (H ε : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℝ) * ε ^ k * (1 - ε) ^ (n - k) * contaminationCountCDF P y n k H

theorem contaminationCountCDF_zero (P : ProbabilityMeasure ℝ) (y : ℝ) (n : ℕ) (H : ℝ) :
    contaminationCountCDF P y n 0 H = rawSumCDF P n H := by
  simp [contaminationCountCDF, rawSumCDF]

theorem contaminationEventPolynomial_zero (P : ProbabilityMeasure ℝ)
    (y : ℝ) (n : ℕ) (H : ℝ) :
    contaminationEventPolynomial P y n H 0 = rawSumCDF P n H := by
  simp [contaminationEventPolynomial, zero_pow_eq, contaminationCountCDF_zero]

/-- Before identifying the one-replacement law, only counts zero and one
contribute to the derivative at zero. -/
theorem hasDerivAt_contaminationEventPolynomial_counts
    (P : ProbabilityMeasure ℝ) (y : ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ) :
    HasDerivAt (contaminationEventPolynomial P y n H)
      ((n : ℝ) * (contaminationCountCDF P y n 1 H - rawSumCDF P n H)) 0 := by
  have hd (k : ℕ) : HasDerivAt
      (fun ε : ℝ => (n.choose k : ℝ) * ε ^ k * (1 - ε) ^ (n-k) *
        contaminationCountCDF P y n k H)
      (if k = 0 then -(n : ℝ) * rawSumCDF P n H else
        if k = 1 then (n : ℝ) * contaminationCountCDF P y n 1 H else 0) 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).pow k).const_mul (n.choose k : ℝ)).mul
      (((hasDerivAt_const (0 : ℝ) 1).sub (hasDerivAt_id 0)).pow (n-k))).mul_const
        (contaminationCountCDF P y n k H)
    by_cases hk0 : k = 0
    · subst k
      simpa [contaminationCountCDF_zero] using h
    · by_cases hk1 : k = 1
      · subst k
        simpa using h
      · have hk : k - 1 ≠ 0 := by omega
        simpa [hk0, hk1, zero_pow hk0, zero_pow hk] using h
  have h := HasDerivAt.fun_sum (u := Finset.range (n+1)) (fun k _ => hd k)
  unfold contaminationEventPolynomial
  convert h using 1
  have he (i : ℕ) :
      (if i = 0 then -(n : ℝ) * rawSumCDF P n H else
        if i = 1 then (n : ℝ) * contaminationCountCDF P y n 1 H else 0) =
      (if i = 0 then -(n : ℝ) * rawSumCDF P n H else 0) +
        (if i = 1 then (n : ℝ) * contaminationCountCDF P y n 1 H else 0) := by
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;> simp_all
  simp_rw [he]
  have h1 : 1 < n + 1 := by omega
  simp [Finset.sum_add_distrib, h1]
  ring

/-- Exact equality with the actual iid contaminated event, including the
endpoints and every collision of a sum atom with the closed threshold. -/
theorem contaminated_closedProbability_eq_polynomial
    (P : ProbabilityMeasure ℝ) (y : ℝ) (n : ℕ) (H ε : ℝ)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi (fun _ : Fin n => contaminatedMeasure P y ε)).real
      {x | (∑ i : Fin n, x i) ≤ H} = contaminationEventPolynomial P y n H ε := by
  let a : ℝ≥0 := ⟨1 - ε, sub_nonneg.mpr hε.2⟩
  let b : ℝ≥0 := ⟨ε, hε.1⟩
  have hm : contaminatedMeasure P y ε = a • (P : Measure ℝ) + b • Measure.dirac y := by
    unfold contaminatedMeasure
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hε.2),
      ENNReal.ofReal_eq_coe_nnreal hε.1]
    rfl
  rw [hm]
  have hsum : Measurable (fun x : Fin n → ℝ => ∑ i, x i) := by fun_prop
  have h := congrArg (fun μ : Measure ℝ => μ.real (Set.Iic H))
    (Mixture.iid_sum_law_two_component (P : Measure ℝ) (Measure.dirac y) a b n)
  rw [Mixture.real_finset_sum] at h
  simp only [measureReal_nnreal_smul_apply,
    map_measureReal_apply hsum measurableSet_Iic] at h
  have hw (k : ℕ) : (Mixture.binomialWeight n a b k : ℝ) =
      (n.choose k : ℝ) * ε ^ k * (1-ε) ^ (n-k) := by
    simp only [Mixture.binomialWeight, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast]
    rfl
  simp only [hw] at h
  exact h

/-- Splitting off the replaced first coordinate identifies the one-atom
coefficient with the original `(n-1)`-summand closed probability. -/
theorem contaminationCountCDF_one_succ (P : ProbabilityMeasure ℝ)
    (y : ℝ) (m : ℕ) (H : ℝ) :
    contaminationCountCDF P y (m+1) 1 H = rawSumCDF P m (H-y) := by
  let μ : Fin (m+1) → Measure ℝ :=
    fun i => if i.val < 1 then Measure.dirac y else (P : Measure ℝ)
  have hp : MeasurePreserving
      (fun z : ℝ × (Fin m → ℝ) => Fin.cons z.1 z.2)
      ((Measure.dirac y).prod (Measure.pi (fun _ : Fin m => (P : Measure ℝ))))
      (Measure.pi μ) := by
    simpa [μ, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero, Fin.consEquiv] using
      MeasurePreserving.symm _ (measurePreserving_piFinSuccAbove μ 0)
  have hs : MeasurableSet {x : Fin (m+1) → ℝ | (∑ i, x i) ≤ H} := by
    exact measurableSet_le (by fun_prop) measurable_const
  have h := hp.measureReal_preimage hs.nullMeasurableSet
  rw [Measure.dirac_prod, map_measureReal_apply measurable_prodMk_left
    (hs.preimage hp.measurable)] at h
  unfold contaminationCountCDF rawSumCDF
  rw [← h]
  change (Measure.pi (fun _ : Fin m => (P : Measure ℝ))).real
      {x | (∑ i : Fin (m+1), Fin.cons y x i) ≤ H} = _
  congr 1
  ext x
  simp [Fin.sum_univ_succ, le_sub_iff_add_le, add_comm]

theorem contaminationCountCDF_one (P : ProbabilityMeasure ℝ)
    (y : ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ) :
    contaminationCountCDF P y n 1 H = rawSumCDF P (n-1) (H-y) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using contaminationCountCDF_one_succ P y m H

/-- The fixed-event derivative is exact without continuity hypotheses on a
CDF. Only the zero- and one-replacement probabilities enter. -/
theorem hasDerivAt_contaminationEventPolynomial
    (P : ProbabilityMeasure ℝ) (y : ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ) :
    HasDerivAt (contaminationEventPolynomial P y n H)
      ((n : ℝ) * (rawSumCDF P (n-1) (H-y) - rawSumCDF P n H)) 0 := by
  simpa only [contaminationCountCDF_one P y n hn H] using
    hasDerivAt_contaminationEventPolynomial_counts P y n hn H

/-- The same derivative for the actual contaminated product measure, from
within the domain where the weights define a probability measure. -/
theorem hasDerivWithinAt_contaminated_closedProbability
    (P : ProbabilityMeasure ℝ) (y : ℝ) (n : ℕ) (hn : 0 < n) (H : ℝ) :
    HasDerivWithinAt (fun ε : ℝ =>
      (Measure.pi (fun _ : Fin n => contaminatedMeasure P y ε)).real
        {x | (∑ i : Fin n, x i) ≤ H})
      ((n : ℝ) * (rawSumCDF P (n-1) (H-y) - rawSumCDF P n H))
      (Set.Icc (0 : ℝ) 1) 0 := by
  exact (hasDerivAt_contaminationEventPolynomial P y n hn H).hasDerivWithinAt.congr_of_mem
    (fun ε hε => contaminated_closedProbability_eq_polynomial P y n H ε hε)
    (by norm_num)

/-- Fubini conservation for the single-coordinate influence probability. -/
theorem integral_rawSumCDF_succ (P : ProbabilityMeasure ℝ) (m : ℕ) (H : ℝ) :
    (∫ y : ℝ, rawSumCDF P m (H-y) ∂(P : Measure ℝ)) = rawSumCDF P (m+1) H := by
  have hp : MeasurePreserving
      (fun z : ℝ × (Fin m → ℝ) => Fin.cons z.1 z.2)
      ((P : Measure ℝ).prod (Measure.pi (fun _ : Fin m => (P : Measure ℝ))))
      (Measure.pi (fun _ : Fin (m+1) => (P : Measure ℝ))) := by
    simpa [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNth_zero, Fin.consEquiv] using
      MeasurePreserving.symm _
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => (P : Measure ℝ)) 0)
  let E : Set (ℝ × (Fin m → ℝ)) := {z | z.1 + (∑ i, z.2 i) ≤ H}
  have hE : MeasurableSet E := measurableSet_le (by fun_prop) measurable_const
  have hs : MeasurableSet {x : Fin (m+1) → ℝ | (∑ i, x i) ≤ H} :=
    measurableSet_le (by fun_prop) measurable_const
  have he : (fun z : ℝ × (Fin m → ℝ) => Fin.cons z.1 z.2) ⁻¹'
      {x | (∑ i : Fin (m+1), x i) ≤ H} = E := by
    ext z
    simp [E, Fin.sum_univ_succ]
  have hpE := hp.measureReal_preimage hs.nullMeasurableSet
  rw [he] at hpE
  have hsec (y : ℝ) : Prod.mk y ⁻¹' E = {x | (∑ i : Fin m, x i) ≤ H-y} := by
    ext x
    simp [E, le_sub_iff_add_le, add_comm]
  unfold rawSumCDF
  rw [← hpE, Measure.real, Measure.prod_apply hE]
  rw [← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Filter.Eventually.of_forall (fun y => measure_lt_top _ _))]
  simp only [hsec, Measure.real]

theorem rawSumCDF_nonneg (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    0 ≤ rawSumCDF P n H := measureReal_nonneg

theorem rawSumCDF_le_one (P : ProbabilityMeasure ℝ) (n : ℕ) (H : ℝ) :
    rawSumCDF P n H ≤ 1 := measureReal_le_one

theorem monotone_rawSumCDF (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Monotone (rawSumCDF P n) := by
  intro a b hab
  exact measureReal_mono (fun _ hx => hx.trans hab)

theorem measurable_rawSumCDF (P : ProbabilityMeasure ℝ) (n : ℕ) :
    Measurable (rawSumCDF P n) := (monotone_rawSumCDF P n).measurable

theorem integrable_rawSumCDF_sub (P : ProbabilityMeasure ℝ) (m : ℕ) (H : ℝ) :
    Integrable (fun y : ℝ => rawSumCDF P m (H-y)) (P : Measure ℝ) := by
  apply (integrable_const (1 : ℝ)).mono'
    ((measurable_rawSumCDF P m).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun y => by
    change |rawSumCDF P m (H-y)| ≤ 1
    rw [abs_of_nonneg (rawSumCDF_nonneg P m (H-y))]
    exact rawSumCDF_le_one P m (H-y))

theorem integral_rawSumCDF_pred (P : ProbabilityMeasure ℝ) (n : ℕ)
    (hn : 0 < n) (H : ℝ) :
    (∫ y : ℝ, rawSumCDF P (n-1) (H-y) ∂(P : Measure ℝ)) = rawSumCDF P n H := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using integral_rawSumCDF_succ P m H

/-- The first variation averages to zero against the original marginal. -/
theorem integral_contamination_event_derivative (P : ProbabilityMeasure ℝ)
    (n : ℕ) (hn : 0 < n) (H : ℝ) :
    (∫ y : ℝ, (n : ℝ) * (rawSumCDF P (n-1) (H-y) - rawSumCDF P n H)
      ∂(P : Measure ℝ)) = 0 := by
  rw [integral_const_mul, integral_sub (integrable_rawSumCDF_sub P (n-1) H)
    (integrable_const _), integral_rawSumCDF_pred P n hn H, integral_const]
  simp

end BerryEsseen
