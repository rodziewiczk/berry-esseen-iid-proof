module

public import BerryEsseen.Probability.CantelliBound
public import BerryEsseen.Analysis.FourierClosedRouteActual

/-!
# Dimensionless reduction for an all-index Prawitz exclusion

The parameter a = rho / sqrt(n) makes it possible to cover every integer n
with a compact real parameter calculation. The inequalities below preserve
the relation between a, rho and n; treating them as independent would lose
the numerical margin. Large a is excluded by the proved universal Cantelli
bound. The remaining compact interval still requires numerical verification.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The actual Lyapunov ratio; no free moment relaxation is introduced. -/
def normalizedThirdMoment (P : ProbabilityMeasure ℝ) (n : ℕ) : ℝ :=
  thirdAbsoluteMoment P / Real.sqrt (n : ℝ)

theorem StandardizedLaw.normalizedThirdMoment_pos
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {n : ℕ} (hn : 0 < n) :
    0 < normalizedThirdMoment P n :=
  div_pos hP.thirdAbsoluteMoment_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

theorem normalizedThirdMoment_mul_sqrt (P : ProbabilityMeasure ℝ)
    {n : ℕ} (hn : 0 < n) :
    normalizedThirdMoment P n * Real.sqrt (n : ℝ) = thirdAbsoluteMoment P := by
  unfold normalizedThirdMoment
  exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'

/-- The fourth-order Taylor error keeps the essential relation
1/n = a²/rho², before using a lower bound on rho. -/
theorem normalizedThirdMoment_sq_identity (P : ProbabilityMeasure ℝ)
    {n : ℕ} (hn : 0 < n) :
    normalizedThirdMoment P n ^ 2 * (n : ℝ) = thirdAbsoluteMoment P ^ 2 := by
  rw [← Real.sq_sqrt (Nat.cast_nonneg n), ← mul_pow, normalizedThirdMoment_mul_sqrt P hn]

theorem StandardizedLaw.normalizedScore_eq_distance_div_normalizedThirdMoment
    {P : ProbabilityMeasure ℝ} (_hP : StandardizedLaw P) (n : ℕ) :
    normalizedScore P n = kolmogorovDistance P n / normalizedThirdMoment P n := by
  unfold normalizedScore normalizedThirdMoment
  rw [div_div_eq_mul_div]
  ring

/-- The discrete lower index bound and the continuous moment lower bound
both constrain the reciprocal index. This is a minimum, not a sum of errors. -/
theorem normalizedThirdMoment_reciprocal_index_bound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P) :
    1/(n : ℝ) ≤ min (1/40) ((20*normalizedThirdMoment P n/37)^2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hid := normalizedThirdMoment_sq_identity P (by omega : 0 < n)
  have hr0 := hP.thirdAbsoluteMoment_pos
  apply le_min
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  · apply (div_le_iff₀ hn0).mpr
    nlinarith [sq_nonneg (thirdAbsoluteMoment P-37/20)]

/-- The profile parameter must also improve when a is large: rho >= 6a
follows from n >= 40. Ignoring this relation spoils the uniform bound. -/
theorem normalizedThirdMoment_effective_rho_lower
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P) :
    max (37/20) (6*normalizedThirdMoment P n) ≤ thirdAbsoluteMoment P := by
  apply max_le hr
  have hsn : (6 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show 36 ≤ n by omega)
  have ha := (hP.normalizedThirdMoment_pos (by omega : 0 < n)).le
  calc
    6*normalizedThirdMoment P n ≤ Real.sqrt (n : ℝ)*normalizedThirdMoment P n :=
      mul_le_mul_of_nonneg_right hsn ha
    _ = thirdAbsoluteMoment P := by
      rw [mul_comm, normalizedThirdMoment_mul_sqrt P (by omega)]

/-- Exact scaling of the cutoff c=k/rho: the total Gaussian exponent has no
remaining n or rho dependence once a is used. -/
theorem StandardizedLaw.normalizedThirdMoment_cutoff_identity
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (_hn : 0 < n) (k t : ℝ) :
    (n : ℝ)*(k/thirdAbsoluteMoment P)^2*t^2 =
      (k*t/normalizedThirdMoment P n)^2 := by
  have hs : Real.sqrt (n : ℝ)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  unfold normalizedThirdMoment
  field_simp [hP.thirdAbsoluteMoment_pos.ne']
  rw [hs]
  ring

/-- The closed large-a ray is completely discharged, with a strict margin
below C_E. It needs no bounded support or higher moments. -/
theorem StandardizedLaw.normalizedScore_le_813_div_2000_of_large_ratio
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (ha : (4/3 : ℝ) ≤ normalizedThirdMoment P n) :
    normalizedScore P n ≤ 813/2000 := by
  rw [hP.normalizedScore_eq_distance_div_normalizedThirdMoment]
  apply (div_le_iff₀ (hP.normalizedThirdMoment_pos hn)).mpr
  have hd := hP.kolmogorovDistance_le_271_div_500 hn
  linarith

theorem StandardizedLaw.normalizedScore_lt_esseen_of_large_ratio
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (ha : (4/3 : ℝ) ≤ normalizedThirdMoment P n) :
    normalizedScore P n < esseenConstant := by
  exact (hP.normalizedScore_le_813_div_2000_of_large_ratio hn ha).trans_lt
    (by linarith [fourierConstants_esseenConstant_bounds.1])

/-- Any actual law with score at least C_E has positive a below 4/3.
Thus the exterior ray is absent from every subsequent counterexample cover. -/
theorem StandardizedLaw.normalizedThirdMoment_mem_of_esseen_le_score
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (hscore : esseenConstant ≤ normalizedScore P n) :
    normalizedThirdMoment P n ∈ Set.Ioo (0 : ℝ) (4/3) := by
  refine ⟨hP.normalizedThirdMoment_pos hn, ?_⟩
  by_contra h
  exact (not_lt_of_ge hscore) (hP.normalizedScore_lt_esseen_of_large_ratio hn (le_of_not_gt h))

end BerryEsseen
