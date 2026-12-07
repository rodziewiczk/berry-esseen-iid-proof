module

public import BerryEsseen.Analysis.EdgeworthPayoff

/-!
# Raw and normalized truncated moments

The first truncated moment keeps its closed endpoint. The quadratic
truncation has zero multiplier at that endpoint, so its min representation
is valid even for an atom of the actual iid sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

theorem integrable_sq_normalizedSumLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) :
    Integrable (fun x : ℝ => x^2) (normalizedSumLaw P n) := by
  rw [normalizedSumLaw_eq_map_rawSumLaw,
    integrable_map_measure (by fun_prop) (by fun_prop)]
  apply ((integrable_sq_rawSumLaw hP n).div_const ((Real.sqrt (n : ℝ))^2)).congr
  exact Filter.Eventually.of_forall fun x => by simp [Function.comp_apply, div_pow]

theorem integrable_id_normalizedSumLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) :
    Integrable (fun x : ℝ => x) (normalizedSumLaw P n) :=
  integrable_id_of_integrable_sq (integrable_sq_normalizedSumLaw hP n)

theorem integral_id_normalizedSumLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) :
    (∫ x : ℝ, x ∂normalizedSumLaw P n) = 0 := by
  rw [normalizedSumLaw_eq_map_rawSumLaw, integral_map (by fun_prop) (by fun_prop)]
  simp only [integral_div, integral_id_rawSumLaw hP n, zero_div]

/-- Actual pushforward scaling of a closed truncated integral. -/
theorem integral_rawSumLaw_Iic_scale (P : ProbabilityMeasure ℝ)
    {n : ℕ} (hn : 0 < n) (H : ℝ) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ s in Iic H, f s ∂rawSumLaw P n) =
      ∫ x in Iic (H / Real.sqrt (n : ℝ)),
        f (Real.sqrt (n : ℝ) * x) ∂normalizedSumLaw P n := by
  rw [← integral_indicator measurableSet_Iic, rawSumLaw_eq_map_normalizedSumLaw P hn,
    integral_map (by fun_prop) (hf.indicator measurableSet_Iic).aestronglyMeasurable,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have he : Real.sqrt (n : ℝ) * x ≤ H ↔ x ≤ H / Real.sqrt (n : ℝ) :=
      by simpa only [mul_comm] using (le_div_iff₀ hs (a := x) (b := H)).symm
    by_cases hx : x ≤ H / Real.sqrt (n : ℝ)
    · rw [Set.indicator_of_mem (show Real.sqrt (n : ℝ)*x ∈ Iic H from he.mpr hx),
        Set.indicator_of_mem (show x ∈ Iic (H / Real.sqrt (n : ℝ)) from hx)]
    · rw [Set.indicator_of_notMem (show Real.sqrt (n : ℝ)*x ∉ Iic H from (not_congr he).mpr hx),
        Set.indicator_of_notMem (show x ∉ Iic (H / Real.sqrt (n : ℝ)) from hx)]

/-- A second moment is enough for the unbounded min payoff. -/
theorem integrable_mul_min_of_integrable_sq {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x^2) μ) (H : ℝ) :
    Integrable (fun x : ℝ => x * min x H) μ := by
  have h1 := integrable_id_of_integrable_sq h2
  have hi := (h1.const_mul H).add ((h2.sub (h1.const_mul H)).indicator (measurableSet_Iic (a := H)))
  apply hi.congr
  exact Filter.Eventually.of_forall fun x => by
    by_cases hx : x ≤ H
    · simp only [Pi.add_apply, Pi.sub_apply, Set.indicator_of_mem (show x ∈ Iic H from hx), min_eq_left hx]
      ring
    · simp only [Pi.add_apply, Set.indicator_of_notMem (show x ∉ Iic H from hx), min_eq_right (le_of_not_ge hx)]
      ring

/-- Centering converts the min payoff into the closed quadratic truncation. -/
theorem integral_mul_min_eq_truncated {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h2 : Integrable (fun x : ℝ => x^2) μ) (h0 : (∫ x : ℝ, x ∂μ) = 0)
    (H : ℝ) :
    (∫ x : ℝ, x * min x H ∂μ) = ∫ x in Iic H, x^2 - H*x ∂μ := by
  have h1 := integrable_id_of_integrable_sq h2
  have heq : (fun x : ℝ => x * min x H) =
      fun x => H*x + (Iic H).indicator (fun x => x^2-H*x) x := by
    funext x
    by_cases hx : x ≤ H
    · simp only [Set.indicator_of_mem (show x ∈ Iic H from hx), min_eq_left hx]; ring
    · simp only [Set.indicator_of_notMem (show x ∉ Iic H from hx), min_eq_right (le_of_not_ge hx)]; ring
  rw [heq, integral_add (f := fun x => H*x) (g := (Iic H).indicator (fun x => x^2-H*x)) (h1.const_mul H) ((h2.sub (h1.const_mul H)).indicator (measurableSet_Iic (a := H))),
    integral_const_mul, h0, mul_zero, zero_add, integral_indicator measurableSet_Iic]

/-- The manuscript's T is the actual normalized truncated quadratic moment. -/
theorem rawMin_div_eq_normalized_truncated {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (hn : 0 < n) (H : ℝ) :
    (∫ s : ℝ, s * min s H ∂rawSumLaw P n) / (n : ℝ) =
      ∫ x in Iic (H / Real.sqrt (n : ℝ)),
        x^2 - (H / Real.sqrt (n : ℝ))*x ∂normalizedSumLaw P n := by
  rw [integral_mul_min_eq_truncated (integrable_sq_rawSumLaw hP n)
    (integral_id_rawSumLaw hP n) H,
    integral_rawSumLaw_Iic_scale P hn H (fun s => s^2-H*s) (by fun_prop)]
  have hs : (Real.sqrt (n : ℝ))^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  have heq (x : ℝ) : (Real.sqrt (n : ℝ)*x)^2-H*(Real.sqrt (n : ℝ)*x) =
      (n : ℝ)*(x^2-(H/Real.sqrt (n : ℝ))*x) := by
    field_simp [hs0]
    rw [hs]
    ring
  simp_rw [heq]
  rw [integral_const_mul]
  field_simp

/-- The first truncated moment retains the closed threshold atom. -/
theorem raw_truncated_first_div_eq_normalized (P : ProbabilityMeasure ℝ)
    (n : ℕ) (hn : 0 < n) (H : ℝ) :
    (∫ s in Iic H, s ∂rawSumLaw P n) / (n : ℝ) =
      (∫ x in Iic (H / Real.sqrt (n : ℝ)), x ∂normalizedSumLaw P n) /
        Real.sqrt (n : ℝ) := by
  rw [integral_rawSumLaw_Iic_scale P hn H (fun s => s) measurable_id, integral_const_mul]
  have hs : (Real.sqrt (n : ℝ))^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have hs0 : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  field_simp
  rw [hs]
  ring

/-- The actual iid raw sum has second moment n; off-diagonal moments vanish
by independence and centering. -/
theorem integral_sq_rawSumLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) :
    (∫ s : ℝ, s^2 ∂rawSumLaw P n) = (n : ℝ) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n => (P : Measure ℝ)
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i ω => ω i
  have hXm (i : Fin n) : Measurable (X i) := by dsimp [X]; fun_prop
  have hXp (i : Fin n) : MemLp (X i) 2 μ := by
    apply (memLp_two_iff_integrable_sq (hXm i).aestronglyMeasurable).2
    exact (measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i).integrable_comp_of_integrable hP.integrable_sq
  have hX0 (i : Fin n) : (∫ ω, X i ω ∂μ) = 0 := by
    have hp := measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i
    have hi := integral_map (f := fun x : ℝ => x) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm.trans hP.mean_zero
  have hX2 (i : Fin n) : (∫ ω, X i ω ^ 2 ∂μ) = 1 := by
    have hp := measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i
    have hi := integral_map (f := fun x : ℝ => x^2) hp.aemeasurable (by fun_prop)
    rw [hp.map_eq] at hi
    exact hi.symm.trans hP.second_moment_one
  have hXi : iIndepFun X μ := iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hsum0 : (∫ ω, (∑ i, X i ω) ∂μ) = 0 := by
    rw [integral_finsetSum _ (fun i _ => (hXp i).integrable (by norm_num))]
    simp [hX0]
  have hv := IndepFun.variance_sum (s := Finset.univ) (fun i _ => hXp i)
    (fun i _ j _ hij => hXi.indepFun hij)
  have hfun : (∑ i, X i) = (fun ω => ∑ i, X i ω) := by
    funext ω
    simp only [Finset.sum_apply]
  rw [hfun, variance_eq_integral (by fun_prop), hsum0] at hv
  simp_rw [variance_eq_integral (hXm _).aemeasurable, hX0, sub_zero, hX2] at hv
  rw [rawSumLaw, integral_map (measurable_rawSum n).aemeasurable (by fun_prop)]
  change (∫ ω, (∑ i, X i ω)^2 ∂μ) = (n : ℝ)
  simpa using hv

/-- The normalized actual sum has second moment one at every positive index. -/
theorem integral_sq_normalizedSumLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (n : ℕ) (hn : 0 < n) :
    (∫ x : ℝ, x^2 ∂normalizedSumLaw P n) = 1 := by
  rw [normalizedSumLaw_eq_map_rawSumLaw, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [div_pow]
  rw [integral_div, integral_sq_rawSumLaw hP n, Real.sq_sqrt (Nat.cast_nonneg n)]
  exact div_self (Nat.cast_pos.mpr hn).ne'

end BerryEsseen
