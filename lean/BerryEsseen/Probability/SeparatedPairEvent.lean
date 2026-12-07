module

public import BerryEsseen.Analysis.FourierHighFrequency

/-!
# A separated pair event without a central support gap

For two independent copies of a standardized law, the squared difference has
mean `2` and second moment `2 * fourthMoment P + 6`. Applying Cauchy–Schwarz
on the closed event `d ≤ |X - X'|` gives an explicit positive mass whenever
`0 < d` and `d² < 2`. This event requires a fourth moment cap, but no sign-mass
or central-gap license. Its constants are deliberately coarse: this module
does not assert that they close a numerical remainder estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The closed pair-separation event, including atoms at distance exactly `d`. -/
def separatedPairEvent (d : ℝ) : Set (ℝ × ℝ) :=
  {p | d ≤ |p.1 - p.2|}

/-- The elementary lower bound obtained from the second and fourth moments. -/
def separatedPairMassLower (M d : ℝ) : ℝ :=
  (2 - d ^ 2) ^ 2 / (2 * M + 6)

theorem measurableSet_separatedPairEvent (d : ℝ) :
    MeasurableSet (separatedPairEvent d) := by
  exact measurableSet_le measurable_const (by fun_prop)

theorem ae_separation_separatedPairEvent (P : ProbabilityMeasure ℝ) (d : ℝ) :
    ∀ᵐ p ∂(pairLaw P).restrict (separatedPairEvent d), d ≤ |p.1 - p.2| :=
  ae_restrict_mem (measurableSet_separatedPairEvent d)

/-- Cauchy–Schwarz against the constant function, proved by integrating the
square `((μ univ) f - ∫ f)²`. The positivity hypothesis is used only to cancel
one factor of the mass. -/
private theorem integral_sq_le_mass_mul_integral_sq {α : Type*}
    [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ)
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hμ : 0 < μ.real Set.univ) :
    (∫ x, f x ∂μ) ^ 2 ≤ μ.real Set.univ * ∫ x, f x ^ 2 ∂μ := by
  let a := ∫ x, f x ∂μ
  let p := μ.real Set.univ
  have hexp : (fun x => (p * f x - a) ^ 2) =
      fun x => p ^ 2 * f x ^ 2 - (2 * p * a) * f x + a ^ 2 := by
    funext x
    ring
  have hnonneg : 0 ≤ ∫ x, (p * f x - a) ^ 2 ∂μ :=
    integral_nonneg (fun x => sq_nonneg _)
  have h1 : Integrable (fun x => p ^ 2 * f x ^ 2) μ := hf2.const_mul _
  have h2 : Integrable (fun x => (2 * p * a) * f x) μ := hf.const_mul _
  have h12 : Integrable (fun x => p ^ 2 * f x ^ 2 - (2 * p * a) * f x) μ := h1.sub h2
  rw [hexp, integral_add h12 (integrable_const (a ^ 2)), integral_sub h1 h2,
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul] at hnonneg
  change 0 ≤ p ^ 2 * (∫ x, f x ^ 2 ∂μ) - (2 * p * a) * a + p * a ^ 2 at hnonneg
  have hfact : 0 ≤ p * (p * (∫ x, f x ^ 2 ∂μ) - a ^ 2) := by
    nlinarith only [hnonneg]
  have : 0 ≤ p * (∫ x, f x ^ 2 ∂μ) - a ^ 2 :=
    (mul_nonneg_iff_of_pos_left hμ).mp hfact
  dsimp [a, p] at this
  linarith

/-- The part of the pair second moment on the separated event is at least
`2 - d²`: its complement contributes at most `d²`. -/
theorem StandardizedLaw.separatedPairEvent_secondMoment_lower
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (d : ℝ) :
    2 - d ^ 2 ≤ ∫ p in separatedPairEvent d, (p.1 - p.2) ^ 2 ∂pairLaw P := by
  have hE := measurableSet_separatedPairEvent d
  have hcompl : (∫ p in (separatedPairEvent d)ᶜ, (p.1 - p.2) ^ 2 ∂pairLaw P) ≤
      d ^ 2 := by
    calc
      _ ≤ ∫ p in (separatedPairEvent d)ᶜ, d ^ 2 ∂pairLaw P := by
        apply integral_mono_ae hP.integrable_pair_sub_sq.restrict (integrable_const _)
        filter_upwards [ae_restrict_mem hE.compl] with p hp
        have habs : |p.1 - p.2| < d := lt_of_not_ge hp
        simpa only [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) habs.le 2)
      _ ≤ d ^ 2 := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) measureReal_le_one
  have hsplit := integral_add_compl hE hP.integrable_pair_sub_sq
  rw [hP.integral_pair_sub_sq] at hsplit
  linarith

/-- Positive explicit mass lower bound. The fourth moment is genuinely
integrable; its numerical cap alone would not be an integrability assumption. -/
theorem StandardizedLaw.separatedPairMassLower_pos
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M d : ℝ} (hM : fourthMoment P ≤ M) (hd2 : d ^ 2 < 2) :
    0 < separatedPairMassLower M d := by
  have hM1 := (hP.one_le_fourthMoment h4).trans hM
  unfold separatedPairMassLower
  exact div_pos (sq_pos_of_pos (by linarith)) (by linarith)

/-- A Paley–Zygmund bound for the actual closed pair-separation event. No
support gap, sign-mass bound, or supplied pair moment identity is assumed. -/
theorem StandardizedLaw.separatedPairEvent_mass_lower
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M d : ℝ} (hM : fourthMoment P ≤ M) (hd2 : d ^ 2 < 2) :
    separatedPairMassLower M d ≤ (pairLaw P).real (separatedPairEvent d) := by
  let E := separatedPairEvent d
  let a := ∫ p in E, (p.1 - p.2) ^ 2 ∂pairLaw P
  have ha : 2 - d ^ 2 ≤ a := hP.separatedPairEvent_secondMoment_lower d
  have ha_pos : 0 < a := lt_of_lt_of_le (by linarith) ha
  have hp_pos : 0 < (pairLaw P).real E := by
    apply lt_of_le_of_ne measureReal_nonneg
    intro hp
    have hz : (pairLaw P).restrict E = 0 :=
      Measure.restrict_eq_zero.mpr ((measureReal_eq_zero_iff).mp hp.symm)
    have : a = 0 := by simp [a, hz]
    linarith
  have hfour : (∫ p in E, (p.1 - p.2) ^ 4 ∂pairLaw P) ≤ 2 * M + 6 := by
    calc
      _ ≤ ∫ p, (p.1 - p.2) ^ 4 ∂pairLaw P :=
        integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall (fun p => by positivity))
          (hP.integrable_pair_sub_pow4 h4)
      _ = 2 * fourthMoment P + 6 := hP.integral_pair_sub_pow4 h4
      _ ≤ 2 * M + 6 := by linarith
  have hi4 : Integrable (fun p : ℝ × ℝ => ((p.1 - p.2) ^ 2) ^ 2)
      ((pairLaw P).restrict E) := by
    simpa only [← pow_mul] using (hP.integrable_pair_sub_pow4 h4).restrict (s := E)
  have hcs := integral_sq_le_mass_mul_integral_sq ((pairLaw P).restrict E)
    (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) hP.integrable_pair_sub_sq.restrict hi4
    (by simpa using hp_pos)
  simp only [Measure.real, Measure.restrict_apply_univ, ← pow_mul] at hcs
  change a ^ 2 ≤ (pairLaw P).real E * (∫ p in E, (p.1 - p.2) ^ 4 ∂pairLaw P) at hcs
  have hlow : (2 - d ^ 2) ^ 2 ≤ a ^ 2 :=
    pow_le_pow_left₀ (by linarith) ha 2
  have hM1 := (hP.one_le_fourthMoment h4).trans hM
  unfold separatedPairMassLower
  apply (div_le_iff₀ (show 0 < 2 * M + 6 by linarith)).mpr
  exact hlow.trans (hcs.trans (mul_le_mul_of_nonneg_left hfour hp_pos.le))

/-- The conditional squared distance is bounded using the actual event mass;
normalization by its explicit lower bound is only the final inequality. -/
theorem StandardizedLaw.pairCondSqDist_separatedPairEvent_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M d : ℝ} (hM : fourthMoment P ≤ M) (hd2 : d ^ 2 < 2) :
    pairCondSqDist P (separatedPairEvent d) ≤ 2 / separatedPairMassLower M d := by
  have hα := hP.separatedPairMassLower_pos h4 hM hd2
  have hmass := hP.separatedPairEvent_mass_lower h4 hM hd2
  have hp := hα.trans_le hmass
  unfold pairCondSqDist pairCondExpect
  calc
    _ ≤ 2 / (pairLaw P).real (separatedPairEvent d) := by
      apply div_le_div_of_nonneg_right _ hp.le
      calc
        _ ≤ ∫ p, (p.1 - p.2) ^ 2 ∂pairLaw P :=
          integral_mono_measure Measure.restrict_le_self
            (Filter.Eventually.of_forall (fun p => sq_nonneg _)) hP.integrable_pair_sub_sq
        _ = 2 := hP.integral_pair_sub_sq
    _ ≤ 2 / separatedPairMassLower M d :=
      div_le_div_of_nonneg_left (by norm_num) hα hmass

end BerryEsseen
