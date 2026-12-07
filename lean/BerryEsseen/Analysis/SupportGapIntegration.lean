module

public import BerryEsseen.Probability.SupportGaps
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Interval.Set.Disjoint

/-!
# Integration over every bounded support gap

The complement of the closed support consists of the bounded gaps and up to
two exterior rays. The zero-bias density vanishes on the exterior rays. Thus
an integrable zero-bias-weighted function that vanishes on the support can be
integrated by summing its integrals over the canonical bounded gaps. This does
not assume that the support itself has Lebesgue measure zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-- Half-open canonical gaps are pairwise disjoint too, even when two gaps
share a support endpoint. Each interval excludes its right endpoint. -/
theorem BoundedSupportGap.pairwise_disjoint_Ico (P : ProbabilityMeasure ℝ) :
    Pairwise fun g h : BoundedSupportGap P =>
      Disjoint (Set.Ico g.left g.right) (Set.Ico h.left h.right) := by
  intro g h hne
  have hd := Set.Ioo_disjoint_Ioo.mp (BoundedSupportGap.pairwise_disjoint P hne)
  apply Set.disjoint_left.mpr
  intro x hg hh
  have hlo : max g.left h.left ≤ x := max_le hg.1 hh.1
  have hhi : x < min g.right h.right := lt_min hg.2 hh.2
  exact (not_lt_of_ge (hd.trans hlo)) hhi

/-- Above every support point the upper tail is empty. Strictness matters:
at a maximal support atom the density need not vanish. -/
theorem zeroBiasDensity_eq_zero_of_support_lt {P : ProbabilityMeasure ℝ} {t : ℝ}
    (ht : ∀ x ∈ (P : Measure ℝ).support, x < t) : zeroBiasDensity P t = 0 := by
  have hnull : (P : Measure ℝ) (Set.Ici t) = 0 := by
    apply measure_mono_null ?_ Measure.measure_compl_support
    intro x hx hxK
    exact (not_lt_of_ge hx) (ht x hxK)
  unfold zeroBiasDensity
  rw [Measure.restrict_eq_zero.mpr hnull]
  simp

/-- Below or at every support point the centering representation has an empty
strict lower tail. It correctly includes a possible atom at the endpoint. -/
theorem StandardizedLaw.zeroBiasDensity_eq_zero_of_le_support
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {t : ℝ}
    (ht : ∀ x ∈ (P : Measure ℝ).support, t ≤ x) : zeroBiasDensity P t = 0 := by
  have hnull : (P : Measure ℝ) (Set.Iio t) = 0 := by
    apply measure_mono_null ?_ Measure.measure_compl_support
    intro x hx hxK
    exact (not_lt_of_ge (ht x hxK)) hx
  rw [hP.zeroBiasDensity_eq_neg_Iio, Measure.restrict_eq_zero.mpr hnull]
  simp

/-- Away from the support, a point not contained in a bounded support gap
lies on an exterior ray and has zero zero-bias density. -/
theorem StandardizedLaw.zeroBiasDensity_eq_zero_outside_support_and_gaps
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {t : ℝ}
    (htK : t ∉ (P : Measure ℝ).support)
    (htg : ∀ g : BoundedSupportGap P, t ∉ Set.Ioo g.left g.right) :
    zeroBiasDensity P t = 0 := by
  by_cases hl : ∃ x ∈ (P : Measure ℝ).support, x < t
  · by_cases hr : ∃ x ∈ (P : Measure ℝ).support, t < x
    · obtain ⟨g, hg⟩ := mem_boundedSupportGap_iff.mpr ⟨htK, hl, hr⟩
      exact False.elim (htg g hg)
    · apply zeroBiasDensity_eq_zero_of_support_lt
      intro x hx
      have hxt : x ≤ t := le_of_not_gt fun h => hr ⟨x, hx, h⟩
      exact lt_of_le_of_ne hxt (fun heq => htK (heq ▸ hx))
  · apply hP.zeroBiasDensity_eq_zero_of_le_support
    intro x hx
    exact le_of_not_gt fun h => hl ⟨x, hx, h⟩

/-- Constancy of the zero-bias density identifies a bounded-gap integral
with its scalar charge. No density or atomlessness assumption is made on P. -/
theorem BoundedSupportGap.integral_zeroBias_mul {P : ProbabilityMeasure ℝ}
    (g : BoundedSupportGap P) (f : ℝ → ℝ) :
    (∫ t in Set.Ioo g.left g.right, zeroBiasDensity P t * f t) =
      zeroBiasDensity P g.right * ∫ t in g.left..g.right, f t := by
  calc
    (∫ t in Set.Ioo g.left g.right, zeroBiasDensity P t * f t) =
        ∫ t in Set.Ioo g.left g.right, zeroBiasDensity P g.right * f t := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro t ht
      dsimp only
      rw [zeroBiasDensity_eq_on_gap g.measure_gap ⟨ht.1, ht.2.le⟩]
    _ = zeroBiasDensity P g.right * ∫ t in Set.Ioo g.left g.right, f t :=
      integral_const_mul _ _
    _ = zeroBiasDensity P g.right * ∫ t in g.left..g.right, f t := by
      rw [intervalIntegral.integral_of_le g.left_lt_right.le, integral_Ioc_eq_integral_Ioo]

/-- Countable integration over all actual bounded support gaps. The only
integrability premise concerns the weighted integrand itself. On the support
it is zero by the given contact relation; on exterior rays tau is zero. -/
theorem StandardizedLaw.hasSum_integral_zeroBias_mul_supportGaps
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {f : ℝ → ℝ}
    (hf : Integrable (fun t => zeroBiasDensity P t * f t))
    (hK : ∀ t ∈ (P : Measure ℝ).support, f t = 0) :
    HasSum (fun g : BoundedSupportGap P =>
      zeroBiasDensity P g.right * ∫ t in g.left..g.right, f t)
      (∫ t, zeroBiasDensity P t * f t) := by
  let S : Set ℝ := ⋃ g : BoundedSupportGap P, Set.Ioo g.left g.right
  have hext : ∀ t, t ∉ S → zeroBiasDensity P t * f t = 0 := by
    intro t ht
    by_cases htK : t ∈ (P : Measure ℝ).support
    · rw [hK t htK, mul_zero]
    · have hgap : ∀ g : BoundedSupportGap P, t ∉ Set.Ioo g.left g.right := by
        intro g hg
        exact ht (Set.mem_iUnion.mpr ⟨g, hg⟩)
      rw [hP.zeroBiasDensity_eq_zero_outside_support_and_gaps htK hgap, zero_mul]
  have hs := hasSum_integral_iUnion (fun g : BoundedSupportGap P =>
      measurableSet_Ioo (a := g.left) (b := g.right))
    (BoundedSupportGap.pairwise_disjoint P) hf.integrableOn
  have hwhole : (∫ t in S, zeroBiasDensity P t * f t) =
      ∫ t, zeroBiasDensity P t * f t :=
    setIntegral_eq_integral_of_forall_compl_eq_zero hext
  change HasSum (fun g : BoundedSupportGap P =>
    ∫ t in Set.Ioo g.left g.right, zeroBiasDensity P t * f t)
    (∫ t in S, zeroBiasDensity P t * f t) at hs
  simp_rw [BoundedSupportGap.integral_zeroBias_mul] at hs
  rwa [hwhole] at hs

/-- The countable gap integrals are summable, rather than merely being a
formal expression involving Lean's totalized infinite sum. -/
theorem StandardizedLaw.summable_integral_zeroBias_mul_supportGaps
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {f : ℝ → ℝ}
    (hf : Integrable (fun t => zeroBiasDensity P t * f t))
    (hK : ∀ t ∈ (P : Measure ℝ).support, f t = 0) :
    Summable (fun g : BoundedSupportGap P =>
      zeroBiasDensity P g.right * ∫ t in g.left..g.right, f t) :=
  (hP.hasSum_integral_zeroBias_mul_supportGaps hf hK).summable

/-- The full weighted contact integral equals the sum of all canonical
bounded-gap charges. -/
theorem StandardizedLaw.integral_zeroBias_mul_eq_tsum_supportGaps
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {f : ℝ → ℝ}
    (hf : Integrable (fun t => zeroBiasDensity P t * f t))
    (hK : ∀ t ∈ (P : Measure ℝ).support, f t = 0) :
    (∫ t, zeroBiasDensity P t * f t) =
      ∑' g : BoundedSupportGap P,
        zeroBiasDensity P g.right * ∫ t in g.left..g.right, f t :=
  (hP.hasSum_integral_zeroBias_mul_supportGaps hf hK).tsum_eq.symm

end BerryEsseen
