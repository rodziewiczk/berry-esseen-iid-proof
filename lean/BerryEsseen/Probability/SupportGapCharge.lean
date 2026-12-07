module

public import BerryEsseen.Analysis.SupportGapIntegration
public import BerryEsseen.Probability.CompactMoments

/-!
# The half-open gap charge

The second measure is kept explicit here. In the contact identity it will be
the actual distribution of `H - S_(n-1)`. The interval is `[u,v)`: an atom at
the left endpoint has zero weight, while an atom at the right endpoint is
excluded. Convergence will follow from disjointness, not from a supplied sum.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

def supportGapLCharge (P : ProbabilityMeasure ℝ) (ν : Measure ℝ)
    (g : BoundedSupportGap P) : ℝ :=
  zeroBiasDensity P g.right * ∫ s in Set.Ico g.left g.right, (s - g.left) ∂ν

def supportGapL (P : ProbabilityMeasure ℝ) (ν : Measure ℝ) : ℝ :=
  ∑' g : BoundedSupportGap P, supportGapLCharge P ν g

theorem integrableOn_supportGap_distance {P : ProbabilityMeasure ℝ}
    (ν : Measure ℝ) [IsFiniteMeasure ν] (g : BoundedSupportGap P) :
    IntegrableOn (fun s : ℝ => s - g.left) (Set.Ico g.left g.right) ν :=
  ((continuous_id.sub continuous_const).integrableOn_Icc).mono_set Ico_subset_Icc_self

theorem StandardizedLaw.supportGapLCharge_nonneg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (ν : Measure ℝ) (g : BoundedSupportGap P) :
    0 ≤ supportGapLCharge P ν g := by
  exact mul_nonneg (hP.zeroBiasDensity_nonneg _) (setIntegral_nonneg measurableSet_Ico
    (fun s hs => sub_nonneg.mpr hs.1))

theorem StandardizedLaw.supportGapLCharge_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (g : BoundedSupportGap P) {R : ℝ} (hR : 0 ≤ R)
    (hg : -R ≤ g.left ∧ g.right ≤ R) :
    supportGapLCharge P ν g ≤
      (2 * R * halfAbsMean P) * ν.real (Set.Ico g.left g.right) := by
  have hi : (∫ s in Set.Ico g.left g.right, (s - g.left) ∂ν) ≤
      2 * R * ν.real (Set.Ico g.left g.right) := by
    have h := norm_setIntegral_le_of_norm_le_const (μ := ν)
      (f := fun s : ℝ => s - g.left) (C := 2 * R)
      (by finiteness : ν (Set.Ico g.left g.right) < ⊤) (fun s hs => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        linarith [hs.2, hg.1, hg.2])
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using h)
  calc
    supportGapLCharge P ν g ≤
        zeroBiasDensity P g.right * (2 * R * ν.real (Set.Ico g.left g.right)) :=
      mul_le_mul_of_nonneg_left hi (hP.zeroBiasDensity_nonneg _)
    _ ≤ halfAbsMean P * (2 * R * ν.real (Set.Ico g.left g.right)) :=
      mul_le_mul_of_nonneg_right (hP.zeroBiasDensity_le_halfAbsMean _)
        (mul_nonneg (by positivity) (measureReal_nonneg))
    _ = _ := by ring

/-- A positive radius is obtained from actual compact support; it is not a
uniform numerical support bound. -/
theorem exists_pos_bound_of_isCompact_support {P : ProbabilityMeasure ℝ}
    (hs : IsCompact (P : Measure ℝ).support) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ (P : Measure ℝ).support, |x| ≤ R := by
  obtain ⟨a, ha⟩ := hs.bddBelow
  obtain ⟨b, hb⟩ := hs.bddAbove
  refine ⟨|a| + |b| + 1, by positivity, ?_⟩
  intro x hx
  apply abs_le.mpr
  constructor
  · have hax := ha hx
    linarith [neg_abs_le a, abs_nonneg b]
  · have hxb := hb hx
    linarith [le_abs_self b, abs_nonneg a]

/-- Finite partial sums are bounded using disjoint half-open intervals of the
same second measure. No density assumption is made on that measure. -/
theorem StandardizedLaw.sum_supportGapLCharge_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ g : BoundedSupportGap P, -R ≤ g.left ∧ g.right ≤ R)
    (s : Finset (BoundedSupportGap P)) :
    (∑ g ∈ s, supportGapLCharge P ν g) ≤
      (2 * R * halfAbsMean P) * ν.real Set.univ := by
  have hm := sum_measureReal_le_measureReal_univ (μ := ν) (s := s)
    (t := fun g : BoundedSupportGap P => Set.Ico g.left g.right)
    (fun _ _ => measurableSet_Ico)
    (fun g _ h _ hgh => BoundedSupportGap.pairwise_disjoint_Ico P hgh)
  calc
    (∑ g ∈ s, supportGapLCharge P ν g) ≤
        ∑ g ∈ s, (2 * R * halfAbsMean P) * ν.real (Set.Ico g.left g.right) :=
      Finset.sum_le_sum (fun g _ => hP.supportGapLCharge_le ν g hR (hbound g))
    _ = (2 * R * halfAbsMean P) * ∑ g ∈ s, ν.real (Set.Ico g.left g.right) := by
      rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity [hP.halfAbsMean_pos])

/-- The full half-open charge converges and has the same explicit finite-measure
bound as every partial sum. -/
theorem StandardizedLaw.supportGapL_summable_and_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (ν : Measure ℝ) [IsFiniteMeasure ν]
    {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ g : BoundedSupportGap P, -R ≤ g.left ∧ g.right ≤ R) :
    Summable (supportGapLCharge P ν) ∧ 0 ≤ supportGapL P ν ∧
      supportGapL P ν ≤ (2 * R * halfAbsMean P) * ν.real Set.univ := by
  have hs := summable_of_sum_le (hP.supportGapLCharge_nonneg ν)
    (hP.sum_supportGapLCharge_le ν hR hbound)
  exact ⟨hs, tsum_nonneg (hP.supportGapLCharge_nonneg ν),
    Real.tsum_le_of_sum_le (hP.supportGapLCharge_nonneg ν)
      (hP.sum_supportGapLCharge_le ν hR hbound)⟩

theorem StandardizedLaw.supportGapL_summable_of_isCompact_support
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : IsCompact (P : Measure ℝ).support)
    (ν : Measure ℝ) [IsFiniteMeasure ν] : Summable (supportGapLCharge P ν) := by
  obtain ⟨R, hR, hbound⟩ := exists_pos_bound_of_isCompact_support hs
  exact (hP.supportGapL_summable_and_bounds ν hR.le (fun g =>
    ⟨(abs_le.mp (hbound g.left g.left_mem)).1,
      (abs_le.mp (hbound g.right g.right_mem)).2⟩)).1

theorem StandardizedLaw.supportGapL_nonneg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (ν : Measure ℝ) : 0 ≤ supportGapL P ν :=
  tsum_nonneg (hP.supportGapLCharge_nonneg ν)

/-- For a probability measure, the sharper bound `L ≤ 2Rm ≤ R` implies
the manuscript's stated `L ≤ 2R`. -/
theorem StandardizedLaw.supportGapL_le_radius {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {R : ℝ} (hR : 0 ≤ R)
    (hbound : ∀ g : BoundedSupportGap P, -R ≤ g.left ∧ g.right ≤ R) :
    supportGapL P ν ≤ 2 * R * halfAbsMean P ∧ supportGapL P ν ≤ R := by
  have h := (hP.supportGapL_summable_and_bounds ν hR hbound).2.2
  simp only [probReal_univ, mul_one] at h
  have hm := hP.four_mul_halfAbsMean_sq_le.2
  exact ⟨h, by nlinarith [hm]⟩

end BerryEsseen
