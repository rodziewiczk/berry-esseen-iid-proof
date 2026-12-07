module

public import SmallMoments.E4.Catalog

/-! Every standardized law in the E.4 moment band belongs to an archived
rectangle. This statement includes laws on the partition boundaries. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.SmallMoments.Compact.Catalog

theorem covers_law {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (low : 71/50 ≤ thirdAbsoluteMoment P) (high : thirdAbsoluteMoment P ≤ 7361/4000) :
    ∃ i : Fin 29, (box i).contains (∫ x : ℝ, x^3 ∂(P:Measure ℝ)) (thirdAbsoluteMoment P) := by
  let g := ∫ x : ℝ, x^3 ∂(P:Measure ℝ)
  have skew : |g| ≤ thirdAbsoluteMoment P := by
    calc
      |g| ≤ ∫ x : ℝ, |x^3| ∂(P:Measure ℝ) := abs_integral_le_integral_abs
      _ = thirdAbsoluteMoment P := by simp [thirdAbsoluteMoment,abs_pow]
  have inside : band.contains g (thirdAbsoluteMoment P) := by
    unfold band Box.contains momentUnits
    norm_num
    exact ⟨⟨by linarith [(abs_le.mp skew).1], by linarith [(abs_le.mp skew).2]⟩,low,by linarith⟩
  obtain ⟨i,hi,h⟩ := tree.sound box 29 (thirdAbsoluteMoment_nonneg P)
    (signed_moment_envelope law) inside checked
  exact ⟨⟨i,hi⟩,h⟩

end Sharp.SmallMoments.Compact.Catalog
#print axioms Sharp.SmallMoments.Compact.Catalog.covers_law
