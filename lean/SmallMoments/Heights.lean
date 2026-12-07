module

public import SmallMoments.GridBounds

@[expose] public section
open MeasureTheory
namespace Sharp.SmallMoments
open BerryEsseen

/-- After zero draws the closed CDF jumps at zero. -/
def start (i : ℤ) : ℤ := if 0 ≤ i then unit else 0

theorem start_sound (P : ProbabilityMeasure ℝ) (c : ℤ) {d : ℤ} (hd : 0 < d) (i : ℤ) :
    chargedCDF P (cdfUnits c) 0 (threshold i d) ≤ cdfUnits (start i) := by
  rw [zero_draws]
  have h : (0:ℝ) ≤ threshold i d ↔ (0:ℤ) ≤ i := by
    unfold threshold
    rw [le_div_iff₀ (show (0:ℝ) < d by exact_mod_cast hd),zero_mul]
    exact_mod_cast Iff.rfl
  by_cases hi : 0 ≤ i <;> simp [h,hi,start,cdfUnits,unit]

/-- At the first draw an observation in (i/d,j/d] has a strict lower
endpoint. In particular at i=h the event x≤h/d is impossible. -/
def heights (prev : ℤ → ℤ) (m : ℕ) (h d c rLo : ℤ) : Heights where
  left := cap m c rLo
  right := prev (h-4*d)
  interior i := if m = 0 then (if i < h then unit else 0) else prev (h-i)

theorem interior_height {P : ProbabilityMeasure ℝ} (prev : ℤ → ℤ)
    {c d h rLo : ℤ} {m : ℕ} (hd : 0 < d)
    (known : ∀ i, chargedCDF P (cdfUnits c) m (threshold i d) ≤ cdfUnits (prev i))
    (i : ℤ) (x : ℝ) (hix : (i:ℝ) < d*x) :
    chargedCDF P (cdfUnits c) m (threshold h d-x) ≤ cdfUnits ((heights prev m h d c rLo).interior i) := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  by_cases zero : m=0
  · subst m
    rw [zero_draws]
    by_cases ih : i<h
    · simp [heights,ih,cdfUnits,unit]
      split <;> norm_num
    · have hiR : (h:ℝ) ≤ i := by exact_mod_cast (le_of_not_gt ih)
      have smaller : threshold h d < x := by
        unfold threshold
        apply (div_lt_iff₀ hdR).mpr
        linarith
      simp [heights,ih,cdfUnits,show ¬ 0 ≤ threshold h d-x by linarith]
  · simp only [heights,ite_eq_right zero]
    apply (charged_mono P (cdfUnits c) m ?_).trans (known (h-i))
    unfold threshold
    push_cast
    apply (le_div_iff₀ hdR).mpr
    field_simp
    linarith

theorem at_row {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (box : Box)
    (hg : (∫ x : ℝ, x^3 ∂(P : Measure ℝ)) ∈ Set.Icc (momentUnits box.gLo) (momentUnits box.gHi))
    (hr : thirdAbsoluteMoment P ∈ Set.Icc (momentUnits box.rLo) (momentUnits box.rHi))
    (prev : ℤ → ℤ) (w : Witness) {c d u h : ℤ} (hd : 0 < d) (hc : 0 ≤ c)
    {m fuel : ℕ}
    (known : ∀ i, chargedCDF P (cdfUnits c) m (threshold i d) ≤ cdfUnits (prev i))
    (pass : rowPass w box c d u fuel (heights prev m h d c box.rLo) = true) :
    chargedCDF P (cdfUnits c) (m+1) (threshold h d) ≤ cdfUnits u := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  apply rowPass_sound hP box hg hr w hd (heights prev m h d c box.rLo) _ _ _ pass
  · intro x _
    exact cap_sound m hc hr.1 _
  · intro x hx
    apply (charged_mono P (cdfUnits c) m ?_).trans (known (h-4*d))
    unfold threshold
    push_cast
    apply (le_div_iff₀ hdR).mpr
    field_simp
    nlinarith [mul_nonneg hdR.le (sub_nonneg.mpr hx)]
  · exact fun i _ _ x hx => interior_height prev hd known i x hx

end Sharp.SmallMoments
