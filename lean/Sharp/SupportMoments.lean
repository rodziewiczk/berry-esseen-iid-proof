module

public import Sharp.IndependentAddMoments

/-! A bounded conditional noise contributes one skew parameter to the
variance triangle. Both moment inequalities must use the same parameter.
Weighting its support inequality by X² gives exactly that coupling. -/

@[expose] public section
open MeasureTheory
namespace Sharp

theorem support_moment_segment {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : Measurable X) {l h : ℝ} (hlh : l ≤ h)
    (hs : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc l h) :
    let m (j : ℕ) := ∫ ω, X ω^j ∂μ
    ∃ t ∈ Set.Icc (0:ℝ) 1, m 3 = m 2*((1-t)*l + t*h) ∧ m 4 ≤ m 2*((1-t)*l^2+t*h^2) := by
  intro m
  have hb : ∀ᵐ ω ∂μ, |X ω| ≤ max (-l) h := by
    filter_upwards [hs] with ω hx
    exact abs_le.mpr ⟨by linarith [le_max_left (-l) h,hx.1], hx.2.trans (le_max_right _ _)⟩
  have hi := BoundedNoise.integrable_pow_of_abs_le hX hb
  have v : 0 ≤ m 2 := integral_nonneg fun ω => sq_nonneg _
  have lo : l*m 2 ≤ m 3 := by
    rw [show l*m 2 = ∫ ω, l*X ω^2 ∂μ by rw [integral_const_mul]]
    apply integral_mono_ae ((hi 2).const_mul _) (hi 3)
    filter_upwards [hs] with ω hx
    nlinarith only [mul_nonneg (sq_nonneg (X ω)) (sub_nonneg.mpr hx.1)]
  have up : m 3 ≤ h*m 2 := by
    rw [show h*m 2 = ∫ ω, h*X ω^2 ∂μ by rw [integral_const_mul]]
    apply integral_mono_ae (hi 3) ((hi 2).const_mul _)
    filter_upwards [hs] with ω hx
    nlinarith only [mul_nonneg (sq_nonneg (X ω)) (sub_nonneg.mpr hx.2)]
  have fourth : m 4 ≤ (l+h)*m 3-(l*h)*m 2 := by
    have bound := integral_mono_ae (hi 4) (((hi 3).const_mul (l+h)).sub ((hi 2).const_mul (l*h))) (by
      filter_upwards [hs] with ω hx
      change X ω^4 ≤ (l+h)*X ω^3 - (l*h)*X ω^2
      nlinarith only [mul_nonneg (sq_nonneg (X ω)) (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))])
    simpa only [Pi.sub_apply,integral_sub ((hi 3).const_mul (l+h)) ((hi 2).const_mul (l*h)),
      integral_const_mul,m] using bound
  by_cases hv : m 2 = 0
  · rw [hv] at lo up fourth ⊢
    have hz : m 3 = 0 := by linarith
    exact ⟨0,⟨by norm_num,by norm_num⟩,by simp [hz],by simpa [hz] using fourth⟩
  by_cases he : l = h
  · subst h
    have eq : m 3 = l*m 2 := le_antisymm up lo
    refine ⟨0,⟨by norm_num,by norm_num⟩,by rw [eq]; ring,?_⟩
    rw [eq] at fourth
    linarith only [fourth]
  have pos : 0 < m 2*(h-l) := mul_pos (v.lt_of_ne (Ne.symm hv)) (sub_pos.mpr (hlh.lt_of_ne he))
  let t := (m 3-l*m 2)/(m 2*(h-l))
  have ht : t*(m 2*(h-l)) = m 3-l*m 2 := div_mul_cancel₀ _ pos.ne'
  refine ⟨t, ⟨div_nonneg (sub_nonneg.mpr lo) pos.le,
    (div_le_one pos).mpr (by linarith only [up])⟩,by linarith only [ht],?_⟩
  linarith only [fourth,congrArg (fun z : ℝ => (l+h)*z) ht]

end Sharp
