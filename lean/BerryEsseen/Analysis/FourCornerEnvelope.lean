module

public import BerryEsseen.Analysis.PairedCancellationNorm

/-!
# Convexity of the four-corner linear envelope

The function `fourCornerB` is the maximum of eight absolute affine functions of
`c`. Its existing segment inequality `fourCornerB_seg_le` therefore needs no
sign or ordering assumptions on the five corner parameters, or on `c`.
This module exposes that fact through the standard `ConvexOn` interface and
gives the endpoint maximum bound, including singleton intervals.

For the `hB_conv` premise of `fourCorner_feedback_before_square_completion`, use
`fun _ ht0 ht1 => fourCornerB_seg_le ht0 ht1` directly. The positive-coordinate
and positive-curvature hypotheses of that feedback theorem are separate from
convexity of this envelope.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-- The eight-branch envelope is convex on all real values of `c`, even when its
corner parameters are negative or are not ordered. -/
theorem convexOn_fourCornerB (k_l k_u u_l u_u φ_min : ℝ) :
    ConvexOn ℝ Set.univ (fourCornerB k_l k_u u_l u_u φ_min) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have hb1 : b ≤ 1 := by linarith
  have ha_eq : 1 - b = a := by linarith
  simpa only [ha_eq, smul_eq_mul] using
    (fourCornerB_seg_le (k_l := k_l) (k_u := k_u) (u_l := u_l)
      (u_u := u_u) (φ_min := φ_min) (c₀ := x) (c₁ := y) hb hb1)

/-- Nonnegativity requires no assumptions on the real corner parameters. -/
theorem fourCornerB_nonneg (k_l k_u u_l u_u φ_min c : ℝ) :
    0 ≤ fourCornerB k_l k_u u_l u_u φ_min c := by
  exact (abs_nonneg (c * k_l + φ_min * u_l)).trans
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _))

/-- On any closed interval the envelope is bounded by the larger endpoint
value. The statement also covers an interval consisting of a single point. -/
theorem fourCornerB_le_max_on_Icc {k_l k_u u_l u_u φ_min c₀ c c₁ : ℝ}
    (hc₀ : c₀ ≤ c) (hc₁ : c ≤ c₁) :
    fourCornerB k_l k_u u_l u_u φ_min c ≤
      max (fourCornerB k_l k_u u_l u_u φ_min c₀)
        (fourCornerB k_l k_u u_l u_u φ_min c₁) := by
  rcases eq_or_lt_of_le (hc₀.trans hc₁) with heq | hlt
  · have hc : c = c₀ := le_antisymm (heq ▸ hc₁) hc₀
    simp only [hc, heq, max_self, le_refl]
  · let t : ℝ := (c - c₀) / (c₁ - c₀)
    have hden : 0 < c₁ - c₀ := sub_pos.mpr hlt
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hc₀) hden.le
    have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hid : (1 - t) * c₀ + t * c₁ = c := by
      dsimp [t]
      field_simp [hden.ne']
      ring
    have hseg := fourCornerB_seg_le (k_l := k_l) (k_u := k_u)
      (u_l := u_l) (u_u := u_u) (φ_min := φ_min)
      (c₀ := c₀) (c₁ := c₁) ht0 ht1
    rw [hid] at hseg
    refine hseg.trans ?_
    have hleft := mul_le_mul_of_nonneg_left
      (le_max_left (fourCornerB k_l k_u u_l u_u φ_min c₀)
        (fourCornerB k_l k_u u_l u_u φ_min c₁)) (sub_nonneg.mpr ht1)
    have hright := mul_le_mul_of_nonneg_left
      (le_max_right (fourCornerB k_l k_u u_l u_u φ_min c₀)
        (fourCornerB k_l k_u u_l u_u φ_min c₁)) ht0
    nlinarith

end BerryEsseen
