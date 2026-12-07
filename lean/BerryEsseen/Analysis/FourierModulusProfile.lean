module

public import BerryEsseen.Certificates.FourierProfileCerts
public import BerryEsseen.Analysis.CharacteristicTaylor
public import BerryEsseen.Analysis.FourierHighFrequency

/-!
# Compatible Modulus Profile and Compensated High-Frequency Envelopes

This module formalizes Subsections `j:fourier:profile` (`j:fourier:scalar-cosine`) and
`j:fourier:compensated` of `sections/fourier.tex` (lines 1841–1905) in manuscript commit
`47a6803ba37adeb7f24c15b80c631a7bd6774f4a`:

1. **Scalar cubic cosine majorant (`j:fourier:scalar-cosine`, lines 1876–1886):**
   - `cos_le_one_sub_sq_div_two_add_fourierProfileKappa_abs_cube`:
     `Real.cos x ≤ 1 - x ^ 2 / 2 + fourierProfileKappa * |x| ^ 3` for all `x : ℝ`, combining
     the degree-16 Maclaurin upper bound on `[0, 625 / 124]` with `C12`–`C13` and the algebraic
     ceiling `1 ≤ 1 - x^2 / 2 + (62 / 625) x^3` for `x ≥ 625 / 124`.

2. **Compatible modulus profile (`j:fourier:profile`, lines 1886–1898):**
   - Continuity (`continuous_fourierProfileQ`), nonnegativity (`fourierProfileQ_nonneg`),
     antitonicity on `[0, ∞)` (`antitoneOn_fourierProfileQ`), and convexity on `[0, ∞)`
     (`convexOn_fourierProfileQ`), proved via `4 ≤ 6 + (z^2 - 6) cos z - 4 z sin z` on
     `[4, 2π]`, the `C14` slope jump at `z = 4`, zero slope jump at `z = 2π`, and an explicit
     monotone subgradient `fourierProfileSubgrad` on `[0, ∞)`.
   - Global scalar cosine bound `Real.cos z ≤ 1 - z ^ 2 * fourierProfileQ |z|` for all `z : ℝ`.

3. **Weighted pair-law Jensen bound (`sections/fourier.tex`, lines 1898–1903):**
   - Internal integrability of `|p.1 - p.2| ^ 3` under `pairLaw P` for any `StandardizedLaw P`,
     `0 ≤ thirdAbsoluteMoment P + surrogateEta P`, and
     `‖marginalCharFun P u‖ ^ 2 ≤ 1 - 2 * u ^ 2 * fourierProfileQ (|u| * (thirdAbsoluteMoment P + surrogateEta P))`
     (hence `≤ 1 - 2 * u ^ 2 * fourierProfileQ (D * |u|)` whenever
     `thirdAbsoluteMoment P + surrogateEta P ≤ D`).

4. **Compensated high-frequency envelopes (`j:fourier:compensated`, lines 1841–1874):**
   - Radial moment ceilings `fourthMoment P ≤ compensatedRadialM4 R r` and
     `fifthAbsoluteMoment P ≤ compensatedRadialM5 R r` under `|X| ≤ R` a.e. and `ρ ≤ r`.
   - Unconditional anchor skewness bound `γ^2 ≤ (ρ - 1)(ρ + 5/3)` for every `StandardizedLaw P`
     and cell-wide skewness cap `thirdSignedMoment P ^ 2 ≤ compensatedSkewCapG r Z`.
   - Imaginary-part Taylor remainder `|Im f(u) + γ u^3 / 6| ≤ min(M₄ u^4 / 24, M₅ u^5 / 120)`
     and `compensatedImagGapB` / `compensatedRealGapA` point-gap bounds.
   - Division-free complex power telescoping (`2 ≤ n`) for `‖f(u)^n - edgeworthCharFun P n u‖`,
     the `[a, b]` inverse-cube cell integral `(a^(-2 : ℤ) - b^(-2 : ℤ)) / 2`, and the `[T, ∞)`
     tail bound `1 / (2 T^2) + (e^{-n T^2 / 2} / (n T)) * (T^(-3 : ℤ) + n √G / 6)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Scalar cubic cosine majorant (`j:fourier:scalar-cosine`, lines 1876–1886) -/

/-- Nonnegative-argument form of `j:fourier:scalar-cosine`:
`Real.cos x ≤ 1 - x ^ 2 / 2 + fourierProfileKappa * x ^ 3` for all `0 ≤ x`. -/
theorem cos_le_one_sub_sq_div_two_add_fourierProfileKappa_cube {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + fourierProfileKappa * x ^ 3 := by
  rcases le_or_gt x (625 / 124 : ℝ) with hhi | hhi
  · have hcos := cos_le_fourierProfileCosPoly16 x
    have hres := fourierCosinePolyQ13_residual_eq x
    have hq13 := certFourierCosineQ13_Icc ⟨hx, hhi⟩
    have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx 3
    have hprod : 0 ≤ x ^ 3 * fourierCosinePolyQ13 x :=
      mul_nonneg hx3 ((by norm_num : (0 : ℝ) ≤ 2479189 / 65585520000).trans hq13)
    linarith
  · have hcos : Real.cos x ≤ 1 := Real.cos_le_one x
    unfold fourierProfileKappa
    have hlin : 0 ≤ (62 / 625 : ℝ) * x - 1 / 2 := by linarith
    have hsq : 0 ≤ x ^ 2 * ((62 / 625 : ℝ) * x - 1 / 2) := mul_nonneg (sq_nonneg x) hlin
    linarith

/-- **Equation `j:fourier:scalar-cosine` (`sections/fourier.tex`, line 1878):**
for every `x : ℝ`, `Real.cos x ≤ 1 - x ^ 2 / 2 + (62 / 625) * |x| ^ 3`. -/
theorem cos_le_one_sub_sq_div_two_add_fourierProfileKappa_abs_cube (x : ℝ) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + fourierProfileKappa * |x| ^ 3 := by
  have h := cos_le_one_sub_sq_div_two_add_fourierProfileKappa_cube (abs_nonneg x)
  rwa [Real.cos_abs, sq_abs] at h

/-! ## 2. Compatible modulus profile (`j:fourier:profile`, lines 1886–1898) -/

theorem fourierProfileQ_of_le_four {z : ℝ} (hz : z ≤ 4) :
    fourierProfileQ z = 1 / 2 - fourierProfileKappa * z := by
  simp [fourierProfileQ, hz]

@[simp]
theorem fourierProfileQ_zero : fourierProfileQ 0 = 1 / 2 := by
  rw [fourierProfileQ_of_le_four (by norm_num)]
  ring

@[simp]
theorem fourierProfileQ_four : fourierProfileQ 4 = fourierProfileA := by
  rw [fourierProfileQ_of_le_four le_rfl, fourierProfileA_eq]
  ring

private theorem four_lt_two_mul_pi : (4 : ℝ) < 2 * Real.pi := by
  linarith [certConstPi_lower]

theorem fourierProfileQ_eq_mid_on_Icc {z : ℝ} (hz : z ∈ Set.Icc (4 : ℝ) (2 * Real.pi)) :
    fourierProfileQ z = fourierProfileA0 * (1 - Real.cos z) / z ^ 2 := by
  rcases lt_or_eq_of_le hz.1 with hgt | rfl
  · have hnot : ¬ z ≤ 4 := not_le.mpr hgt
    simp [fourierProfileQ, hnot, hz.2]
  · rw [fourierProfileQ_four]
    unfold fourierProfileA0
    have hne : 1 - Real.cos 4 ≠ 0 := one_sub_cos_four_pos.ne'
    field_simp [hne]
    ring

@[simp]
theorem fourierProfileQ_two_pi : fourierProfileQ (2 * Real.pi) = 0 := by
  rw [fourierProfileQ_eq_mid_on_Icc ⟨four_lt_two_mul_pi.le, le_rfl⟩, Real.cos_two_pi]
  ring

theorem fourierProfileQ_of_two_pi_le {z : ℝ} (hz : 2 * Real.pi ≤ z) :
    fourierProfileQ z = 0 := by
  rcases lt_or_eq_of_le hz with hgt | rfl
  · have hnot4 : ¬ z ≤ 4 := not_le.mpr (four_lt_two_mul_pi.trans hgt)
    have hnot2pi : ¬ z ≤ 2 * Real.pi := not_le.mpr hgt
    simp [fourierProfileQ, hnot4, hnot2pi]
  · exact fourierProfileQ_two_pi

/-- Global continuity of `fourierProfileQ` on `ℝ` (`sections/fourier.tex`, line 1887). -/
@[continuity, fun_prop]
theorem continuous_fourierProfileQ : Continuous fourierProfileQ := by
  let midSafe : ℝ → ℝ := fun z => fourierProfileA0 * (1 - Real.cos z) / (max z 1) ^ 2
  have hmid_cont : Continuous midSafe := by
    refine Continuous.div (by fun_prop) ((continuous_id.max continuous_const).pow 2) fun z => ?_
    have h1 : (0 : ℝ) < max z 1 := lt_of_lt_of_le zero_lt_one (le_max_right z 1)
    positivity
  have htail_cont : Continuous (fun z : ℝ => if z ≤ 2 * Real.pi then midSafe z else 0) := by
    refine Continuous.if_le hmid_cont continuous_const continuous_id continuous_const fun z hz => ?_
    dsimp [midSafe]
    rw [hz, Real.cos_two_pi]
    ring
  have hfull_cont :
      Continuous (fun z : ℝ =>
        if z ≤ 4 then 1 / 2 - fourierProfileKappa * z
        else if z ≤ 2 * Real.pi then midSafe z else 0) := by
    refine Continuous.if_le (by fun_prop) htail_cont continuous_id continuous_const fun z hz => ?_
    subst hz
    have hnot : (4 : ℝ) ≤ 2 * Real.pi := four_lt_two_mul_pi.le
    simp only [hnot, ↓reduceIte, midSafe]
    rw [max_eq_left (by norm_num : (1 : ℝ) ≤ 4)]
    unfold fourierProfileA0 fourierProfileA fourierProfileKappa
    have hne : 1 - Real.cos 4 ≠ 0 := one_sub_cos_four_pos.ne'
    field_simp [hne]
    ring
  have heq : fourierProfileQ = fun z : ℝ =>
      if z ≤ 4 then 1 / 2 - fourierProfileKappa * z
      else if z ≤ 2 * Real.pi then midSafe z else 0 := by
    funext z
    unfold fourierProfileQ
    split_ifs with h4 h2pi
    · rfl
    · have hz1 : 1 ≤ z := by linarith
      dsimp [midSafe]
      rw [max_eq_left hz1]
    · rfl
  rwa [heq]

theorem continuousOn_fourierProfileQ : ContinuousOn fourierProfileQ (Set.Ici 0) :=
  continuous_fourierProfileQ.continuousOn

/-- Second-derivative numerator `B_0(z) = 6 + (z^2 - 6) cos z - 4 z sin z ≥ 4` across
`[4, 2π]` (`sections/fourier.tex`, line 1896). -/
theorem fourierProfileB0_ge_four {z : ℝ} (hz : z ∈ Set.Icc (4 : ℝ) (2 * Real.pi)) :
    (4 : ℝ) ≤ 6 + (z ^ 2 - 6) * Real.cos z - 4 * z * Real.sin z := by
  let B0 : ℝ → ℝ := fun t => 6 + (t ^ 2 - 6) * Real.cos t - 4 * t * Real.sin t
  have hderiv_B0 : ∀ t : ℝ,
      HasDerivAt B0 (-2 * t * Real.cos t - (t ^ 2 - 2) * Real.sin t) t := by
    intro t
    have hpoly : HasDerivAt (fun u : ℝ => u ^ 2 - 6) (2 * t) t := by
      convert ((hasDerivAt_id' t).pow 2).sub_const 6 using 1
      ring
    have ht1 : HasDerivAt (fun u : ℝ => (u ^ 2 - 6) * Real.cos u)
        (2 * t * Real.cos t + (t ^ 2 - 6) * (-Real.sin t)) t :=
      hpoly.mul (Real.hasDerivAt_cos t)
    have ht2 : HasDerivAt (fun u : ℝ => 4 * u * Real.sin u)
        (4 * Real.sin t + 4 * t * Real.cos t) t := by
      have hlin : HasDerivAt (fun u : ℝ => 4 * u) 4 t := by
        simpa using (hasDerivAt_id' t).const_mul (4 : ℝ)
      exact hlin.mul (Real.hasDerivAt_sin t)
    dsimp [B0]
    convert (ht1.const_add 6).sub ht2 using 1
    ring
  rcases le_or_gt z (3 * Real.pi / 2) with hmid | hmid
  · have hdiff_all : Differentiable ℝ B0 := fun t => (hderiv_B0 t).differentiableAt
    have hmono : MonotoneOn B0 (Set.Icc 4 (3 * Real.pi / 2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 4 (3 * Real.pi / 2))
        hdiff_all.continuous.continuousOn hdiff_all.differentiableOn fun t ht => ?_
      rw [interior_Icc] at ht
      have ht1 : 4 < t := ht.1
      have ht2 : t < 3 * Real.pi / 2 := ht.2
      rw [(hderiv_B0 t).deriv]
      have hpi_lt_four : Real.pi < 4 := by linarith [certConstPi_upper]
      have hcos_np : Real.cos t ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [Real.pi_pos]) (by linarith)
      have hsin_sub : 0 ≤ Real.sin (t - Real.pi) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
      have hsin_np : Real.sin t ≤ 0 := by
        have heq : Real.sin (t - Real.pi) = -Real.sin t := Real.sin_sub_pi t
        linarith
      have ht_pos : 0 ≤ 2 * t := by linarith
      have ht2_pos : 0 ≤ t ^ 2 - 2 := by nlinarith
      nlinarith
    have h4_le : (4 : ℝ) ≤ 3 * Real.pi / 2 := hz.1.trans hmid
    have hB4 : (4 : ℝ) ≤ B0 4 := fourierProfileB0_four_ge
    exact hB4.trans (hmono ⟨le_rfl, h4_le⟩ ⟨hz.1, hmid⟩ hz.1)
  · set w : ℝ := 2 * Real.pi - z
    have hw0 : 0 ≤ w := sub_nonneg.mpr hz.2
    have hw_hi : w ≤ Real.pi / 2 := by linarith
    have hcos_eq : Real.cos z = Real.cos w := by
      have hz_eq : z = -(w - 2 * Real.pi) := by dsimp [w]; ring
      rw [hz_eq, Real.cos_neg, Real.cos_sub_two_pi]
    have hsin_eq : Real.sin z = -Real.sin w := by
      have hz_eq : z = -(w - 2 * Real.pi) := by dsimp [w]; ring
      rw [hz_eq, Real.sin_neg, Real.sin_sub_two_pi]
    have hcos_nn : 0 ≤ Real.cos z := by
      rw [hcos_eq]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hw_hi⟩
    have hsin_np : Real.sin z ≤ 0 := by
      rw [hsin_eq]
      have hs : 0 ≤ Real.sin w :=
        Real.sin_nonneg_of_nonneg_of_le_pi hw0 (by linarith [Real.pi_pos])
      linarith
    have hz2 : 0 ≤ z ^ 2 - 6 := by nlinarith [hz.1]
    have h4z : 0 ≤ 4 * z := by linarith [hz.1]
    nlinarith

/-- Explicit global subgradient (left derivative at `4`, classical derivative elsewhere) of
`fourierProfileQ` on `[0, ∞)`. -/
def fourierProfileSubgrad (z : ℝ) : ℝ :=
  if z ≤ 4 then
    -fourierProfileKappa
  else if z ≤ 2 * Real.pi then
    fourierProfileA0 * (z * Real.sin z - 2 * (1 - Real.cos z)) / z ^ 3
  else
    0

private def fourierProfileMidSlope (z : ℝ) : ℝ :=
  fourierProfileA0 * (z * Real.sin z - 2 * (1 - Real.cos z)) / z ^ 3

private theorem hasDerivAt_fourierProfileMid {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ => fourierProfileA0 * (1 - Real.cos t) / t ^ 2)
      (fourierProfileMidSlope z) z := by
  have hnum : HasDerivAt (fun t : ℝ => fourierProfileA0 * (1 - Real.cos t))
      (fourierProfileA0 * Real.sin z) z := by
    convert ((Real.hasDerivAt_cos z).const_sub 1).const_mul fourierProfileA0 using 1
    ring
  have hden : HasDerivAt (fun t : ℝ => t ^ 2) (2 * z) z := by
    convert (hasDerivAt_id' z).pow 2 using 1
    ring
  have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 hz
  convert hnum.div hden hz2 using 1
  unfold fourierProfileMidSlope
  field_simp [hz]

private theorem hasDerivAt_fourierProfileMidSlope {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt fourierProfileMidSlope
      (fourierProfileA0 * (6 + (z ^ 2 - 6) * Real.cos z - 4 * z * Real.sin z) / z ^ 4) z := by
  unfold fourierProfileMidSlope
  have ht1 : HasDerivAt (fun t : ℝ => t * Real.sin t) (Real.sin z + z * Real.cos z) z := by
    convert (hasDerivAt_id' z).mul (Real.hasDerivAt_sin z) using 1
    ring
  have ht2 : HasDerivAt (fun t : ℝ => 2 * (1 - Real.cos t)) (2 * Real.sin z) z := by
    convert ((Real.hasDerivAt_cos z).const_sub 1).const_mul (2 : ℝ) using 1
    ring
  have hnum : HasDerivAt (fun t : ℝ => fourierProfileA0 * (t * Real.sin t - 2 * (1 - Real.cos t)))
      (fourierProfileA0 * (z * Real.cos z - Real.sin z)) z := by
    convert (ht1.sub ht2).const_mul fourierProfileA0 using 1
    ring
  have hden : HasDerivAt (fun t : ℝ => t ^ 3) (3 * z ^ 2) z := by
    convert (hasDerivAt_id' z).pow 3 using 1
    ring
  have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
  convert hnum.div hden hz3 using 1
  field_simp [hz]
  ring

private theorem monotoneOn_fourierProfileMidSlope :
    MonotoneOn fourierProfileMidSlope (Set.Icc 4 (2 * Real.pi)) := by
  have hcont : ContinuousOn fourierProfileMidSlope (Set.Icc 4 (2 * Real.pi)) := by
    unfold fourierProfileMidSlope
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    have hz_pos : 0 < z := lt_of_lt_of_le (by norm_num) hz.1
    exact pow_ne_zero 3 hz_pos.ne'
  have hdiff : DifferentiableOn ℝ fourierProfileMidSlope (interior (Set.Icc 4 (2 * Real.pi))) := by
    intro z hz
    rw [interior_Icc] at hz
    have hz_ne : z ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 4) hz.1).ne'
    exact (hasDerivAt_fourierProfileMidSlope hz_ne).differentiableAt.differentiableWithinAt
  refine monotoneOn_of_deriv_nonneg (convex_Icc 4 (2 * Real.pi)) hcont hdiff fun z hz => ?_
  rw [interior_Icc] at hz
  have hz_ne : z ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 4) hz.1).ne'
  rw [(hasDerivAt_fourierProfileMidSlope hz_ne).deriv]
  have hB0 : 0 ≤ 6 + (z ^ 2 - 6) * Real.cos z - 4 * z * Real.sin z :=
    (by norm_num : (0 : ℝ) ≤ 4).trans (fourierProfileB0_ge_four ⟨hz.1.le, hz.2.le⟩)
  exact div_nonneg (mul_nonneg fourierProfileA0_pos.le hB0) (by positivity)

private theorem fourierProfileJump4_slope_lt :
    -fourierProfileKappa < fourierProfileMidSlope 4 := by
  unfold fourierProfileMidSlope fourierProfileA0 fourierProfileA fourierProfileKappa
  have hden : 0 < 1 - Real.cos 4 := one_sub_cos_four_pos
  have hne : 1 - Real.cos 4 ≠ 0 := hden.ne'
  have hid :
      (16 * (129 / 1250 : ℝ) / (1 - Real.cos 4)) * (4 * Real.sin 4 - 2 * (1 - Real.cos 4)) /
          (4 : ℝ) ^ 3 -
        (-(62 / 625 : ℝ)) =
        (258 * Real.sin 4 + 119 * (1 - Real.cos 4)) / (2500 * (1 - Real.cos 4)) := by
    field_simp [hne]
    ring
  have hpos : 0 < (258 * Real.sin 4 + 119 * (1 - Real.cos 4)) / (2500 * (1 - Real.cos 4)) :=
    div_pos certFourierProfileJump4_trig (by positivity)
  linarith

private theorem fourierProfileMidSlope_two_pi :
    fourierProfileMidSlope (2 * Real.pi) = 0 := by
  unfold fourierProfileMidSlope
  rw [Real.sin_two_pi, Real.cos_two_pi]
  ring

/-- Monotonicity of `fourierProfileSubgrad` on `[0, ∞)`, combining constant slope on `[0, 4]`,
the positive `C14` jump at `4`, `B_0(z) ≥ 4 > 0` on `[4, 2π]`, and zero jump at `2π`. -/
theorem monotoneOn_fourierProfileSubgrad : MonotoneOn fourierProfileSubgrad (Set.Ici 0) := by
  intro x _ y _ hxy
  unfold fourierProfileSubgrad
  have hmid4_lt := fourierProfileJump4_slope_lt
  have hmid2pi := fourierProfileMidSlope_two_pi
  split_ifs with hx4 hy4 hy2pi hx2pi hy4' hy2pi' hy4''
  · exact le_rfl
  · have hmono := monotoneOn_fourierProfileMidSlope
      ⟨le_rfl, four_lt_two_mul_pi.le⟩ ⟨le_of_not_ge hy4, hy2pi⟩ (le_of_not_ge hy4)
    exact hmid4_lt.le.trans hmono
  · have h4le2pi : fourierProfileMidSlope 4 ≤ 0 := by
      rw [← hmid2pi]
      exact monotoneOn_fourierProfileMidSlope
        ⟨le_rfl, four_lt_two_mul_pi.le⟩ ⟨four_lt_two_mul_pi.le, le_rfl⟩ four_lt_two_mul_pi.le
    exact (hmid4_lt.trans_le h4le2pi).le
  · linarith
  · exact monotoneOn_fourierProfileMidSlope
      ⟨le_of_not_ge hx4, hx2pi⟩ ⟨le_of_not_ge hy4', hy2pi'⟩ hxy
  · rw [← hmid2pi]
    exact monotoneOn_fourierProfileMidSlope
      ⟨le_of_not_ge hx4, hx2pi⟩ ⟨four_lt_two_mul_pi.le, le_rfl⟩ hx2pi
  · linarith
  · linarith
  · exact le_rfl

/-- Every subgradient value of `fourierProfileQ` on `[0, ∞)` is nonpositive. -/
theorem fourierProfileSubgrad_nonpos {z : ℝ} (hz : 0 ≤ z) :
    fourierProfileSubgrad z ≤ 0 := by
  have htop : fourierProfileSubgrad (max z (2 * Real.pi + 1)) = 0 := by
    have hgt2pi : 2 * Real.pi < max z (2 * Real.pi + 1) :=
      lt_of_lt_of_le (by linarith) (le_max_right z _)
    have hgt4 : 4 < max z (2 * Real.pi + 1) := four_lt_two_mul_pi.trans hgt2pi
    simp [fourierProfileSubgrad, not_le.mpr hgt4, not_le.mpr hgt2pi]
  rw [← htop]
  exact monotoneOn_fourierProfileSubgrad hz (hz.trans (le_max_left _ _)) (le_max_left _ _)

private theorem monotoneOn_Icc_trans {f : ℝ → ℝ} {a b c : ℝ}
    (hab : MonotoneOn f (Set.Icc a b)) (hbc : MonotoneOn f (Set.Icc b c)) :
    MonotoneOn f (Set.Icc a c) := by
  intro u hu v hv huv
  rcases le_total v b with hvb | hbv
  · exact hab ⟨hu.1, huv.trans hvb⟩ ⟨hu.1.trans huv, hvb⟩ huv
  · rcases le_total b u with hbu | hub
    · exact hbc ⟨hbu, hv.2.trans' huv⟩ ⟨hbu.trans huv, hv.2⟩ huv
    · exact (hab ⟨hu.1, hub⟩ ⟨hu.1.trans hub, le_rfl⟩ hub).trans
        (hbc ⟨le_rfl, hbv.trans hv.2⟩ ⟨hbv, hv.2⟩ hbv)

private theorem monotoneOn_Icc_Ici {f : ℝ → ℝ} {a b : ℝ}
    (hab : MonotoneOn f (Set.Icc a b)) (hb : MonotoneOn f (Set.Ici b)) :
    MonotoneOn f (Set.Ici a) := by
  intro u hu v hv huv
  rcases le_total v b with hvb | hbv
  · exact hab ⟨hu, huv.trans hvb⟩ ⟨hv, hvb⟩ huv
  · rcases le_total b u with hbu | hub
    · exact hb hbu hbv huv
    · exact (hab ⟨hu, hub⟩ ⟨hu.trans hub, le_rfl⟩ hub).trans (hb le_rfl hbv hbv)

private theorem antitoneOn_Icc_trans {f : ℝ → ℝ} {a b c : ℝ}
    (hab : AntitoneOn f (Set.Icc a b)) (hbc : AntitoneOn f (Set.Icc b c)) :
    AntitoneOn f (Set.Icc a c) :=
  fun _ hu _ hv huv =>
    monotoneOn_Icc_trans (f := fun t => -f t)
      (fun _ hx _ hy h => neg_le_neg (hab hx hy h))
      (fun _ hx _ hy h => neg_le_neg (hbc hx hy h)) hu hv huv |> neg_le_neg_iff.mp

/-- **Global subgradient inequality for `fourierProfileQ` on `[0, ∞)`:**
for all `0 ≤ x` and `0 ≤ y`,
`fourierProfileQ x + fourierProfileSubgrad x * (y - x) ≤ fourierProfileQ y`. -/
theorem fourierProfileQ_ge_subgrad {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    fourierProfileQ x + fourierProfileSubgrad x * (y - x) ≤ fourierProfileQ y := by
  set s : ℝ := fourierProfileSubgrad x
  let Φ : ℝ → ℝ := fun t => fourierProfileQ t - s * t
  have hΦ_cont : Continuous Φ := continuous_fourierProfileQ.sub (continuous_const.mul continuous_id)
  -- Helper: deriv of Φ on each open piece equals fourierProfileSubgrad t - s
  have hderiv_seg1 : ∀ t ∈ Set.Ioo (0 : ℝ) 4,
      HasDerivAt Φ (fourierProfileSubgrad t - s) t := by
    intro t ht
    have heq : Φ =ᶠ[nhds t] fun u => (1 / 2 - fourierProfileKappa * u) - s * u := by
      filter_upwards [Iio_mem_nhds ht.2] with u hu
      dsimp [Φ]
      rw [fourierProfileQ_of_le_four (le_of_lt hu)]
    have hd : HasDerivAt (fun u : ℝ => (1 / 2 - fourierProfileKappa * u) - s * u)
        (-fourierProfileKappa - s) t := by
      have h1 : HasDerivAt (fun u : ℝ => 1 / 2 - fourierProfileKappa * u) (-fourierProfileKappa) t := by
        convert ((hasDerivAt_id' t).const_mul fourierProfileKappa).const_sub (1 / 2 : ℝ) using 1
        ring
      have h2 : HasDerivAt (fun u : ℝ => s * u) s t := by
        simpa using (hasDerivAt_id' t).const_mul s
      exact h1.sub h2
    have hsub : fourierProfileSubgrad t = -fourierProfileKappa := by
      simp [fourierProfileSubgrad, ht.2.le]
    rw [hsub]
    exact hd.congr_of_eventuallyEq heq
  have hderiv_seg2 : ∀ t ∈ Set.Ioo (4 : ℝ) (2 * Real.pi),
      HasDerivAt Φ (fourierProfileSubgrad t - s) t := by
    intro t ht
    have heq : Φ =ᶠ[nhds t] fun u => fourierProfileA0 * (1 - Real.cos u) / u ^ 2 - s * u := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
      dsimp [Φ]
      rw [fourierProfileQ_eq_mid_on_Icc ⟨hu.1.le, hu.2.le⟩]
    have ht_ne : t ≠ 0 := (lt_trans (by norm_num : (0 : ℝ) < 4) ht.1).ne'
    have hd1 := hasDerivAt_fourierProfileMid ht_ne
    have hd2 : HasDerivAt (fun u : ℝ => s * u) s t := by
      simpa using (hasDerivAt_id' t).const_mul s
    have hsub : fourierProfileSubgrad t = fourierProfileMidSlope t := by
      simp [fourierProfileSubgrad, fourierProfileMidSlope, not_le.mpr ht.1, ht.2.le]
    rw [hsub]
    exact (hd1.sub hd2).congr_of_eventuallyEq heq
  have hderiv_seg3 : ∀ t ∈ Set.Ioi (2 * Real.pi),
      HasDerivAt Φ (fourierProfileSubgrad t - s) t := by
    intro t ht
    have heq : Φ =ᶠ[nhds t] fun u => 0 - s * u := by
      filter_upwards [Ioi_mem_nhds ht] with u hu
      dsimp [Φ]
      rw [fourierProfileQ_of_two_pi_le (le_of_lt hu)]
    have hd : HasDerivAt (fun u : ℝ => 0 - s * u) (0 - s) t := by
      have h2 : HasDerivAt (fun u : ℝ => s * u) s t := by
        simpa using (hasDerivAt_id' t).const_mul s
      exact (hasDerivAt_const t (0 : ℝ)).sub h2
    have hsub : fourierProfileSubgrad t = 0 := by
      simp [fourierProfileSubgrad, not_le.mpr (four_lt_two_mul_pi.trans ht), not_le.mpr ht]
    rw [hsub]
    exact hd.congr_of_eventuallyEq heq
  rcases le_total x y with hxy | hyx
  · -- Case x ≤ y: Φ is MonotoneOn [max x 0, ∞) = [x, ∞)
    let a1 := max x 0
    let a2 := max x 4
    let a3 := max x (2 * Real.pi)
    have hseg1_mem : ∀ {t : ℝ}, t ∈ Set.Ioo a1 a2 → t ∈ Set.Ioo (0 : ℝ) 4 := by
      intro t ht
      have h1 : x < t ∧ 0 < t := max_lt_iff.mp ht.1
      have h2 : t < max x 4 := ht.2
      rcases le_or_gt x 4 with hx4 | hx4
      · rw [max_eq_right hx4] at h2
        exact ⟨h1.2, h2⟩
      · rw [max_eq_left hx4.le] at h2
        exact absurd (h1.1.trans h2) (lt_irrefl x)
    have hseg2_mem : ∀ {t : ℝ}, t ∈ Set.Ioo a2 a3 → t ∈ Set.Ioo (4 : ℝ) (2 * Real.pi) := by
      intro t ht
      have h1 : x < t ∧ 4 < t := max_lt_iff.mp ht.1
      have h2 : t < max x (2 * Real.pi) := ht.2
      rcases le_or_gt x (2 * Real.pi) with hx2 | hx2
      · rw [max_eq_right hx2] at h2
        exact ⟨h1.2, h2⟩
      · rw [max_eq_left hx2.le] at h2
        exact absurd (h1.1.trans h2) (lt_irrefl x)
    have hm1 : MonotoneOn Φ (Set.Icc a1 a2) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a1 a2) hΦ_cont.continuousOn
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht
        exact (hderiv_seg1 t (hseg1_mem ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht_ioo := hseg1_mem ht
        rw [(hderiv_seg1 t ht_ioo).deriv]
        have hxt : x ≤ t := (le_max_left x 0).trans ht.1.le
        exact sub_nonneg.mpr (monotoneOn_fourierProfileSubgrad hx ht_ioo.1.le hxt)
    have hm2 : MonotoneOn Φ (Set.Icc a2 a3) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc a2 a3) hΦ_cont.continuousOn
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht
        exact (hderiv_seg2 t (hseg2_mem ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht_ioo := hseg2_mem ht
        rw [(hderiv_seg2 t ht_ioo).deriv]
        have hxt : x ≤ t := (le_max_left x 4).trans ht.1.le
        exact sub_nonneg.mpr (monotoneOn_fourierProfileSubgrad hx (hx.trans hxt) hxt)
    have hm3 : MonotoneOn Φ (Set.Ici a3) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici a3) hΦ_cont.continuousOn
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Ici] at ht
        have ht_ioi : t ∈ Set.Ioi (2 * Real.pi) := lt_of_le_of_lt (le_max_right x _) ht
        exact (hderiv_seg3 t ht_ioi).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have ht_ioi : t ∈ Set.Ioi (2 * Real.pi) := lt_of_le_of_lt (le_max_right x _) ht
        rw [(hderiv_seg3 t ht_ioi).deriv]
        have hxt : x ≤ t := (le_max_left x _).trans ht.le
        exact sub_nonneg.mpr (monotoneOn_fourierProfileSubgrad hx (hx.trans hxt) hxt)
    have hm_all : MonotoneOn Φ (Set.Ici a1) :=
      monotoneOn_Icc_Ici (monotoneOn_Icc_trans hm1 hm2) hm3
    have ha1 : a1 = x := max_eq_left hx
    rw [ha1] at hm_all
    have hle := hm_all le_rfl hxy hxy
    dsimp [Φ] at hle
    linarith
  · -- Case y ≤ x: Φ is AntitoneOn [0, x]
    let b1 := min x 4
    let b2 := min x (2 * Real.pi)
    have hb2_mem : ∀ {t : ℝ}, t ∈ Set.Ioo b1 b2 → t ∈ Set.Ioo (4 : ℝ) (2 * Real.pi) := by
      intro t ht
      have h1 : min x 4 < t := ht.1
      have h2 : t < x ∧ t < 2 * Real.pi := lt_min_iff.mp ht.2
      rcases le_or_gt x 4 with hx4 | hx4
      · rw [min_eq_left hx4] at h1
        exact absurd (h2.1.trans h1) (lt_irrefl t)
      · rw [min_eq_right hx4.le] at h1
        exact ⟨h1, h2.2⟩
    have hb3_mem : ∀ {t : ℝ}, t ∈ Set.Ioo b2 x → t ∈ Set.Ioi (2 * Real.pi) := by
      intro t ht
      have h1 : min x (2 * Real.pi) < t := ht.1
      rcases le_or_gt x (2 * Real.pi) with hx2 | hx2
      · rw [min_eq_left hx2] at h1
        exact absurd (ht.2.trans h1) (lt_irrefl t)
      · rw [min_eq_right hx2.le] at h1
        exact h1
    have ha1 : AntitoneOn Φ (Set.Icc 0 b1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b1) hΦ_cont.continuousOn
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht
        have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 4 := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right x 4)⟩
        exact (hderiv_seg1 t ht_ioo).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht_ioo : t ∈ Set.Ioo (0 : ℝ) 4 := ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_right x 4)⟩
        rw [(hderiv_seg1 t ht_ioo).deriv]
        have htx : t ≤ x := ht.2.le.trans (min_le_left x 4)
        exact sub_nonpos.mpr (monotoneOn_fourierProfileSubgrad ht.1.le hx htx)
    have ha2 : AntitoneOn Φ (Set.Icc b1 b2) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc b1 b2) hΦ_cont.continuousOn
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht
        exact (hderiv_seg2 t (hb2_mem ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht_ioo := hb2_mem ht
        rw [(hderiv_seg2 t ht_ioo).deriv]
        have htx : t ≤ x := ht.2.le.trans (min_le_left x _)
        have ht0 : 0 ≤ t := le_trans (by norm_num) ht_ioo.1.le
        exact sub_nonpos.mpr (monotoneOn_fourierProfileSubgrad ht0 hx htx)
    have ha3 : AntitoneOn Φ (Set.Icc b2 x) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc b2 x) hΦ_cont.continuousOn
        (fun t ht => ?_) fun t ht => ?_
      · rw [interior_Icc] at ht
        exact (hderiv_seg3 t (hb3_mem ht)).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at ht
        have ht_ioi := hb3_mem ht
        rw [(hderiv_seg3 t ht_ioi).deriv]
        have ht0 : 0 ≤ t := le_trans (by positivity) ht_ioi.le
        exact sub_nonpos.mpr (monotoneOn_fourierProfileSubgrad ht0 hx ht.2.le)
    have ha_all : AntitoneOn Φ (Set.Icc 0 x) :=
      antitoneOn_Icc_trans (antitoneOn_Icc_trans ha1 ha2) ha3
    have hle := ha_all ⟨hy, hyx⟩ ⟨hx, le_rfl⟩ hyx
    dsimp [Φ] at hle
    linarith

/-- **Convexity of `fourierProfileQ` on `[0, ∞)` (`sections/fourier.tex`, line 1895).** -/
theorem convexOn_fourierProfileQ : ConvexOn ℝ (Set.Ici 0) fourierProfileQ := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
  set z : ℝ := a * x + b * y
  have hz : 0 ≤ z := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have h1 := fourierProfileQ_ge_subgrad hz hx
  have h2 := fourierProfileQ_ge_subgrad hz hy
  have hm1 := mul_le_mul_of_nonneg_left h1 ha
  have hm2 := mul_le_mul_of_nonneg_left h2 hb
  have hcomb :
      a * (fourierProfileQ z + fourierProfileSubgrad z * (x - z)) +
          b * (fourierProfileQ z + fourierProfileSubgrad z * (y - z)) =
        fourierProfileQ z := by
    have hlin : a * (x - z) + b * (y - z) = 0 := by
      dsimp [z]
      linear_combination (-(x * a + y * b)) * hab
    linear_combination fourierProfileQ z * hab + fourierProfileSubgrad z * hlin
  simp only [smul_eq_mul]
  linarith

/-- **Antitonicity (nonincreasing property) of `fourierProfileQ` on `[0, ∞)`
(`sections/fourier.tex`, line 1895).** -/
theorem antitoneOn_fourierProfileQ : AntitoneOn fourierProfileQ (Set.Ici 0) := by
  intro x hx y hy hxy
  have hsub := fourierProfileQ_ge_subgrad hy hx
  have hsl : fourierProfileSubgrad y ≤ 0 := fourierProfileSubgrad_nonpos hy
  have hprod : 0 ≤ fourierProfileSubgrad y * (x - y) :=
    mul_nonneg_of_nonpos_of_nonpos hsl (sub_nonpos.mpr hxy)
  linarith

/-- Nonnegativity of `fourierProfileQ` on all of `ℝ` (in particular on `[0, ∞)`,
`sections/fourier.tex`, line 1895). -/
theorem fourierProfileQ_nonneg (z : ℝ) : 0 ≤ fourierProfileQ z := by
  rcases lt_or_ge z 0 with hz | hz
  · rw [fourierProfileQ_of_le_four (by linarith)]
    unfold fourierProfileKappa
    linarith
  · rcases le_or_gt z (2 * Real.pi) with h2 | h2
    · rw [← fourierProfileQ_two_pi]
      exact antitoneOn_fourierProfileQ hz (mul_nonneg zero_le_two Real.pi_pos.le) h2
    · rw [fourierProfileQ_of_two_pi_le h2.le]

/-- Upper bound `fourierProfileQ z ≤ 1 / 2` for all `0 ≤ z`. -/
theorem fourierProfileQ_le_half {z : ℝ} (hz : 0 ≤ z) : fourierProfileQ z ≤ 1 / 2 := by
  rw [← fourierProfileQ_zero]
  exact antitoneOn_fourierProfileQ le_rfl hz hz

/-- Nonnegative-argument cosine profile bound `Real.cos z ≤ 1 - z ^ 2 * fourierProfileQ z`
for `0 ≤ z` (`sections/fourier.tex`, line 1895). -/
theorem cos_le_one_sub_sq_mul_fourierProfileQ_of_nonneg {z : ℝ} (hz : 0 ≤ z) :
    Real.cos z ≤ 1 - z ^ 2 * fourierProfileQ z := by
  rcases le_or_gt z 4 with h4 | h4
  · rw [fourierProfileQ_of_le_four h4]
    have h := cos_le_one_sub_sq_div_two_add_fourierProfileKappa_cube hz
    linarith [show 1 - z ^ 2 * (1 / 2 - fourierProfileKappa * z) =
      1 - z ^ 2 / 2 + fourierProfileKappa * z ^ 3 by ring]
  · rcases le_or_gt z (2 * Real.pi) with h2pi | h2pi
    · rw [fourierProfileQ_eq_mid_on_Icc ⟨h4.le, h2pi⟩]
      have hz2 : z ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith : z ≠ 0)
      have hcancel : z ^ 2 * (fourierProfileA0 * (1 - Real.cos z) / z ^ 2) =
          fourierProfileA0 * (1 - Real.cos z) := by
        field_simp [hz2]
      rw [hcancel]
      have h1cos : 0 ≤ 1 - Real.cos z := sub_nonneg.mpr (Real.cos_le_one z)
      have hle : fourierProfileA0 * (1 - Real.cos z) ≤ 1 * (1 - Real.cos z) :=
        mul_le_mul_of_nonneg_right fourierProfileA0_le_one h1cos
      linarith
    · rw [fourierProfileQ_of_two_pi_le h2pi.le]
      linarith [Real.cos_le_one z]

/-- **Global cosine profile inequality (`sections/fourier.tex`, line 1895):**
`Real.cos z ≤ 1 - z ^ 2 * fourierProfileQ |z|` for every `z : ℝ`. -/
theorem cos_le_one_sub_sq_mul_fourierProfileQ (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 * fourierProfileQ |z| := by
  have h := cos_le_one_sub_sq_mul_fourierProfileQ_of_nonneg (abs_nonneg z)
  rwa [Real.cos_abs, sq_abs] at h

/-! ## 3. Weighted pair-law Jensen bound (`sections/fourier.tex`, lines 1898–1903) -/

/-- Under `StandardizedLaw P`, `p ↦ |p.1 - p.2| ^ 3` is integrable on `pairLaw P`. -/
theorem StandardizedLaw.integrable_pairLaw_abs_sub_cube_profile {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ 3) (pairLaw P) := by
  unfold pairLaw
  have habs : Integrable (fun x : ℝ => |x|) (P : Measure ℝ) :=
    hP.integrable_id.norm
  have h1 : Integrable (fun p : ℝ × ℝ => |p.1| ^ 3 * (1 : ℝ))
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    hP.integrable_abs_cube.mul_prod (integrable_const 1)
  have h2 : Integrable (fun p : ℝ × ℝ => (3 * p.1 ^ 2) * |p.2|)
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_sq.const_mul 3).mul_prod habs
  have h3 : Integrable (fun p : ℝ × ℝ => (3 * |p.1|) * p.2 ^ 2)
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (habs.const_mul 3).mul_prod hP.integrable_sq
  have h4 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * |p.2| ^ 3)
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (integrable_const 1).mul_prod hP.integrable_abs_cube
  refine (((h1.add h2).add h3).add h4).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  have htri : |p.1 - p.2| ≤ |p.1| + |p.2| := by
    simpa [sub_eq_add_neg] using abs_add_le p.1 (-p.2)
  have hpow : |p.1 - p.2| ^ 3 ≤ (|p.1| + |p.2|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) htri 3
  have hexp : (|p.1| + |p.2|) ^ 3 =
      |p.1| ^ 3 * 1 + (3 * p.1 ^ 2) * |p.2| + (3 * |p.1|) * p.2 ^ 2 + 1 * |p.2| ^ 3 := by
    have hs1 : |p.1| ^ 2 = p.1 ^ 2 := sq_abs p.1
    have hs2 : |p.2| ^ 2 = p.2 ^ 2 := sq_abs p.2
    linear_combination 3 * |p.2| * hs1 + 3 * |p.1| * hs2
  dsimp only [Pi.add_apply]
  linarith

/-- Structural identity `thirdAbsoluteMoment P + surrogateEta P = (∫ |p.1 - p.2|^3 ∂pairLaw P) / 2`
(`sections/fourier.tex`, lines 1804, 1899). -/
theorem thirdAbsoluteMoment_add_surrogateEta_eq (P : ProbabilityMeasure ℝ) :
    thirdAbsoluteMoment P + surrogateEta P =
      (∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂pairLaw P) / 2 := by
  unfold surrogateEta
  ring

/-- Nonnegativity of the first absolute moment `ρ + η = (1 / 2) 𝔼[|X - X'|^3]` of the
size-biased pair law `(1 / 2) (X - X')^2 d(P ⊗ P)`. -/
theorem thirdAbsoluteMoment_add_surrogateEta_nonneg (P : ProbabilityMeasure ℝ) :
    0 ≤ thirdAbsoluteMoment P + surrogateEta P := by
  rw [thirdAbsoluteMoment_add_surrogateEta_eq]
  exact div_nonneg (integral_nonneg fun p => pow_nonneg (abs_nonneg _) 3) (by norm_num)

/-- **Weighted pair-law Jensen modulus bound (`j:fourier:profile`, `sections/fourier.tex`,
line 1902):**
for every `StandardizedLaw P` and every `u : ℝ`,
`‖marginalCharFun P u‖ ^ 2 ≤ 1 - 2 * u ^ 2 * fourierProfileQ (|u| * (thirdAbsoluteMoment P + surrogateEta P))`. -/
theorem StandardizedLaw.norm_marginalCharFun_sq_le_fourierProfileQ
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) (u : ℝ) :
    ‖marginalCharFun P u‖ ^ 2 ≤
      1 - 2 * u ^ 2 * fourierProfileQ (|u| * (thirdAbsoluteMoment P + surrogateEta P)) := by
  rw [norm_marginalCharFun_sq_eq_integral_cos]
  set m1 : ℝ := thirdAbsoluteMoment P + surrogateEta P
  have hm1_nn : 0 ≤ m1 := thirdAbsoluteMoment_add_surrogateEta_nonneg P
  set x0 : ℝ := |u| * m1
  have hx0_nn : 0 ≤ x0 := mul_nonneg (abs_nonneg u) hm1_nn
  set s0 : ℝ := fourierProfileSubgrad x0
  set q0 : ℝ := fourierProfileQ x0
  have hi_cos : Integrable (fun p : ℝ × ℝ => Real.cos (u * (p.1 - p.2))) (pairLaw P) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hi_0 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (pairLaw P) := integrable_const 1
  have hi_2 : Integrable
      (fun p : ℝ × ℝ => (-u ^ 2 * (q0 - s0 * x0)) * (p.1 - p.2) ^ 2) (pairLaw P) :=
    hP.integrable_pairLaw_sub_sq.const_mul _
  have hi_3 : Integrable
      (fun p : ℝ × ℝ => (-u ^ 2 * |u| * s0) * |p.1 - p.2| ^ 3) (pairLaw P) :=
    hP.integrable_pairLaw_abs_sub_cube_profile.const_mul _
  have hi_maj : Integrable
      (fun p : ℝ × ℝ =>
        1 + (-u ^ 2 * (q0 - s0 * x0)) * (p.1 - p.2) ^ 2 +
          (-u ^ 2 * |u| * s0) * |p.1 - p.2| ^ 3) (pairLaw P) :=
    (hi_0.fun_add hi_2).fun_add hi_3
  have hmono :
      (∫ p : ℝ × ℝ, Real.cos (u * (p.1 - p.2)) ∂pairLaw P) ≤
        ∫ p : ℝ × ℝ,
          (1 + (-u ^ 2 * (q0 - s0 * x0)) * (p.1 - p.2) ^ 2 +
            (-u ^ 2 * |u| * s0) * |p.1 - p.2| ^ 3) ∂pairLaw P := by
    refine integral_mono hi_cos hi_maj fun p => ?_
    have hc := cos_le_one_sub_sq_mul_fourierProfileQ (u * (p.1 - p.2))
    rw [abs_mul] at hc
    have hsub := fourierProfileQ_ge_subgrad hx0_nn (mul_nonneg (abs_nonneg u) (abs_nonneg (p.1 - p.2)))
    have hmul := mul_le_mul_of_nonneg_left hsub (sq_nonneg (u * (p.1 - p.2)))
    have hcube : (p.1 - p.2) ^ 2 * |p.1 - p.2| = |p.1 - p.2| ^ 3 := by
      rw [← sq_abs (p.1 - p.2)]
      ring
    have halg :
        1 - (u * (p.1 - p.2)) ^ 2 * (q0 + s0 * (|u| * |p.1 - p.2| - x0)) =
          1 + (-u ^ 2 * (q0 - s0 * x0)) * (p.1 - p.2) ^ 2 +
            (-u ^ 2 * |u| * s0) * |p.1 - p.2| ^ 3 := by
      linear_combination (-u ^ 2 * |u| * s0) * hcube
    linarith
  have hval :
      (∫ p : ℝ × ℝ,
          (1 + (-u ^ 2 * (q0 - s0 * x0)) * (p.1 - p.2) ^ 2 +
            (-u ^ 2 * |u| * s0) * |p.1 - p.2| ^ 3) ∂pairLaw P) =
        1 - 2 * u ^ 2 * q0 := by
    rw [integral_add (hi_0.fun_add hi_2) hi_3,
      integral_add hi_0 hi_2,
      integral_const_mul, integral_const_mul,
      hP.integral_pairLaw_sub_sq]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have hm1_int : (∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂pairLaw P) = 2 * m1 := by
      dsimp [m1]
      rw [thirdAbsoluteMoment_add_surrogateEta_eq]
      ring
    rw [hm1_int]
    dsimp [x0]
    ring
  linarith

/-- Nonnegative-frequency specialization (`0 ≤ u`) of `norm_marginalCharFun_sq_le_fourierProfileQ`. -/
theorem StandardizedLaw.norm_marginalCharFun_sq_le_fourierProfileQ_of_nonneg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {u : ℝ} (hu : 0 ≤ u) :
    ‖marginalCharFun P u‖ ^ 2 ≤
      1 - 2 * u ^ 2 * fourierProfileQ (u * (thirdAbsoluteMoment P + surrogateEta P)) := by
  simpa [abs_of_nonneg hu] using hP.norm_marginalCharFun_sq_le_fourierProfileQ u

/-- Monotone ceiling form `‖f(u)‖^2 ≤ 1 - 2 u^2 q(D |u|)` whenever
`thirdAbsoluteMoment P + surrogateEta P ≤ D` (`sections/fourier.tex`, line 1902). -/
theorem StandardizedLaw.norm_marginalCharFun_sq_le_fourierProfileQ_of_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {D : ℝ}
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D) (u : ℝ) :
    ‖marginalCharFun P u‖ ^ 2 ≤ 1 - 2 * u ^ 2 * fourierProfileQ (D * |u|) := by
  have hbase := hP.norm_marginalCharFun_sq_le_fourierProfileQ u
  have hm1_nn : 0 ≤ thirdAbsoluteMoment P + surrogateEta P :=
    thirdAbsoluteMoment_add_surrogateEta_nonneg P
  have hD_nn : 0 ≤ D := hm1_nn.trans hD
  have harg_le : |u| * (thirdAbsoluteMoment P + surrogateEta P) ≤ D * |u| := by
    rw [mul_comm D |u|]
    exact mul_le_mul_of_nonneg_left hD (abs_nonneg u)
  have hq_le :
      fourierProfileQ (D * |u|) ≤
        fourierProfileQ (|u| * (thirdAbsoluteMoment P + surrogateEta P)) :=
    antitoneOn_fourierProfileQ
      (mul_nonneg (abs_nonneg u) hm1_nn)
      (mul_nonneg hD_nn (abs_nonneg u))
      harg_le
  have hu2 : 0 ≤ 2 * u ^ 2 := by positivity
  linarith [mul_le_mul_of_nonneg_left hq_le hu2]

/-- Modulus form `‖f(u)‖ ≤ √(1 - 2 u^2 q(D |u|))` under `thirdAbsoluteMoment P + surrogateEta P ≤ D`. -/
theorem StandardizedLaw.norm_marginalCharFun_le_sqrt_fourierProfileQ_of_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {D : ℝ}
    (hD : thirdAbsoluteMoment P + surrogateEta P ≤ D) (u : ℝ) :
    ‖marginalCharFun P u‖ ≤ Real.sqrt (1 - 2 * u ^ 2 * fourierProfileQ (D * |u|)) := by
  rw [← Real.sqrt_sq (norm_nonneg (marginalCharFun P u))]
  exact Real.sqrt_le_sqrt (hP.norm_marginalCharFun_sq_le_fourierProfileQ_of_le hD u)

/-! ## 4. Compensated high-frequency envelopes (`j:fourier:compensated`, lines 1841–1874) -/

/-- Monotonicity of the radial `M_4` kernel `x ↦ (x + 1)^2 / (x + 1 / 2)` on `[0, ∞)`
(`sections/fourier.tex`, line 1844). -/
theorem monotoneOn_compensatedRadialKernel4 :
    MonotoneOn (fun x : ℝ => (x + 1) ^ 2 / (x + 1 / 2)) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx_den : 0 < x + 1 / 2 := by linarith [show (0 : ℝ) ≤ x from hx]
  have hy_den : 0 < y + 1 / 2 := by linarith [show (0 : ℝ) ≤ y from hy]
  rw [div_le_div_iff₀ hx_den hy_den]
  have hid :
      (y + 1) ^ 2 * (x + 1 / 2) - (x + 1) ^ 2 * (y + 1 / 2) =
        (y - x) * ((x + 1 / 2) * (y + 1 / 2) - 1 / 4) := by
    ring
  have hprod : (1 / 4 : ℝ) ≤ (x + 1 / 2) * (y + 1 / 2) := by
    nlinarith [show (0 : ℝ) ≤ x from hx, show (0 : ℝ) ≤ y from hy]
  have hnn : 0 ≤ (y - x) * ((x + 1 / 2) * (y + 1 / 2) - 1 / 4) :=
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hprod)
  linarith

/-- Monotonicity of the radial `M_5` kernel `x ↦ (x^3 + 2 x^2 + 3 x + 3 / 2) / (x + 1 / 2)`
on `[0, ∞)` (`sections/fourier.tex`, line 1844). -/
theorem monotoneOn_compensatedRadialKernel5 :
    MonotoneOn (fun x : ℝ => (x ^ 3 + 2 * x ^ 2 + 3 * x + 3 / 2) / (x + 1 / 2)) (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hx_den : 0 < x + 1 / 2 := by linarith
  have hy_den : 0 < y + 1 / 2 := by linarith
  rw [div_le_div_iff₀ hx_den hy_den]
  have hid :
      (y ^ 3 + 2 * y ^ 2 + 3 * y + 3 / 2) * (x + 1 / 2) -
          (x ^ 3 + 2 * x ^ 2 + 3 * x + 3 / 2) * (y + 1 / 2) =
        (y - x) * ((x + y + 3 / 2) * ((x + 1 / 2) * (y + 1 / 2)) - 3 / 8) := by
    ring
  have hprod : (1 / 4 : ℝ) ≤ (x + 1 / 2) * (y + 1 / 2) := by nlinarith
  have hcore : (3 / 8 : ℝ) ≤ (x + y + 3 / 2) * ((x + 1 / 2) * (y + 1 / 2)) := by
    nlinarith
  have hnn : 0 ≤ (y - x) * ((x + y + 3 / 2) * ((x + 1 / 2) * (y + 1 / 2)) - 3 / 8) :=
    mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hcore)
  linarith

private theorem nonneg_of_ae_abs_le_prob {P : ProbabilityMeasure ℝ} {R : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) : 0 ≤ R := by
  obtain ⟨x, hx⟩ := hsupp.exists
  exact (abs_nonneg x).trans hx

/-- **Radial fourth-moment ceiling (`j:fourier:compensated`, `sections/fourier.tex`, line 1846):**
under `|X| ≤ R` a.e. and `thirdAbsoluteMoment P ≤ r`,
`fourthMoment P ≤ compensatedRadialM4 R r`. -/
theorem StandardizedLaw.fourthMoment_le_compensatedRadialM4
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R r : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hr : thirdAbsoluteMoment P ≤ r) :
    fourthMoment P ≤ compensatedRadialM4 R r := by
  have hR0 : 0 ≤ R := nonneg_of_ae_abs_le_prob hsupp
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_ae_abs_le hsupp
  unfold compensatedRadialM4
  refine le_min ?_ ?_
  · -- First branch: fourthMoment P ≤ R * r
    have hle1 : fourthMoment P ≤ R * thirdAbsoluteMoment P := by
      unfold fourthMoment thirdAbsoluteMoment
      rw [← integral_const_mul]
      refine integral_mono_ae h4 (hP.integrable_abs_cube.const_mul R) ?_
      filter_upwards [hsupp] with x hx
      have hx4 : x ^ 4 = |x| * |x| ^ 3 := by
        have hs : |x| ^ 2 = x ^ 2 := sq_abs x
        calc
          x ^ 4 = (x ^ 2) ^ 2 := by ring
          _ = (|x| ^ 2) ^ 2 := by rw [hs]
          _ = |x| * |x| ^ 3 := by ring
      rw [hx4]
      exact mul_le_mul_of_nonneg_right hx (pow_nonneg (abs_nonneg x) 3)
    exact hle1.trans (mul_le_mul_of_nonneg_left hr hR0)
  · -- Second branch: radial pricing identity + monotone kernel on [0, R]
    have hrad := hP.fourthMoment_sub_one_eq_radial_integral h4
    set C : ℝ := (R + 1) ^ 2 / (R + 1 / 2)
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hint_lhs :
        Integrable (fun x : ℝ => ((|x| + 1) ^ 2 / (|x| + 1 / 2)) * radialPricingDensity x)
          (P : Measure ℝ) := by
      have hcont4 : Continuous
          (fun x : ℝ => ((|x| + 1) ^ 2 / (|x| + 1 / 2)) * radialPricingDensity x) :=
        (Continuous.div (by fun_prop) (by fun_prop) fun x => (abs_add_half_pos x).ne').mul
          (by unfold radialPricingDensity; fun_prop)
      refine (hP.integrable_radialPricingDensity.const_mul C).mono' hcont4.aestronglyMeasurable ?_
      filter_upwards [hsupp] with x hx
      have hk := monotoneOn_compensatedRadialKernel4 (abs_nonneg x) hR0 hx
      have hnn1 : 0 ≤ (|x| + 1) ^ 2 / (|x| + 1 / 2) :=
        div_nonneg (sq_nonneg _) (abs_add_half_pos x).le
      have hnn2 : 0 ≤ radialPricingDensity x := radialPricingDensity_nonneg x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
      exact mul_le_mul_of_nonneg_right hk hnn2
    have hle_int :
        fourthMoment P - 1 ≤ C * (thirdAbsoluteMoment P - 1) := by
      rw [hrad, ← hP.integral_radialPricingDensity, ← integral_const_mul]
      refine integral_mono_ae hint_lhs (hP.integrable_radialPricingDensity.const_mul C) ?_
      filter_upwards [hsupp] with x hx
      exact mul_le_mul_of_nonneg_right
        (monotoneOn_compensatedRadialKernel4 (abs_nonneg x) hR0 hx)
        (radialPricingDensity_nonneg x)
    have hmono_r : C * (thirdAbsoluteMoment P - 1) ≤ C * (r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hC_nn
    linarith

/-- **Radial fifth-moment ceiling (`j:fourier:compensated`, `sections/fourier.tex`, line 1847):**
under `|X| ≤ R` a.e. and `thirdAbsoluteMoment P ≤ r`,
`fifthAbsoluteMoment P ≤ compensatedRadialM5 R r`. -/
theorem StandardizedLaw.fifthAbsoluteMoment_le_compensatedRadialM5
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {R r : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hr : thirdAbsoluteMoment P ≤ r) :
    fifthAbsoluteMoment P ≤ compensatedRadialM5 R r := by
  have hR0 : 0 ≤ R := nonneg_of_ae_abs_le_prob hsupp
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_ae_abs_le hsupp
  have h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ) := integrable_abs_pow_of_ae_abs_le hsupp 5
  unfold compensatedRadialM5
  refine le_min ?_ ?_
  · -- First branch: fifthAbsoluteMoment P ≤ R * fourthMoment P ≤ R * compensatedRadialM4 R r
    have hle1 : fifthAbsoluteMoment P ≤ R * fourthMoment P := by
      unfold fifthAbsoluteMoment fourthMoment
      rw [← integral_const_mul]
      refine integral_mono_ae h5 (h4.const_mul R) ?_
      filter_upwards [hsupp] with x hx
      have hx5 : |x| ^ 5 = |x| * x ^ 4 := by
        have hs : |x| ^ 2 = x ^ 2 := sq_abs x
        calc
          |x| ^ 5 = |x| * (|x| ^ 2) ^ 2 := by ring
          _ = |x| * (x ^ 2) ^ 2 := by rw [hs]
          _ = |x| * x ^ 4 := by ring
      rw [hx5]
      exact mul_le_mul_of_nonneg_right hx (by positivity)
    exact hle1.trans
      (mul_le_mul_of_nonneg_left (hP.fourthMoment_le_compensatedRadialM4 hsupp hr) hR0)
  · -- Second branch: radial pricing identity + monotone kernel on [0, R]
    have hrad := hP.fifthAbsoluteMoment_sub_one_eq_radial_integral h5
    set C : ℝ := (R ^ 3 + 2 * R ^ 2 + 3 * R + 3 / 2) / (R + 1 / 2)
    have hC_nn : 0 ≤ C := by dsimp [C]; positivity
    have hint_lhs :
        Integrable
          (fun x : ℝ =>
            ((|x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2) / (|x| + 1 / 2)) * radialPricingDensity x)
          (P : Measure ℝ) := by
      have hcont5 : Continuous
          (fun x : ℝ =>
            ((|x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2) / (|x| + 1 / 2)) * radialPricingDensity x) :=
        (Continuous.div (by fun_prop) (by fun_prop) fun x => (abs_add_half_pos x).ne').mul
          (by unfold radialPricingDensity; fun_prop)
      refine (hP.integrable_radialPricingDensity.const_mul C).mono' hcont5.aestronglyMeasurable ?_
      filter_upwards [hsupp] with x hx
      have hk := monotoneOn_compensatedRadialKernel5 (abs_nonneg x) hR0 hx
      have hnn1 : 0 ≤ (|x| ^ 3 + 2 * |x| ^ 2 + 3 * |x| + 3 / 2) / (|x| + 1 / 2) :=
        div_nonneg (by positivity) (abs_add_half_pos x).le
      have hnn2 : 0 ≤ radialPricingDensity x := radialPricingDensity_nonneg x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn1 hnn2)]
      exact mul_le_mul_of_nonneg_right hk hnn2
    have hle_int :
        fifthAbsoluteMoment P - 1 ≤ C * (thirdAbsoluteMoment P - 1) := by
      rw [hrad, ← hP.integral_radialPricingDensity, ← integral_const_mul]
      refine integral_mono_ae hint_lhs (hP.integrable_radialPricingDensity.const_mul C) ?_
      filter_upwards [hsupp] with x hx
      exact mul_le_mul_of_nonneg_right
        (monotoneOn_compensatedRadialKernel5 (abs_nonneg x) hR0 hx)
        (radialPricingDensity_nonneg x)
    have hmono_r : C * (thirdAbsoluteMoment P - 1) ≤ C * (r - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hC_nn
    linarith

/-- **Unconditional anchor skewness bound for every `StandardizedLaw P`**
(`j:fourier:anchor` `u → 0` limit / `j:fourier:compensated`, `sections/fourier.tex`,
lines 1779, 1797, 1849):
`thirdSignedMoment P ^ 2 ≤ (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3)`. -/
theorem StandardizedLaw.thirdSignedMoment_sq_le_sub_one_mul_add_five_thirds
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    thirdSignedMoment P ^ 2 ≤
      (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) := by
  have hquad : ∀ t : ℝ,
      0 ≤ 2 * (thirdAbsoluteMoment P - 1) * t ^ 2 - 2 * thirdSignedMoment P * t +
        (thirdAbsoluteMoment P + 5 / 3) / 2 := by
    intro t
    have hdom_pt : ∀ x : ℝ,
        0 ≤ (2 * t ^ 2) * radialPricingDensity x + (-2 * t) * x ^ 3 + (2 * t) * x +
          (1 / 2 : ℝ) * |x| ^ 3 + (29 / 36 : ℝ) * x ^ 2 + (1 / 36 : ℝ) := by
      intro x
      set r : ℝ := |x|
      have hr0 : 0 ≤ r := abs_nonneg x
      have h2r1 : 0 < 2 * r + 1 := by positivity
      have hsq_nonneg :
          0 ≤ (t * (r - 1) * (2 * r + 1) - x * (r + 1)) ^ 2 / (2 * r + 1) :=
        div_nonneg (sq_nonneg _) h2r1.le
      have hc11 :
          x ^ 2 * (r + 1) ^ 2 / (2 * r + 1) ≤ (1 / 2 : ℝ) * r ^ 3 + (29 / 36 : ℝ) * x ^ 2 + 1 / 36 := by
        rw [div_le_iff₀ h2r1]
        have hrsq : r ^ 2 = x ^ 2 := sq_abs x
        have hid :
            ((1 / 2 : ℝ) * r ^ 3 + (29 / 36 : ℝ) * r ^ 2 + 1 / 36) * (2 * r + 1) -
                r ^ 2 * (r + 1) ^ 2 =
              (r - 1) ^ 2 * (4 * r + 1) / 36 := by
          ring
        have hnn : 0 ≤ (r - 1) ^ 2 * (4 * r + 1) / 36 := by positivity
        rw [← hrsq]
        linarith
      have hexp :
          (t * (r - 1) * (2 * r + 1) - x * (r + 1)) ^ 2 / (2 * r + 1) =
            (2 * t ^ 2) * radialPricingDensity x + (-2 * t) * x ^ 3 + (2 * t) * x +
              x ^ 2 * (r + 1) ^ 2 / (2 * r + 1) := by
        unfold radialPricingDensity
        change (t * (r - 1) * (2 * r + 1) - x * (r + 1)) ^ 2 / (2 * r + 1) =
          (2 * t ^ 2) * ((r - 1) ^ 2 * (r + 1 / 2)) + (-2 * t) * x ^ 3 + (2 * t) * x +
            x ^ 2 * (r + 1) ^ 2 / (2 * r + 1)
        have hne : 2 * r + 1 ≠ 0 := h2r1.ne'
        have hrsq : r ^ 2 = x ^ 2 := sq_abs x
        field_simp [hne]
        linear_combination (-2 * t * x * (2 * r + 1)) * hrsq
      linarith
    have hi1 : Integrable (fun x : ℝ => (2 * t ^ 2) * radialPricingDensity x) (P : Measure ℝ) :=
      hP.integrable_radialPricingDensity.const_mul _
    have hi2 : Integrable (fun x : ℝ => (-2 * t) * x ^ 3) (P : Measure ℝ) :=
      hP.integrable_cube.const_mul _
    have hi3 : Integrable (fun x : ℝ => (2 * t) * x) (P : Measure ℝ) :=
      hP.integrable_id.const_mul _
    have hi4 : Integrable (fun x : ℝ => (1 / 2 : ℝ) * |x| ^ 3) (P : Measure ℝ) :=
      hP.integrable_abs_cube.const_mul _
    have hi5 : Integrable (fun x : ℝ => (29 / 36 : ℝ) * x ^ 2) (P : Measure ℝ) :=
      hP.integrable_sq.const_mul _
    have hi6 : Integrable (fun _ : ℝ => (1 / 36 : ℝ)) (P : Measure ℝ) := integrable_const _
    have hnn_int :
        0 ≤ ∫ x : ℝ,
          ((2 * t ^ 2) * radialPricingDensity x + (-2 * t) * x ^ 3 + (2 * t) * x +
            (1 / 2 : ℝ) * |x| ^ 3 + (29 / 36 : ℝ) * x ^ 2 + (1 / 36 : ℝ)) ∂(P : Measure ℝ) :=
      integral_nonneg hdom_pt
    rw [integral_add ((((hi1.fun_add hi2).fun_add hi3).fun_add hi4).fun_add hi5) hi6,
      integral_add (((hi1.fun_add hi2).fun_add hi3).fun_add hi4) hi5,
      integral_add ((hi1.fun_add hi2).fun_add hi3) hi4,
      integral_add (hi1.fun_add hi2) hi3,
      integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      hP.integral_radialPricingDensity, hP.mean_zero, hP.second_moment_one] at hnn_int
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hnn_int
    unfold thirdSignedMoment thirdAbsoluteMoment at *
    linarith
  have hrho1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  rcases eq_or_lt_of_le hrho1 with h_eq | h_gt
  · -- Degenerate boundary ρ = 1 forces γ = 0
    have h0 : thirdSignedMoment P = 0 := by
      by_contra hne
      have hpos : 0 < thirdSignedMoment P ^ 2 := sq_pos_of_ne_zero hne
      have ht := hquad ((thirdSignedMoment P) / (thirdSignedMoment P ^ 2) * 1)
      have ht2 := hquad (thirdSignedMoment P / (thirdSignedMoment P ^ 2))
      have hsim : thirdSignedMoment P * (thirdSignedMoment P / thirdSignedMoment P ^ 2) = 1 := by
        field_simp [hpos.ne']
      rw [← h_eq] at ht2
      linarith
    rw [h0, ← h_eq]
    norm_num
  · -- Strict case ρ > 1: evaluate quadratic at t = γ / (2 * (ρ - 1))
    have hden_pos : 0 < thirdAbsoluteMoment P - 1 := sub_pos.mpr h_gt
    have hden_ne : thirdAbsoluteMoment P - 1 ≠ 0 := hden_pos.ne'
    have ht := hquad (thirdSignedMoment P / (2 * (thirdAbsoluteMoment P - 1)))
    have hmul := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2 * (thirdAbsoluteMoment P - 1))
    have hid :
        2 * (thirdAbsoluteMoment P - 1) *
            (2 * (thirdAbsoluteMoment P - 1) *
                (thirdSignedMoment P / (2 * (thirdAbsoluteMoment P - 1))) ^ 2 -
              2 * thirdSignedMoment P * (thirdSignedMoment P / (2 * (thirdAbsoluteMoment P - 1))) +
              (thirdAbsoluteMoment P + 5 / 3) / 2) =
          (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) -
            thirdSignedMoment P ^ 2 := by
      field_simp [hden_ne]
      ring
    linarith

/-- **Cell-wide squared-skewness cap (`j:fourier:compensated`, `sections/fourier.tex`,
line 1849):**
under `thirdAbsoluteMoment P ≤ r` and `thirdSignedMoment P ^ 2 + Z ^ 2 ≤ thirdAbsoluteMoment P ^ 2`,
`thirdSignedMoment P ^ 2 ≤ compensatedSkewCapG r Z`. -/
theorem StandardizedLaw.thirdSignedMoment_sq_le_compensatedSkewCapG_of_sq_add_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {r Z : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r)
    (hγZ : thirdSignedMoment P ^ 2 + Z ^ 2 ≤ thirdAbsoluteMoment P ^ 2) :
    thirdSignedMoment P ^ 2 ≤ compensatedSkewCapG r Z := by
  unfold compensatedSkewCapG
  have hrho1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  refine le_min ?_ ?_
  · have hbase := hP.thirdSignedMoment_sq_le_sub_one_mul_add_five_thirds
    have hmono :
        (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) ≤
          (r - 1) * (r + 5 / 3) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    exact hbase.trans hmono
  · have hr_sq : thirdAbsoluteMoment P ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (by positivity) hr 2
    linarith

/-- Convenience wrapper for `thirdSignedMoment_sq_le_compensatedSkewCapG_of_sq_add_le` taking
`0 ≤ Z`, `Z ≤ surrogateZeta P`, and the `j:fourier:surrogate` inequality
`thirdSignedMoment P ^ 2 + surrogateZeta P ^ 2 ≤ thirdAbsoluteMoment P ^ 2`. -/
theorem StandardizedLaw.thirdSignedMoment_sq_le_compensatedSkewCapG_of_surrogateZeta
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) {r Z : ℝ}
    (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (hsurr : thirdSignedMoment P ^ 2 + surrogateZeta P ^ 2 ≤ thirdAbsoluteMoment P ^ 2) :
    thirdSignedMoment P ^ 2 ≤ compensatedSkewCapG r Z := by
  have hZ_sq : Z ^ 2 ≤ surrogateZeta P ^ 2 := pow_le_pow_left₀ hZ0 hZ 2
  exact hP.thirdSignedMoment_sq_le_compensatedSkewCapG_of_sq_add_le hr (by linarith)

/-! ### Imaginary-part Taylor remainder and complex point-gap bounds (lines 1854–1858) -/

/-- Fourth-order scalar sine Taylor remainder:
`|Real.sin y - y + y ^ 3 / 6| ≤ y ^ 4 / 24` for all `y : ℝ`. -/
theorem abs_sin_sub_id_add_cube_div_six_le_pow_four (y : ℝ) :
    |Real.sin y - y + y ^ 3 / 6| ≤ y ^ 4 / 24 := by
  have hnorm := norm_expImagTaylorRem_le 4 y
  have him := Complex.abs_im_le_norm (expImagTaylorRem 4 y)
  have hexp_im : (Complex.exp (Complex.I * (y : ℂ))).im = Real.sin y := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hsum4 :
      ∑ k ∈ Finset.range 4, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ) =
        ((1 - y ^ 2 / 2 : ℝ) : ℂ) + ((y - y ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
    push_cast
    simp only [mul_pow]
    rw [hI2, hI3]
    ring
  have hrem_im : (expImagTaylorRem 4 y).im = Real.sin y - y + y ^ 3 / 6 := by
    unfold expImagTaylorRem
    rw [hsum4, Complex.sub_im, hexp_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  have hy4 : |y| ^ 4 = y ^ 4 := by
    calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
      _ = (y ^ 2) ^ 2 := by rw [sq_abs]
      _ = y ^ 4 := by ring
  rw [hrem_im] at him
  norm_num [Nat.factorial] at hnorm
  rw [hy4] at hnorm
  exact him.trans hnorm

/-- Fifth-order scalar sine Taylor remainder (using that `(I * y)^4 / 24 = y^4 / 24` is purely
real): `|Real.sin y - y + y ^ 3 / 6| ≤ |y| ^ 5 / 120` for all `y : ℝ`. -/
theorem abs_sin_sub_id_add_cube_div_six_le_abs_pow_five (y : ℝ) :
    |Real.sin y - y + y ^ 3 / 6| ≤ |y| ^ 5 / 120 := by
  have hnorm := norm_expImagTaylorRem_le 5 y
  have him := Complex.abs_im_le_norm (expImagTaylorRem 5 y)
  have hexp_im : (Complex.exp (Complex.I * (y : ℂ))).im = Real.sin y := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  have hsum5 :
      ∑ k ∈ Finset.range 5, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ) =
        ((1 - y ^ 2 / 2 + y ^ 4 / 24 : ℝ) : ℂ) + ((y - y ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
    have hI4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hI2]; ring
    push_cast
    simp only [mul_pow]
    rw [hI2, hI3, hI4]
    ring
  have hrem_im : (expImagTaylorRem 5 y).im = Real.sin y - y + y ^ 3 / 6 := by
    unfold expImagTaylorRem
    rw [hsum5, Complex.sub_im, hexp_im, Complex.add_im, Complex.ofReal_im,
      Complex.mul_im, Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  rw [hrem_im] at him
  norm_num [Nat.factorial] at hnorm
  exact him.trans hnorm

private theorem im_marginalCharFun_eq_integral_sin_aux (P : ProbabilityMeasure ℝ) (u : ℝ) :
    (marginalCharFun P u).im = ∫ x : ℝ, Real.sin (u * x) ∂(P : Measure ℝ) := by
  rw [marginalCharFun_apply]
  have hi_exp : Integrable (fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I))
      (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    have hmul : (u : ℂ) * (x : ℂ) * Complex.I = (((u * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hre_im := Complex.imCLM.integral_comp_comm hi_exp
  simp only [Complex.imCLM_apply] at hre_im
  rw [← hre_im]
  congr 1
  funext x
  have hmul : (u : ℂ) * (x : ℂ) * Complex.I = (((u * x : ℝ) : ℂ) * Complex.I) := by
    push_cast; ring
  rw [hmul, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

/-- **Imaginary-part Taylor remainder bound (`j:fourier:compensated`, `sections/fourier.tex`,
line 1857):**
under `StandardizedLaw P`, `Integrable (|·|^5) P`, `fourthMoment P ≤ M₄`, `fifthAbsoluteMoment P ≤ M₅`,
and `0 ≤ u`,
`|(marginalCharFun P u).im + thirdSignedMoment P * u ^ 3 / 6| ≤ min (M₄ * u ^ 4 / 24) (M₅ * u ^ 5 / 120)`. -/
theorem StandardizedLaw.abs_im_marginalCharFun_add_cubic_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    {M₄ M₅ u : ℝ} (hM4 : fourthMoment P ≤ M₄) (hM5 : fifthAbsoluteMoment P ≤ M₅)
    (hu : 0 ≤ u) :
    |(marginalCharFun P u).im + thirdSignedMoment P * u ^ 3 / 6| ≤
      min (M₄ * u ^ 4 / 24) (M₅ * u ^ 5 / 120) := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_abs_fifth h5
  have hi_sin : Integrable (fun x : ℝ => Real.sin (u * x)) (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have hi_1 : Integrable (fun x : ℝ => (-u) * x) (P : Measure ℝ) := hP.integrable_id.const_mul (-u)
  have hi_3 : Integrable (fun x : ℝ => (u ^ 3 / 6) * x ^ 3) (P : Measure ℝ) :=
    hP.integrable_cube.const_mul _
  have hi_rem : Integrable (fun x : ℝ => Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3)
      (P : Measure ℝ) := (hi_sin.fun_add hi_1).fun_add hi_3
  have heq :
      (marginalCharFun P u).im + thirdSignedMoment P * u ^ 3 / 6 =
        ∫ x : ℝ, (Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3) ∂(P : Measure ℝ) := by
    rw [integral_add (hi_sin.fun_add hi_1) hi_3, integral_add hi_sin hi_1,
      integral_const_mul, integral_const_mul, hP.mean_zero, mul_zero, add_zero,
      im_marginalCharFun_eq_integral_sin_aux]
    unfold thirdSignedMoment
    ring
  rw [heq]
  have hnorm_le :
      |∫ x : ℝ, (Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3) ∂(P : Measure ℝ)| ≤
        ∫ x : ℝ, |Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3| ∂(P : Measure ℝ) := by
    have h := norm_integral_le_integral_norm (μ := (P : Measure ℝ))
      (fun x : ℝ => Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3)
    simp_rw [Real.norm_eq_abs] at h
    exact h
  refine le_min ?_ ?_
  · have hb4 :
        (∫ x : ℝ, |Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3| ∂(P : Measure ℝ)) ≤
          fourthMoment P * u ^ 4 / 24 := by
      have hint4 : Integrable (fun x : ℝ => (u ^ 4 / 24) * x ^ 4) (P : Measure ℝ) :=
        h4.const_mul _
      have hm := integral_mono hi_rem.norm hint4 fun x => by
        rw [Real.norm_eq_abs]
        have hs := abs_sin_sub_id_add_cube_div_six_le_pow_four (u * x)
        rw [show Real.sin (u * x) - u * x + (u * x) ^ 3 / 6 =
              Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3 by ring,
            show (u * x) ^ 4 / 24 = (u ^ 4 / 24) * x ^ 4 by ring] at hs
        exact hs
      simp only [Real.norm_eq_abs] at hm
      rw [integral_const_mul] at hm
      change _ ≤ (u ^ 4 / 24) * fourthMoment P at hm
      linarith [show (u ^ 4 / 24) * fourthMoment P = fourthMoment P * u ^ 4 / 24 by ring]
    have hM4_u : fourthMoment P * u ^ 4 / 24 ≤ M₄ * u ^ 4 / 24 := by
      have hu4 : 0 ≤ u ^ 4 / 24 := by positivity
      nlinarith
    exact hnorm_le.trans (hb4.trans hM4_u)
  · have hb5 :
        (∫ x : ℝ, |Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3| ∂(P : Measure ℝ)) ≤
          fifthAbsoluteMoment P * u ^ 5 / 120 := by
      have hint5 : Integrable (fun x : ℝ => (u ^ 5 / 120) * |x| ^ 5) (P : Measure ℝ) :=
        h5.const_mul _
      have hm := integral_mono hi_rem.norm hint5 fun x => by
        rw [Real.norm_eq_abs]
        have hs := abs_sin_sub_id_add_cube_div_six_le_abs_pow_five (u * x)
        rw [show Real.sin (u * x) - u * x + (u * x) ^ 3 / 6 =
              Real.sin (u * x) + (-u) * x + (u ^ 3 / 6) * x ^ 3 by ring,
            abs_mul, abs_of_nonneg hu, mul_pow,
            show u ^ 5 * |x| ^ 5 / 120 = (u ^ 5 / 120) * |x| ^ 5 by ring] at hs
        exact hs
      simp only [Real.norm_eq_abs] at hm
      rw [integral_const_mul] at hm
      change _ ≤ (u ^ 5 / 120) * fifthAbsoluteMoment P at hm
      linarith [show (u ^ 5 / 120) * fifthAbsoluteMoment P = fifthAbsoluteMoment P * u ^ 5 / 120 by ring]
    have hM5_u : fifthAbsoluteMoment P * u ^ 5 / 120 ≤ M₅ * u ^ 5 / 120 := by
      have hu5 : 0 ≤ u ^ 5 / 120 := by positivity
      nlinarith
    exact hnorm_le.trans (hb5.trans hM5_u)

/-- **Imaginary-part Edgeworth gap bound (`j:fourier:compensated`, `sections/fourier.tex`,
lines 1855–1858):**
`|(marginalCharFun P u).im - (-Real.exp (-u ^ 2 / 2) * thirdSignedMoment P * u ^ 3 / 6)| ≤ compensatedImagGapB M₄ M₅ G u`. -/
theorem StandardizedLaw.abs_im_marginalCharFun_sub_edgeworth_le_compensatedImagGapB
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    {M₄ M₅ G u : ℝ} (hM4 : fourthMoment P ≤ M₄) (hM5 : fifthAbsoluteMoment P ≤ M₅)
    (_hG0 : 0 ≤ G) (hγG : thirdSignedMoment P ^ 2 ≤ G) (hu : 0 ≤ u) :
    |(marginalCharFun P u).im -
        (-Real.exp (-u ^ 2 / 2) * thirdSignedMoment P * u ^ 3 / 6)| ≤
      compensatedImagGapB M₄ M₅ G u := by
  have hrem := hP.abs_im_marginalCharFun_add_cubic_le h5 hM4 hM5 hu
  have hγ : |thirdSignedMoment P| ≤ Real.sqrt G := by
    rw [← Real.sqrt_sq (abs_nonneg (thirdSignedMoment P)), sq_abs]
    exact Real.sqrt_le_sqrt hγG
  have hexp_le : Real.exp (-u ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
  have h1exp : 0 ≤ 1 - Real.exp (-u ^ 2 / 2) := sub_nonneg.mpr hexp_le
  have hsplit :
      (marginalCharFun P u).im - (-Real.exp (-u ^ 2 / 2) * thirdSignedMoment P * u ^ 3 / 6) =
        ((marginalCharFun P u).im + thirdSignedMoment P * u ^ 3 / 6) -
          (thirdSignedMoment P * u ^ 3 / 6) * (1 - Real.exp (-u ^ 2 / 2)) := by
    ring
  rw [hsplit]
  have htri := abs_sub ((marginalCharFun P u).im + thirdSignedMoment P * u ^ 3 / 6)
    ((thirdSignedMoment P * u ^ 3 / 6) * (1 - Real.exp (-u ^ 2 / 2)))
  have hsec :
      |(thirdSignedMoment P * u ^ 3 / 6) * (1 - Real.exp (-u ^ 2 / 2))| ≤
        (Real.sqrt G * u ^ 3 / 6) * (1 - Real.exp (-u ^ 2 / 2)) := by
    rw [abs_mul, abs_of_nonneg h1exp, abs_div, abs_mul, abs_pow, abs_of_nonneg hu]
    norm_num
    refine mul_le_mul_of_nonneg_right ?_ h1exp
    have hu3 : 0 ≤ u ^ 3 / 6 := by positivity
    nlinarith
  unfold compensatedImagGapB
  linarith

/-- Real-part comparison envelope helper (`sections/fourier.tex`, line 1854):
whenever `Real.cos u ≤ x ≤ Real.cos u + (r - 1) * u ^ 3 / 6` (as furnished by `j:fourier:anchor`
on `[0, π]`), `|x - Real.exp (-u ^ 2 / 2)| ≤ compensatedRealGapA r u`. -/
theorem abs_sub_exp_le_compensatedRealGapA {r u x : ℝ}
    (hlo : Real.cos u ≤ x) (hhi : x ≤ Real.cos u + (r - 1) * u ^ 3 / 6) :
    |x - Real.exp (-u ^ 2 / 2)| ≤ compensatedRealGapA r u := by
  unfold compensatedRealGapA
  rw [abs_le]
  constructor
  · have h1 : -(Real.cos u - Real.exp (-u ^ 2 / 2)) ≤ |Real.cos u - Real.exp (-u ^ 2 / 2)| :=
      neg_le_abs _
    have hle :
        -(Real.cos u - Real.exp (-u ^ 2 / 2)) ≤
          max |Real.cos u - Real.exp (-u ^ 2 / 2)|
            |Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2)| :=
      h1.trans (le_max_left _ _)
    linarith
  · have h2 :
        Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2) ≤
          |Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2)| :=
      le_abs_self _
    have hle :
        Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2) ≤
          max |Real.cos u - Real.exp (-u ^ 2 / 2)|
            |Real.cos u + (r - 1) * u ^ 3 / 6 - Real.exp (-u ^ 2 / 2)| :=
      h2.trans (le_max_right _ _)
    linarith

/-- **Pointwise Euclidean comparison bound (`j:fourier:compensated`, `sections/fourier.tex`,
line 1858):**
if `|Re f(u) - e^{-u^2/2}| ≤ A_u` and `|Im f(u) - (-e^{-u^2/2} γ u^3 / 6)| ≤ B_u`, then
`‖f(u) - e^{-u^2/2} (1 - i γ u^3 / 6)‖ ≤ √(A_u^2 + B_u^2)`. -/
theorem norm_marginalCharFun_sub_cubicLinear_le
    (P : ProbabilityMeasure ℝ) {A_u B_u u : ℝ}
    (hre : |(marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)| ≤ A_u)
    (him : |(marginalCharFun P u).im -
        (-Real.exp (-u ^ 2 / 2) * thirdSignedMoment P * u ^ 3 / 6)| ≤ B_u) :
    ‖marginalCharFun P u -
        (Real.exp (-u ^ 2 / 2) : ℂ) *
          (1 - Complex.I * (thirdSignedMoment P : ℂ) * (u : ℂ) ^ 3 / 6)‖ ≤
      Real.sqrt (A_u ^ 2 + B_u ^ 2) := by
  set z : ℂ :=
    marginalCharFun P u -
      (Real.exp (-u ^ 2 / 2) : ℂ) *
        (1 - Complex.I * (thirdSignedMoment P : ℂ) * (u : ℂ) ^ 3 / 6)
  have hlin_eq :
      (Real.exp (-u ^ 2 / 2) : ℂ) *
          (1 - Complex.I * (thirdSignedMoment P : ℂ) * (u : ℂ) ^ 3 / 6) =
        ((Real.exp (-u ^ 2 / 2) : ℝ) : ℂ) +
          ((-Real.exp (-u ^ 2 / 2) * thirdSignedMoment P * u ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have hz_re : z.re = (marginalCharFun P u).re - Real.exp (-u ^ 2 / 2) := by
    dsimp [z]
    rw [hlin_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have hz_im : z.im =
      (marginalCharFun P u).im - (-Real.exp (-u ^ 2 / 2) * thirdSignedMoment P * u ^ 3 / 6) := by
    dsimp [z]
    rw [hlin_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.norm_eq_sqrt_sq_add_sq, hz_re, hz_im]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hre 2
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) him 2

/-- Specialization of `norm_marginalCharFun_sub_cubicLinear_le` to `compensatedRealGapA r u`
and `compensatedImagGapB M₄ M₅ G u` (`sections/fourier.tex`, line 1858). -/
theorem StandardizedLaw.norm_marginalCharFun_sub_cubicLinear_le_compensated
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    {r M₄ M₅ G u : ℝ}
    (hre : |(marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)| ≤ compensatedRealGapA r u)
    (hM4 : fourthMoment P ≤ M₄) (hM5 : fifthAbsoluteMoment P ≤ M₅)
    (hG0 : 0 ≤ G) (hγG : thirdSignedMoment P ^ 2 ≤ G) (hu : 0 ≤ u) :
    ‖marginalCharFun P u -
        (Real.exp (-u ^ 2 / 2) : ℂ) *
          (1 - Complex.I * (thirdSignedMoment P : ℂ) * (u : ℂ) ^ 3 / 6)‖ ≤
      Real.sqrt (compensatedRealGapA r u ^ 2 + compensatedImagGapB M₄ M₅ G u ^ 2) :=
  norm_marginalCharFun_sub_cubicLinear_le P hre
    (hP.abs_im_marginalCharFun_sub_edgeworth_le_compensatedImagGapB h5 hM4 hM5 hG0 hγG hu)

/-! ### Division-free complex power telescoping (`2 ≤ n`, lines 1859–1865) -/

/-- The division-free compensated power-difference upper envelope (`sections/fourier.tex`,
lines 1861–1864) with `g = e^{-u^2/2}`, `b_u = √G u^3 / 6`, and `W = g √(1 + b_u^2)`. -/
def compensatedTelescopeBound (n : ℕ) (m_u A_u B_u G u : ℝ) : ℝ :=
  let g := Real.exp (-u ^ 2 / 2)
  let b_u := Real.sqrt G * u ^ 3 / 6
  let W := g * Real.sqrt (1 + b_u ^ 2)
  min
    (Real.sqrt (A_u ^ 2 + B_u ^ 2) * (∑ j ∈ Finset.range n, m_u ^ j * W ^ (n - 1 - j)) +
      (Nat.choose n 2 : ℝ) * b_u ^ 2 * g ^ n * (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2))
    (m_u ^ n + g ^ n * Real.sqrt (1 + (n : ℝ) ^ 2 * b_u ^ 2))

private theorem nat_choose_two_cast_eq {n : ℕ} (hn : 2 ≤ n) :
    (Nat.choose n 2 : ℝ) = (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.choose_two_right]
  have hsub : k + 2 - 1 = k + 1 := by omega
  rw [hsub]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmul : (m + m + 2) * (m + m + 1) = 2 * ((m + 1) * (2 * m + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
    push_cast
    ring
  · have hmul : (2 * m + 1 + 2) * (2 * m + 1 + 1) = 2 * ((2 * m + 3) * (m + 1)) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
    push_cast
    ring

/-- **Division-free compensated power telescoping (`j:fourier:compensated`,
`sections/fourier.tex`, lines 1861–1864):**
for `2 ≤ n`, `0 ≤ u`, `0 ≤ G`, `thirdSignedMoment P ^ 2 ≤ G`, `‖marginalCharFun P u‖ ≤ m_u`,
`|Re f(u) - e^{-u^2/2}| ≤ A_u`, and `|Im f(u) - (-e^{-u^2/2} γ u^3 / 6)| ≤ B_u`,
`‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖` is bounded by the exact `min` of the
telescoping sum plus binomial quadratic correction and the triangle fallback. -/
theorem norm_marginalCharFun_pow_sub_edgeworthCharFun_le
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 2 ≤ n)
    {m_u A_u B_u G u : ℝ}
    (hu : 0 ≤ u) (_hG0 : 0 ≤ G) (hγG : thirdSignedMoment P ^ 2 ≤ G)
    (hm : ‖marginalCharFun P u‖ ≤ m_u)
    (hre : |(marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)| ≤ A_u)
    (him : |(marginalCharFun P u).im -
        (-Real.exp (-u ^ 2 / 2) * thirdSignedMoment P * u ^ 3 / 6)| ≤ B_u) :
    let g := Real.exp (-u ^ 2 / 2)
    let b_u := Real.sqrt G * u ^ 3 / 6
    let W := g * Real.sqrt (1 + b_u ^ 2)
    ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ ≤
      min
        (Real.sqrt (A_u ^ 2 + B_u ^ 2) * (∑ j ∈ Finset.range n, m_u ^ j * W ^ (n - 1 - j)) +
          (Nat.choose n 2 : ℝ) * b_u ^ 2 * g ^ n * (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2))
        (m_u ^ n + g ^ n * Real.sqrt (1 + (n : ℝ) ^ 2 * b_u ^ 2)) := by
  intro g b_u W
  set f : ℂ := marginalCharFun P u
  set v : ℂ := -Complex.I * (thirdSignedMoment P : ℂ) * (u : ℂ) ^ 3 / 6
  set w : ℂ := (g : ℂ) * (1 + v)
  have hg_pos : 0 < g := Real.exp_pos _
  have hm_nn : 0 ≤ m_u := (norm_nonneg f).trans hm
  have hγ : |thirdSignedMoment P| ≤ Real.sqrt G := by
    rw [← Real.sqrt_sq (abs_nonneg (thirdSignedMoment P)), sq_abs]
    exact Real.sqrt_le_sqrt hγG
  have hv_norm : ‖v‖ ≤ b_u := by
    dsimp [v, b_u]
    rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hu]
    norm_num
    have hu3 : 0 ≤ u ^ 3 / 6 := by positivity
    nlinarith
  have hbu_nn : 0 ≤ b_u := (norm_nonneg v).trans hv_norm
  have h1v_norm : ‖1 + v‖ ≤ Real.sqrt (1 + b_u ^ 2) := by
    have hv_eq : 1 + v = ((1 : ℝ) : ℂ) + ((-thirdSignedMoment P * u ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
      dsimp [v]
      push_cast
      ring
    have hre_1v : (1 + v).re = 1 := by
      rw [hv_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    have him_1v : (1 + v).im = -thirdSignedMoment P * u ^ 3 / 6 := by
      rw [hv_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im]
      ring
    rw [Complex.norm_eq_sqrt_sq_add_sq, hre_1v, him_1v]
    refine Real.sqrt_le_sqrt ?_
    have hsq_im : (-thirdSignedMoment P * u ^ 3 / 6) ^ 2 ≤ b_u ^ 2 := by
      dsimp [b_u]
      have h1 : (-thirdSignedMoment P * u ^ 3 / 6) ^ 2 =
          (|thirdSignedMoment P| * u ^ 3 / 6) ^ 2 := by
        have hs : |thirdSignedMoment P| ^ 2 = thirdSignedMoment P ^ 2 := sq_abs _
        linear_combination (u ^ 6 / 36) * hs.symm
      rw [h1]
      have hnonneg : 0 ≤ |thirdSignedMoment P| * u ^ 3 / 6 :=
        div_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg hu 3)) (by norm_num)
      have hbase_le : |thirdSignedMoment P| * u ^ 3 / 6 ≤ Real.sqrt G * u ^ 3 / 6 := by gcongr
      exact pow_le_pow_left₀ hnonneg hbase_le 2
    linarith
  have hw_norm : ‖w‖ ≤ W := by
    dsimp [w, W]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg_pos]
    exact mul_le_mul_of_nonneg_left h1v_norm hg_pos.le
  have hW_nn : 0 ≤ W := (norm_nonneg w).trans hw_norm
  have hfw : ‖f - w‖ ≤ Real.sqrt (A_u ^ 2 + B_u ^ 2) := by
    have heq : w = (Real.exp (-u ^ 2 / 2) : ℂ) *
        (1 - Complex.I * (thirdSignedMoment P : ℂ) * (u : ℂ) ^ 3 / 6) := by
      dsimp [w, g, v]; ring
    rw [heq]
    exact norm_marginalCharFun_sub_cubicLinear_le P hre him
  have hedge_eq : edgeworthCharFun P n u = (g : ℂ) ^ n * (1 + (n : ℂ) * v) := by
    rw [edgeworthCharFun_eq_pow_mul]
    dsimp [g, v]
    ring
  refine le_min ?_ ?_
  · -- First branch: telescoping f^n - w^n + g^n ((1 + v)^n - 1 - n v)
    have hdecomp :
        f ^ n - edgeworthCharFun P n u =
          (f ^ n - w ^ n) +
            (g : ℂ) ^ n * ((1 + v) ^ n - (1 : ℂ) ^ n - (n : ℂ) * ((1 + v) - 1) * (1 : ℂ) ^ (n - 1)) := by
      rw [hedge_eq]
      dsimp [w]
      rw [mul_pow]
      ring
    rw [hdecomp]
    have hpart1 :
        ‖f ^ n - w ^ n‖ ≤
          Real.sqrt (A_u ^ 2 + B_u ^ 2) * ∑ j ∈ Finset.range n, m_u ^ j * W ^ (n - 1 - j) := by
      rw [← geom_sum₂_mul f w n, norm_mul, mul_comm]
      have hsum_norm :
          ‖∑ j ∈ Finset.range n, f ^ j * w ^ (n - 1 - j)‖ ≤
            ∑ j ∈ Finset.range n, m_u ^ j * W ^ (n - 1 - j) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_pow, norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg f) hm j)
          (pow_le_pow_left₀ (norm_nonneg w) hw_norm (n - 1 - j))
          (pow_nonneg (norm_nonneg w) _) (pow_nonneg hm_nn j)
      exact mul_le_mul hfw hsum_norm (norm_nonneg _) (Real.sqrt_nonneg _)
    have hpart2 :
        ‖(g : ℂ) ^ n *
            ((1 + v) ^ n - (1 : ℂ) ^ n - (n : ℂ) * ((1 + v) - 1) * (1 : ℂ) ^ (n - 1))‖ ≤
          (Nat.choose n 2 : ℝ) * b_u ^ 2 * g ^ n * (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg_pos]
      set R : ℝ := Real.sqrt (1 + b_u ^ 2)
      have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
      have h1_le_R : ‖(1 : ℂ)‖ ≤ R := by
        rw [norm_one]
        dsimp [R]
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + b_u ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg b_u])
      have htel := norm_pow_sub_pow_sub_linear_le hn (1 + v) 1 hR_nn h1v_norm h1_le_R
      have hsub_v : (1 + v) - (1 : ℂ) = v := by ring
      rw [hsub_v] at htel
      have hv_sq : ‖v‖ ^ 2 ≤ b_u ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv_norm 2
      have hR_pow : R ^ (n - 2) = (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
        dsimp [R]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        ring
      have hch := nat_choose_two_cast_eq hn
      have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
        rw [← hch]; positivity
      have htel2 :
          ‖(1 + v) ^ n - (1 : ℂ) ^ n - (n : ℂ) * v * (1 : ℂ) ^ (n - 1)‖ ≤
            (Nat.choose n 2 : ℝ) * b_u ^ 2 * (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
        calc
          ‖(1 + v) ^ n - (1 : ℂ) ^ n - (n : ℂ) * v * (1 : ℂ) ^ (n - 1)‖ ≤
              (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ‖v‖ ^ 2 * R ^ (n - 2) := htel
          _ ≤ (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * b_u ^ 2 * R ^ (n - 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv_sq hcoeff_nn)
                (pow_nonneg hR_nn _)
          _ = (Nat.choose n 2 : ℝ) * b_u ^ 2 * (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) := by
              rw [hch, hR_pow]
      calc
        g ^ n * ‖(1 + v) ^ n - (1 : ℂ) ^ n - (n : ℂ) * ((1 + v) - 1) * (1 : ℂ) ^ (n - 1)‖ =
            g ^ n * ‖(1 + v) ^ n - (1 : ℂ) ^ n - (n : ℂ) * v * (1 : ℂ) ^ (n - 1)‖ := by
          rw [hsub_v]
        _ ≤ g ^ n * ((Nat.choose n 2 : ℝ) * b_u ^ 2 *
              (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left htel2 (pow_nonneg hg_pos.le n)
        _ = (Nat.choose n 2 : ℝ) * b_u ^ 2 * g ^ n *
              (1 + b_u ^ 2) ^ (((n - 2 : ℕ) : ℝ) / 2) := by ring
    exact (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
  · -- Second branch: triangle inequality ‖f‖^n + ‖edgeworthCharFun P n u‖
    have htri := norm_sub_le (f ^ n) (edgeworthCharFun P n u)
    rw [norm_pow] at htri
    have hf_pow : ‖f‖ ^ n ≤ m_u ^ n := pow_le_pow_left₀ (norm_nonneg f) hm n
    have hedge_norm :
        ‖edgeworthCharFun P n u‖ ≤ g ^ n * Real.sqrt (1 + (n : ℝ) ^ 2 * b_u ^ 2) := by
      rw [hedge_eq, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg_pos]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hg_pos.le n)
      have hnv_eq :
          1 + (n : ℂ) * v =
            ((1 : ℝ) : ℂ) + ((-(n : ℝ) * thirdSignedMoment P * u ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
        dsimp [v]
        push_cast
        ring
      have hre_nv : (1 + (n : ℂ) * v).re = 1 := by
        rw [hnv_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have him_nv : (1 + (n : ℂ) * v).im = -(n : ℝ) * thirdSignedMoment P * u ^ 3 / 6 := by
        rw [hnv_eq, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_re, Complex.I_im]
        ring
      rw [Complex.norm_eq_sqrt_sq_add_sq, hre_nv, him_nv]
      refine Real.sqrt_le_sqrt ?_
      have hsq_im : (-(n : ℝ) * thirdSignedMoment P * u ^ 3 / 6) ^ 2 ≤ (n : ℝ) ^ 2 * b_u ^ 2 := by
        dsimp [b_u]
        have h1 : (-(n : ℝ) * thirdSignedMoment P * u ^ 3 / 6) ^ 2 =
            ((n : ℝ) * |thirdSignedMoment P| * u ^ 3 / 6) ^ 2 := by
          have hs : |thirdSignedMoment P| ^ 2 = thirdSignedMoment P ^ 2 := sq_abs _
          linear_combination ((n : ℝ) ^ 2 * u ^ 6 / 36) * hs.symm
        have h2 : (n : ℝ) ^ 2 * (Real.sqrt G * u ^ 3 / 6) ^ 2 =
            ((n : ℝ) * Real.sqrt G * u ^ 3 / 6) ^ 2 := by ring
        rw [h1, h2]
        have hnonneg : 0 ≤ (n : ℝ) * |thirdSignedMoment P| * u ^ 3 / 6 :=
          div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (abs_nonneg _)) (pow_nonneg hu 3))
            (by norm_num)
        have hbase_le :
            (n : ℝ) * |thirdSignedMoment P| * u ^ 3 / 6 ≤
              (n : ℝ) * Real.sqrt G * u ^ 3 / 6 := by gcongr
        exact pow_le_pow_left₀ hnonneg hbase_le 2
      linarith
    exact htri.trans (add_le_add hf_pow hedge_norm)

/-- Named-wrapper equivalent of `norm_marginalCharFun_pow_sub_edgeworthCharFun_le` using
`compensatedTelescopeBound` and `compensatedRealGapA` / `compensatedImagGapB`. -/
theorem StandardizedLaw.norm_compensatedCharDiff_le_compensatedTelescopeBound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    {n : ℕ} (hn : 2 ≤ n)
    {m_u r M₄ M₅ G u : ℝ}
    (hu : 0 ≤ u) (hG0 : 0 ≤ G) (hγG : thirdSignedMoment P ^ 2 ≤ G)
    (hm : ‖marginalCharFun P u‖ ≤ m_u)
    (hre : |(marginalCharFun P u).re - Real.exp (-u ^ 2 / 2)| ≤ compensatedRealGapA r u)
    (hM4 : fourthMoment P ≤ M₄) (hM5 : fifthAbsoluteMoment P ≤ M₅) :
    ‖compensatedCharDiff P n u‖ ≤
      compensatedTelescopeBound n m_u (compensatedRealGapA r u)
        (compensatedImagGapB M₄ M₅ G u) G u := by
  unfold compensatedCharDiff compensatedTelescopeBound
  exact norm_marginalCharFun_pow_sub_edgeworthCharFun_le P hn hu hG0 hγG hm hre
    (hP.abs_im_marginalCharFun_sub_edgeworth_le_compensatedImagGapB h5 hM4 hM5 hG0 hγG hu)

/-! ### Cell-integral inverse-cube weight on `[a, b]` and `[T, ∞)` tail bound (lines 1866–1873) -/

/-- Exact inverse-cube integral on `(a, b]`:
`∫ u in Set.Ioc a b, (1 / u ^ 3) = (a ^ (-2 : ℤ) - b ^ (-2 : ℤ)) / 2` for `0 < a ≤ b`
(`sections/fourier.tex`, line 1867). -/
theorem integral_Ioc_inv_cube_eq_zpow {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ u in Set.Ioc a b, (1 / u ^ 3)) = (a ^ (-2 : ℤ) - b ^ (-2 : ℤ)) / 2 := by
  have hb : 0 < b := ha.trans_le hab
  have hunion : Set.Ioc a b ∪ Set.Ioi b = Set.Ioi a := Set.Ioc_union_Ioi_eq_Ioi hab
  have hdisj : Disjoint (Set.Ioc a b) (Set.Ioi b) := Set.Ioc_disjoint_Ioi_same
  have hint_a := integrableOn_inv_cube_Ioi ha
  have hint_ioc : IntegrableOn (fun u : ℝ => 1 / u ^ 3) (Set.Ioc a b) :=
    hint_a.mono_set (by rw [← hunion]; exact Set.subset_union_left)
  have hint_ioi : IntegrableOn (fun u : ℝ => 1 / u ^ 3) (Set.Ioi b) :=
    integrableOn_inv_cube_Ioi hb
  have hsplit := setIntegral_union hdisj measurableSet_Ioi hint_ioc hint_ioi
  rw [hunion, integral_Ioi_inv_cube ha, integral_Ioi_inv_cube hb] at hsplit
  have hza : a ^ (-2 : ℤ) = 1 / a ^ 2 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  have hzb : b ^ (-2 : ℤ) = 1 / b ^ 2 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  have ha2 : 1 / (2 * a ^ 2) = (1 / a ^ 2) / 2 := by ring
  have hb2 : 1 / (2 * b ^ 2) = (1 / b ^ 2) / 2 := by ring
  rw [hza, hzb]
  rw [ha2, hb2] at hsplit
  linarith

/-- Cell-integral bound on `(a, b]` multiplying any uniform numerator cap `C` by
`(a ^ (-2 : ℤ) - b ^ (-2 : ℤ)) / 2` (`sections/fourier.tex`, lines 1866–1867). -/
theorem integral_Ioc_compensatedCharDiff_div_cube_le
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n) {a b C : ℝ}
    (ha : 0 < a) (hab : a ≤ b)
    (hcap : ∀ u ∈ Set.Ioc a b, ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ ≤ C) :
    (∫ u in Set.Ioc a b, ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ / u ^ 3) ≤
      C * ((a ^ (-2 : ℤ) - b ^ (-2 : ℤ)) / 2) := by
  have hint_lhs : IntegrableOn
      (fun u : ℝ => ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ / u ^ 3) (Set.Ioc a b) := by
    have h := integrableOn_norm_compensatedCharDiff_div_cube P hn ha
    unfold compensatedCharDiff at h
    exact h.mono_set (fun u hu => hu.1)
  have hint_rhs : IntegrableOn (fun u : ℝ => C * (1 / u ^ 3)) (Set.Ioc a b) :=
    ((integrableOn_inv_cube_Ioi ha).mono_set (fun u hu => hu.1)).const_mul C
  have hmono :
      (∫ u in Set.Ioc a b, ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ / u ^ 3) ≤
        ∫ u in Set.Ioc a b, C * (1 / u ^ 3) := by
    refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun u hu => ?_
    have hu_pos : 0 < u := ha.trans hu.1
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (hcap u hu) (by positivity)
  rwa [integral_const_mul, integral_Ioc_inv_cube_eq_zpow ha hab] at hmono

/-- **Compensated high-frequency tail bound on `(T, ∞)` (`j:fourier:compensated`,
`sections/fourier.tex`, lines 1871–1872):**
for `0 < T`, `0 < n`, `0 ≤ G`, and `thirdSignedMoment P ^ 2 ≤ G`,
`∫_{u > T} ‖f(u)^n - edgeworthCharFun P n u‖ / u^3 du ≤ 1 / (2 T^2) + (e^{-n T^2 / 2} / (n T)) * (T^(-3 : ℤ) + n √G / 6)`. -/
theorem integral_Ioi_compensatedCharDiff_div_cube_le
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n) {T G : ℝ}
    (hT : 0 < T) (_hG0 : 0 ≤ G) (hγG : thirdSignedMoment P ^ 2 ≤ G) :
    (∫ u in Set.Ioi T, ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ / u ^ 3) ≤
      1 / (2 * T ^ 2) +
        (Real.exp (-(n : ℝ) * T ^ 2 / 2) / ((n : ℝ) * T)) *
          (T ^ (-3 : ℤ) + (n : ℝ) * Real.sqrt G / 6) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hγ : |thirdSignedMoment P| ≤ Real.sqrt G := by
    rw [← Real.sqrt_sq (abs_nonneg (thirdSignedMoment P)), sq_abs]
    exact Real.sqrt_le_sqrt hγG
  have hint_lhs : IntegrableOn
      (fun u : ℝ => ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ / u ^ 3) (Set.Ioi T) := by
    have h := integrableOn_norm_compensatedCharDiff_div_cube P hn hT
    simpa [compensatedCharDiff] using h
  have hint_inv : IntegrableOn (fun u : ℝ => 1 / u ^ 3) (Set.Ioi T) :=
    integrableOn_inv_cube_Ioi hT
  set K : ℝ := 1 / T ^ 4 + (n : ℝ) * Real.sqrt G / (6 * T)
  have hint_gauss : IntegrableOn
      (fun u : ℝ => K * (u * Real.exp (-((n : ℝ) / 2) * u ^ 2))) (Set.Ioi T) := by
    have h1 := integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1
      (c := (n : ℝ) / 2) (b := T) (by positivity) hT.le
    exact (h1.congr_fun (fun _ _ => by ring) measurableSet_Ioi).const_mul K
  have hmono :
      (∫ u in Set.Ioi T, ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ / u ^ 3) ≤
        ∫ u in Set.Ioi T, (1 / u ^ 3 + K * (u * Real.exp (-((n : ℝ) / 2) * u ^ 2))) := by
    refine setIntegral_mono_on hint_lhs (hint_inv.add hint_gauss) measurableSet_Ioi fun u hu => ?_
    have hu_gt : T < u := hu
    have hu_pos : 0 < u := hT.trans hu_gt
    have htri := norm_sub_le (marginalCharFun P u ^ n) (edgeworthCharFun P n u)
    rw [norm_pow] at htri
    have hf_le : ‖marginalCharFun P u‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) (norm_marginalCharFun_le_one P u)
    have hedge_le := norm_edgeworthCharFun_le P n hu_pos.le
    have hdiv :
        ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ / u ^ 3 ≤
          1 / u ^ 3 +
            Real.exp (-((n : ℝ) / 2) * u ^ 2) * (1 / u ^ 3 + (n : ℝ) * |thirdSignedMoment P| / 6) := by
      have h1 : ‖marginalCharFun P u ^ n - edgeworthCharFun P n u‖ ≤
          1 + Real.exp (-((n : ℝ) * u ^ 2 / 2)) *
            (1 + (n : ℝ) * |thirdSignedMoment P| * u ^ 3 / 6) := by
        linarith
      have h2 := div_le_div_of_nonneg_right h1 (pow_nonneg hu_pos.le 3)
      refine h2.trans_eq ?_
      have hexp : -((n : ℝ) * u ^ 2 / 2) = -((n : ℝ) / 2) * u ^ 2 := by ring
      rw [hexp]
      field_simp [hu_pos.ne']
    have hT4_le : 1 / u ^ 3 ≤ u / T ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hu_pos 3) (pow_pos hT 4)]
      have hp4 : T ^ 4 ≤ u ^ 4 := pow_le_pow_left₀ hT.le hu_gt.le 4
      linarith [show u * u ^ 3 = u ^ 4 by ring]
    have hcub_le :
        (n : ℝ) * |thirdSignedMoment P| / 6 ≤ ((n : ℝ) * Real.sqrt G / (6 * T)) * u := by
      have hs1 : (n : ℝ) * |thirdSignedMoment P| / 6 ≤ (n : ℝ) * Real.sqrt G / 6 := by gcongr
      have hs2 : (n : ℝ) * Real.sqrt G / 6 ≤ ((n : ℝ) * Real.sqrt G / (6 * T)) * u := by
        have htu : 1 ≤ u / T := (one_le_div hT).mpr hu_gt.le
        have hnn : 0 ≤ (n : ℝ) * Real.sqrt G / 6 := by positivity
        calc
          (n : ℝ) * Real.sqrt G / 6 = ((n : ℝ) * Real.sqrt G / 6) * 1 := by ring
          _ ≤ ((n : ℝ) * Real.sqrt G / 6) * (u / T) := mul_le_mul_of_nonneg_left htu hnn
          _ = ((n : ℝ) * Real.sqrt G / (6 * T)) * u := by ring
      exact hs1.trans hs2
    have hK_le :
        Real.exp (-((n : ℝ) / 2) * u ^ 2) * (1 / u ^ 3 + (n : ℝ) * |thirdSignedMoment P| / 6) ≤
          K * (u * Real.exp (-((n : ℝ) / 2) * u ^ 2)) := by
      have hsum : 1 / u ^ 3 + (n : ℝ) * |thirdSignedMoment P| / 6 ≤ K * u := by
        have hKu : K * u = u / T ^ 4 + ((n : ℝ) * Real.sqrt G / (6 * T)) * u := by
          dsimp [K]
          ring
        rw [hKu]
        linarith
      have hrw : K * (u * Real.exp (-((n : ℝ) / 2) * u ^ 2)) =
          Real.exp (-((n : ℝ) / 2) * u ^ 2) * (K * u) := by ring
      rw [hrw]
      exact mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
    linarith
  rw [integral_add hint_inv hint_gauss, integral_Ioi_inv_cube hT, integral_const_mul,
    integral_Ioi_mul_exp_neg_mul_sq (c := (n : ℝ) / 2) (b := T) (by positivity) hT.le] at hmono
  refine hmono.trans_eq ?_
  dsimp [K]
  have hz3 : T ^ (-3 : ℤ) = 1 / T ^ 3 := by
    rw [zpow_neg, zpow_ofNat, one_div]
  rw [hz3]
  have hexp_eq : -((n : ℝ) / 2) * T ^ 2 = -(n : ℝ) * T ^ 2 / 2 := by ring
  rw [hexp_eq]
  field_simp [hn_pos.ne', hT.ne']

end BerryEsseen
