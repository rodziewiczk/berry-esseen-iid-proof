module

public import integration.FourierTailRounding
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.Deriv

/-! On the first half-period the squared sine is concave as a function
of squared frequency. The chord still bounds it after rounding the
height down and moving the right endpoint to the right. -/

@[expose] public section
noncomputable section
open BerryEsseen Set
namespace Sharp.HighFrequency

private def sineProfile (y : ℝ) := Real.sin (Real.sqrt y/2)^2

private theorem profile_concave : ConcaveOn ℝ (Icc 0 (Real.pi^2)) sineProfile := by
  have derivative {y : ℝ} (hy : 0 < y) : HasDerivAt sineProfile
      ((Real.sin (Real.sqrt y)/Real.sqrt y)/4) y := by
    have h := (((Real.hasDerivAt_sqrt hy.ne').div_const 2).sin).pow 2
    convert h using 1
    · funext t; rfl
    · have angle := Real.sin_two_mul (Real.sqrt y/2)
      rw [show 2*(Real.sqrt y/2)=Real.sqrt y by ring] at angle
      rw [angle]; norm_num; ring
  apply AntitoneOn.concaveOn_of_deriv (convex_Icc ..) (by unfold sineProfile; fun_prop)
  · rw [interior_Icc]; exact fun y hy => (derivative hy.1).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx y hy hxy
    rw [(derivative hx.1).deriv,(derivative hy.1).deriv]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rcases hxy.eq_or_lt with rfl|hxy
    · rfl
    have sx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have sy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy.1
    have range {z : ℝ} (hz : z ∈ Ioo 0 (Real.pi^2)) : Real.sqrt z ∈ Icc 0 Real.pi :=
      ⟨Real.sqrt_nonneg _, (Real.sqrt_le_left Real.pi_pos.le).mpr hz.2.le⟩
    have slope := strictConcaveOn_sin_Icc.secant_strict_mono (a:=0) ⟨le_rfl,Real.pi_pos.le⟩
      (range hx) (range hy) sx.ne' sy.ne' (Real.sqrt_lt_sqrt hx.1.le hxy)
    simpa using slope.le

private theorem chord_from_endpoints {x y a : ℝ} (hx : 0 < x)
    (hxy : x < y) (hy : y ≤ Real.pi) (ha : a ≤ Real.sin (x/2)^2) :
    a+(1-a)*((y^2-x^2)/(Real.pi^2-x^2)) ≤ Real.sin (y/2)^2 := by
  let w := (y^2-x^2)/(Real.pi^2-x^2)
  have y₀ := hx.trans hxy
  have den : 0 < Real.pi^2-x^2 := sub_pos.mpr (pow_lt_pow_left₀ (hxy.trans_le hy) hx.le (by decide))
  have w₀ : 0 ≤ w := div_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hx.le hxy.le 2)) den.le
  have w₁ : w ≤ 1 := (div_le_one den).mpr (by linarith only [pow_le_pow_left₀ y₀.le hy 2])
  have mix := profile_concave.2 (x:=x^2) ⟨sq_nonneg _,by linarith only [den]⟩
    (y:=Real.pi^2) ⟨sq_nonneg _,le_rfl⟩ (sub_nonneg.mpr w₁) w₀ (show 1-w+w=1 by ring)
  simp only [smul_eq_mul] at mix
  have identity : (1-w)*x^2+w*Real.pi^2=y^2 := by dsimp [w]; field_simp [den.ne']; ring
  rw [identity] at mix
  simp only [sineProfile,Real.sqrt_sq hx.le,Real.sqrt_sq Real.pi_pos.le,
    Real.sqrt_sq y₀.le,Real.sin_pi_div_two,one_pow,mul_one] at mix
  linarith only [mix,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr w₁)]

theorem bottom_bounds {τ d : ℚ} (ht : 0 < τ) (hd : 0 < d) :
    0 < chordBottom τ d ∧ chordBottom τ d < 1 := by
  let x := chordAngle τ d
  have pos : 0 < x := lt_min (by norm_num) (by positivity)
  have cap : x ≤ 333/212 := min_le_left _ _
  have cubic : 0 < x*(1-x^2/6) := mul_pos pos (by
    nlinarith only [pow_le_pow_left₀ pos.le cap 2])
  have less := Real.sin_gt_sub_cube (by exact_mod_cast pos : (0:ℝ) < x)
  have small : x*(1-x^2/6) < 1 := by
    have h : (x:ℝ)*(1-(x:ℝ)^2/6) < 1 := by linarith only [less,Real.sin_le_one (x:ℝ)]
    exact_mod_cast h
  refine ⟨sq_pos_of_pos cubic,?_⟩
  change (x*(1-x^2/6))^2 < 1
  exact (pow_lt_pow_left₀ small cubic.le (by decide : 2 ≠ 0)).trans_eq (one_pow _)

theorem principal_chord {τ d : ℚ} (ht : 0 < τ) (hd : 0 < d) {D u : ℝ}
    (hD : (d:ℝ) ≤ D) (start : (τ:ℝ) < u) (stop : u ≤ Real.pi / D) :
    let a : ℝ := chordBottom τ d
    let T : ℝ := ((22/7)/d:ℚ)
    a + ((1-a)/(T^2-(τ:ℝ)^2))*(u^2-(τ:ℝ)^2) ≤ Real.sin (u*D/2)^2 := by
  intro a T
  have t₀ : 0 < (τ:ℝ) := by exact_mod_cast ht
  have d₀ : 0 < (d:ℝ) := by exact_mod_cast hd
  have D₀ := d₀.trans_le hD
  have u₀ := t₀.trans start
  have trueStop := (le_div_iff₀ D₀).mp stop
  have lowerStop : u*(d:ℝ) ≤ Real.pi := (mul_le_mul_of_nonneg_left hD u₀.le).trans trueStop
  let x := chordAngle τ d
  have x₀ : 0 < x := lt_min (by norm_num) (by positivity)
  have x₁ : x ≤ 333/212 := min_le_left _ _
  have x₂ : (x:ℝ) ≤ (τ:ℝ)*d/2 := by exact_mod_cast (min_le_right (333/212:ℚ) (τ*d/2))
  have cut : (τ:ℝ)*d < u*(d:ℝ) := mul_lt_mul_of_pos_right start d₀
  have sin_mono {l r : ℝ} (hl : 0 ≤ l) (lr : l ≤ r) (hr : r ≤ Real.pi/2) :
      Real.sin l ≤ Real.sin r := monotoneOn_sin_Icc_zero_pi_div_two ⟨hl,lr.trans hr⟩ ⟨hl.trans lr,hr⟩ lr
  have poly₀ : 0 ≤ (x:ℝ)*(1-(x:ℝ)^2/6) := by
    have pos : (0:ℝ) ≤ x := by exact_mod_cast x₀.le
    have upper : (x:ℝ) ≤ 333/212 := by simpa using (Rat.cast_le (K:=ℝ)).mpr x₁
    exact mul_nonneg pos (by nlinarith only [pow_le_pow_left₀ pos upper 2])
  have bottom : a ≤ Real.sin ((τ:ℝ)*d/2)^2 := by
    have mono := sin_mono (by exact_mod_cast x₀.le) x₂ (by linarith only [cut,lowerStop])
    have low : (x:ℝ)*(1-(x:ℝ)^2/6) ≤ Real.sin (x:ℝ) := by
      linarith only [sub_cube_div_six_le_sin (by exact_mod_cast x₀.le : 0 ≤ (x:ℝ))]
    simpa [a,chordBottom,x] using pow_le_pow_left₀ poly₀ (low.trans mono) 2
  have physical := chord_from_endpoints (mul_pos t₀ d₀) cut lowerStop bottom
  have hp : Real.pi ≤ 22/7 := by linarith only [Real.pi_lt_d20]
  have first : (τ:ℝ) < Real.pi/d := (lt_div_iff₀ d₀).mpr (cut.trans_le lowerStop)
  have short : Real.pi/(d:ℝ) ≤ T := by dsimp [T]; push_cast; exact div_le_div_of_nonneg_right hp d₀.le
  have den : 0 < (Real.pi/(d:ℝ))^2-(τ:ℝ)^2 := sub_pos.mpr (pow_lt_pow_left₀ first t₀.le (by decide))
  have widen := pow_le_pow_left₀ (div_pos Real.pi_pos d₀).le short 2
  have fractions := div_le_div_of_nonneg_left (sub_nonneg.mpr (pow_le_pow_left₀ t₀.le start.le 2)) den
    (sub_le_sub_right widen ((τ:ℝ)^2))
  have scale : (u^2-(τ:ℝ)^2)/((Real.pi/(d:ℝ))^2-(τ:ℝ)^2) =
      ((u*(d:ℝ))^2-((τ:ℝ)*d)^2)/(Real.pi^2-((τ:ℝ)*d)^2) := by
    have den₂ : 0 < Real.pi^2-((τ:ℝ)*d)^2 := sub_pos.mpr
      (pow_lt_pow_left₀ (cut.trans_le lowerStop) (mul_pos t₀ d₀).le (by decide))
    field_simp [d₀.ne',den.ne',den₂.ne']
  rw [scale] at fractions
  have slack : 0 ≤ 1-a := sub_nonneg.mpr (by dsimp only [a]; exact_mod_cast (bottom_bounds ht hd).2.le)
  have sine := sin_mono (by positivity : 0 ≤ u*(d:ℝ)/2) (by linarith only [mul_le_mul_of_nonneg_left hD u₀.le])
    (by linarith only [trueStop] : u*D/2 ≤ Real.pi/2)
  have sine₀ := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ u*(d:ℝ)/2)
    (by linarith only [lowerStop,Real.pi_pos])
  apply le_trans _ (pow_le_pow_left₀ sine₀ sine 2)
  calc
    _ = a+(1-a)*((u^2-(τ:ℝ)^2)/(T^2-(τ:ℝ)^2)) := by ring
    _ ≤ _ := (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left fractions slack)).trans physical

end Sharp.HighFrequency
