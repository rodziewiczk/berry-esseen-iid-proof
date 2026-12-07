module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A signed seventh-order remainder for the logarithm -/

@[expose] public section
noncomputable section
open Set
namespace BerryEsseen.StationaryPanels

/-- Cauchy's mean value theorem for the sixth-order Taylor remainder and
the seventh power gives the coefficient `1 / (7 * (1 + c * z))` at some
`0 < c < 1`. Its interval bound holds for both signs of the argument. -/
private theorem log_one_add_seventh_band {z l h : ℝ} (hl : -1 < l) (hl0 : l ≤ 0) (hh0 : 0 ≤ h)
    (hz : z ∈ Icc l h) :
    ∃ η ∈ Icc (1/(7*(1+h))) (1/(7*(1+l))), Real.log (1+z) =
      (z-z^2/2+z^3/3-z^4/4+z^5/5)+(-1/6+η*z)*z^6 := by
  let R (v : ℝ) := Real.log (1+v)-(v-v^2/2+v^3/3-v^4/4+v^5/5-v^6/6)
  have dR (v : ℝ) (hv : 0 < 1+v) : HasDerivAt R (v^6/(1+v)) v := by
    have dlog := ((hasDerivAt_id v).const_add 1).log hv.ne'
    have dpoly := ((((((hasDerivAt_id v).sub ((hasDerivAt_pow 2 v).div_const 2)).add
      ((hasDerivAt_pow 3 v).div_const 3)).sub ((hasDerivAt_pow 4 v).div_const 4)).add
      ((hasDerivAt_pow 5 v).div_const 5)).sub ((hasDerivAt_pow 6 v).div_const 6))
    apply (dlog.sub dpoly).congr_deriv
    simp only [id_eq]
    field_simp [hv.ne']
    ring
  have band (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z*t ∈ Icc l h :=
    ⟨by linarith only [mul_le_mul_of_nonneg_right hz.1 ht.1,mul_nonneg (neg_nonneg.mpr hl0) (sub_nonneg.mpr ht.2)],
     by linarith only [mul_le_mul_of_nonneg_right hz.2 ht.1,mul_nonneg hh0 (sub_nonneg.mpr ht.2)]⟩
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun x => R (z*x)) ((z*t)^6/(1+z*t)*z) t := by
    have h := dR (z*t) (by linarith only [(band t ht).1,hl])
    simpa only [Function.comp_def, id_eq, mul_one] using
      h.comp t ((hasDerivAt_id t).const_mul z)
  obtain ⟨c,hc,eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => R (z*t)) (fun t => (z*t)^6/(1+z*t)*z) (by norm_num : (0:ℝ)<1)
    (continuousOn_of_forall_continuousAt fun t ht => (d t ht).continuousAt)
    (fun t ht => d t ⟨ht.1.le,ht.2.le⟩) (fun t => t^7) (fun t => 7*t^6)
    (continuous_pow 7).continuousOn (fun t _ => by simpa using hasDerivAt_pow 7 t)
  have hc₀ : c ≠ 0 := hc.1.ne'
  have b := band c ⟨hc.1.le,hc.2.le⟩
  have pos : 0 < 1+z*c := by linarith only [b.1,hl]
  have den : 0 < 7*(1+z*c) := by positivity
  refine ⟨1/(7*(1+z*c)), ⟨one_div_le_one_div_of_le den ?_,one_div_le_one_div_of_le (by linarith : 0 < 7*(1+l)) ?_⟩, ?_⟩
  · linarith only [b.2]
  · linarith only [b.1]
  · have R0 : R 0 = 0 := by norm_num [R]
    change ((1:ℝ)^7-0^7)*((z*c)^6/(1+z*c)*z) = (R (z*1) - R (z*0))*(7*c^6) at eq
    have endpoints : R (z*1)-R (z*0) = R z := by rw [mul_one,mul_zero,R0,sub_zero]
    rw [endpoints] at eq
    norm_num only [one_pow, zero_pow (by decide : 7 ≠ 0), sub_zero, one_mul] at eq
    have value : R z = z^7/(7*(1+z*c)) := by
      apply (eq_div_iff den.ne').2
      field_simp [pos.ne'] at eq
      linear_combination -eq
    calc Real.log (1+z) = (z-z^2/2+z^3/3-z^4/4+z^5/5-z^6/6)+ R z := by dsimp [R]; ring
         _ = _ := by rw [value]; ring

theorem log_one_add_seventh_coefficient {z : ℝ} (hz : z ∈ Icc (-1/4:ℝ) (1/4)) :
    ∃ η ∈ Icc (4/35:ℝ) (4/21), Real.log (1+z) =
      (z-z^2/2+z^3/3-z^4/4+z^5/5)+(-1/6+η*z)*z^6 := by
  simpa only [show (1/(7*(1+(1/4:ℝ))))=4/35 by norm_num, show (1/(7*(1+(-1/4:ℝ))))=4/21 by norm_num] using
    log_one_add_seventh_band (by norm_num) (by norm_num) (by norm_num) hz

/-- A positive log argument has a smaller coefficient than a negative
argument of the same size. This matters on the lowest sample-size band. -/
theorem log_one_add_seventh_pos {z : ℝ} (hz : z ∈ Icc (0:ℝ) (2/5)) :
    ∃ η ∈ Icc (5/49:ℝ) (1/7), Real.log (1+z) =
      (z-z^2/2+z^3/3-z^4/4+z^5/5)+(-1/6+η*z)*z^6 := by
  simpa only [show (1/(7*(1+(2/5:ℝ))))=5/49 by norm_num,add_zero,mul_one] using
    log_one_add_seventh_band (by norm_num) (by norm_num) (by norm_num) hz

theorem log_one_add_seventh_pos_three_sevenths {z : ℝ} (hz : z ∈ Icc (0:ℝ) (3/7)) :
    ∃ η ∈ Icc (1/10:ℝ) (1/7), Real.log (1+z) =
      (z-z^2/2+z^3/3-z^4/4+z^5/5)+(-1/6+η*z)*z^6 := by
  simpa only [show (1/(7*(1+(3/7:ℝ))))=1/10 by norm_num,add_zero,mul_one] using
    log_one_add_seventh_band (by norm_num) (by norm_num) (by norm_num) hz

theorem log_one_add_seventh_neg {z : ℝ} (hz : z ∈ Icc (-2/5:ℝ) 0) :
    ∃ η ∈ Icc (1/7:ℝ) (5/21), Real.log (1+z) =
      (z-z^2/2+z^3/3-z^4/4+z^5/5)+(-1/6+η*z)*z^6 := by
  simpa only [show (1/(7*(1+(-2/5:ℝ))))=5/21 by norm_num,add_zero,mul_one] using
    log_one_add_seventh_band (by norm_num) (by norm_num) (by norm_num) hz

end BerryEsseen.StationaryPanels
