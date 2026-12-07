module

public import BerryEsseen.Analysis.UniformPrawitzMajorant
public import BerryEsseen.Probability.UniformPrawitzReduction
public import BerryEsseen.Certificates.SmallRatioProfile

/-!
# Actual Fourier bounds for the small Lyapunov-ratio regime

Every inequality applies to the same standardized law. The cutoff is 4/rho,
and the positive ratio a=rho/sqrt(n) is never an independent relaxation.
No bounded support, fourth moment, or certificate oracle is assumed.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- Profile argument domination at cutoff 4/rho. -/
theorem StandardizedLaw.smallRatio_profile_argument
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P) {t : ℝ} (ht : 0 ≤ t) :
    (thirdAbsoluteMoment P+1)*|(4/thirdAbsoluteMoment P)*t| ≤ (228/37)*t := by
  have hr0 := hP.thirdAbsoluteMoment_pos
  rw [abs_of_nonneg (by positivity : 0 ≤ (4/thirdAbsoluteMoment P)*t)]
  have hi : 1/thirdAbsoluteMoment P ≤ (20/37 : ℝ) := by
    apply (div_le_iff₀ hr0).mpr
    linarith
  calc
    (thirdAbsoluteMoment P+1)*((4/thirdAbsoluteMoment P)*t) =
        4*(1+1/thirdAbsoluteMoment P)*t := by field_simp
    _ ≤ (228/37)*t := mul_le_mul_of_nonneg_right (by linarith) ht

/-- The global surrogate restriction eta<=1 is proved from standardization. -/
theorem StandardizedLaw.smallRatio_surrogate_bound
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    thirdAbsoluteMoment P+surrogateEta P ≤ thirdAbsoluteMoment P+1 :=
  add_le_add_right (hP.surrogateEta_le_absFirstMoment.trans hP.absFirstMoment_le_one) _

theorem StandardizedLaw.smallRatio_profile_floor
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P) {t : ℝ} (ht : 0 ≤ t) :
    fourierProfileQ ((228/37)*t) ≤
      fourierProfileQ ((thirdAbsoluteMoment P+1)*|(4/thirdAbsoluteMoment P)*t|) := by
  exact antitoneOn_fourierProfileQ
    (show 0 ≤ (thirdAbsoluteMoment P+1)*|(4/thirdAbsoluteMoment P)*t| by
      have := hP.thirdAbsoluteMoment_pos; positivity)
    (show 0 ≤ (228/37)*t by positivity)
    (hP.smallRatio_profile_argument hr ht)

/-- Exact coefficient algebra before outward rounding. -/
theorem normalized_cubic_quartic_error_identity {a rho N t : ℝ}
    (ha : 0 < a) (hrho : 0 < rho) (hid : a^2*N=rho^2) :
    N*(rho*((4/rho)*t)^3/6+((4/rho)*t)^4/8)/a =
      ((32/3)*t^3+(32/rho^2)*t^4)/a^3 := by
  have hN : N=rho^2/a^2 := (eq_div_iff (pow_ne_zero 2 ha.ne')).mpr (by nlinarith only [hid])
  rw [hN]
  field_simp [ha.ne', hrho.ne']; ring

/-- A support-free low-frequency error bound, normalized by the actual a. -/
theorem StandardizedLaw.smallRatio_normalized_low_difference
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 40 ≤ n) (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1/20)) :
    ‖marginalCharFun P ((4/thirdAbsoluteMoment P)*t)^n -
        (Real.exp (-(n : ℝ)*(4/thirdAbsoluteMoment P)^2*t^2/2) : ℂ)‖ /
        normalizedThirdMoment P n ≤
      (((32/3)*t^3+10*t^4)/normalizedThirdMoment P n^3)*
        Real.exp (-7*t^2/normalizedThirdMoment P n^2) := by
  let a := normalizedThirdMoment P n
  have hn0 : 0 < n := by omega
  have ha : 0 < a := hP.normalizedThirdMoment_pos hn0
  have ht0 := ht.1
  have hr0 := hP.thirdAbsoluteMoment_pos
  have hq : (15/32 : ℝ) ≤
      fourierProfileQ ((thirdAbsoluteMoment P+1)*|(4/thirdAbsoluteMoment P)*t|) :=
    (smallRatio_profile_low.trans
      (antitoneOn_fourierProfileQ (show 0 ≤ (228/37)*t by linarith [ht.1])
        (by norm_num) (by linarith [ht.2]))).trans (hP.smallRatio_profile_floor hr ht.1)
  have hnd : 1/(n : ℝ) ≤ (1/40 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hn)
  have hbound := hP.norm_marginalCharFun_pow_sub_exp_le_uniform_weak hn0
    hP.smallRatio_surrogate_bound le_rfl (by norm_num : (0 : ℝ) ≤ 15/32)
    (by norm_num) hq hnd (by norm_num : (1/40 : ℝ) ≤ 1)
  have hargs : (n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2 = 16*t^2/a^2 := by
    convert hP.normalizedThirdMoment_cutoff_identity hn0 4 t using 1 <;> ring
  have hexp : Real.exp (-(1-1/40)*(n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2*(15/32)) ≤
      Real.exp (-7*t^2/a^2) := by
    apply Real.exp_le_exp.mpr
    have hh : -(1-1/40)*(n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2*(15/32) =
        -(117/16)*(t^2/a^2) := by rw [show -(1-1/40)*(n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2*(15/32) =
          -(1-1/40)*((n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2)*(15/32) by ring, hargs]; ring
    rw [hh]
    have hnonneg : 0 ≤ t^2/a^2 := by positivity
    convert mul_le_mul_of_nonneg_right (show -(117/16 : ℝ) ≤ -7 by norm_num)
      hnonneg using 1; ring
  have hcoef : (n : ℝ)*(thirdAbsoluteMoment P*|((4/thirdAbsoluteMoment P)*t)|^3/6+
      ((4/thirdAbsoluteMoment P)*t)^4/8)/a ≤ ((32/3)*t^3+10*t^4)/a^3 := by
    rw [abs_of_nonneg (by have := hP.thirdAbsoluteMoment_pos; positivity),
      normalized_cubic_quartic_error_identity ha hP.thirdAbsoluteMoment_pos
        (normalizedThirdMoment_sq_identity P hn0)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h32 : 32/thirdAbsoluteMoment P^2 ≤ (10 : ℝ) := by
      apply (div_le_iff₀ (sq_pos_of_pos hP.thirdAbsoluteMoment_pos)).mpr
      nlinarith [sq_nonneg (thirdAbsoluteMoment P-37/20)]
    nlinarith [mul_le_mul_of_nonneg_right h32 (pow_nonneg ht.1 4)]
  have hb := div_le_div_of_nonneg_right hbound ha.le
  have hleft : -(n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2/2 =
      -(n : ℝ)*(4/thirdAbsoluteMoment P)^2*t^2/2 := by ring
  rw [hleft] at hb
  have hb' : ‖marginalCharFun P ((4/thirdAbsoluteMoment P)*t)^n -
        (Real.exp (-(n : ℝ)*(4/thirdAbsoluteMoment P)^2*t^2/2) : ℂ)‖ / a ≤
      ((n : ℝ)*(thirdAbsoluteMoment P*|((4/thirdAbsoluteMoment P)*t)|^3/6+
        ((4/thirdAbsoluteMoment P)*t)^4/8)/a)*
        Real.exp (-(1-1/40)*(n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2*(15/32)) := by
    convert hb using 1; ring
  exact hb'.trans (mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity))

/-- The entire high interval has a common decaying exponential majorant. -/
theorem StandardizedLaw.smallRatio_high_modulus
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (hr : (37/20 : ℝ) ≤ thirdAbsoluteMoment P)
    {t : ℝ} (ht : t ∈ Set.Icc (1/20 : ℝ) 1) :
    ‖marginalCharFun P ((4/thirdAbsoluteMoment P)*t)‖^n ≤
      Real.exp (-(81/43750)/normalizedThirdMoment P n^2) := by
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hb := hP.norm_marginalCharFun_pow_le_exp_of_profile_lower
    hP.smallRatio_surrogate_bound (hP.smallRatio_profile_floor hr ht0) n
  rw [norm_pow] at hb
  refine hb.trans (Real.exp_le_exp.mpr ?_)
  have hid : (n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2 =
      16*t^2/normalizedThirdMoment P n^2 := by
    convert hP.normalizedThirdMoment_cutoff_identity hn 4 t using 1 <;> ring
  rw [show -(n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2*fourierProfileQ ((228/37)*t) =
    -((n : ℝ)*((4/thirdAbsoluteMoment P)*t)^2)*fourierProfileQ ((228/37)*t) by ring, hid]
  have hp := smallRatio_sq_mul_profile_high ht
  have ha : 0 < normalizedThirdMoment P n^2 := sq_pos_of_pos (hP.normalizedThirdMoment_pos hn)
  calc
    -(16*t^2/normalizedThirdMoment P n^2)*fourierProfileQ ((228/37)*t) =
        (-16*(t^2*fourierProfileQ ((228/37)*t)))/normalizedThirdMoment P n^2 := by ring
    _ ≤ -(81/43750)/normalizedThirdMoment P n^2 :=
      div_le_div_of_nonneg_right (by linarith) ha.le

end BerryEsseen
