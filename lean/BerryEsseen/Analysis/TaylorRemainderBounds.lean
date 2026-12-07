module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Ring

/-!
# Sharp low-order Taylor bounds from explicit derivatives

The estimates use the fundamental theorem of calculus and the mean-value
bound for the derivative. Integrating the linear or quadratic majorant retains
the factors 1/2 and 1/6. Derivatives are required only on the displayed closed
interval, so the bounds apply to variance parameters restricted to be positive.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Topology

namespace BerryEsseen

private theorem integral_linear_left (a b M : ℝ) :
    (∫ t in a..b, M * (t-a)) = M * (b-a)^2/2 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => M * (t-a)^2/2) (M*(x-a)) x := by
    convert ((((hasDerivAt_id x).sub_const a).pow 2).const_mul M).div_const 2 using 1
    · rfl
    · dsimp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => M*(t-a)) by fun_prop).intervalIntegrable a b)]
  simp

private theorem integral_linear_right (a b M : ℝ) :
    (∫ t in a..b, M * (b-t)) = M * (b-a)^2/2 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -(M * (b-t)^2/2)) (M*(b-x)) x := by
    convert (((((hasDerivAt_id x).const_sub b).pow 2).const_mul M).div_const 2).neg using 1
    · rfl
    · dsimp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => M*(b-t)) by fun_prop).intervalIntegrable a b)]
  simp

private theorem integral_quadratic_left (a b M : ℝ) :
    (∫ t in a..b, M * (t-a)^2/2) = M * (b-a)^3/6 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => M * (t-a)^3/6) (M*(x-a)^2/2) x := by
    convert ((((hasDerivAt_id x).sub_const a).pow 3).const_mul M).div_const 6 using 1
    · rfl
    · dsimp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => M*(t-a)^2/2) by fun_prop).intervalIntegrable a b)]
  simp

private theorem integral_quadratic_right (a b M : ℝ) :
    (∫ t in a..b, M * (b-t)^2/2) = M * (b-a)^3/6 := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => -(M * (b-t)^3/6)) (M*(b-x)^2/2) x := by
    convert (((((hasDerivAt_id x).const_sub b).pow 3).const_mul M).div_const 6).neg using 1
    · rfl
    · dsimp
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => M*(b-t)^2/2) by fun_prop).intervalIntegrable a b)]
  simp

private theorem first_remainder_eq_integral {f f₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hc : ContinuousOn f₁ (Icc a b)) (c : ℝ) :
    f b - f a - (b-a)*f₁ c = ∫ t in a..b, f₁ t - f₁ c := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun x => f x - (x-a)*f₁ c) (f₁ t - f₁ c) t := by
    convert (hf t ht).sub (((hasDerivAt_id t).sub_const a).mul_const (f₁ c)) using 1
    · rfl
    · simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa [uIcc_of_le hab] using ht))
    ((hc.sub continuousOn_const).intervalIntegrable_of_Icc hab)]
  simp only [sub_self, zero_mul, sub_zero]
  ring

/-- First-order Taylor bound expanded at the left endpoint. All derivatives
are local to the interval; the second derivative need not be continuous. -/
theorem abs_first_order_remainder_le {f f₁ f₂ : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (f₂ t) t)
    (hM : ∀ t ∈ Icc a b, |f₂ t| ≤ M) :
    |f b - f a - (b-a)*f₁ a| ≤ M*(b-a)^2/2 := by
  rw [first_remainder_eq_integral hab hf (HasDerivAt.continuousOn hf₁) a]
  have hb (t : ℝ) (ht : t ∈ Icc a b) : |f₁ t-f₁ a| ≤ M*(t-a) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hf₁ x hx).hasDerivWithinAt)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx)
      (convex_Icc a b) (left_mem_Icc.mpr hab) ht
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1)] using h
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => f₁ t-f₁ a) (g := fun t => M*(t-a)) (μ := volume) hab
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le, ht.2⟩))
    ((show Continuous (fun t : ℝ => M*(t-a)) by fun_prop).intervalIntegrable a b)
  simpa only [Real.norm_eq_abs, integral_linear_left] using h

/-- First-order Taylor bound expanded at the right endpoint. -/
theorem abs_first_order_remainder_right_le {f f₁ f₂ : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (f₂ t) t)
    (hM : ∀ t ∈ Icc a b, |f₂ t| ≤ M) :
    |f b - f a - (b-a)*f₁ b| ≤ M*(b-a)^2/2 := by
  rw [first_remainder_eq_integral hab hf (HasDerivAt.continuousOn hf₁) b]
  have hb (t : ℝ) (ht : t ∈ Icc a b) : |f₁ t-f₁ b| ≤ M*(b-t) := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hf₁ x hx).hasDerivWithinAt)
      (fun x hx => by simpa only [Real.norm_eq_abs] using hM x hx)
      (convex_Icc a b) ht (right_mem_Icc.mpr hab)
    simpa only [Real.norm_eq_abs, abs_sub_comm (f₁ b),
      abs_of_nonneg (sub_nonneg.mpr ht.2)] using h
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => f₁ t-f₁ b) (g := fun t => M*(b-t)) (μ := volume) hab
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le, ht.2⟩))
    ((show Continuous (fun t : ℝ => M*(b-t)) by fun_prop).intervalIntegrable a b)
  simpa only [Real.norm_eq_abs, integral_linear_right] using h

private theorem second_remainder_eq_integral {f f₁ : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hc : ContinuousOn f₁ (Icc a b)) (c d : ℝ) :
    f b - f a - (b-a)*f₁ c - ((b-c)^2-(a-c)^2)/2*d =
      ∫ t in a..b, f₁ t - f₁ c - (t-c)*d := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun x => f x - (x-c)*f₁ c - (x-c)^2/2*d)
        (f₁ t - f₁ c - (t-c)*d) t := by
    convert ((hf t ht).sub (((hasDerivAt_id t).sub_const c).mul_const (f₁ c))).sub
      (((((hasDerivAt_id t).sub_const c).pow 2).div_const 2).mul_const d) using 1
    · rfl
    · dsimp
      ring
  have hc' : ContinuousOn (fun t : ℝ => f₁ t - f₁ c - (t-c)*d) (Icc a b) :=
    (hc.sub continuousOn_const).sub (by fun_prop)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa [uIcc_of_le hab] using ht))
    (hc'.intervalIntegrable_of_Icc hab)]
  ring

/-- The sharp cubic remainder on an ordered interval, expanded at its left
endpoint. Only the displayed derivative chain and third-derivative bound enter. -/
theorem abs_second_order_remainder_le_of_le {f f₁ f₂ f₃ : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ Icc a b, HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ t ∈ Icc a b, |f₃ t| ≤ M) :
    |f b-f a-(b-a)*f₁ a-(b-a)^2/2*f₂ a| ≤ M*(b-a)^3/6 := by
  have hi := second_remainder_eq_integral hab hf (HasDerivAt.continuousOn hf₁) a (f₂ a)
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hi
  rw [hi]
  have hb (t : ℝ) (ht : t ∈ Icc a b) :
      |f₁ t-f₁ a-(t-a)*f₂ a| ≤ M*(t-a)^2/2 := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    exact abs_first_order_remainder_le ht.1
      (fun x hx => hf₁ x (hsub hx)) (fun x hx => hf₂ x (hsub hx))
      (fun x hx => hM x (hsub hx))
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => f₁ t-f₁ a-(t-a)*f₂ a) (g := fun t => M*(t-a)^2/2) (μ := volume) hab
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le, ht.2⟩))
    ((show Continuous (fun t : ℝ => M*(t-a)^2/2) by fun_prop).intervalIntegrable a b)
  simpa only [Real.norm_eq_abs, integral_quadratic_left] using h

/-- The sharp cubic remainder expanded at the right endpoint of an ordered
interval; the evaluated point lies to its left. -/
theorem abs_second_order_remainder_right_le {f f₁ f₂ f₃ : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ Icc a b, HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ t ∈ Icc a b, |f₃ t| ≤ M) :
    |f a-f b-(a-b)*f₁ b-(a-b)^2/2*f₂ b| ≤ M*(b-a)^3/6 := by
  have hi := second_remainder_eq_integral hab hf (HasDerivAt.continuousOn hf₁) b (f₂ b)
  have he : f a-f b-(a-b)*f₁ b-(a-b)^2/2*f₂ b =
      -(∫ t in a..b, f₁ t-f₁ b-(t-b)*f₂ b) := by rw [← hi]; ring
  rw [he, abs_neg]
  have hb (t : ℝ) (ht : t ∈ Icc a b) :
      |f₁ t-f₁ b-(t-b)*f₂ b| ≤ M*(b-t)^2/2 := by
    have hsub : Icc t b ⊆ Icc a b := Icc_subset_Icc_left ht.1
    have h := abs_first_order_remainder_right_le ht.2
      (fun x hx => hf₁ x (hsub hx)) (fun x hx => hf₂ x (hsub hx))
      (fun x hx => hM x (hsub hx))
    rw [show f₁ t-f₁ b-(t-b)*f₂ b = -(f₁ b-f₁ t-(b-t)*f₂ b) by ring, abs_neg]
    exact h
  have h := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => f₁ t-f₁ b-(t-b)*f₂ b) (g := fun t => M*(b-t)^2/2) (μ := volume) hab
    (Filter.Eventually.of_forall (fun t ht => by
      simpa only [Real.norm_eq_abs] using hb t ⟨ht.1.le, ht.2⟩))
    ((show Continuous (fun t : ℝ => M*(b-t)^2/2) by fun_prop).intervalIntegrable a b)
  simpa only [Real.norm_eq_abs, integral_quadratic_right] using h

/-- A cubic Taylor estimate valid for either sign of the displacement.
All hypotheses are restricted to the interval between the two points. -/
theorem abs_second_order_remainder_le {f f₁ f₂ f₃ : ℝ → ℝ} (a b M : ℝ)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ uIcc a b, HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ uIcc a b, HasDerivAt f₂ (f₃ t) t)
    (hM : ∀ t ∈ uIcc a b, |f₃ t| ≤ M) :
    |f b-f a-(b-a)*f₁ a-(b-a)^2/2*f₂ a| ≤ M*|b-a|^3/6 := by
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hf hf₁ hf₂ hM
    simpa only [abs_of_nonneg (sub_nonneg.mpr hab)] using
      abs_second_order_remainder_le_of_le hab hf hf₁ hf₂ hM
  · rw [uIcc_of_ge hba] at hf hf₁ hf₂ hM
    simpa only [abs_of_nonpos (sub_nonpos.mpr hba), neg_sub] using
      abs_second_order_remainder_right_le hba hf hf₁ hf₂ hM

end BerryEsseen
