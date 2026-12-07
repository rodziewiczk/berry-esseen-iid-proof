module

public import BerryEsseen.Analysis.TaylorRemainderBounds
public import Mathlib.Tactic.FieldSimp

/-! Gaussian support estimates selected from Berry-Esseen_Lean at 7be87bb. -/

@[expose] public section
noncomputable section
open MeasureTheory Set BerryEsseen
namespace Sharp

private theorem integral_power_left (a b C : ℝ) (k : ℕ) :
    (∫ t in a..b, C * (t-a)^k) = C * (b-a)^(k+1)/(k+1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd (x : ℝ) : HasDerivAt
      (fun t : ℝ => C * (t-a)^(k+1)/(k+1)) (C*(x-a)^k) x := by
    convert ((((hasDerivAt_id x).sub_const a).pow (k+1)).const_mul C).div_const
      ((k : ℝ)+1) using 1
    · rfl
    · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, id_eq]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => C*(t-a)^k) by fun_prop).intervalIntegrable a b)]
  simp

private theorem integral_power_right (a b C : ℝ) (k : ℕ) :
    (∫ t in a..b, C * (b-t)^k) = C * (b-a)^(k+1)/(k+1) := by
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  have hd (x : ℝ) : HasDerivAt
      (fun t : ℝ => -(C * (b-t)^(k+1)/(k+1))) (C*(b-x)^k) x := by
    convert (((((hasDerivAt_id x).const_sub b).pow (k+1)).const_mul C).div_const
      ((k : ℝ)+1)).neg using 1
    · rfl
    · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, mul_neg_one, id_eq]
      field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun t : ℝ => C*(b-t)^k) by fun_prop).intervalIntegrable a b)]
  simp

private theorem abs_sub_le_of_deriv_power {f f' : ℝ → ℝ} (a b C : ℝ) (k : ℕ)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f' t) t)
    (hc : ContinuousOn f' (uIcc a b))
    (hb : ∀ t ∈ uIcc a b, |f' t| ≤ C*|t-a|^k) :
    |f b-f a| ≤ C*|b-a|^(k+1)/(k+1) := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hf hc.intervalIntegrable]
  rcases le_total a b with hab | hba
  · rw [uIcc_of_le hab] at hb
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f := f') (g := fun t => C*(t-a)^k) (μ := volume) hab
      (Filter.Eventually.of_forall (fun t ht => by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
          using hb t ⟨ht.1.le, ht.2⟩))
      ((show Continuous (fun t : ℝ => C*(t-a)^k) by fun_prop).intervalIntegrable a b)
    simpa only [Real.norm_eq_abs, integral_power_left,
      abs_of_nonneg (sub_nonneg.mpr hab)] using h
  · rw [uIcc_of_ge hba] at hb
    rw [intervalIntegral.integral_symm, abs_neg]
    have h := intervalIntegral.norm_integral_le_of_norm_le
      (f := f') (g := fun t => C*(a-t)^k) (μ := volume) hba
      (Filter.Eventually.of_forall (fun t ht => by
        simpa only [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub]
          using hb t ⟨ht.1.le, ht.2⟩))
      ((show Continuous (fun t : ℝ => C*(a-t)^k) by fun_prop).intervalIntegrable b a)
    simpa only [Real.norm_eq_abs, integral_power_right,
      abs_of_nonpos (sub_nonpos.mpr hba), neg_sub] using h

private theorem abs_third_order_remainder_le {f f₁ f₂ f₃ f₄ : ℝ → ℝ} (a b M : ℝ)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ uIcc a b, HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ uIcc a b, HasDerivAt f₂ (f₃ t) t)
    (hf₃ : ∀ t ∈ uIcc a b, HasDerivAt f₃ (f₄ t) t)
    (hM : ∀ t ∈ uIcc a b, |f₄ t| ≤ M) :
    |f b-f a-(b-a)*f₁ a-(b-a)^2/2*f₂ a-(b-a)^3/6*f₃ a| ≤
      M*|b-a|^4/24 := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun x => f x-(x-a)*f₁ a-(x-a)^2/2*f₂ a-(x-a)^3/6*f₃ a)
        (f₁ t-f₁ a-(t-a)*f₂ a-(t-a)^2/2*f₃ a) t := by
    convert (((hf t ht).sub (((hasDerivAt_id t).sub_const a).mul_const (f₁ a))).sub
      (((((hasDerivAt_id t).sub_const a).pow 2).div_const 2).mul_const (f₂ a))).sub
      (((((hasDerivAt_id t).sub_const a).pow 3).div_const 6).mul_const (f₃ a)) using 1
    · rfl
    · dsimp
      ring
  have hc : ContinuousOn (fun t => f₁ t-f₁ a-(t-a)*f₂ a-(t-a)^2/2*f₃ a)
      (uIcc a b) :=
    (((HasDerivAt.continuousOn hf₁).sub continuousOn_const).sub (by fun_prop)).sub
      (by fun_prop)
  have hb (t : ℝ) (ht : t ∈ uIcc a b) :
      |f₁ t-f₁ a-(t-a)*f₂ a-(t-a)^2/2*f₃ a| ≤ (M/6)*|t-a|^3 := by
    have hsub := uIcc_subset_uIcc_left ht
    convert abs_second_order_remainder_le a t M
      (fun x hx => hf₁ x (hsub hx)) (fun x hx => hf₂ x (hsub hx))
      (fun x hx => hf₃ x (hsub hx)) (fun x hx => hM x (hsub hx)) using 1
    ring
  have h := abs_sub_le_of_deriv_power a b (M/6) 3 hd hc hb
  convert h using 1
  · congr 1
    ring
  · norm_num
    ring

theorem abs_fourth_order_remainder_le {f f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} (a b M : ℝ)
    (hf : ∀ t ∈ uIcc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ uIcc a b, HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ uIcc a b, HasDerivAt f₂ (f₃ t) t)
    (hf₃ : ∀ t ∈ uIcc a b, HasDerivAt f₃ (f₄ t) t)
    (hf₄ : ∀ t ∈ uIcc a b, HasDerivAt f₄ (f₅ t) t)
    (hM : ∀ t ∈ uIcc a b, |f₅ t| ≤ M) :
    |f b-f a-(b-a)*f₁ a-(b-a)^2/2*f₂ a-(b-a)^3/6*f₃ a-(b-a)^4/24*f₄ a| ≤
      M*|b-a|^5/120 := by
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt
        (fun x => f x-(x-a)*f₁ a-(x-a)^2/2*f₂ a-(x-a)^3/6*f₃ a-(x-a)^4/24*f₄ a)
        (f₁ t-f₁ a-(t-a)*f₂ a-(t-a)^2/2*f₃ a-(t-a)^3/6*f₄ a) t := by
    convert ((((hf t ht).sub (((hasDerivAt_id t).sub_const a).mul_const (f₁ a))).sub
      (((((hasDerivAt_id t).sub_const a).pow 2).div_const 2).mul_const (f₂ a))).sub
      (((((hasDerivAt_id t).sub_const a).pow 3).div_const 6).mul_const (f₃ a))).sub
      (((((hasDerivAt_id t).sub_const a).pow 4).div_const 24).mul_const (f₄ a)) using 1
    · rfl
    · dsimp
      ring
  have hc : ContinuousOn
      (fun t => f₁ t-f₁ a-(t-a)*f₂ a-(t-a)^2/2*f₃ a-(t-a)^3/6*f₄ a)
      (uIcc a b) :=
    ((((HasDerivAt.continuousOn hf₁).sub continuousOn_const).sub (by fun_prop)).sub
      (by fun_prop)).sub (by fun_prop)
  have hb (t : ℝ) (ht : t ∈ uIcc a b) :
      |f₁ t-f₁ a-(t-a)*f₂ a-(t-a)^2/2*f₃ a-(t-a)^3/6*f₄ a| ≤ (M/24)*|t-a|^4 := by
    have hsub := uIcc_subset_uIcc_left ht
    convert abs_third_order_remainder_le a t M
      (fun x hx => hf₁ x (hsub hx)) (fun x hx => hf₂ x (hsub hx))
      (fun x hx => hf₃ x (hsub hx)) (fun x hx => hf₄ x (hsub hx))
      (fun x hx => hM x (hsub hx)) using 1
    ring
  have h := abs_sub_le_of_deriv_power a b (M/24) 4 hd hc hb
  convert h using 1
  · congr 1
    ring
  · norm_num
    ring

end Sharp
