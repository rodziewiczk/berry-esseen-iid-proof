module

public import Sharp.RationalRoot
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith

/-! Price the variance of one sign from its inward displacement and cubic
residual. Integrating a square with the nonnegative weight W+a avoids
division by the actual variance. In particular it applies to a point mass. -/

@[expose] public section
open MeasureTheory
namespace Sharp.Displacement

/-- Here q is the mass of the sign, V its unnormalized variance, and
J the integral of (W+a)W² over this sign. -/
structure Side (q a u V J : ℝ) : Prop where
  mass : 0 ≤ q
  inward : 0 ≤ a
  cubic : 0 ≤ J
  variance : V ≤ q*a*u
  tangent : ∀ t : ℝ, 2*t*V-t^2*a*q ≤ J

theorem Side.of_centered {μ : Measure ℝ} [IsFiniteMeasure μ] {W : ℝ → ℝ} {a u : ℝ}
    (ha : 0 ≤ a) (supp : ∀ᵐ x ∂μ, -a ≤ W x ∧ W x ≤ u)
    (mean : ∫ x, W x ∂μ = 0) (h1 : Integrable W μ)
    (h2 : Integrable (fun x => W x^2) μ) (h3 : Integrable (fun x => (W x+a)*W x^2) μ) :
    Side (μ.real Set.univ) a u (∫ x, W x^2 ∂μ) (∫ x, (W x+a)*W x^2 ∂μ) := by
  refine ⟨measureReal_nonneg,ha,integral_nonneg_of_ae ?_,?_,?_⟩
  · filter_upwards [supp] with x h
    exact mul_nonneg (by linarith only [h.1]) (sq_nonneg _)
  · have hn : ∀ᵐ x ∂μ, W x^2 ≤ (u-a)*W x + a*u := by
      filter_upwards [supp] with x h
      nlinarith only [mul_nonneg (show 0 ≤ W x+a by linarith only [h.1]) (sub_nonneg.mpr h.2)]
    have integral := integral_mono_ae h2 ((h1.const_mul (u-a)).add (integrable_const (a*u))) hn
    simp only [Pi.add_apply] at integral
    rw [integral_add (h1.const_mul _) (integrable_const _),integral_const_mul,mean,integral_const] at integral
    simp only [smul_eq_mul,mul_zero,zero_add] at integral
    linarith only [integral]
  · intro t
    have hn : ∀ᵐ x ∂μ, (2*t)*W x^2+(2*t*a-t^2)*W x-t^2*a ≤ (W x+a)*W x^2 := by
      filter_upwards [supp] with x h
      nlinarith only [mul_nonneg (show 0 ≤ W x+a by linarith only [h.1]) (sq_nonneg (W x-t))]
    have h := integral_mono_ae (((h2.const_mul (2*t)).add (h1.const_mul (2*t*a-t^2))).sub
      (integrable_const (t^2*a))) h3 hn
    simp only [Pi.add_apply,Pi.sub_apply] at h
    have isum : Integrable (fun x => (2*t)*W x^2+(2*t*a-t^2)*W x) μ :=
      (h2.const_mul _).add (h1.const_mul _)
    rw [integral_sub isum (integrable_const _),
      integral_add (h2.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul,mean,integral_const] at h
    simp only [smul_eq_mul,mul_zero,add_zero] at h
    linarith only [h]

/-- A tangent at t pays 2dt per unit variance. Any unused movement pays
another s, since V ≤ qau. The probability supplied by a strip may be
larger than the true mass q. -/
theorem Side.linear_price {q a u V J : ℝ} (side : Side q a u V J)
    {prob move d t s : ℝ} (hu : 0 ≤ u) (hp : q ≤ prob) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (budget : prob*(d*t^2+s*u) ≤ move) :
    (2*d*t+s)*V ≤ move*a+d*J := by
  have cost := (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ d*t^2+s*u)).trans budget
  have v := mul_le_mul_of_nonneg_left side.variance hs
  have tangent := mul_le_mul_of_nonneg_left (side.tangent t) hd
  nlinarith only [v,tangent,mul_le_mul_of_nonneg_right cost side.inward]

def price (move prob u d : ℚ) : ℚ :=
  let k := move/prob
  if u = 0 then 0
  else if d*u^2 ≤ k then k/u+d*u
  else 2*RationalRoot.lower (k*d)

theorem Side.price_sound {q a V J : ℝ} {move prob u d : ℚ} (side : Side q a (u:ℝ) V J)
    (hp : 0 < prob) (mass : q ≤ (prob:ℝ)) (hm : 0 ≤ move) (hu : 0 ≤ u) (hd : 0 < d) :
    (price move prob u d:ℝ)*V ≤ (move:ℝ)*a+(d:ℝ)*J := by
  have pay {t s : ℚ} (hs : 0 ≤ s) (h : prob*(d*t^2+s*u) ≤ move) :=
    side.linear_price (t := (t:ℝ)) (s := (s:ℝ)) (d := (d:ℝ)) (move := (move:ℝ))
      (by exact_mod_cast hu) mass (by exact_mod_cast hd.le) (by exact_mod_cast hs) (by exact_mod_cast h)
  let k := move/prob
  have kp : k*prob = move := div_mul_cancel₀ _ hp.ne'
  change (((if u = 0 then 0 else if d*u^2 ≤ k then k/u+d*u else 2*RationalRoot.lower (k*d)):ℚ):ℝ)*V ≤ _
  split_ifs with zero edge
  · simp only [Rat.cast_zero,zero_mul]
    exact add_nonneg (mul_nonneg (by exact_mod_cast hm) side.inward)
      (mul_nonneg (by exact_mod_cast hd.le) side.cubic)
  · have upos : 0 < u := lt_of_le_of_ne hu (Ne.symm zero)
    have div : k/u*u = k := div_mul_cancel₀ _ zero
    have slack : 0 ≤ k/u-d*u := by
      apply sub_nonneg.mpr; apply (le_div_iff₀ upos).mpr; linarith only [edge]
    have budget : prob*(d*u^2+(k/u-d*u)*u) ≤ move := by
      rw [← kp]; apply le_of_eq; calc
        _ = prob*(k/u*u) := by ring
        _ = _ := by rw [div,mul_comm]
    have h := pay slack budget
    push_cast at h ⊢
    linarith only [h]
  · let r := RationalRoot.lower (k*d)
    have square : r^2 ≤ k*d := (RationalRoot.brackets (mul_nonneg (div_nonneg hm hp.le) hd.le)).2.1
    have scale : d*(r/d)^2 = r^2/d := by field_simp
    have budget : prob*(d*(r/d)^2+0*u) ≤ move := by
      rw [zero_mul,add_zero,scale,← kp,mul_comm k]
      exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hd).mpr square) hp.le
    have h := pay (show (0:ℚ) ≤ 0 by rfl) budget
    have coef : 2*d*(r/d)+0 = 2*r := by field_simp; ring
    have equal : 2*(d:ℝ)*(↑(r/d):ℝ)+((0:ℚ):ℝ) = ((2*r:ℚ):ℝ) := by exact_mod_cast coef
    rw [equal] at h
    exact h

end Sharp.Displacement
