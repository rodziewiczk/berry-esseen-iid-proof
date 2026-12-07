module

public import integration.FourierFirstArc
public import integration.FourierTailRounding
public import integration.FourierDamping
import BerryEsseen.Analysis.FourierModulusProfile
import BerryEsseen.Analysis.PrawitzSmoothing

/-! Enclose the sine on each admissible first-arc interval, then
integrate the inverse cube exactly against the frozen modulus. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

private theorem folded_sine {x t : ℝ} (hx : 0 ≤ x) (hxt : x ≤ t)
    (hπ : x ≤ Real.pi-t) : x*(1-x^2/6+x^4/120-x^6/5040) ≤ Real.sin t := by
  have septic := septic_le_sin_of_nonneg hx
  have poly : x*(1-x^2/6+x^4/120-x^6/5040) ≤ Real.sin x := by linarith only [septic]
  apply poly.trans
  by_cases left : t ≤ Real.pi/2
  · exact monotoneOn_sin_Icc_zero_pi_div_two ⟨hx,hxt.trans left⟩ ⟨hx.trans hxt,left⟩ hxt
  · rw [←Real.sin_pi_sub t]
    have right : Real.pi-t ≤ Real.pi/2 := by linarith only [le_of_not_ge left]
    exact monotoneOn_sin_Icc_zero_pi_div_two ⟨hx,hπ.trans right⟩ ⟨hx.trans hπ,right⟩ hπ

private theorem power_price (n : ℕ) {f y : ℝ} (hf : 0 ≤ f) (hy : 0 ≤ y) (bound : f^2 ≤ 1-y) :
    f^n ≤ Real.exp (-((n:ℝ)*(y/2+y^2/4))) := by
  let r := y/2+y^2/4
  have exponent : -(y+y^2/2) = -r + -r := by dsimp [r]; ring
  have squared := bound.trans (LowFrequency.one_sub_le_exp hy)
  rw [exponent,Real.exp_add,←sq] at squared
  have single : f ≤ Real.exp (-r) := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.exp_pos _).le squared
  have raised := pow_le_pow_left₀ hf single n
  rw [←Real.exp_nat_mul] at raised
  convert raised using 2
  dsimp [r]; ring

theorem arc_price {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {K l h : ℚ}
    (four : fourthMoment P+3 ≤ (K:ℝ)) (hl : 0 < l) (lh : l ≤ h)
    (gate : h*RationalRoot.upper K < 2*(333/106)) :
    Real.sqrt (n:ℝ)*(∫ u in Ioc (l:ℝ) (h:ℝ), ‖marginalCharFun P u‖^n/u^3) ≤
      (arcPriceAt n K (RationalRoot.lower K) (RationalRoot.upper K) l h:ℝ) := by
  let x := max 0 (min (l*RationalRoot.lower K/2) (min (333/106-h*RationalRoot.upper K/2) (333/212)))
  let p := x*(1-x^2/6+x^4/120-x^6/5040)
  let y := 4*p^2/K
  let r := y/2+y^2/4
  have K₀ : 0 < K := by
    have : (0:ℝ) < K := by linarith only [four,law.one_le_fourthMoment h4]
    exact_mod_cast this
  obtain ⟨root₀,rootSq,_,_⟩ := RationalRoot.brackets K₀.le
  have x₀ : 0 ≤ x := le_max_left ..
  have xmin : x=min (l*RationalRoot.lower K/2) (min (333/106-h*RationalRoot.upper K/2) (333/212)) :=
    max_eq_right (le_min (by positivity) (le_min (by linarith only [gate]) (by norm_num)))
  have x₁ : x ≤ l*RationalRoot.lower K/2 := xmin ▸ min_le_left ..
  have x₂ : x ≤ 333/106-h*RationalRoot.upper K/2 := xmin ▸ (min_le_right ..).trans (min_le_left ..)
  have cap : x ≤ 333/212 := xmin ▸ (min_le_right ..).trans (min_le_right ..)
  have p₀ : 0 ≤ p := by
    have small : x^2 ≤ (333/212:ℚ)^2 := pow_le_pow_left₀ x₀ cap 2
    have extra := mul_nonneg (show 0 ≤ x^4 by positivity) (show 0 ≤ 42-x^2 by linarith only [small])
    exact mul_nonneg x₀ (by nlinarith only [small,extra])
  have y₀ : 0 ≤ y := div_nonneg (by positivity) K₀.le
  have r₀ : 0 ≤ r := by dsimp [r]; positivity
  have lr : 0 < (l:ℝ) := by exact_mod_cast hl
  have hr : (l:ℝ) ≤ (h:ℝ) := by exact_mod_cast lh
  have sq := Real.sqrt_nonneg (K:ℝ)
  have lower : (RationalRoot.lower K:ℝ) ≤ Real.sqrt (K:ℝ) :=
    (Real.le_sqrt (by exact_mod_cast root₀) (by exact_mod_cast K₀.le)).mpr (by exact_mod_cast rootSq)
  have bound (u : ℝ) (hu : u ∈ Ioc (l:ℝ) (h:ℝ)) :
      ‖marginalCharFun P u‖^n ≤ Real.exp (-((n:ℝ)*(r:ℝ))) := by
    have u₀ := lr.trans hu.1
    have low := mul_le_mul hu.1.le lower (by exact_mod_cast root₀) u₀.le
    have high := mul_le_mul hu.2 (sqrt_upper K₀.le) sq (lr.le.trans hr)
    have loAngle := (Rat.cast_le (K:=ℝ)).mpr x₁
    have hiAngle := (Rat.cast_le (K:=ℝ)).mpr x₂
    have gg := (Rat.cast_lt (K:=ℝ)).mpr gate
    push_cast at loAngle hiAngle gg
    have folded := folded_sine (x:=(x:ℝ)) (t:=u*Real.sqrt (K:ℝ)/2) (by exact_mod_cast x₀)
      (by linarith only [low,loAngle]) (by linarith only [high,hiAngle,Real.pi_gt_d20])
    have price : (p:ℝ) ≤ Real.sin (u*Real.sqrt (K:ℝ)/2) := by simpa [p] using folded
    have lost := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by exact_mod_cast p₀) price 2)
      (show 0 ≤ 4/(K:ℝ) by exact div_nonneg (by norm_num) (by exact_mod_cast K₀.le))
    have modulus := first_arc_modulus law h4 four u₀.le (by linarith only [high,gg,Real.pi_gt_d20])
    have localBound : ‖marginalCharFun P u‖^2 ≤ 1-(y:ℝ) := by
      dsimp only [y]; push_cast
      rw [show 4*(p:ℝ)^2/(K:ℝ)=4/(K:ℝ)*(p:ℝ)^2 by ring]
      exact modulus.trans (sub_le_sub_left lost 1)
    simpa [r] using power_price n (norm_nonneg _) (by exact_mod_cast y₀) localBound
  let e := Real.exp (-((n:ℝ)*(r:ℝ)))
  have integral := setIntegral_mono_on
    ((integrableOn_norm_marginalCharFun_pow_div_cube P n lr).mono_set Ioc_subset_Ioi_self)
    (((integrableOn_inv_cube_Ioi lr).mono_set (show Ioc (l:ℝ) (h:ℝ) ⊆ Ioi (l:ℝ) from Ioc_subset_Ioi_self)).const_mul e)
    measurableSet_Ioc (fun u hu => show ‖marginalCharFun P u‖^n/u^3 ≤ e*(1/u^3) by
      rw [mul_one_div]; exact div_le_div_of_nonneg_right (bound u hu) (pow_pos (lr.trans hu.1) 3).le)
  rw [integral_const_mul,integral_Ioc_inv_cube_eq_zpow lr hr] at integral
  simp only [zpow_neg,zpow_ofNat,←one_div] at integral
  have ww : 0 ≤ (1/(l:ℝ)^2-1/(h:ℝ)^2)/2 :=
    div_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (sq_pos_of_pos lr)
      (pow_le_pow_left₀ lr.le hr 2))) (by norm_num)
  apply (mul_le_mul_of_nonneg_left integral (Real.sqrt_nonneg (n:ℝ))).trans
  rw [←mul_assoc]
  have scaled := mul_le_mul_of_nonneg_right (decay_sound hn r₀) ww
  change _ ≤ ((decayAt n r*(1/l^2-1/h^2)/2:ℚ):ℝ)
  push_cast; apply scaled.trans_eq; ring

end Sharp.HighFrequency
