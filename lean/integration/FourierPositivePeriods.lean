module

public import integration.FourierPeriodMoments
public import integration.FourierPeriodWeight
public import integration.FourierPairAverage
import Mathlib.Order.SuccPred.IntervalSucc

/-! Sum the inverse-cube-weighted sine kernel over all positive
periods, starting at the first midpoint π/D for a fixed distance D. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

private theorem centered_period {k : ℝ} (hk : 1 ≤ k) (s : ℝ) :
    (∫ x in (-(1/2):ℝ)..1/2, periodDensity s x/(k+x)^3) ≤
      (1/k^3)*periodMoment 0 s + ((340/27)/k^5)*periodMoment 2 s := by
  let F (x : ℝ) := periodDensity s x/(k+x)^3
  have cont {a b : ℝ} (l : -(1/2) ≤ a) (r : a ≤ b) : IntervalIntegrable F volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le r]; refine ContinuousOn.div (by unfold periodDensity; fun_prop) (by fun_prop) ?_
    intro x hx; exact (pow_pos (by linarith only [hk,hx.1,l]) 3).ne'
  have neg := cont (le_refl _) (by norm_num : -(1/2:ℝ) ≤ 0)
  have pos := cont (by norm_num : -(1/2:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/2)
  have reflected : IntervalIntegrable (fun x => F (-x)) volume (0:ℝ) (1/2) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)]
    refine ContinuousOn.div (by dsimp [periodDensity]; fun_prop) (by fun_prop) ?_
    intro x hx; exact (pow_pos (by linarith only [hk,hx.2]) 3).ne'
  change (∫ x in (-(1/2):ℝ)..1/2, F x) ≤ _
  rw [←intervalIntegral.integral_add_adjacent_intervals neg pos]
  have reflection := intervalIntegral.integral_comp_neg (f:=F) (a:=(0:ℝ)) (b:=1/2)
  rw [neg_zero] at reflection
  rw [←reflection,←intervalIntegral.integral_add reflected pos]
  let c := 1/k^3
  let m := (340/27)/k^5
  let G (x : ℝ) := 2*c*periodDensity s x+2*m*(x^2*periodDensity s x)
  have gi : Continuous G := by dsimp [G,periodDensity]; fun_prop
  have bound : (∫ x in (0:ℝ)..1/2, F (-x)+F x) ≤ ∫ x in (0:ℝ)..1/2, G x := by
    apply intervalIntegral.integral_mono_on (by norm_num) (reflected.add pos) (gi.intervalIntegrable ..)
    intro x hx
    have weight := paired_weight hk (by rw [abs_of_nonneg hx.1]; exact hx.2)
    have even : periodDensity s (-x) = periodDensity s x := by simp [periodDensity]
    have d₀ : 0 ≤ periodDensity s x := (Real.exp_pos _).le
    dsimp only [F,G,c,m]; rw [even,←sub_eq_add_neg]
    calc
      _ = ((1/(k-x)^3+1/(k+x)^3)/2)*(2*periodDensity s x) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right weight (mul_nonneg (by norm_num) d₀)).trans_eq (by ring)
  apply bound.trans_eq
  dsimp only [G,periodMoment]
  have one : Continuous (periodDensity s) := by unfold periodDensity; fun_prop
  have two : Continuous (fun x : ℝ => x^2*periodDensity s x) := by unfold periodDensity; fun_prop
  rw [intervalIntegral.integral_add ((one.intervalIntegrable ..).const_mul _) ((two.intervalIntegrable ..).const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]
  simp only [pow_zero,one_mul]; dsimp only [c,m]; ring

private theorem rescale (n : ℕ) {k : ℕ} (hk : 1 ≤ k) {D : ℝ} (hD : 0 < D) (α : ℚ) :
    let L := 2*Real.pi/D
    (∫ t in Ioc (L*((k:ℝ)-1/2)) (L*((k:ℝ)+1/2)), periodKernelAt n α D t) ≤
      1/L^2*((1/(k:ℝ)^3)*periodMoment 0 ((n:ℝ)*(α:ℝ))+
        ((340/27)/(k:ℝ)^5)*periodMoment 2 ((n:ℝ)*(α:ℝ))) := by
  intro L
  have hL : 0 < L := by dsimp [L]; positivity
  have k₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  let f := periodKernelAt n α D
  have changevar := intervalIntegral.integral_comp_mul_add (a:=(-(1/2):ℝ)) (b:=1/2) f hL.ne' (L*(k:ℝ))
  rw [show L * -(1/2)+L*(k:ℝ) = L*((k:ℝ)-1/2) by ring,
      show L*(1/2)+L*(k:ℝ)=L*((k:ℝ)+1/2) by ring,smul_eq_mul] at changevar
  rw [←intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left (by linarith : (k:ℝ)-1/2 ≤ k+1/2) hL.le)]
  have scaled : (∫ t in L*((k:ℝ)-1/2)..L*((k:ℝ)+1/2), f t) =
      ∫ x in (-(1/2):ℝ)..1/2, L*f (L*x+L*k) := by
    rw [intervalIntegral.integral_const_mul,changevar,mul_inv_cancel_left₀ hL.ne']
  rw [scaled]
  have equal : (∫ x in (-(1/2):ℝ)..1/2, L*f (L*x+L*k)) =
      (1/L^2)*∫ x in (-(1/2):ℝ)..1/2, periodDensity ((n:ℝ)*(α:ℝ)) x/((k:ℝ)+x)^3 := by
    rw [←intervalIntegral.integral_const_mul]; apply intervalIntegral.integral_congr
    intro x hx
    have arg : (L*x+L*k)*D/2 = Real.pi*x+(k:ℝ)*Real.pi := by dsimp [L]; field_simp [hD.ne']
    have sine : Real.sin ((L*x+L*k)*D/2)^2=Real.sin (Real.pi*x)^2 := by
      rw [arg,Real.sin_add_nat_mul_pi]
      rcases Nat.even_or_odd' k with ⟨j,rfl|rfl⟩ <;> simp [pow_add,pow_mul]
    dsimp only [f,periodKernelAt,periodDensity]; rw [sine,show L*x+L*(k:ℝ)=L*((k:ℝ)+x) by ring,mul_pow]
    rw [uIcc_of_le (by norm_num : -(1/2:ℝ) ≤ 1/2)] at hx
    have pos : 0 < (k:ℝ)+x := by linarith only [k₁,hx.1]
    field_simp [hL.ne',pos.ne']
  rw [equal]
  exact mul_le_mul_of_nonneg_left (centered_period k₁ _) (by positivity)

theorem periodKernel_integrable (n : ℕ) {α D b : ℝ} (ha : 0 ≤ α) (hb : 0 < b) :
    IntegrableOn (periodKernelAt n α D) (Ioi b) := by
  have meas : Measurable (periodKernelAt n α D) := by unfold periodKernelAt; fun_prop
  apply (integrableOn_inv_cube_Ioi hb).mono' meas.aestronglyMeasurable
  filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=b))] with x hx
  have pos := hb.trans hx
  dsimp only [periodKernelAt]; rw [Real.norm_eq_abs,abs_of_pos (div_pos (Real.exp_pos _) (pow_pos pos 3))]
  apply div_le_div_of_nonneg_right _ (pow_pos pos 3).le
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) ha) (sq_nonneg _))

private theorem all_periods (n : ℕ) {α : ℚ} (ha : 0 < α) {D : ℝ} (hD : 0 < D) :
    let L := 2*Real.pi/D
    let s := (n:ℝ)*(α:ℝ)
    (∫ t in Ioi (L/2), periodKernelAt n α D t) ≤
      1/L^2*((1203/1000)*periodMoment 0 s+(340/27)*(1038/1000)*periodMoment 2 s) := by
  intro L s
  have hL : 0 < L := by dsimp [L]; positivity
  let e (j : ℕ) := L*((j:ℝ)+1/2)
  let S (j : ℕ) := Ioc (e j) (e (j+1))
  have mono : Monotone e := fun _ _ h => mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr h) (le_refl _)) hL.le
  have unbounded : ¬BddAbove (range e) := by
    rintro ⟨B,hB⟩
    obtain ⟨j,hj⟩ := exists_nat_gt (B/L)
    have small := (div_lt_iff₀ hL).mp hj
    have big := hB (mem_range_self j)
    dsimp [e] at big
    nlinarith only [small,big,hL]
  have cover : (⋃ j, S j) = Ioi (L/2) := by
    have h := iUnion_Ioc_map_succ_eq_Ioi (fun j => mono (bot_le : (⊥:ℕ) ≤ j)) unbounded
    simpa [S,e,Nat.succ_eq_add_one,div_eq_mul_inv] using h
  have whole := periodKernel_integrable n (D:=D) (by exact_mod_cast ha.le : (0:ℝ) ≤ α) (half_pos hL)
  have sum := hasSum_integral_iUnion (fun j : ℕ => measurableSet_Ioc (a:=e j) (b:=e (j+1)))
    mono.pairwise_disjoint_on_Ioc_succ (by rwa [←cover] at whole)
  let f (j : ℕ) := (((j+1:ℕ):ℝ)^3)⁻¹
  let g (j : ℕ) := (((j+1:ℕ):ℝ)^5)⁻¹
  have sf : Summable f := summable_inv_succ_cube
  have sg : Summable g := by simpa [g] using summable_inv_succ_sub_pow5 (r:=0) (by norm_num)
  let a := periodMoment 0 s
  let b := (340/27)*periodMoment 2 s
  have momentPos (j : ℕ) : 0 ≤ periodMoment j s := by
    apply mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) _)
    intro x hx; exact mul_nonneg (pow_nonneg hx.1 _) (Real.exp_pos _).le
  have point (j : ℕ) : (∫ t in S j, periodKernelAt n α D t) ≤ (1/L^2)*(f j*a+g j*b) := by
    have h := rescale n (by omega : 1 ≤ j+1) hD α
    change (∫ t in Ioc (L*((j:ℝ)+1/2)) (L*(((j+1:ℕ):ℝ)+1/2)), periodKernelAt n α D t) ≤ _
    rw [show (j:ℝ)+1/2 = ((j+1:ℕ):ℝ)-1/2 by push_cast; ring]
    apply h.trans_eq; dsimp [f,g,a,b,L,s]; ring
  have sums := ((sf.hasSum.mul_right a).add (sg.hasSum.mul_right b)).mul_left (1/L^2)
  have cmp := sum.summable.tsum_le_tsum point sums.summable
  rw [sum.tsum_eq,sums.tsum_eq] at cmp
  change (∫ t in ⋃ j, S j, periodKernelAt n α D t) ≤ _ at cmp
  rw [cover] at cmp
  apply cmp.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have m := mul_le_mul_of_nonneg_right period_series.1 (momentPos 0)
  have n := mul_le_mul_of_nonneg_right period_series.2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 340/27) (momentPos 2))
  dsimp only [f,g,a,b]; linarith only [m,n]

theorem positive_periods_price {n : ℕ} (hn : 0 < n) {α : ℚ} (ha : 0 < α) {D : ℝ} (hD : 0 < D) :
    Real.sqrt (n:ℝ)*(∫ t in Ioi (Real.pi/D), periodKernelAt n α D t) ≤ D^2*(positivePeriodsAt n α 1:ℝ) := by
  have h := all_periods n ha hD
  dsimp only at h
  rw [show 2*Real.pi/D/2=Real.pi/D by ring] at h
  have prices := period_prices hn ha
  let q := periodPricesAt n α
  have major : Real.sqrt (n:ℝ)*((1203/1000)*periodMoment 0 ((n:ℝ)*(α:ℝ))+(340/27)*(1038/1000)*periodMoment 2 ((n:ℝ)*(α:ℝ)))
      ≤ (1203/1000)*(q.mass:ℝ)+(340/27)*(1038/1000)*(q.second:ℝ) := by linarith only [prices.1,prices.2]
  have nonneg (j : ℕ) : 0 ≤ periodMoment j ((n:ℝ)*(α:ℝ)) := by
    apply mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) _)
    intro x hx; exact mul_nonneg (pow_nonneg hx.1 _) (Real.exp_pos _).le
  have denom : 1/(2*Real.pi/D)^2 ≤ D^2/(4*(333/106)^2) := by
    rw [div_pow,one_div_div,mul_pow]
    apply div_le_div_of_nonneg_left (sq_nonneg D) (by norm_num)
    have pi := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 333/106) (by linarith only [Real.pi_gt_d6] : (333/106:ℝ) ≤ Real.pi) 2
    linarith only [pi]
  have total := mul_le_mul denom major (mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (mul_nonneg (by norm_num) (nonneg 0)) (mul_nonneg (by norm_num) (nonneg 2)))) (by positivity)
  apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (n:ℝ))).trans
  dsimp only [positivePeriodsAt,q] at *
  push_cast
  convert total using 1 <;> ring

end Sharp.HighFrequency
