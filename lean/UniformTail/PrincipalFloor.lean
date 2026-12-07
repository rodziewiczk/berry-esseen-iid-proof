module

public import UniformTail.PeriodFloor
public import integration.FourierPeriodsFrom

/-! The principal half-period uses a chord in squared frequency.
After integration the sample size appears only in the exponential and
the decreasing rational Gaussian tail factor. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set BerryEsseen Sharp.HighFrequency
namespace Sharp.UniformTail

def principalCheck (N : ℕ) (α d τ : ℚ) : Bool :=
  if τ < (22/7)/d then decayFloorCheck N (α*chordBottom τ d) else true

theorem principal_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {α d τ : ℚ} (ha : 0 < α) (hd : 0 < d) (ht : 0 < τ)
    (safe : principalCheck N α d τ) {D : ℝ} (hD : (d:ℝ) ≤ D) :
    Real.sqrt (n:ℝ)*(∫ t in Ioc (τ:ℝ) (Real.pi/D), periodKernelAt n α D t) ≤ (principalPeriodAt N α d τ:ℝ) := by
  have n0 := hN.trans_le hn
  have hr : 0 < (τ:ℝ) := by exact_mod_cast ht
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have ar : 0 < (α:ℝ) := by exact_mod_cast ha
  let T : ℚ := (22/7)/d
  have actual : Real.pi/D ≤ (T:ℝ) := by
    change _ ≤ (((22/7)/d:ℚ):ℝ)
    push_cast
    apply (div_le_div_of_nonneg_left Real.pi_pos.le dr hD).trans
    exact div_le_div_of_nonneg_right (by linarith only [Real.pi_lt_d20]) dr.le
  unfold principalPeriodAt
  dsimp only
  by_cases gate : τ < T
  · rw [ite_eq_left gate]
    let a := chordBottom τ d
    let r := (1-a)/(T^2-τ^2)
    let c : ℝ := (n:ℝ)*(α:ℝ)*(r:ℝ)
    let e := Real.exp (-((n:ℝ)*(α:ℝ)*(a:ℝ))+c*(τ:ℝ)^2)
    have a₀ : 0 < a := (bottom_bounds ht hd).1
    have r₀ : 0 < r := div_pos (sub_pos.mpr (bottom_bounds ht hd).2)
      (sub_pos.mpr (pow_lt_pow_left₀ gate ht.le (by decide)))
    have rr : 0 < (r:ℝ) := by exact_mod_cast r₀
    have c₀ : 0 < c := by dsimp [c]; positivity
    have ie : IntegrableOn (fun u => e*(Real.exp (-c*u^2)/u^3)) (Ioi (τ:ℝ)) :=
      (integrableOn_exp_neg_mul_sq_div_cube c₀ hr).const_mul e
    have bound : (∫ u in Ioc (τ:ℝ) (Real.pi/D), periodKernelAt n α D u) ≤
        ∫ u in Ioi (τ:ℝ), e*(Real.exp (-c*u^2)/u^3) := by
      apply (setIntegral_mono_on ((periodKernel_integrable n ar.le hr).mono_set Ioc_subset_Ioi_self)
        (ie.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc _).trans
      · apply setIntegral_mono_set ie _ Ioc_subset_Ioi_self.eventuallyLE
        filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(τ:ℝ)))] with u hu
        have u₀ := hr.trans hu
        exact mul_nonneg (Real.exp_pos _).le (div_nonneg (Real.exp_pos _).le (pow_pos u₀ 3).le)
      · intro u hu
        have chord := principal_chord ht hd hD hu.1 hu.2
        change (a:ℝ)+((1-(a:ℝ))/((T:ℝ)^2-(τ:ℝ)^2))*(u^2-(τ:ℝ)^2) ≤ _ at chord
        have rCast : (r:ℝ)=(1-(a:ℝ))/((T:ℝ)^2-(τ:ℝ)^2) := by dsimp only [r]; push_cast; rfl
        rw [←rCast] at chord
        have ex : -(n:ℝ)*(α:ℝ)*Real.sin (u*D/2)^2 ≤ -((n:ℝ)*(α:ℝ)*(a:ℝ))+c*(τ:ℝ)^2+(-c*u^2) := by
          dsimp only [c]
          nlinarith only [mul_le_mul_of_nonneg_left chord (by positivity : 0 ≤ (n:ℝ)*(α:ℝ))]
        dsimp only [periodKernelAt,e]; rw [←mul_div_assoc,←Real.exp_add]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ex) (pow_pos (hr.trans hu.1) 3).le
    rw [integral_const_mul] at bound
    have b := bound.trans (mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sq_div_cube_le_rationalL c₀ hr) (Real.exp_pos _).le)
    apply (mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg (n:ℝ))).trans
    have cancel : e*Real.exp (-c*(τ:ℝ)^2) = Real.exp (-((n:ℝ)*(α:ℝ)*(a:ℝ))) := by
      unfold e; rw [←Real.exp_add]; congr 1; ring
    have safe' : decayFloorCheck N (α*a) := by
      unfold principalCheck at safe
      change (if τ < T then decayFloorCheck N (α*a) else true) = true at safe
      rwa [ite_eq_left gate] at safe
    have price := decay_at_floor hN hn safe'
    push_cast at price
    change _ ≤ ((decayAt N (α*a)*tailFactor ((N:ℚ)*α*r*τ^2)/(2*τ^2):ℚ):ℝ)
    let cN : ℝ := (N:ℝ)*(α:ℝ)*(r:ℝ)
    have order : cN*(τ:ℝ)^2 ≤ c*(τ:ℝ)^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) ar.le) rr.le) (sq_nonneg _)
    have small : 0 ≤ cN*(τ:ℝ)^2 := by dsimp [cN]; positivity
    have Lpos := (highTailRationalL_pos (mul_nonneg c₀.le (sq_nonneg (τ:ℝ)))).le
    have tail := antitoneOn_highTailRationalL small (small.trans order) order
    have num := mul_le_mul price tail Lpos ((by positivity : 0 ≤ Real.sqrt (n:ℝ)*Real.exp (-((n:ℝ)*((α:ℝ)*(a:ℝ))))).trans price)
    have dc : ((tailFactor ((N:ℚ)*α*r*τ^2):ℚ):ℝ) = highTailRationalL (cN*(τ:ℝ)^2) := by
      dsimp only [tailFactor,highTailRationalL,cN]; push_cast; rfl
    calc
      _ = (Real.sqrt (n:ℝ)*(e*Real.exp (-c*(τ:ℝ)^2))*highTailRationalL (c*(τ:ℝ)^2))/(2*(τ:ℝ)^2) := by ring
      _ ≤ _ := by
        rw [cancel]; push_cast; rw [dc]; apply div_le_div_of_nonneg_right _ (by positivity)
        rw [show -((n:ℝ)*(α:ℝ)*(a:ℝ))= -((n:ℝ)*((α:ℝ)*(a:ℝ))) by ring]
        exact num
  · rw [ite_eq_right gate]
    have cap : (T:ℝ) ≤ (τ:ℝ) := by exact_mod_cast (le_of_not_gt gate : T ≤ τ)
    rw [Ioc_eq_empty_of_le (actual.trans cap),setIntegral_empty,mul_zero,Rat.cast_zero]

theorem fixed_periods_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {α d τ : ℚ} (ha : 0 < α) (hd : 0 < d) (ht : 0 < τ)
    (posSafe : decayFloorCheck N (α/2)) (safe : principalCheck N α d τ) {D : ℝ} (hD : (d:ℝ) ≤ D) :
    Real.sqrt (n:ℝ)*(∫ t in Ioi (τ:ℝ), periodKernelAt n α D t) ≤
      (principalPeriodAt N α d τ:ℝ) + D^2*(positivePeriodsAt N α 1:ℝ) := by
  have hr : 0 < (τ:ℝ) := by exact_mod_cast ht
  have dr : 0 < (d:ℝ) := by exact_mod_cast hd
  have ar : 0 ≤ (α:ℝ) := by exact_mod_cast ha.le
  let mid := Real.pi/D
  have mid₀ : 0 < mid := div_pos Real.pi_pos (dr.trans_le hD)
  have pos := positive_periods_at_floor hN hn ha posSafe (dr.trans_le hD)
  have start := principal_at_floor hN hn ha hd ht safe hD
  by_cases earlier : (τ:ℝ) ≤ mid
  · have it := periodKernel_integrable n (D:=D) ar hr
    rw [←Ioc_union_Ioi_eq_Ioi earlier,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (it.mono_set Ioc_subset_Ioi_self) (it.mono_set (Ioi_subset_Ioi earlier)),mul_add]
    exact add_le_add start pos
  · have before : mid ≤ (τ:ℝ) := le_of_not_ge earlier
    rw [Ioc_eq_empty_of_le before,setIntegral_empty,mul_zero] at start
    have drop : (∫ t in Ioi (τ:ℝ), periodKernelAt n α D t) ≤ ∫ t in Ioi mid, periodKernelAt n α D t := by
      apply setIntegral_mono_set (periodKernel_integrable n ar mid₀) _ (Ioi_subset_Ioi before).eventuallyLE
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=mid))] with u hu
      exact div_nonneg (Real.exp_pos _).le (pow_pos (mid₀.trans hu) 3).le
    linarith only [mul_le_mul_of_nonneg_left drop (Real.sqrt_nonneg (n:ℝ)),pos,start]

theorem from_cutoff_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {E : Set (ℝ × ℝ)} {α S d τ : ℚ} (ev : PairBounds P E α S d) (ht : 0 < τ)
    (posSafe : decayFloorCheck N (α/2)) (safe : principalCheck N α d τ) :
    scaledMarginalTailAt n P τ ≤ (periodsFromAt N α S d τ:ℝ) := by
  have n0 := hN.trans_le hn
  have hr : 0 < (τ:ℝ) := by exact_mod_cast ht
  let A : ℝ := principalPeriodAt N α d τ
  let B : ℝ := positivePeriodsAt N α 1
  have nonneg (j : ℕ) : 0 ≤ periodMoment j ((n:ℝ)*(α:ℝ)) := by
    apply mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) _)
    intro x hx; exact mul_nonneg (pow_nonneg hx.1 _) (Real.exp_pos _).le
  have prices := period_moments_at_floor hN hn ev.positive posSafe
  have h₀ := (mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (nonneg 0)).trans prices.1
  have h₂ := (mul_nonneg (Real.sqrt_nonneg (n:ℝ)) (nonneg 2)).trans prices.2
  have b₀ : 0 ≤ B := by dsimp [B,positivePeriodsAt]; push_cast; positivity
  have rt : 0 < Real.sqrt (n:ℝ) := by positivity
  have bound := ev.average n law hr (B:=B/Real.sqrt (n:ℝ)) (A:=A/Real.sqrt (n:ℝ)) (div_nonneg b₀ rt.le)
    (fun D hD => by
      have h := fixed_periods_at_floor hN hn ev.positive ev.distance_pos ht posSafe safe hD
      have div := (le_div_iff₀ rt).mpr (by simpa only [mul_comm (Real.sqrt (n:ℝ)) _] using h)
      apply div.trans_eq; dsimp [A,B]; ring)
  change Real.sqrt (n:ℝ)*_ ≤ _
  apply (mul_le_mul_of_nonneg_left bound rt.le).trans_eq
  dsimp only [A,B,periodsFromAt,positivePeriodsAt]; push_cast; field_simp [rt.ne']; ring

end Sharp.UniformTail
#print axioms Sharp.UniformTail.from_cutoff_at_floor
