module

public import UniformTail.DecayFloor
public import integration.FourierPositivePeriods
import all integration.FourierPeriodMoments
import all integration.FourierPositivePeriods

/-! Scale by the square root of the actual sample size first. The
Gaussian mass of a rescaled period is then independent of n; the two
remaining moment bounds decrease as n increases. -/

@[expose] public section
noncomputable section
open Real MeasureTheory Set BerryEsseen Sharp.HighFrequency
namespace Sharp.UniformTail

theorem period_moments_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {α : ℚ} (ha : 0 < α) (safe : decayFloorCheck N (α/2)) :
    Real.sqrt (n:ℝ)*periodMoment 0 ((n:ℝ)*(α:ℝ)) ≤ ((periodPricesAt N α).mass:ℝ) ∧
    Real.sqrt (n:ℝ)*periodMoment 2 ((n:ℝ)*(α:ℝ)) ≤ ((periodPricesAt N α).second:ℝ) := by
  let s : ℝ := (n:ℝ)*(α:ℝ)
  let t : ℝ := (N:ℝ)*(α:ℝ)
  have a : (0:ℝ) < α := by exact_mod_cast ha
  have n0 : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have t0 : 0 < t := mul_pos (Nat.cast_pos.mpr hN) a
  have st : t ≤ s := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) a.le
  have s0 := t0.trans_le st
  obtain ⟨mass,second⟩ := HighFrequency.moment_bounds s0
  let G := Real.sqrt (Real.pi/(8*s))
  let common := RationalRoot.upper ((22/7)/(8*α))
  have p := HighFrequency.sqrt_upper (x:=(22/7)/(8*α)) (by positivity)
  push_cast at p
  have root : Real.sqrt (n:ℝ)*G ≤ (common:ℝ) := by
    rw [show Real.sqrt (n:ℝ)*G = Real.sqrt (Real.pi/(8*(α:ℝ))) by
      dsimp [G,s]; rw [←Real.sqrt_mul (by positivity : 0 ≤ (n:ℝ))]; congr 1; field_simp]
    exact (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (show Real.pi ≤ 22/7 by linarith only [Real.pi_lt_d20])
      (by positivity))).trans p
  have decay := decay_at_floor hN hn safe
  push_cast at decay
  have ex : Real.sqrt (n:ℝ)*Real.exp (-s/2) ≤ (decayAt N (α/2):ℝ) := by
    dsimp [s]; rwa [show -((n:ℝ)*(α:ℝ))/2 = -((n:ℝ)*((α:ℝ)/2)) by ring]
  have dec0 := (by positivity : 0 ≤ Real.sqrt (n:ℝ)*Real.exp (-s/2)).trans ex
  have mono {k : ℝ} (hk : 0 ≤ k) : k/s ≤ k/t := div_le_div_of_nonneg_left hk t0 st
  have mono16 : (1:ℝ)/(16*s) ≤ 1/(16*t) := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (mul_le_mul_of_nonneg_left st (by norm_num))
  have mono8 : (3:ℝ)/(8*s^2) ≤ 3/(8*t^2) := div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t0.le st 2) (by norm_num))
  have main : Real.sqrt (n:ℝ)*(G/(16*s)) ≤ (common:ℝ)/(16*t) := by
    rw [←mul_div_assoc]
    exact div_le_div₀ ((by positivity : 0 ≤ Real.sqrt (n:ℝ)*G).trans root) root (by positivity)
      (mul_le_mul_of_nonneg_left st (by norm_num))
  have combine {X A B q b : ℝ} (h : X ≤ A+Real.exp (-s/2)*B)
      (hA : Real.sqrt (n:ℝ)*A ≤ q) (hB : 0 ≤ B) (order : B ≤ b) :
      Real.sqrt (n:ℝ)*X ≤ q+(decayAt N (α/2):ℝ)*b := by
    apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
    rw [mul_add,←mul_assoc]
    exact add_le_add hA (mul_le_mul ex order hB dec0)
  unfold periodPricesAt
  push_cast
  exact ⟨combine mass root (le_min (by norm_num) (by positivity)) (min_le_min_left _ (mono (by norm_num))),
    combine second main (le_min (by norm_num) (by positivity)) (min_le_min_left _ (add_le_add mono16 mono8))⟩

theorem positive_periods_at_floor {N n : ℕ} (hN : 0 < N) (hn : N ≤ n) {α : ℚ} (ha : 0 < α) (safe : decayFloorCheck N (α/2)) {D : ℝ} (hD : 0 < D) :
    Real.sqrt (n:ℝ)*(∫ t in Ioi (Real.pi/D), periodKernelAt n α D t) ≤ D^2*(positivePeriodsAt N α 1:ℝ) := by
  have h := HighFrequency.all_periods n ha hD
  dsimp only at h
  rw [show 2*Real.pi/D/2=Real.pi/D by ring] at h
  have prices := period_moments_at_floor hN hn ha safe
  let q := periodPricesAt N α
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

end Sharp.UniformTail
#print axioms Sharp.UniformTail.positive_periods_at_floor
