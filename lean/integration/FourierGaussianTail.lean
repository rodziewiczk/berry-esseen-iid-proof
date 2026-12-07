module

public import BerryEsseen.Analysis.FourierHighFrequency
public import integration.FourierSplit

/-! The Gaussian comparison above a positive cutoff. Keeping the lower
endpoint symbolic recovers the factor 1/(6b) at the manuscript cutoff. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

theorem gaussian_tail {n : ℕ} (hn : 0 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M b : ℝ}
    (four : fourthMoment P ≤ M) (hb : 0 < b) :
    (∫ t in Ioi b, ‖edgeworthCharFun P n t‖ / t^3) ≤
      Real.exp (-((n:ℝ)/2)*b^2) *
        (highTailRationalL (((n:ℝ)/2)*b^2)/(2*b^2) + Real.sqrt (M-1)/(6*b)) := by
  let c : ℝ := (n:ℝ)/2
  let k := (n:ℝ)*Real.sqrt (M-1)/(6*b)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨_,skew⟩ := law.abs_thirdSignedMoment_le_sqrt_sub_one h4 four
  have lead := integrableOn_exp_neg_mul_sq_div_cube hc hb
  have first : IntegrableOn (fun t => t * Real.exp (-c*t^2)) (Ioi b) := by
    simpa using integrableOn_pow_mul_exp_neg_mul_sq_Ioi 1 hc hb.le
  have compare (t : ℝ) (ht : b < t) :
      ‖edgeworthCharFun P n t‖/t^3 ≤ Real.exp (-c*t^2)/t^3 + k*(t*Real.exp (-c*t^2)) := by
    have t₀ := hb.trans ht
    have poly := div_le_div_of_nonneg_right (norm_edgeworthCharFun_le P n t₀.le) (pow_nonneg t₀.le 3)
    have ex : -((n:ℝ)*t^2/2) = -c*t^2 := by dsimp [c]; ring
    rw [ex] at poly
    have price : (n:ℝ)*|thirdSignedMoment P|/6 ≤ k*t := by
      have major : (n:ℝ)*|thirdSignedMoment P|/6 ≤ (n:ℝ)*Real.sqrt (M-1)/6 := by gcongr
      apply major.trans
      have step := mul_le_mul_of_nonneg_left ht.le (Real.sqrt_nonneg (M-1))
      dsimp [k]; field_simp [hb.ne']; nlinarith only [step]
    apply poly.trans
    calc
      _ = Real.exp (-c*t^2)/t^3 + ((n:ℝ)*|thirdSignedMoment P|/6)*Real.exp (-c*t^2) := by field_simp [t₀.ne']
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right price (Real.exp_pos (-c*t^2)).le]
  have bound := setIntegral_mono_on (integrableOn_norm_edgeworthCharFun_div_cube P hn hb)
    (lead.fun_add (first.const_mul k)) measurableSet_Ioi (fun t ht => compare t ht)
  rw [integral_add lead (first.const_mul k), integral_const_mul, integral_Ioi_mul_exp_neg_mul_sq hc hb.le] at bound
  apply bound.trans
  apply (add_le_add (integral_exp_neg_mul_sq_div_cube_le_rationalL hc hb) (le_refl _)).trans_eq
  dsimp [c,k]; field_simp

/-- Both parts of the high-frequency remainder are integrated above the
same cutoff. The Gaussian term is counted once for any marginal split. -/
theorem high_le_sum {n : ℕ} (hn : 0 < n) (P : ProbabilityMeasure ℝ) :
    let b : ℝ := LowFrequency.cutoff
    LowFrequency.highIntegralAt n P ≤ (∫ t in Ioi b, ‖marginalCharFun P t‖^n/t^3) +
      ∫ t in Ioi b, ‖edgeworthCharFun P n t‖/t^3 := by
  intro b
  have hb : 0 < b := by norm_num [b,LowFrequency.cutoff]
  have i₁ := integrableOn_norm_marginalCharFun_pow_div_cube P n hb
  have i₂ := integrableOn_norm_edgeworthCharFun_div_cube P hn hb
  have bound := setIntegral_mono_on (integrableOn_norm_compensatedCharDiff_div_cube P hn hb)
    (i₁.fun_add i₂) measurableSet_Ioi (fun t ht => by
      have triangle := norm_sub_le (marginalCharFun P t^n) (edgeworthCharFun P n t)
      rw [norm_pow] at triangle
      simpa only [compensatedCharDiff,add_div] using
        div_le_div_of_nonneg_right triangle (pow_nonneg (hb.trans ht).le 3))
  rw [integral_add i₁ i₂] at bound
  exact bound

end Sharp.HighFrequency
