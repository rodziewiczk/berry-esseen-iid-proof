module

public import integration.FourierPairEvent
import BerryEsseen.Analysis.FourierAnchoredCharFun

/-! A fourth moment bounds the characteristic function on its first arc.
Integrating a supporting quadratic for cosine gives one for sinc.
Squaring by a tangent inequality then needs only two pair moments. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

private theorem sinc_nonneg {a : ℝ} (ha : a ∈ Icc 0 Real.pi) : 0 ≤ Real.sinc a := by
  by_cases h : a = 0
  · simp [h]
  · rw [Real.sinc_of_ne_zero h]
    exact div_nonneg (Real.sin_nonneg_of_mem_Icc ha) ha.1

private theorem sinc_support {a : ℝ} (ha : a ∈ Icc 0 Real.pi) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ v : ℝ,
      Real.sinc a + B*(a^2-v^2) ≤ Real.sinc v := by
  let w (s : ℝ) := Real.sinc (s*a)/2*s^2
  have pos {s : ℝ} (hs : s ∈ Icc 0 1) : s*a ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg hs.1 ha.1, (mul_le_of_le_one_left ha.1 hs.2).trans ha.2⟩
  have wc : Continuous w := by unfold w; fun_prop
  refine ⟨∫ s in (0:ℝ)..1, w s,intervalIntegral.integral_nonneg zero_le_one
    (fun s hs => mul_nonneg (div_nonneg (sinc_nonneg (pos hs)) (by norm_num)) (sq_nonneg s)),?_⟩
  intro v
  have bound : (∫ s in (0:ℝ)..1, Real.cos (s*a)+w s*(a^2-v^2)) ≤
      ∫ s in (0:ℝ)..1, Real.cos (s*v) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous (fun s : ℝ => Real.cos (s*a)+w s*(a^2-v^2))).intervalIntegrable ..)
      ((by fun_prop : Continuous (fun s : ℝ => Real.cos (s*v))).intervalIntegrable ..)
    intro s hs
    have h := cos_add_sinc_mul_sq_ge (pos hs) (s*v)
    dsimp [w]; linarith only [h]
  have cost : IntervalIntegrable (fun s => w s*(a^2-v^2)) volume 0 1 :=
    (wc.mul continuous_const).intervalIntegrable ..
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) ..)
    cost,intervalIntegral.integral_mul_const,
    ←sinc_eq_integral_cos, ←sinc_eq_integral_cos] at bound
  exact bound

/-- For a standardized law and K ≥ μ₄+3, the modulus on the first arc
is bounded by the two-point formula. The squared pair distance has
mean 2 and its second moment is at most 2K. -/
theorem first_arc_modulus {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {u K : ℝ}
    (four : fourthMoment P+3 ≤ K) (hu : 0 ≤ u) (arc : u*Real.sqrt K ≤ 2*Real.pi) :
    ‖marginalCharFun P u‖^2 ≤ 1-4/K*Real.sin (u*Real.sqrt K/2)^2 := by
  let a := u*Real.sqrt K/2
  let k := u/2
  let U (q : ℝ × ℝ) := (q.1-q.2)^2
  have K₀ : 0 < K := by linarith only [law.one_le_fourthMoment h4,four]
  have ha : a ∈ Icc 0 Real.pi := ⟨by dsimp [a]; positivity,by dsimp [a]; linarith only [arc]⟩
  obtain ⟨B,hB,support⟩ := sinc_support ha
  let b := 2*Real.sinc a*B
  have b₀ : 0 ≤ b := mul_nonneg (mul_nonneg (by norm_num) (sinc_nonneg ha)) hB
  have sq_a : a^2=k^2*K := by dsimp [a,k]; rw [div_pow,mul_pow, Real.sq_sqrt K₀.le]; ring
  have hU : Integrable U (pairLaw P) := law.integrable_pair_sub_sq
  have hU₂ : Integrable (fun q => U q^2) (pairLaw P) := by
    simpa [U,←pow_mul] using law.integrable_pair_sub_pow4 h4
  let c := 2*k^2*(Real.sinc a^2+b*a^2)
  let d := 2*b*k^4
  have d₀ : 0 ≤ d := by dsimp [d]; positivity
  have hpoly : Integrable (fun q => 1-(c*U q-d*U q^2)) (pairLaw P) :=
    (integrable_const 1).sub ((hU.const_mul _).sub (hU₂.const_mul _))
  have hcos : Integrable (fun q : ℝ × ℝ => Real.cos (u*(q.1-q.2))) (pairLaw P) :=
    (integrable_const (1:ℝ)).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun q => by simpa using Real.abs_cos_le_one (u*(q.1-q.2)))
  have point (q : ℝ × ℝ) : Real.cos (u*(q.1-q.2)) ≤ 1-(c*U q-d*U q^2) := by
    let v := k*(q.1-q.2)
    have lower := mul_le_mul_of_nonneg_left (support v) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sinc_nonneg ha))
    have tangent : Real.sinc a^2+b*(a^2-v^2) ≤ Real.sinc v^2 := by
      dsimp only [b]; nlinarith only [lower,sq_nonneg (Real.sinc v-Real.sinc a)]
    have weighted := mul_le_mul_of_nonneg_left tangent (show 0 ≤ 2*v^2 by positivity)
    have cosine : Real.cos (2*v)=1-2*v^2*Real.sinc v^2 := by
      rw [Real.cos_two_mul_eq_one_sub,←mul_sinc_eq_sin v]; ring
    rw [show u*(q.1-q.2)=2*v by dsimp [v,k]; ring,cosine]
    dsimp [c,d,U,v] at weighted ⊢
    linarith only [weighted]
  have integral := integral_mono hcos hpoly point
  have diff : Integrable (fun q => c*U q-d*U q^2) (pairLaw P) :=
    (hU.const_mul c).sub (hU₂.const_mul d)
  rw [←norm_marginalCharFun_sq_eq_pairLaw_cos,integral_sub (integrable_const 1)
    diff,integral_sub (hU.const_mul c) (hU₂.const_mul d),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at integral
  have μ₂ : ∫ q, U q ∂pairLaw P = 2 := law.integral_pair_sub_sq
  have μ₄ : (∫ q, U q^2 ∂pairLaw P) ≤ 2*K := by
    simpa [U,←pow_mul,law.integral_pair_sub_pow4 h4] using (show 2*fourthMoment P+6 ≤ 2*K by linarith only [four])
  rw [μ₂] at integral
  have margin : 4/K*Real.sin a^2 = 4*k^2*Real.sinc a^2 := by
    rw [←mul_sinc_eq_sin a,mul_pow,sq_a]; field_simp [K₀.ne']
  change _ ≤ 1-4/K*Real.sin a^2
  rw [margin]
  dsimp only [c,d] at integral
  rw [sq_a] at integral
  have upper := mul_le_mul_of_nonneg_left μ₄ d₀
  dsimp only [d] at upper
  linarith only [upper,integral]

end Sharp.HighFrequency
