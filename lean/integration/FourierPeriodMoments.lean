module

public import integration.FourierTailRounding
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv

/-! The two moments of a full sine period. On the central quarter the
sine dominates a line through zero. On the outer quarter its square
dominates 2x. The latter bound can be integrated, or frozen at 1/2. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

def periodDensity (s x : ℝ) : ℝ := Real.exp (-s * Real.sin (Real.pi*x)^2)

def periodMoment (j : ℕ) (s : ℝ) : ℝ := 2 * ∫ x in (0:ℝ)..1/2, x^j * periodDensity s x

private theorem central_sine {x : ℝ} (hx : x ∈ Icc 0 (1/4:ℝ)) :
    8*x^2 ≤ Real.sin (Real.pi*x)^2 := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0:ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
    (show Real.pi/4 ∈ Icc 0 Real.pi from ⟨by positivity,by linarith only [Real.pi_pos]⟩)
    (show 0 ≤ 1-4*x by linarith only [hx.2])
    (show 0 ≤ 4*x by linarith only [hx.1]) (show 1-4*x+4*x=1 by ring)
  simp only [smul_eq_mul,Real.sin_zero,mul_zero,zero_add,Real.sin_pi_div_four] at h
  rw [show 4*x*(Real.pi/4) = Real.pi*x by ring] at h
  have hs := pow_le_pow_left₀ (mul_nonneg (by linarith only [hx.1]) (by positivity)) h 2
  nlinarith only [hs,show (4*x*(Real.sqrt 2/2))^2 = 8*x^2 by
    ring_nf; rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; ring]

private theorem outer_sine {x : ℝ} (hx : x ∈ Icc (1/4:ℝ) (1/2)) :
    2*x ≤ Real.sin (Real.pi*x)^2 := by
  have h := Real.le_sin_mul (x:=4*x-1) (by linarith only [hx.1]) (by linarith only [hx.2])
  rw [show Real.pi/2*(4*x-1) = 2*(Real.pi*x)-Real.pi/2 by ring,Real.sin_sub] at h
  simp only [Real.cos_pi_div_two,Real.sin_pi_div_two,mul_zero,mul_one,zero_sub] at h
  linarith only [h,Real.cos_two_mul_eq_one_sub (Real.pi*x)]

private theorem core {s : ℝ} (hs : 0 < s) (j : ℕ) :
    (∫ x in (0:ℝ)..1/4, x^j*periodDensity s x) ≤ ∫ x in Ioi (0:ℝ), x^j*Real.exp (-(8*s)*x^2) := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1/4)]
  have major := integrableOn_pow_mul_exp_neg_mul_sq_Ioi j (c:=8*s) (b:=0) (by positivity) le_rfl
  apply (setIntegral_mono_on (integrableOn_Ioc_of_continuous (by unfold periodDensity; fun_prop) (by norm_num))
    (major.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc _).trans
  · apply setIntegral_mono_set major _ Ioc_subset_Ioi_self.eventuallyLE
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with x hx
    exact mul_nonneg (pow_nonneg hx.le _) (Real.exp_pos _).le
  · intro x hx
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg hx.1.le _)
    nlinarith only [mul_le_mul_of_nonneg_left (central_sine ⟨hx.1.le,hx.2⟩) hs.le]

private theorem wing_affine {s : ℝ} (hs : 0 < s) {c m : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) :
    (∫ x in (1/4:ℝ)..1/2, (c+m*(x-1/4))*Real.exp (-2*s*x)) ≤
      Real.exp (-s/2)*(c/(2*s)+m/(4*s^2)) := by
  let F (x : ℝ) := -Real.exp (-2*s*x)*((c+m*(x-1/4))/(2*s)+m/(4*s^2))
  have deriv (x : ℝ) : HasDerivAt F ((c+m*(x-1/4))*Real.exp (-2*s*x)) x := by
    have a := (((hasDerivAt_id' x).const_mul (-2*s)).exp).neg
    have b := (((((hasDerivAt_id' x).sub_const (1/4)).const_mul m).const_add c).div_const (2*s)).add_const (m/(4*s^2))
    convert a.mul b using 1
    dsimp; field_simp [hs.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => deriv x) (Continuous.intervalIntegrable (by fun_prop) ..)]
  have endSign : F (1/2) ≤ 0 := by
    unfold F; apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le)
    apply add_nonneg (div_nonneg (add_nonneg hc (mul_nonneg hm (by norm_num))) (by positivity)) (by positivity)
  have start : F (1/4) = -(Real.exp (-s/2)*(c/(2*s)+m/(4*s^2))) := by
    simp only [F,sub_self,mul_zero,add_zero,neg_mul]
    rw [show 2*s*(1/4)=s/2 by ring]
    rw [neg_div]
  linarith only [endSign,start]

private theorem outer_bound {s : ℝ} (hs : 0 < s) {x : ℝ} (hx : x ∈ Icc (1/4:ℝ) (1/2)) :
    periodDensity s x ≤ Real.exp (-2*s*x) ∧ periodDensity s x ≤ Real.exp (-s/2) := by
  have e : periodDensity s x ≤ Real.exp (-2*s*x) := Real.exp_le_exp.mpr
    (by nlinarith only [mul_le_mul_of_nonneg_left (outer_sine hx) hs.le])
  refine ⟨e,e.trans (Real.exp_le_exp.mpr ?_)⟩
  nlinarith only [mul_le_mul_of_nonneg_left hx.1 hs.le]

private theorem wings {s : ℝ} (hs : 0 < s) :
    (2 * ∫ x in (1/4:ℝ)..1/2, periodDensity s x) ≤ Real.exp (-s/2)*min (1/2) (1/s) ∧
    (2 * ∫ x in (1/4:ℝ)..1/2, x^2*periodDensity s x) ≤ Real.exp (-s/2)*min (7/96) (1/(16*s)+3/(8*s^2)) := by
  have order : (1/4:ℝ) ≤ 1/2 := by norm_num
  have mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (point : ∀ x ∈ Icc (1/4:ℝ) (1/2), f x ≤ g x) :
      (∫ x in (1/4:ℝ)..1/2, f x) ≤ ∫ x in (1/4:ℝ)..1/2, g x :=
    intervalIntegral.integral_mono_on order (hf.intervalIntegrable ..) (hg.intervalIntegrable ..) point
  have crude₀ := mono (f:=periodDensity s) (g:=fun _ => Real.exp (-s/2))
    (by unfold periodDensity; fun_prop) continuous_const (fun _ hx => (outer_bound hs hx).2)
  rw [intervalIntegral.integral_const,smul_eq_mul] at crude₀
  have sharp₀ := mono (f:=periodDensity s) (g:=fun x => Real.exp (-2*s*x))
    (by unfold periodDensity; fun_prop) (by fun_prop) (fun _ hx => (outer_bound hs hx).1)
  have a := wing_affine hs zero_le_one (le_refl (0:ℝ))
  simp only [zero_mul,add_zero,zero_div] at a
  have crude₂ := mono (f:=fun x => x^2*periodDensity s x) (g:=fun x => x^2*Real.exp (-s/2))
    (by unfold periodDensity; fun_prop) (by fun_prop)
    (fun x hx => mul_le_mul_of_nonneg_left (outer_bound hs hx).2 (sq_nonneg _))
  rw [intervalIntegral.integral_mul_const,integral_pow] at crude₂
  norm_num at crude₂
  have sharp₂ := mono (f:=fun x => x^2*periodDensity s x)
    (g:=fun x => (1/16+3/4*(x-1/4))*Real.exp (-2*s*x))
    (by unfold periodDensity; fun_prop) (by fun_prop) (fun x hx => by
      have sec : x^2 ≤ 1/16+3/4*(x-1/4) := by nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
      exact mul_le_mul sec (outer_bound hs hx).1 (Real.exp_pos _).le ((sq_nonneg _).trans sec))
  have b := sharp₂.trans (wing_affine hs (by norm_num) (by norm_num))
  rw [mul_min_of_nonneg _ _ (Real.exp_pos _).le,mul_min_of_nonneg _ _ (Real.exp_pos _).le]
  refine ⟨le_min (by linarith only [crude₀]) ?_,le_min (by linarith only [crude₂]) ?_⟩
  · have := sharp₀.trans (by simpa only [one_mul] using a)
    linarith only [this,show 2*(Real.exp (-s/2)*(1/(2*s))) = Real.exp (-s/2)*(1/s) by ring]
  · apply (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    ring

private theorem split_moment (j : ℕ) (s : ℝ) :
    periodMoment j s = (2 * ∫ x in (0:ℝ)..1/4, x^j*periodDensity s x) +
      (2 * ∫ x in (1/4:ℝ)..1/2, x^j*periodDensity s x) := by
  have cont : Continuous (fun x : ℝ => x^j*periodDensity s x) := by unfold periodDensity; fun_prop
  rw [←mul_add,intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable ..) (cont.intervalIntegrable ..)]
  rfl

private theorem moment_bounds {s : ℝ} (hs : 0 < s) :
    let G := Real.sqrt (Real.pi/(8*s))
    periodMoment 0 s ≤ G + Real.exp (-s/2)*min (1/2) (1/s) ∧
    periodMoment 2 s ≤ G/(16*s) + Real.exp (-s/2)*min (7/96) (1/(16*s)+3/(8*s^2)) := by
  intro G
  have k₀ := core hs 0
  simp only [pow_zero,one_mul,integral_gaussian_Ioi] at k₀
  have k₂ := core hs 2
  rw [integral_Ioi_zero_sq_mul_exp_neg_mul_sq (mul_pos (by norm_num) hs)] at k₂
  have w := wings hs
  rw [split_moment 0,split_moment 2]
  simp only [pow_zero,one_mul]
  refine ⟨add_le_add (by dsimp [G]; linarith only [k₀]) w.1,add_le_add ?_ w.2⟩
  apply (mul_le_mul_of_nonneg_left k₂ (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  dsimp only [G]; ring

theorem period_prices {n : ℕ} (hn : 0 < n) {α : ℚ} (ha : 0 < α) :
    Real.sqrt (n:ℝ)*periodMoment 0 ((n:ℝ)*(α:ℝ)) ≤ ((periodPricesAt n α).mass:ℝ) ∧
    Real.sqrt (n:ℝ)*periodMoment 2 ((n:ℝ)*(α:ℝ)) ≤ ((periodPricesAt n α).second:ℝ) := by
  let s : ℝ := (n:ℝ)*(α:ℝ)
  have hα : (0:ℝ) < α := by exact_mod_cast ha
  have hs : 0 < s := by dsimp [s]; positivity
  obtain ⟨h₀,h₂⟩ := moment_bounds hs
  let G := Real.sqrt (Real.pi/(8*s))
  let Gq := RationalRoot.upper ((22/7)/(8*α))
  have root : Real.sqrt (n:ℝ) * G ≤ (Gq:ℝ) := by
    rw [show Real.sqrt (n:ℝ)*G = Real.sqrt (Real.pi/(8*(α:ℝ))) by
      dsimp [G,s]; rw [←Real.sqrt_mul (by positivity : (0:ℝ) ≤ (n:ℝ))]; congr 1; field_simp]
    apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (show Real.pi ≤ 22/7 by linarith only [Real.pi_lt_d20])
      (by positivity : 0 ≤ 8*(α:ℝ)))).trans
    simpa [Gq] using sqrt_upper (x:=(22/7)/(8*α)) (by positivity)
  have ex := decay_sound hn (r:=α/2) (by positivity)
  push_cast at ex
  have ex' : Real.sqrt (n:ℝ)*Real.exp (-s/2) ≤ (decayAt n (α/2):ℝ) := by
    dsimp [s]; rwa [show -((n:ℝ)*(α:ℝ))/2= -((n:ℝ)*((α:ℝ)/2)) by ring]
  have combine {X A B q : ℝ} (h : X ≤ A+Real.exp (-s/2)*B)
      (hA : Real.sqrt (n:ℝ)*A ≤ q) (hB : 0 ≤ B) :
      Real.sqrt (n:ℝ)*X ≤ q+(decayAt n (α/2):ℝ)*B := by
    apply (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)).trans
    rw [mul_add,←mul_assoc]
    exact add_le_add hA (mul_le_mul_of_nonneg_right ex' hB)
  unfold periodPricesAt
  push_cast
  refine ⟨combine h₀ root (le_min (by norm_num) (by positivity)),combine h₂ ?_ (le_min (by norm_num) (by positivity))⟩
  change Real.sqrt (n:ℝ)*(G/(16*s)) ≤ (Gq:ℝ)/(16*s)
  rw [←mul_div_assoc]
  exact div_le_div_of_nonneg_right root (by positivity)

end Sharp.HighFrequency
