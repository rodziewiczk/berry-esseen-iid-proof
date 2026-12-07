module

public import integration.FourierDamping

/-! Sharp Taylor bounds for the complex Gaussian reference on the same
frequency interval as the manuscript. The negative real part of its
exponent keeps the integral remainder bounded by the first omitted
term, without an exponential prefactor. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.LowFrequency

theorem exp_quadratic_remainder (w : ℂ) (hw : w.re ≤ 0) :
    ‖Complex.exp w-1-w-w^2/2‖ ≤ ‖w‖^3/6 := by
  let F (t : ℝ) := Complex.exp ((t:ℂ)*w) *
    (1+(1-(t:ℂ))*w+(1-(t:ℂ))^2*w^2/2)
  let D (t : ℝ) := Complex.exp ((t:ℂ)*w)*(1-(t:ℂ))^2*w^3/2
  have deriv (t : ℝ) : HasDerivAt F (D t) t := by
    have x : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have v := x.const_sub 1
    convert ((x.mul_const w).cexp).mul
      (((v.mul_const w).const_add 1).add (((v.pow 2).mul_const (w^2)).div_const 2)) using 1
    dsimp [D]; ring
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun t _ => deriv t) ((show Continuous D by dsimp [D]; fun_prop).intervalIntegrable 0 1)
  have form : Complex.exp w-1-w-w^2/2 = F 1 - F 0 := by simp [F]; ring
  rw [form,←eq]
  let majorant (t : ℝ) := (1-t)^2*‖w‖^3/2
  have bound := intervalIntegral.norm_integral_le_of_norm_le
    (f:=D) (g:=majorant) (μ:=volume) (zero_le_one' ℝ)
    (Filter.Eventually.of_forall (fun t ht => by
      have modexp : ‖Complex.exp ((t:ℂ)*w)‖ ≤ 1 := by
        rw [Complex.norm_exp,Real.exp_le_one_iff]
        simpa using mul_nonpos_of_nonneg_of_nonpos ht.1.le hw
      have cast : (1-(t:ℂ)) = ((1-t:ℝ):ℂ) := by push_cast; rfl
      dsimp [D,majorant]
      rw [norm_div,norm_mul,norm_mul,norm_pow,norm_pow,cast,Complex.norm_real,
        Real.norm_eq_abs,sq_abs]
      norm_num only [Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_right modexp (sq_nonneg (1-t)))
        (pow_nonneg (norm_nonneg w) 3)) (by norm_num)))
    ((show Continuous majorant by dsimp [majorant]; fun_prop).intervalIntegrable 0 1)
  refine bound.trans_eq ?_
  have primitive (t : ℝ) : HasDerivAt (fun v : ℝ => -(1-v)^3*‖w‖^3/6) (majorant t) t := by
    convert (((((hasDerivAt_id t).const_sub 1).pow 3).neg).mul_const (‖w‖^3)).div_const 6 using 1
    all_goals first | rfl | (dsimp [majorant]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive t)
    ((show Continuous majorant by dsimp [majorant]; fun_prop).intervalIntegrable 0 1)]
  ring

def errorPrice (sixth skew cutoff : ℝ) : ℝ :=
  sixth/720+skew^2/72+(1/2+skew^2*cutoff^2/36)^3/6

private theorem gaussian_exponent {gamma g cutoff t : ℝ} (skew : |gamma| ≤ g)
    (ht : t ∈ Set.Icc 0 cutoff) :
    let w : ℂ := -((t:ℂ)^2/2)-Complex.I*(gamma:ℂ)*(t:ℂ)^3/6
    w.re ≤ 0 ∧ ‖w‖ ≤ (1/2+g^2*cutoff^2/36)*t^2 := by
  intro w
  have form : w = ((-t^2/2:ℝ):ℂ) + ((-gamma*t^3/6:ℝ):ℂ)*Complex.I := by
    dsimp [w]; push_cast; ring
  rw [form]
  constructor
  · rw [Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,add_zero]
    nlinarith only [sq_nonneg t]
  have hγ := pow_le_pow_left₀ (abs_nonneg gamma) skew 2
  rw [sq_abs] at hγ
  have prod := mul_le_mul hγ (pow_le_pow_left₀ ht.1 ht.2 2) (sq_nonneg t) (sq_nonneg g)
  let k := g^2*cutoff^2/36
  have scalar : 1/4 + gamma^2*t^2/36 ≤ (1/2+k)^2 := by
    dsimp [k]; nlinarith only [prod,sq_nonneg (g^2*cutoff^2/36)]
  have square := mul_le_mul_of_nonneg_right scalar (show 0 ≤ t^4 by positivity)
  have calcNorm := Complex.normSq_add_mul_I (-t^2/2) (-gamma*t^3/6)
  rw [Complex.normSq_eq_norm_sq] at calcNorm
  have nn : 0 ≤ (1/2+k)*t^2 := by dsimp [k]; positivity
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) nn
  rw [calcNorm]
  change _ ≤ ((1/2+k)*t^2)^2
  linarith only [square]

/-- The sixth-order remainder with the constants used by the rational
checker. All three of the retained moments are from the same law. -/
theorem taylor_sixth {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h6 : Integrable (fun x : ℝ => x^6) (P:Measure ℝ)) {g M₆ cutoff t : ℝ}
    (skew : |thirdSignedMoment P| ≤ g) (sixth : sixthMoment P ≤ M₆)
    (ht : t ∈ Set.Icc 0 cutoff) :
    ‖charTaylorRem6 P t‖ ≤ errorPrice M₆ g cutoff*t^6 := by
  let γ := thirdSignedMoment P
  let w : ℂ := -((t:ℂ)^2/2)-Complex.I*(γ:ℂ)*(t:ℂ)^3/6
  let T : ℂ := 1-(t:ℂ)^2/2-Complex.I*(γ:ℂ)*(t:ℂ)^3/6+
    (fourthMoment P:ℂ)*(t:ℂ)^4/24+Complex.I*(fifthSignedMoment P:ℂ)*(t:ℂ)^5/120
  let k := 1/2+g^2*cutoff^2/36
  have ⟨neg,size⟩ := gaussian_exponent skew ht
  have ref : ‖Complex.exp w-1-w-w^2/2‖ ≤ k^3*t^6/6 := by
    have pow3 := pow_le_pow_left₀ (norm_nonneg w) size 3
    change ‖w‖^3 ≤ (k*t^2)^3 at pow3
    linarith only [exp_quadratic_remainder w neg,pow3]
  have fit : ‖marginalCharFun P t-T‖ ≤ M₆*t^6/720 := by
    have hd := law.norm_marginalCharFun_sub_taylor5_le h6 t
    rw [abs_of_nonneg ht.1] at hd
    exact hd.trans (by linarith only [mul_le_mul_of_nonneg_right sixth (show 0 ≤ t^6 by positivity)])
  have split : charTaylorRem6 P t = (marginalCharFun P t-T) -
      (Complex.exp w-1-w-w^2/2) + ((γ^2*t^6/72:ℝ):ℂ) := by
    unfold charTaylorRem6 cubicGaussianCharFun fourierCoeffA fourierCoeffZ
    dsimp [T,w,γ]; push_cast
    linear_combination -(thirdSignedMoment P:ℂ)^2*(t:ℂ)^6/72 * Complex.I_sq
  have square := pow_le_pow_left₀ (abs_nonneg (thirdSignedMoment P)) skew 2
  rw [sq_abs] at square
  have charge : ‖((γ^2*t^6/72:ℝ):ℂ)‖ ≤ g^2*t^6/72 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right square (show 0 ≤ t^6 by positivity)]
  rw [split]
  calc
    _ ≤ ‖marginalCharFun P t-T‖ + ‖Complex.exp w-1-w-w^2/2‖ + ‖((γ^2*t^6/72:ℝ):ℂ)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by
      change _ ≤ (M₆/720+g^2/72+k^3/6)*t^6
      linarith only [fit,ref,charge]

/-- The quartic coefficient is real and the quintic coefficient purely
imaginary. Their joint Euclidean norm gives the amplitude in gaussian_low. -/
theorem amplitude {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h6 : Integrable (fun x : ℝ => x^6) (P:Measure ℝ)) {g M₆ cutoff t A Z b : ℝ}
    (skew : |thirdSignedMoment P| ≤ g) (sixth : sixthMoment P ≤ M₆)
    (aCap : |fourierCoeffA P| ≤ A) (zCap : |fourierCoeffZ P| ≤ Z)
    (b₀ : 0 ≤ b) (bSq : A^2+cutoff^2*Z^2 ≤ b^2) (ht : t ∈ Set.Icc 0 cutoff) :
    ‖marginalCharFun P t-cubicGaussianCharFun P t‖ ≤
      (b+cutoff^2*errorPrice M₆ g cutoff)*t^4 := by
  let a := fourierCoeffA P
  let z := fourierCoeffZ P
  let v : ℂ := ((-a:ℝ):ℂ) + ((-t*z:ℝ):ℂ)*Complex.I
  have size : ‖v‖ ≤ b := by
    have aq := pow_le_pow_left₀ (abs_nonneg _) aCap 2
    have zq := pow_le_pow_left₀ (abs_nonneg _) zCap 2
    rw [sq_abs] at aq zq
    have prod := mul_le_mul (pow_le_pow_left₀ ht.1 ht.2 2) zq (sq_nonneg _) (sq_nonneg _)
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) b₀
    dsimp only [v]
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_add_mul_I]
    dsimp only [a,z]
    nlinarith only [aq,prod,bSq]
  have charge := taylor_sixth law h6 skew sixth ht
  have M₀ := (sixthMoment_nonneg P).trans sixth
  have E₀ : 0 ≤ errorPrice M₆ g cutoff := by unfold errorPrice; positivity
  have ratio := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.1 ht.2 2)
    (mul_nonneg E₀ (show 0 ≤ t^4 by positivity))
  have eq : marginalCharFun P t-cubicGaussianCharFun P t =
      v*(t:ℂ)^4+charTaylorRem6 P t := by
    rw [marginalCharFun_sub_cubicGaussianCharFun_eq]
    dsimp only [v,a,z]; push_cast; ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
  nlinarith only [mul_le_mul_of_nonneg_right size (show 0 ≤ t^4 by positivity),charge,ratio]

end Sharp.LowFrequency
