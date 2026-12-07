module

public import integration.FourierCellTaylor
public import BerryEsseen.Analysis.FourierLowFrequency

/-! Bound the rotated imaginary part for arbitrary sample size before
integration. Each term has a stated power of frequency and a Gaussian
rate, so the resulting bound can be integrated term by term. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.LowFrequency

def gaussianTerm (j : ℕ) (rate t : ℝ) : ℝ := t^j*Real.exp (-rate*t^2)

def integrandMajorantAt (n : ℕ) (A Z E B rate g H t : ℝ) : ℝ :=
  (n:ℝ)*(Z+A*|H|)*gaussianTerm 2 (((n:ℝ)-1)/2) t + ((n:ℝ)*(n-1)/6)*A*g*gaussianTerm 4 (((n:ℝ)-1)/2) t +
    (n:ℝ)*E*gaussianTerm 3 (((n:ℝ)-1)/2) t + ((n:ℝ)*(n-1)/2)*B^2*gaussianTerm 5 (((n:ℝ)-2)*rate) t +
    (n:ℝ)^3*g^3/1296*gaussianTerm 6 ((n:ℝ)/2) t + |H| * (n:ℝ)^2*g^2/72*gaussianTerm 4 ((n:ℝ)/2) t

private def powerRemainder (n : ℕ) (P : ProbabilityMeasure ℝ) (t : ℝ) : ℂ :=
  let f := marginalCharFun P t
  let h := cubicGaussianCharFun P t
  f^n-h^n-(n:ℂ)*(f-h)*h^(n-1)

private theorem power_bound {n : ℕ} (hn : 2 ≤ n) {P : ProbabilityMeasure ℝ} {t B rate : ℝ}
    (diff : ‖marginalCharFun P t-cubicGaussianCharFun P t‖ ≤ B*t^4)
    (damping : ‖marginalCharFun P t‖ ≤ Real.exp (-rate*t^2) ∧
      ‖cubicGaussianCharFun P t‖ ≤ Real.exp (-rate*t^2)) :
    ‖powerRemainder n P t‖ ≤ ((n:ℝ)*(n-1)/2)*B^2*t^8*Real.exp (-(((n:ℝ)-2)*rate)*t^2) := by
  have p := norm_pow_sub_pow_sub_linear_le hn
    (marginalCharFun P t) (cubicGaussianCharFun P t) (Real.exp_pos _).le damping.1 damping.2
  have pow2 := pow_le_pow_left₀ (norm_nonneg _) diff 2
  have decay : Real.exp (-rate*t^2)^(n-2) = Real.exp (-(((n:ℝ)-2)*rate)*t^2) := by
    rw [←Real.exp_nat_mul,Nat.cast_sub hn]; congr 1; push_cast; ring
  rw [decay] at p
  apply p.trans
  have scaled := mul_le_mul_of_nonneg_right pow2 (Real.exp_pos (-(((n:ℝ)-2)*rate)*t^2)).le
  have nn : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  linarith only [mul_le_mul_of_nonneg_left scaled (show 0 ≤ (n:ℝ)*(n-1)/2 by positivity)]

private theorem leading_bound {n : ℕ} (hn : 2 ≤ n) (P : ProbabilityMeasure ℝ) (H : ℝ) {t A Z g : ℝ}
    (ht : 0 < t) (ac : |fourierCoeffA P| ≤ A) (zc : |fourierCoeffZ P| ≤ Z)
    (gc : |thirdSignedMoment P| ≤ g) :
    |(Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))*lowLeadingTerm P n t).im|/t^3 ≤
      (n:ℝ)*(Z+A*|H|)*gaussianTerm 2 (((n:ℝ)-1)/2) t+((n:ℝ)*(n-1)/6)*A*g*gaussianTerm 4 (((n:ℝ)-1)/2) t := by
  rw [abs_im_lowLeadingTerm_div_cube_eq P (by omega) H ht]
  have nn : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  let θ := H*t+((n:ℝ)-1)*thirdSignedMoment P*t^3/6
  have phase : |θ| ≤ |H| * t+((n:ℝ)-1)*g*t^3/6 := by
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_div,abs_of_nonneg ht.le,abs_pow,abs_of_nonneg nn]
    norm_num
    gcongr
  have sg := Real.abs_sin_le_abs (x:=θ)
  have cs := Real.abs_cos_le_one θ
  have a₀ := (abs_nonneg _).trans ac
  have z₀ := (abs_nonneg _).trans zc
  have atBound : |fourierCoeffA P*t*Real.sin θ| ≤ A*t*(|H| * t+((n:ℝ)-1)*g*t^3/6) := by
    rw [abs_mul,abs_mul,abs_of_nonneg ht.le]
    exact mul_le_mul (mul_le_mul_of_nonneg_right ac ht.le) (sg.trans phase) (abs_nonneg _) (by positivity)
  have ztBound : |fourierCoeffZ P*t^2*Real.cos θ| ≤ Z*t^2*1 := by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right zc (sq_nonneg t)) cs (abs_nonneg _) (by positivity)
  have terms := (abs_sub_le (fourierCoeffA P*t*Real.sin θ) 0 (fourierCoeffZ P*t^2*Real.cos θ))
  simp only [sub_zero,zero_sub,abs_neg] at terms
  have charge := mul_le_mul_of_nonneg_left (terms.trans (add_le_add atBound ztBound))
    (Real.exp_pos (-(((n:ℝ)-1)/2)*t^2)).le
  dsimp only [gaussianTerm]
  dsimp only [θ] at charge
  linarith only [mul_le_mul_of_nonneg_left charge (Nat.cast_nonneg (α := ℝ) n)]

/-- Pointwise comparison for the original rotated, compensated transform.
The low-frequency integral uses this inequality for every 0 < t ≤ 4/5. -/
theorem integrand_bound_at {n : ℕ} (hn : 2 ≤ n) (P : ProbabilityMeasure ℝ) (H : ℝ) {t A Z E B rate g : ℝ}
    (ht : 0 < t) (ac : |fourierCoeffA P| ≤ A) (zc : |fourierCoeffZ P| ≤ Z)
    (gc : |thirdSignedMoment P| ≤ g) (rem : ‖charTaylorRem6 P t‖ ≤ E*t^6)
    (diff : ‖marginalCharFun P t-cubicGaussianCharFun P t‖ ≤ B*t^4)
    (damping : ‖marginalCharFun P t‖ ≤ Real.exp (-rate*t^2) ∧
      ‖cubicGaussianCharFun P t‖ ≤ Real.exp (-rate*t^2)) :
    |(Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))*compensatedCharDiff P n t).im|/t^3 ≤
      integrandMajorantAt n A Z E B rate g H t := by
  let χ := Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))
  let h := cubicGaussianCharFun P t
  let linear := (n:ℂ)*charTaylorRem6 P t*h^(n-1)
  let edge := h^n-edgeworthCharFun P n t
  let cost := fun (v : ℂ) => |(χ*v).im|/t^3
  have tri (v w : ℂ) : cost (v+w) ≤ cost v+cost w := by
    dsimp only [cost]; rw [mul_add,Complex.add_im,←add_div]
    exact div_le_div_of_nonneg_right (abs_add_le _ _) (pow_nonneg ht.le 3)
  have decomp : compensatedCharDiff P n t =
      lowLeadingTerm P n t+linear+powerRemainder n P t+edge := by
    unfold compensatedCharDiff lowLeadingTerm powerRemainder
    dsimp [linear,edge,h,charTaylorRem6]
    ring
  have gauss : ‖h^(n-1)‖ = Real.exp (-(((n:ℝ)-1)/2)*t^2) := by
    rw [norm_pow,norm_cubicGaussianCharFun,←Real.exp_nat_mul,Nat.cast_sub (show 1 ≤ n by omega)]; congr 1; push_cast; ring
  have linearCap : cost linear ≤ (n:ℝ)*E*gaussianTerm 3 (((n:ℝ)-1)/2) t := by
    have norm : ‖linear‖ = (n:ℝ)*‖charTaylorRem6 P t‖*Real.exp (-(((n:ℝ)-1)/2)*t^2) := by
      dsimp only [linear]; rw [norm_mul,norm_mul,gauss]; norm_num
    have charge := (abs_im_cexp_neg_I_mul_le_norm t H linear).trans_eq norm
    refine (div_le_div_of_nonneg_right (charge.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left rem (by positivity : (0:ℝ) ≤ (n:ℝ))) (Real.exp_pos _).le))
      (pow_nonneg ht.le 3)).trans_eq ?_
    unfold gaussianTerm; field_simp [ht.ne']
  have powerCap : cost (powerRemainder n P t) ≤ ((n:ℝ)*(n-1)/2)*B^2*gaussianTerm 5 (((n:ℝ)-2)*rate) t := by
    have charge := (abs_im_cexp_neg_I_mul_le_norm t H _).trans (power_bound hn diff damping)
    refine (div_le_div_of_nonneg_right charge (pow_nonneg ht.le 3)).trans_eq ?_
    unfold gaussianTerm; field_simp [ht.ne']
  have edgeCap := abs_im_cubicGaussian_sub_edgeworth_div_cube_le P n H gc ht
  change cost edge ≤ _ at edgeCap
  have lead := leading_bound hn P H ht ac zc gc
  change cost (lowLeadingTerm P n t) ≤ _ at lead
  change cost (compensatedCharDiff P n t) ≤ _
  rw [decomp]
  calc
    _ ≤ cost (lowLeadingTerm P n t)+cost linear+cost (powerRemainder n P t)+cost edge :=
      (tri _ _).trans (add_le_add ((tri _ _).trans (add_le_add (tri _ _) le_rfl)) le_rfl)
    _ ≤ _ := by
      unfold integrandMajorantAt
      simp only [gaussianTerm] at lead linearCap powerCap ⊢
      linarith only [lead,linearCap,powerCap,edgeCap]

theorem cell_integrand_at {n : ℕ} (hn : 2 ≤ n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {R M lo hi : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Set.Icc (lo:ℝ) hi) (rad : hi < R)
    (guard : 0 ≤ 1-(min M (R^2)+3)/12*cutoff^2) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 (cutoff:ℝ)) :
    let a := fourthPrice M lo
    let z := fifthPrice R M lo hi
    let E := taylorError R M hi
    let B := leadingNorm a z+cutoff^2*E
    |(Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))*compensatedCharDiff P n t).im|/t^3 ≤
      integrandMajorantAt n a z E B (dampingRate (min (M:ℝ) ((R:ℝ)^2)) cutoff) hi H t := by
  have window : t ∈ Set.Icc 0 (cutoff:ℝ) := ⟨ht.1.le,ht.2⟩
  obtain ⟨ac,zc,rem,diff⟩ := cell_taylor law supp four lo₀ skew rad window
  have damping := gaussian_moduli law (integrable_fourth_of_ae_abs_le supp)
    (clipped_fourth law supp four) window (by exact_mod_cast guard)
  exact integrand_bound_at hn P H ht.1 ac zc skew.2 rem diff damping

abbrev integrandMajorant := integrandMajorantAt 15

theorem cell_integrand {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {R M lo hi : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Set.Icc (lo:ℝ) hi) (rad : hi < R)
    (guard : 0 ≤ 1-(min M (R^2)+3)/12*cutoff^2) {t : ℝ}
    (ht : t ∈ Set.Ioc 0 (cutoff:ℝ)) :
    let a := fourthPrice M lo
    let z := fifthPrice R M lo hi
    let E := taylorError R M hi
    let B := leadingNorm a z+cutoff^2*E
    |(Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))*compensatedCharDiff P 15 t).im|/t^3 ≤
      integrandMajorant a z E B (dampingRate (min (M:ℝ) ((R:ℝ)^2)) cutoff) hi H t :=
  cell_integrand_at (n:=15) (by decide) law H supp four lo₀ skew rad guard ht

end Sharp.LowFrequency
