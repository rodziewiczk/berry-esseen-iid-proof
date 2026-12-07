module

public import integration.FourierIntegral
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Round the integrated low-frequency bound to the exact Gaussian
prices stored for a cell. The two uses of sqrt(pi/2) are rounded
differently in the certificate. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.LowFrequency

private theorem sqrt_upper {r : ℚ} (hr : 0 ≤ r) :
    Real.sqrt (r:ℝ) ≤ (RationalRoot.upper r:ℝ) := by
  have root := RationalRoot.brackets hr
  exact (Real.sqrt_le_left (by exact_mod_cast root.2.2.1.le)).mpr (by exact_mod_cast root.2.2.2.le)

/-- This is the bound consumed by the first call to conservation and by
every subsequent pass. It applies to the actual law and raw threshold. -/
theorem cell_integral_estimate_at {n : ℕ} (hn : 2 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {R M lo hi : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Icc (lo:ℝ) hi) (rad : hi < R)
    (guard : 0 < 1-(min M (R^2)+3)/12*cutoff^2) :
    let p := pricesAt n R M lo hi
    0 ≤ p.remainder ∧
      Real.sqrt n*lowIntegralAt n P H ≤ (p.constant:ℝ)+(p.slope:ℝ)*|H|+(p.remainder:ℝ)/Real.sqrt n := by
  let A := fourthPrice M lo
  let Z := fifthPrice R M lo hi
  let E := taylorError R M hi
  let B := leadingNorm A Z+cutoff^2*E
  let rate := cellDamping R M
  let I := Real.sqrt (Real.pi/2)
  let Iq : ℝ := RationalRoot.upper (11/7)
  let f := ((n:ℝ)/(n-1))*Real.sqrt ((n:ℝ)/(n-1))
  have hn₂ : (2:ℚ) < n := by exact_mod_cast hn
  have hn₁ : (0:ℚ) < n-1 := by linarith only [hn₂]
  have nr₁ : (0:ℝ) < n-1 := by exact_mod_cast hn₁
  let fq : ℝ := ((n:ℝ)/(n-1))*(RationalRoot.upper ((n:ℚ)/(n-1)):ℝ)
  have ac := coefficients law supp four lo₀ skew rad
  have a₀ : (0:ℝ) ≤ A := (abs_nonneg _).trans ac.1
  have z₀ : (0:ℝ) ≤ Z := (abs_nonneg _).trans ac.2
  have g₀ := (abs_nonneg _).trans skew.2
  have s₀ := (sixthMoment_nonneg P).trans (sixth_moment law supp four)
  have e₀ : (0:ℝ) ≤ E := by
    dsimp only [E,taylorError]; push_cast; positivity
  have m₀ : 0 ≤ min M (R^2) := by
    have h := (law.one_le_fourthMoment (integrable_fourth_of_ae_abs_le supp)).trans (clipped_fourth law supp four)
    exact_mod_cast (show (0:ℝ) ≤ min (M:ℝ) ((R:ℝ)^2) by linarith only [h])
  have rate₀ : 0 < rate := by
    let a := (min M (R^2)+3)/12
    have a₀ : 0 ≤ a/2 := by dsimp [a]; positivity
    have loss := max_le a₀ (show a/2-(1-a*cutoff^2)^2/4 ≤ a/2 by nlinarith only [sq_nonneg (1-a*cutoff^2)])
    change 0 < 1/2-cutoff^2*max 0 _
    change 0 < 1-a*cutoff^2 at guard
    nlinarith only [guard,mul_le_mul_of_nonneg_left loss (sq_nonneg cutoff)]
  have form : (rate:ℝ) = dampingRate (min (M:ℝ) ((R:ℝ)^2)) cutoff := by
    dsimp only [rate,cellDamping,dampingRate]; push_cast; rfl
  have base := gaussian_integral_at hn law a₀ z₀ e₀ g₀ ((Rat.cast_pos (K:=ℝ)).mpr rate₀)
    (B:=(B:ℝ)) (H:=H) (fun t ht => by rw [form]; exact cell_integrand_at (n:=n) (by omega) law H supp four lo₀ skew rad guard.le ht)
  constructor
  · change 0 ≤ E/(2*(((n:ℚ)-1)/(2*n))^2)+B^2/(2*(rate*(1-2/(n:ℚ)))^3)
    have nonneg : 0 ≤ E := by exact_mod_cast e₀
    have : (0:ℚ) < 1-2/n := sub_pos.mpr ((div_lt_one (by positivity)).mpr hn₂)
    positivity
  have ib : I ≤ Iq := by
    apply (Real.sqrt_le_sqrt (show Real.pi/2 ≤ (11/7:ℚ) by
      push_cast; linarith only [Real.pi_lt_d20])).trans (sqrt_upper (by norm_num))
  have ib' : I ≤ 251/200 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith only [Real.pi_lt_d20])
  have fb : f ≤ fq := by
    have u := sqrt_upper (r:=(n:ℚ)/(n-1)) (by positivity)
    push_cast at u
    exact mul_le_mul_of_nonneg_left u (by positivity)
  have coef := mul_le_mul fb ib (Real.sqrt_nonneg _) ((by dsimp [f]; positivity : 0 ≤ f).trans fb)
  have leading := mul_le_mul_of_nonneg_right coef (show (0:ℝ) ≤ Z+(A:ℝ)*|H|+(A:ℝ)*hi/2 by positivity)
  have edge1 := mul_le_mul_of_nonneg_right ib' (pow_nonneg g₀ 3)
  have edge2 := mul_le_mul_of_nonneg_right ib' (mul_nonneg (abs_nonneg H) (sq_nonneg (hi:ℝ)))
  change Real.sqrt n*lowIntegralAt n P H ≤ f*I*((Z:ℝ)+(A:ℝ)*|H|+(A:ℝ)*hi/2)+
    (15*I/1296)*(hi:ℝ)^3+(3*I/72)*|H| * (hi:ℝ)^2+
    ((E:ℝ)/(2*(((n:ℝ)-1)/(2*n))^2)+(B:ℝ)^2/(2*((1-2/(n:ℝ))*(rate:ℝ))^3))/Real.sqrt n at base
  apply base.trans
  change _ ≤ ((((((n:ℚ)/(n-1))*RationalRoot.upper ((n:ℚ)/(n-1)))*(RationalRoot.upper (11/7)*(Z+A*hi/2))+
    251/17280*hi^3:ℚ):ℝ) + ((((n:ℚ)/(n-1))*RationalRoot.upper ((n:ℚ)/(n-1))*RationalRoot.upper (11/7)*A+
    251/4800*hi^2:ℚ):ℝ)*|H| + ((E/(2*(((n:ℚ)-1)/(2*n))^2)+B^2/(2*(rate*(1-2/(n:ℚ)))^3):ℚ):ℝ)/Real.sqrt n)
  push_cast
  dsimp only [fq,Iq] at leading
  rw [mul_comm (rate:ℝ) (1-2/(n:ℝ))]
  linarith only [leading,edge1,edge2]

theorem cell_integral_estimate {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {R M lo hi : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Icc (lo:ℝ) hi) (rad : hi < R)
    (guard : 0 < 1-(min M (R^2)+3)/12*cutoff^2) :
    let p := prices R M lo hi
    0 ≤ p.remainder ∧
      Real.sqrt 15*lowIntegral P H ≤ (p.constant:ℝ)+(p.slope:ℝ)*|H|+(p.remainder:ℝ)/Real.sqrt 15 :=
  cell_integral_estimate_at (n:=15) (by decide) law H supp four lo₀ skew rad guard

theorem cell_integral_price {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) (H : ℝ)
    {R M lo hi : ℚ} (supp : ∀ᵐ x ∂(P:Measure ℝ), |x| ≤ (R:ℝ))
    (four : fourthMoment P ≤ (M:ℝ)) (lo₀ : 0 ≤ lo)
    (skew : |thirdSignedMoment P| ∈ Icc (lo:ℝ) hi) (rad : hi < R)
    (guard : 0 < 1-(min M (R^2)+3)/12*cutoff^2) :
    let p := prices R M lo hi
    Real.sqrt 15*lowIntegral P H ≤ (p.constant:ℝ)+(p.slope:ℝ)*|H|+(p.remainder:ℝ)/Real.sqrt 15 :=
  (cell_integral_estimate law H supp four lo₀ skew rad guard).2

end Sharp.LowFrequency
