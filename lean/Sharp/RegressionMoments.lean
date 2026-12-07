module

public import Sharp.FourthMoment
public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Data.Fin.VecNotation

/-! Project X² and X|X| onto the constant and linear functions of X.
The determinant of the residual covariance matrix gives the error in
the signed fourth moment. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp

private def basis (x : ℝ) : Fin 8 → ℝ :=
  ![1, x, x^2, x*|x|, x^3, |x|^3, x^4, x*|x|^3]

private def moments (P : ProbabilityMeasure ℝ) : Fin 8 → ℝ :=
  ![1, 0, 1, signedSecondMoment P, thirdSignedMoment P, thirdAbsoluteMoment P,
    fourthMoment P, signedFourthMoment P]

private theorem integrated {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {L R : ℚ} (rad : SignRadii P L R) (c : Fin 8 → ℝ)
    (hn : ∀ x : ℝ, 0 ≤ ∑ i, c i * basis x i) : 0 ≤ ∑ i, c i * moments P i := by
  have hi := integrable_abs_pow_of_ae_abs_le rad.global
  have i4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ) := by simpa only [abs_four] using hi 4
  have signed := integrable_mul_abs_cube_of_fourth i4
  have ib (i : Fin 8) : Integrable (fun x => basis x i) (P:Measure ℝ) := by
    fin_cases i
    · exact integrable_const 1
    · exact law.integrable_id
    · exact law.integrable_sq
    · exact law.integrable_mul_abs
    · exact law.integrable_cube
    · exact law.integrable_abs_cube
    · exact i4
    · exact signed
  have eb (i : Fin 8) : (∫ x, basis x i ∂(P:Measure ℝ)) = moments P i := by
    fin_cases i <;> first | rfl | exact law.mean_zero | exact law.second_moment_one | simp [basis,moments]
  have eq : (∫ x, ∑ i, c i*basis x i ∂(P:Measure ℝ)) = ∑ i, c i*moments P i := by
    rw [integral_finsetSum _ (fun i _ => (ib i).const_mul (c i))]
    simp only [integral_const_mul,eb]
  rw [← eq]
  exact integral_nonneg hn

private theorem residual_form {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {L R : ℚ} (rad : SignRadii P L R) (u v : ℝ) :
    0 ≤ u^2*(fourthMoment P-1-thirdSignedMoment P^2) +
      2*u*v*(signedFourthMoment P-signedSecondMoment P-thirdAbsoluteMoment P*thirdSignedMoment P) +
      v^2*(fourthMoment P-signedSecondMoment P^2-thirdAbsoluteMoment P^2) := by
  let a := u+v*signedSecondMoment P
  let b := u*thirdSignedMoment P+v*thirdAbsoluteMoment P
  let c : Fin 8 → ℝ := ![a^2, 2*a*b, b^2-2*a*u, -2*a*v, -2*b*u, -2*b*v, u^2+v^2, 2*u*v]
  have sq (x : ℝ) : ∑ i, c i*basis x i = (u*x^2+v*x*|x|-a-b*x)^2 := by
    simp only [c,basis,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,
      Matrix.cons_val_zero,Matrix.cons_val_succ]
    rcases le_total 0 x with hx | hx <;>
      simp only [abs_of_nonneg,abs_of_nonpos,hx] <;> ring
  have nonneg := integrated law rad c (fun x => (sq x) ▸ sq_nonneg _)
  simp only [c,moments,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,
    Matrix.cons_val_zero,Matrix.cons_val_succ,a,b] at nonneg
  linarith only [nonneg]

/-- Diagonal and determinant inequalities for the two regression residuals.
This includes singular laws for which either residual vanishes. -/
theorem residual_covariance {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {L R : ℚ} (rad : SignRadii P L R) :
    let A := fourthMoment P-1-thirdSignedMoment P^2
    let B := signedFourthMoment P-signedSecondMoment P-thirdAbsoluteMoment P*thirdSignedMoment P
    let D := fourthMoment P-signedSecondMoment P^2-thirdAbsoluteMoment P^2
    0 ≤ A ∧ 0 ≤ D ∧ B^2 ≤ A*D := by
  dsimp only
  refine ⟨by simpa using residual_form law rad 1 0, by simpa using residual_form law rad 0 1,?_⟩
  have disc := discrim_le_zero (a := fourthMoment P-1-thirdSignedMoment P^2)
    (b := 2*(signedFourthMoment P-signedSecondMoment P-thirdAbsoluteMoment P*thirdSignedMoment P))
    (c := fourthMoment P-signedSecondMoment P^2-thirdAbsoluteMoment P^2)
    (fun x => by nlinarith only [residual_form law rad x 1])
  unfold discrim at disc
  nlinarith only [disc]

end Sharp
