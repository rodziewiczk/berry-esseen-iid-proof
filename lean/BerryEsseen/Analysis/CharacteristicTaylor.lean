module

public import BerryEsseen.Probability.CharacteristicSums
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Direct Characteristic-Function Taylor Expansion and Telescoping (`j:fourier:taylor`)

This module proves the direct complex-analytic and measure-theoretic characteristic-function
estimates for Milestone A of the actual-law smooth-payoff Fourier remainder campaign
(`sections/fourier.tex`, lines 1991–2056), without complex logarithms:

1. **Scalar oscillatory exponential Taylor remainder (`expImagTaylorRem`):**
   - For every `n : ℕ` and `y : ℝ`,
     `‖Complex.exp (I * y) - ∑ k ∈ Finset.range n, (I * y)^k / k!‖ ≤ |y|^n / n!`,
     proved by induction on `n` via the fundamental theorem of calculus on `[0, y]` and
     conjugation symmetry `y ↦ -y`.
   - Specializes at `n = 6` to `|y|^6 / 720` (`norm_exp_mul_I_sub_sum_range_six_le`) and at
     `n = 4` (real part) to `Real.cos u ≤ 1 - u^2 / 2 + u^4 / 24` for all `u : ℝ`.
   - Integrates against `P` under `StandardizedLaw P` and finite sixth moment to give the
     quantitative fifth-order expansion of `marginalCharFun P t` with error
     `sixthMoment P * |t|^6 / 720` (`StandardizedLaw.norm_marginalCharFun_sub_taylor5_le`).

2. **Quadratic complex exponential remainder on `‖w‖ ≤ 1 / 6`:**
   - Proves `Real.exp (1 / 6) < 6 / 5` (`exp_one_sixth_lt_six_fifths`) and
     `‖Complex.exp w - 1 - w - w^2 / 2‖ ≤ ‖w‖^3 / 5` (`norm_cexp_sub_quadratic_le`) via
     Mathlib's power-series majorants `Complex.norm_exp_sub_sum_le_exp_norm_sub_sum` and
     `Real.exp_bound'`.

3. **Direct low-frequency comparison `j:fourier:taylor` (`sections/fourier.tex`, eq. 2041–2044):**
   - Defines `charTaylorRem6 P t` (`r_6(t)`) satisfying
     `marginalCharFun P t - cubicGaussianCharFun P t = -a t^4 - i z t^5 + charTaylorRem6 P t`.
   - On `0 ≤ t ≤ 1 / 2` with `|thirdSignedMoment P| ≤ g ≤ 37 / 20`, `sixthMoment P ≤ M₆`,
     `|fourierCoeffA P| ≤ A`, `|fourierCoeffZ P| ≤ Z`, proves
     `‖charTaylorRem6 P t‖ ≤ pairedLowE M₆ g * t^6` and
     `‖marginalCharFun P t - cubicGaussianCharFun P t‖ ≤ pairedLowB A Z M₆ g * t^4`.

4. **Symmetrized fourth moment, Gaussian modulus decay, and 2-term power telescoping:**
   - Proves `‖marginalCharFun P t‖^2 = ∫ cos(t (p.1 - p.2)) ∂pairLaw P` and
     `∫ (p.1 - p.2)^4 ∂pairLaw P = 2 * fourthMoment P + 6`.
   - Derives `‖marginalCharFun P t‖^2 ≤ 1 - t^2 + (M + 3) t^4 / 12` for all `t : ℝ`,
     `≤ 1 - (45 - M) t^2 / 48` on `[0, 1 / 2]`, and the common Gaussian modulus cap
     `‖marginalCharFun P t‖, ‖cubicGaussianCharFun P t‖ ≤ Real.exp (-((45 - M) * t^2 / 96))`
     (valid for all `M ≥ fourthMoment P`, in particular `M ≤ 45` and `M ≤ 111 / 10`).
   - Proves the general 2-term complex power telescoping inequality (`2 ≤ n`)
     `‖u^n - v^n - n (u - v) v^(n - 1)‖ ≤ (1 / 2) n (n - 1) ‖u - v‖^2 R^(n - 2)` and
     instantiates it on `[0, 1 / 2]` for `marginalCharFun P t` and `cubicGaussianCharFun P t`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate

namespace BerryEsseen

/-! ## 1. Quantitative Taylor remainder for `exp(I * y)` and 5th-order `marginalCharFun` -/

/-- Order-`n` Taylor remainder of `y ↦ Complex.exp (I * y)` at `0`:
`R_n(y) = exp(I * y) - ∑_{k=0}^{n-1} (I * y)^k / k!`. -/
def expImagTaylorRem (n : ℕ) (y : ℝ) : ℂ :=
  Complex.exp (Complex.I * (y : ℂ)) -
    ∑ k ∈ Finset.range n, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)

@[continuity, fun_prop]
theorem continuous_expImagTaylorRem (n : ℕ) : Continuous (expImagTaylorRem n) := by
  unfold expImagTaylorRem
  fun_prop

/-- At `y = 0`, `expImagTaylorRem (n + 1) 0 = 0`. -/
@[simp]
theorem expImagTaylorRem_succ_zero (n : ℕ) : expImagTaylorRem (n + 1) 0 = 0 := by
  unfold expImagTaylorRem
  rw [Finset.sum_range_succ']
  simp

/-- Conjugation flips the sign of `y`: `conj (R_n(y)) = R_n(-y)`. -/
theorem conj_expImagTaylorRem (n : ℕ) (y : ℝ) :
    conj (expImagTaylorRem n y) = expImagTaylorRem n (-y) := by
  unfold expImagTaylorRem
  rw [map_sub, ← Complex.exp_conj, map_sum]
  have hIy : conj (Complex.I * (y : ℂ)) = Complex.I * ((-y : ℝ) : ℂ) := by
    simp [Complex.conj_I]
  rw [hIy]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_div₀, map_pow, hIy, Complex.conj_natCast]

/-- Evenness of the remainder norm: `‖R_n(-y)‖ = ‖R_n(y)‖`. -/
theorem norm_expImagTaylorRem_neg (n : ℕ) (y : ℝ) :
    ‖expImagTaylorRem n (-y)‖ = ‖expImagTaylorRem n y‖ := by
  rw [← conj_expImagTaylorRem, RCLike.norm_conj]

/-- Differential recurrence `(d/dy) R_{n+1}(y) = I * R_n(y)`. -/
theorem hasDerivAt_expImagTaylorRem_succ (n : ℕ) (y : ℝ) :
    HasDerivAt (expImagTaylorRem (n + 1)) (Complex.I * expImagTaylorRem n y) y := by
  have hofReal : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 y := by
    simpa only [Complex.ofRealCLM_apply] using! Complex.ofRealCLM.hasDerivAt (x := y)
  have hIy : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I y := by
    simpa using hofReal.const_mul Complex.I
  have hexp : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (y : ℂ))) y := by
    convert hIy.cexp using 1
    ring
  have hterm : ∀ k : ℕ, HasDerivAt
      (fun x : ℝ => (Complex.I * (x : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ))
      (Complex.I * ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ))) y := by
    intro k
    convert (hIy.pow (k + 1)).div_const ((k + 1).factorial : ℂ) using 1
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    field_simp [hk1]
  have hsum : HasDerivAt
      (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ))
      (Complex.I * ∑ k ∈ Finset.range n, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) y := by
    have hfun :
        (fun x : ℝ => ∑ k ∈ Finset.range (n + 1), (Complex.I * (x : ℂ)) ^ k / (k.factorial : ℂ)) =
          fun x : ℝ =>
            (∑ k ∈ Finset.range n,
              (Complex.I * (x : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ)) + 1 := by
      funext x
      rw [Finset.sum_range_succ']
      simp
    rw [hfun]
    convert (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.range n) => hterm k).add_const (1 : ℂ)
      using 1
    rw [Finset.mul_sum]
  unfold expImagTaylorRem
  convert hexp.fun_sub hsum using 1
  ring

private theorem integral_pow_div_factorial (n : ℕ) (y : ℝ) :
    (∫ u in (0 : ℝ)..y, u ^ n / (n.factorial : ℝ)) = y ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun t : ℝ => t ^ (n + 1) / ((n + 1).factorial : ℝ))
      (u ^ n / (n.factorial : ℝ)) u := by
    intro u
    convert ((hasDerivAt_id u).pow (n + 1)).div_const ((n + 1).factorial : ℝ) using 1
    · rfl
    · simp only [Nat.add_sub_cancel, id_eq, mul_one, Nat.factorial_succ, Nat.cast_mul]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hn1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u : ℝ => u ^ n / (n.factorial : ℝ)) by fun_prop).intervalIntegrable 0 y)]
  simp

/-- Sharp scalar oscillatory Taylor bound for all `n : ℕ` and `y : ℝ`:
`‖exp(I * y) - ∑_{k < n} (I * y)^k / k!‖ ≤ |y|^n / n!`. -/
theorem norm_expImagTaylorRem_le (n : ℕ) (y : ℝ) :
    ‖expImagTaylorRem n y‖ ≤ |y| ^ n / (n.factorial : ℝ) := by
  induction n generalizing y with
  | zero =>
    unfold expImagTaylorRem
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  | succ n ih =>
    have hnonneg : ∀ t : ℝ, 0 ≤ t →
        ‖expImagTaylorRem (n + 1) t‖ ≤ t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      intro t ht
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := 0) (b := t)
        (f := expImagTaylorRem (n + 1))
        (f' := fun u => Complex.I * expImagTaylorRem n u)
        (fun u _ => hasDerivAt_expImagTaylorRem_succ n u)
        ((continuous_const.mul (continuous_expImagTaylorRem n)).intervalIntegrable 0 t)
      rw [expImagTaylorRem_succ_zero, sub_zero] at hftc
      rw [← hftc]
      have hle := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun u => Complex.I * expImagTaylorRem n u)
        (g := fun u => u ^ n / (n.factorial : ℝ))
        (μ := volume) ht
        (Filter.Eventually.of_forall fun u hu => by
          rw [norm_mul, Complex.norm_I, one_mul]
          simpa [abs_of_nonneg hu.1.le] using ih u)
        ((show Continuous (fun u : ℝ => u ^ n / (n.factorial : ℝ)) by
          fun_prop).intervalIntegrable 0 t)
      rwa [integral_pow_div_factorial] at hle
    rcases le_or_gt 0 y with hy | hy
    · simpa [abs_of_nonneg hy] using hnonneg y hy
    · have hny : 0 ≤ -y := by linarith
      rw [← norm_expImagTaylorRem_neg, ← abs_neg]
      simpa [abs_of_nonneg hny] using hnonneg (-y) hny

/-- Quantitative order-5 scalar exponential Taylor remainder:
`‖exp(I * y) - ∑_{k=0}^{5} (I * y)^k / k!‖ ≤ |y|^6 / 720` for every `y : ℝ`. -/
theorem norm_exp_mul_I_sub_sum_range_six_le (y : ℝ) :
    ‖Complex.exp (Complex.I * (y : ℂ)) -
        ∑ k ∈ Finset.range 6, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
      |y| ^ 6 / 720 := by
  have h := norm_expImagTaylorRem_le 6 y
  unfold expImagTaylorRem at h
  norm_num [Nat.factorial] at h
  exact h

/-- Explicit expansion of `∑_{k=0}^{5} (I * y)^k / k!`. -/
theorem sum_range_six_mul_I_eq (y : ℝ) :
    (∑ k ∈ Finset.range 6, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) =
      1 + Complex.I * (y : ℂ) - (y : ℂ) ^ 2 / 2 - Complex.I * (y : ℂ) ^ 3 / 6 +
        (y : ℂ) ^ 4 / 24 + Complex.I * (y : ℂ) ^ 5 / 120 := by
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
    _ = -Complex.I := by rw [hI2]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
    _ = 1 := by rw [hI2]; ring
  have hI5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = Complex.I ^ 4 * Complex.I := by ring
    _ = Complex.I := by rw [hI4]; ring
  simp only [mul_pow]
  rw [hI2, hI3, hI4, hI5]
  ring

/-- Quantitative fifth-order Taylor expansion of `marginalCharFun P t` under `StandardizedLaw P`
and finite sixth moment:
`‖f(t) - (1 - t^2/2 - i γ t^3/6 + μ_4 t^4/24 + i μ_5 t^5/120)‖ ≤ μ_6 |t|^6 / 720`. -/
theorem StandardizedLaw.norm_marginalCharFun_sub_taylor5_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)) (t : ℝ) :
    ‖marginalCharFun P t -
        (1 - (t : ℂ) ^ 2 / 2 -
          Complex.I * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6 +
          (fourthMoment P : ℂ) * (t : ℂ) ^ 4 / 24 +
          Complex.I * (fifthSignedMoment P : ℂ) * (t : ℂ) ^ 5 / 120)‖ ≤
      sixthMoment P * |t| ^ 6 / 720 := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_sixth h6
  have h5 : Integrable (fun x : ℝ => x ^ 5) (P : Measure ℝ) := integrable_fifth_of_sixth h6
  have hi_exp : Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
      (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    have hmul : (t : ℂ) * (x : ℂ) * Complex.I = (((t * x : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  let poly : ℝ → ℂ := fun x =>
    1 + Complex.I * (t : ℂ) * (x : ℂ) - ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ) -
      (Complex.I * (t : ℂ) ^ 3 / 6) * ((x ^ 3 : ℝ) : ℂ) +
      ((t : ℂ) ^ 4 / 24) * ((x ^ 4 : ℝ) : ℂ) +
      (Complex.I * (t : ℂ) ^ 5 / 120) * ((x ^ 5 : ℝ) : ℂ)
  have hi0 : Integrable (fun _ : ℝ => (1 : ℂ)) (P : Measure ℝ) := integrable_const _
  have hi1 : Integrable (fun x : ℝ => Complex.I * (t : ℂ) * (x : ℂ)) (P : Measure ℝ) :=
    hP.integrable_id.ofReal.const_mul (Complex.I * (t : ℂ))
  have hi2 : Integrable (fun x : ℝ => ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ)) (P : Measure ℝ) :=
    hP.integrable_sq.ofReal.const_mul _
  have hi3 : Integrable (fun x : ℝ => (Complex.I * (t : ℂ) ^ 3 / 6) * ((x ^ 3 : ℝ) : ℂ))
      (P : Measure ℝ) :=
    hP.integrable_cube.ofReal.const_mul _
  have hi4 : Integrable (fun x : ℝ => ((t : ℂ) ^ 4 / 24) * ((x ^ 4 : ℝ) : ℂ)) (P : Measure ℝ) :=
    h4.ofReal.const_mul _
  have hi5 : Integrable (fun x : ℝ => (Complex.I * (t : ℂ) ^ 5 / 120) * ((x ^ 5 : ℝ) : ℂ))
      (P : Measure ℝ) :=
    h5.ofReal.const_mul _
  have hi01 : Integrable (fun x : ℝ => 1 + Complex.I * (t : ℂ) * (x : ℂ)) (P : Measure ℝ) :=
    hi0.add hi1
  have hi012 : Integrable
      (fun x : ℝ => 1 + Complex.I * (t : ℂ) * (x : ℂ) - ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ))
      (P : Measure ℝ) :=
    hi01.sub hi2
  have hi0123 : Integrable
      (fun x : ℝ =>
        1 + Complex.I * (t : ℂ) * (x : ℂ) - ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ) -
          (Complex.I * (t : ℂ) ^ 3 / 6) * ((x ^ 3 : ℝ) : ℂ))
      (P : Measure ℝ) :=
    hi012.sub hi3
  have hi01234 : Integrable
      (fun x : ℝ =>
        1 + Complex.I * (t : ℂ) * (x : ℂ) - ((t : ℂ) ^ 2 / 2) * ((x ^ 2 : ℝ) : ℂ) -
          (Complex.I * (t : ℂ) ^ 3 / 6) * ((x ^ 3 : ℝ) : ℂ) +
          ((t : ℂ) ^ 4 / 24) * ((x ^ 4 : ℝ) : ℂ))
      (P : Measure ℝ) :=
    hi0123.add hi4
  have hi_poly : Integrable poly (P : Measure ℝ) :=
    hi01234.add hi5
  have hint_poly :
      (∫ x : ℝ, poly x ∂(P : Measure ℝ)) =
        1 - (t : ℂ) ^ 2 / 2 -
          Complex.I * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6 +
          (fourthMoment P : ℂ) * (t : ℂ) ^ 4 / 24 +
          Complex.I * (fifthSignedMoment P : ℂ) * (t : ℂ) ^ 5 / 120 := by
    dsimp [poly]
    rw [integral_add hi01234 hi5,
      integral_add hi0123 hi4,
      integral_sub hi012 hi3,
      integral_sub hi01 hi2,
      integral_add hi0 hi1,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul,
      integral_complex_ofReal, integral_complex_ofReal, integral_complex_ofReal,
      integral_complex_ofReal, integral_complex_ofReal]
    simp only [integral_const, probReal_univ, one_smul,
      hP.mean_zero, hP.second_moment_one, Complex.ofReal_zero, Complex.ofReal_one]
    unfold thirdSignedMoment fourthMoment fifthSignedMoment
    ring
  have hdiff_eq :
      marginalCharFun P t -
          (1 - (t : ℂ) ^ 2 / 2 -
            Complex.I * (thirdSignedMoment P : ℂ) * (t : ℂ) ^ 3 / 6 +
            (fourthMoment P : ℂ) * (t : ℂ) ^ 4 / 24 +
            Complex.I * (fifthSignedMoment P : ℂ) * (t : ℂ) ^ 5 / 120) =
        ∫ x : ℝ, (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - poly x) ∂(P : Measure ℝ) := by
    rw [marginalCharFun_apply, ← hint_poly, ← integral_sub hi_exp hi_poly]
  rw [hdiff_eq]
  have hpoint : ∀ x : ℝ,
      ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - poly x‖ ≤ (|t| ^ 6 / 720) * x ^ 6 := by
    intro x
    have hexp_eq : (t : ℂ) * (x : ℂ) * Complex.I = Complex.I * ((t * x : ℝ) : ℂ) := by
      push_cast; ring
    have hpoly_eq : poly x =
        ∑ k ∈ Finset.range 6, (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) := by
      rw [sum_range_six_mul_I_eq]
      dsimp [poly]
      push_cast
      ring
    rw [hexp_eq, hpoly_eq]
    calc
      ‖Complex.exp (Complex.I * ((t * x : ℝ) : ℂ)) -
          ∑ k ∈ Finset.range 6, (Complex.I * ((t * x : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)‖ ≤
          |t * x| ^ 6 / 720 := norm_exp_mul_I_sub_sum_range_six_le (t * x)
      _ = (|t| ^ 6 / 720) * x ^ 6 := by
          rw [abs_mul, mul_pow]
          have hx6 : |x| ^ 6 = x ^ 6 := by
            calc |x| ^ 6 = (|x| ^ 2) ^ 3 := by ring
            _ = (x ^ 2) ^ 3 := by rw [sq_abs]
            _ = x ^ 6 := by ring
          rw [hx6]
          ring
  calc
    ‖∫ x : ℝ, (Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - poly x) ∂(P : Measure ℝ)‖ ≤
        ∫ x : ℝ, ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) - poly x‖ ∂(P : Measure ℝ) :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, (|t| ^ 6 / 720) * x ^ 6 ∂(P : Measure ℝ) :=
      integral_mono (hi_exp.sub hi_poly).norm (h6.const_mul _) hpoint
    _ = sixthMoment P * |t| ^ 6 / 720 := by
      rw [integral_const_mul]
      unfold sixthMoment
      ring

/-! ## 2. Quadratic complex exponential bound on `‖w‖ ≤ 1 / 6` -/

/-- Rational upper bound `Real.exp (1 / 6) < 6 / 5` proved from Mathlib's `Real.exp_bound'`. -/
theorem exp_one_sixth_lt_six_fifths : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
  have h := Real.exp_bound' (x := (1 / 6 : ℝ)) (by norm_num) (by norm_num)
    (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

/-- For `‖w‖ ≤ 1 / 6`, `‖exp w - 1 - w - w^2 / 2‖ ≤ ‖w‖^3 / 5`
(`sections/fourier.tex`, line 2038). -/
theorem norm_cexp_sub_quadratic_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 6) :
    ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ ≤ ‖w‖ ^ 3 / 5 := by
  have hsum_c :
      Complex.exp w - 1 - w - w ^ 2 / 2 =
        Complex.exp w - ∑ m ∈ Finset.range 3, w ^ m / (m.factorial : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast
    ring
  rw [hsum_c]
  have hmaj := Complex.norm_exp_sub_sum_le_exp_norm_sub_sum w 3
  have hsum_r :
      (∑ m ∈ Finset.range 3, ‖w‖ ^ m / (m.factorial : ℝ)) = 1 + ‖w‖ + ‖w‖ ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  rw [hsum_r] at hmaj
  have h0 : 0 ≤ ‖w‖ := norm_nonneg w
  have h1 : ‖w‖ ≤ 1 := hw.trans (by norm_num)
  have hexp := Real.exp_bound' h0 h1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hexp
  norm_num at hexp
  have hw3 : 0 ≤ ‖w‖ ^ 3 := pow_nonneg h0 3
  have hw4 : ‖w‖ ^ 4 ≤ (1 / 6 : ℝ) * ‖w‖ ^ 3 := by
    calc ‖w‖ ^ 4 = ‖w‖ * ‖w‖ ^ 3 := by ring
    _ ≤ (1 / 6 : ℝ) * ‖w‖ ^ 3 := mul_le_mul_of_nonneg_right hw hw3
  linarith

/-! ## 3. Direct low-frequency Taylor expansion `j:fourier:taylor` (eq. 2041–2044) -/

/-- Sixth-order direct low-frequency remainder `r_6(t)` defined by
`f(t) - h(t) = -a t^4 - i z t^5 + r_6(t)` (`sections/fourier.tex`, eq. 2042). -/
def charTaylorRem6 (P : ProbabilityMeasure ℝ) (t : ℝ) : ℂ :=
  marginalCharFun P t - cubicGaussianCharFun P t +
    (fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 + Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5

/-- Exact decomposition `f(t) - h(t) = -a t^4 - i z t^5 + r_6(t)`
(`sections/fourier.tex`, eq. 2042). -/
theorem marginalCharFun_sub_cubicGaussianCharFun_eq (P : ProbabilityMeasure ℝ) (t : ℝ) :
    marginalCharFun P t - cubicGaussianCharFun P t =
      -(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 -
        Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5 + charTaylorRem6 P t := by
  unfold charTaylorRem6
  ring

/-- Norm bound on the cubic Gaussian exponent `w = -t^2 / 2 - i γ t^3 / 6` on `0 ≤ t ≤ 1 / 2`:
`‖w‖ ≤ t^2 (1 / 2 + g^2 / 144) < 1 / 6` when `|γ| ≤ g ≤ 37 / 20`
(`sections/fourier.tex`, lines 2037–2038). -/
theorem norm_cubicGaussianExponent_le {γ g t : ℝ}
    (hg : |γ| ≤ g) (hg_hi : g ≤ 37 / 20) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    let w : ℂ := -((t : ℂ) ^ 2 / 2) - Complex.I * (γ : ℂ) * (t : ℂ) ^ 3 / 6
    ‖w‖ ≤ t ^ 2 * (1 / 2 + g ^ 2 / 144) ∧ t ^ 2 * (1 / 2 + g ^ 2 / 144) < 1 / 6 := by
  intro w
  have hg0 : 0 ≤ g := (abs_nonneg γ).trans hg
  have hγ_sq : γ ^ 2 ≤ g ^ 2 := by
    have habs : |γ| ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (abs_nonneg γ) hg 2
    rwa [sq_abs] at habs
  have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hw_eq : w = ((-t ^ 2 / 2 : ℝ) : ℂ) + ((-γ * t ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    dsimp [w]
    push_cast
    ring
  have hw_norm_sq : ‖w‖ ^ 2 = t ^ 4 * (1 / 4 + γ ^ 2 * t ^ 2 / 36) := by
    rw [← Complex.normSq_eq_norm_sq, hw_eq, Complex.normSq_add_mul_I]
    ring
  have hinner_le : 1 / 4 + γ ^ 2 * t ^ 2 / 36 ≤ (1 / 2 + g ^ 2 / 144) ^ 2 := by
    have hprod : γ ^ 2 * t ^ 2 ≤ g ^ 2 * (1 / 4 : ℝ) :=
      mul_le_mul hγ_sq ht_sq (sq_nonneg t) (sq_nonneg g)
    have hg4 : 0 ≤ (g ^ 2 / 144) ^ 2 := sq_nonneg _
    nlinarith
  have hsq_bound : ‖w‖ ^ 2 ≤ (t ^ 2 * (1 / 2 + g ^ 2 / 144)) ^ 2 := by
    calc
      ‖w‖ ^ 2 = t ^ 4 * (1 / 4 + γ ^ 2 * t ^ 2 / 36) := hw_norm_sq
      _ ≤ t ^ 4 * (1 / 2 + g ^ 2 / 144) ^ 2 :=
        mul_le_mul_of_nonneg_left hinner_le (by positivity)
      _ = (t ^ 2 * (1 / 2 + g ^ 2 / 144)) ^ 2 := by ring
  have hrhs_nn : 0 ≤ t ^ 2 * (1 / 2 + g ^ 2 / 144) := by positivity
  have hnorm_le : ‖w‖ ≤ t ^ 2 * (1 / 2 + g ^ 2 / 144) := by
    nlinarith [norm_nonneg w]
  have hg_sq_hi : g ^ 2 ≤ (37 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hg0 hg_hi 2
  have hlt_sixth : t ^ 2 * (1 / 2 + g ^ 2 / 144) < 1 / 6 := by
    have hfac : 1 / 2 + g ^ 2 / 144 ≤ 1 / 2 + (37 / 20 : ℝ) ^ 2 / 144 := by linarith
    have hmul : t ^ 2 * (1 / 2 + g ^ 2 / 144) ≤
        (1 / 4 : ℝ) * (1 / 2 + (37 / 20 : ℝ) ^ 2 / 144) :=
      mul_le_mul ht_sq hfac (by positivity) (by norm_num)
    linarith
  exact ⟨hnorm_le, hlt_sixth⟩

/-- Direct sixth-order remainder bound `‖r_6(t)‖ ≤ E t^6` on `0 ≤ t ≤ 1 / 2`
(`j:fourier:taylor`, `sections/fourier.tex`, eq. 2043), reusing `pairedLowE M₆ g`. -/
theorem StandardizedLaw.norm_charTaylorRem6_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {g M₆ t : ℝ} (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hM6 : sixthMoment P ≤ M₆) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    ‖charTaylorRem6 P t‖ ≤ pairedLowE M₆ g * t ^ 6 := by
  set γ := thirdSignedMoment P
  set w : ℂ := -((t : ℂ) ^ 2 / 2) - Complex.I * (γ : ℂ) * (t : ℂ) ^ 3 / 6
  set T₅ : ℂ :=
    1 - (t : ℂ) ^ 2 / 2 - Complex.I * (γ : ℂ) * (t : ℂ) ^ 3 / 6 +
      (fourthMoment P : ℂ) * (t : ℂ) ^ 4 / 24 +
      Complex.I * (fifthSignedMoment P : ℂ) * (t : ℂ) ^ 5 / 120
  have hrem_split :
      charTaylorRem6 P t =
        (marginalCharFun P t - T₅) - (Complex.exp w - 1 - w - w ^ 2 / 2) +
          ((γ ^ 2 * t ^ 6 / 72 : ℝ) : ℂ) := by
    unfold charTaylorRem6 cubicGaussianCharFun fourierCoeffA fourierCoeffZ
    dsimp [T₅, w, γ]
    push_cast
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      marginalCharFun P t - Complex.exp (-((t : ℂ) ^ 2 / 2) - Complex.I * (γ : ℂ) * (t : ℂ) ^ 3 / 6) +
          ((3 - (fourthMoment P : ℂ)) / 24) * (t : ℂ) ^ 4 +
          Complex.I * ((10 * (γ : ℂ) - (fifthSignedMoment P : ℂ)) / 120) * (t : ℂ) ^ 5 =
        (marginalCharFun P t -
            (1 - (t : ℂ) ^ 2 / 2 - Complex.I * (γ : ℂ) * (t : ℂ) ^ 3 / 6 +
              (fourthMoment P : ℂ) * (t : ℂ) ^ 4 / 24 +
              Complex.I * (fifthSignedMoment P : ℂ) * (t : ℂ) ^ 5 / 120)) -
          (Complex.exp (-((t : ℂ) ^ 2 / 2) - Complex.I * (γ : ℂ) * (t : ℂ) ^ 3 / 6) - 1 -
            (-((t : ℂ) ^ 2 / 2) - Complex.I * (γ : ℂ) * (t : ℂ) ^ 3 / 6) -
            (-((t : ℂ) ^ 2 / 2) - Complex.I * (γ : ℂ) * (t : ℂ) ^ 3 / 6) ^ 2 / 2) +
          (-(Complex.I ^ 2) * (γ : ℂ) ^ 2 * (t : ℂ) ^ 6 / 72) := by ring
      _ = _ := by rw [hI2]; ring
  obtain ⟨hw_le, hw_lt⟩ := norm_cubicGaussianExponent_le hg hg_hi ht0 ht_half
  have hf_bound : ‖marginalCharFun P t - T₅‖ ≤ M₆ / 720 * t ^ 6 := by
    have h1 := hP.norm_marginalCharFun_sub_taylor5_le h6 t
    rw [abs_of_nonneg ht0] at h1
    have h2 : sixthMoment P * t ^ 6 / 720 ≤ M₆ / 720 * t ^ 6 := by
      have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
      nlinarith
    exact h1.trans h2
  have hw_bound : ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ ≤
      (1 / 2 + g ^ 2 / 144) ^ 3 / 5 * t ^ 6 := by
    calc
      ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ ≤ ‖w‖ ^ 3 / 5 :=
        norm_cexp_sub_quadratic_le (hw_le.trans hw_lt.le)
      _ ≤ (t ^ 2 * (1 / 2 + g ^ 2 / 144)) ^ 3 / 5 := by
        have hpow := pow_le_pow_left₀ (norm_nonneg w) hw_le 3
        linarith
      _ = (1 / 2 + g ^ 2 / 144) ^ 3 / 5 * t ^ 6 := by ring
  have hγ_bound : ‖((γ ^ 2 * t ^ 6 / 72 : ℝ) : ℂ)‖ ≤ g ^ 2 / 72 * t ^ 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hγ_sq : γ ^ 2 ≤ g ^ 2 := by
      have habs : |γ| ^ 2 ≤ g ^ 2 := pow_le_pow_left₀ (abs_nonneg γ) hg 2
      rwa [sq_abs] at habs
    have ht6 : 0 ≤ t ^ 6 := pow_nonneg ht0 6
    nlinarith
  rw [hrem_split]
  calc
    ‖(marginalCharFun P t - T₅) - (Complex.exp w - 1 - w - w ^ 2 / 2) +
        ((γ ^ 2 * t ^ 6 / 72 : ℝ) : ℂ)‖ ≤
      ‖(marginalCharFun P t - T₅) - (Complex.exp w - 1 - w - w ^ 2 / 2)‖ +
        ‖((γ ^ 2 * t ^ 6 / 72 : ℝ) : ℂ)‖ := norm_add_le _ _
    _ ≤ ‖marginalCharFun P t - T₅‖ + ‖Complex.exp w - 1 - w - w ^ 2 / 2‖ +
          ‖((γ ^ 2 * t ^ 6 / 72 : ℝ) : ℂ)‖ := by
        linarith [norm_sub_le (marginalCharFun P t - T₅) (Complex.exp w - 1 - w - w ^ 2 / 2)]
    _ ≤ M₆ / 720 * t ^ 6 + (1 / 2 + g ^ 2 / 144) ^ 3 / 5 * t ^ 6 + g ^ 2 / 72 * t ^ 6 := by
        linarith
    _ = pairedLowE M₆ g * t ^ 6 := by
        unfold pairedLowE
        ring

/-- Direct fourth-order difference bound `‖f(t) - h(t)‖ ≤ B t^4` on `0 ≤ t ≤ 1 / 2`
(`j:fourier:taylor`, `sections/fourier.tex`, eq. 2044), reusing `pairedLowB A Z M₆ g`. -/
theorem StandardizedLaw.norm_marginalCharFun_sub_cubicGaussianCharFun_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {A Z M₆ g t : ℝ} (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hM6 : sixthMoment P ≤ M₆)
    (hA : |fourierCoeffA P| ≤ A) (hZ : |fourierCoeffZ P| ≤ Z)
    (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    ‖marginalCharFun P t - cubicGaussianCharFun P t‖ ≤ pairedLowB A Z M₆ g * t ^ 4 := by
  rw [marginalCharFun_sub_cubicGaussianCharFun_eq]
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hZ
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hE0 : 0 ≤ pairedLowE M₆ g := by
    unfold pairedLowE
    positivity
  have ht4 : 0 ≤ t ^ 4 := pow_nonneg ht0 4
  have ht_sq : t ^ 2 ≤ 1 / 4 := by nlinarith
  have htA : ‖-(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4‖ ≤ A * t ^ 4 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_right hA ht4
  have htZ : ‖Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5‖ ≤ (Z / 2) * t ^ 4 := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    calc
      |fourierCoeffZ P| * t ^ 5 ≤ Z * (t * t ^ 4) := by
        have hpow5 : t ^ 5 = t * t ^ 4 := by ring
        rw [hpow5]
        exact mul_le_mul_of_nonneg_right hZ (by positivity)
      _ ≤ Z * ((1 / 2 : ℝ) * t ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_half ht4) hZ0
      _ = (Z / 2) * t ^ 4 := by ring
  have htE : ‖charTaylorRem6 P t‖ ≤ (pairedLowE M₆ g / 4) * t ^ 4 := by
    calc
      ‖charTaylorRem6 P t‖ ≤ pairedLowE M₆ g * t ^ 6 :=
        hP.norm_charTaylorRem6_le h6 hg hg_hi hM6 ht0 ht_half
      _ = pairedLowE M₆ g * (t ^ 2 * t ^ 4) := by ring
      _ ≤ pairedLowE M₆ g * ((1 / 4 : ℝ) * t ^ 4) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht_sq ht4) hE0
      _ = (pairedLowE M₆ g / 4) * t ^ 4 := by ring
  calc
    ‖-(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 -
        Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5 + charTaylorRem6 P t‖ ≤
      ‖-(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 -
          Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5‖ + ‖charTaylorRem6 P t‖ :=
      norm_add_le _ _
    _ ≤ ‖-(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4‖ +
          ‖Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5‖ + ‖charTaylorRem6 P t‖ := by
      linarith [norm_sub_le (-(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4)
        (Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5)]
    _ ≤ A * t ^ 4 + (Z / 2) * t ^ 4 + (pairedLowE M₆ g / 4) * t ^ 4 := by linarith
    _ = pairedLowB A Z M₆ g * t ^ 4 := by
      unfold pairedLowB
      ring

/-- Existential packaging of `charTaylorRem6` on `Set.Icc (0 : ℝ) (1 / 2)` matching the
pointwise Taylor interface for `j:fourier:low-common`. -/
theorem StandardizedLaw.exists_charTaylorRem6_on_Icc
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {g M₆ : ℝ} (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hM6 : sixthMoment P ≤ M₆) :
    ∃ r₆ : ℝ → ℂ, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      marginalCharFun P t - cubicGaussianCharFun P t =
        -(fourierCoeffA P : ℂ) * (t : ℂ) ^ 4 -
          Complex.I * (fourierCoeffZ P : ℂ) * (t : ℂ) ^ 5 + r₆ t ∧
        ‖r₆ t‖ ≤ pairedLowE M₆ g * t ^ 6 :=
  ⟨charTaylorRem6 P, fun t ht =>
    ⟨marginalCharFun_sub_cubicGaussianCharFun_eq P t,
      hP.norm_charTaylorRem6_le h6 hg hg_hi hM6 ht.1 ht.2⟩⟩

/-! ## 4. Symmetrized fourth moment and Gaussian modulus decay on `[0, 1 / 2]` -/

/-- Global fourth-order cosine upper bound `cos u ≤ 1 - u^2 / 2 + u^4 / 24` for all `u : ℝ`,
extracted from the real part of `norm_expImagTaylorRem_le 4 u`. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four_div_twenty_four (u : ℝ) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h4 := norm_expImagTaylorRem_le 4 u
  have hsum4 :
      (∑ k ∈ Finset.range 4, (Complex.I * (u : ℂ)) ^ k / (k.factorial : ℂ)) =
        ((1 - u ^ 2 / 2 : ℝ) : ℂ) + ((u - u ^ 3 / 6 : ℝ) : ℂ) * Complex.I := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast
    simp only [mul_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hI3 : Complex.I ^ 3 = -Complex.I := by
      calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [hI2]; ring
    rw [hI2, hI3]
    ring
  have hre : (expImagTaylorRem 4 u).re = Real.cos u - (1 - u ^ 2 / 2) := by
    unfold expImagTaylorRem
    have hexp_re : (Complex.exp (Complex.I * (u : ℂ))).re = Real.cos u := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    rw [hsum4, Complex.sub_re, hexp_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, add_zero]
  have habs : |Real.cos u - (1 - u ^ 2 / 2)| ≤ u ^ 4 / 24 := by
    have hle := (Complex.abs_re_le_norm (expImagTaylorRem 4 u)).trans h4
    rw [hre] at hle
    have hu4 : |u| ^ 4 / ((4 : ℕ).factorial : ℝ) = u ^ 4 / 24 := by
      have hpow : |u| ^ 4 = (|u| ^ 2) ^ 2 := by ring
      rw [hpow, sq_abs]
      norm_num [Nat.factorial]
      ring
    rwa [hu4] at hle
  linarith [(abs_le.mp habs).2]

/-- Symmetrization identity `‖f(t)‖^2 = ∫ cos(t (p.1 - p.2)) ∂pairLaw P`
(`sections/fourier.tex`, lines 1901 and 2173). -/
theorem norm_marginalCharFun_sq_eq_integral_cos (P : ProbabilityMeasure ℝ) (t : ℝ) :
    ‖marginalCharFun P t‖ ^ 2 =
      ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂pairLaw P := by
  have hprod :
      marginalCharFun P t * conj (marginalCharFun P t) =
        ∫ p : ℝ × ℝ, Complex.exp (((t * (p.1 - p.2) : ℝ) : ℂ) * Complex.I) ∂pairLaw P := by
    rw [marginalCharFun_apply, ← integral_conj]
    unfold pairLaw
    rw [← integral_prod_mul]
    congr 1; funext p
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp [Complex.conj_I]
    ring
  have hi_pair : Integrable
      (fun p : ℝ × ℝ => Complex.exp (((t * (p.1 - p.2) : ℝ) : ℂ) * Complex.I)) (pairLaw P) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have hre := congr_arg Complex.re hprod
  have hlhs : (marginalCharFun P t * conj (marginalCharFun P t)).re = ‖marginalCharFun P t‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hrhs :
      (∫ p : ℝ × ℝ, Complex.exp (((t * (p.1 - p.2) : ℝ) : ℂ) * Complex.I) ∂pairLaw P).re =
        ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂pairLaw P := by
    have hre_int := integral_re hi_pair
    simp only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re] at hre_int
    exact hre_int.symm
  rw [hlhs, hrhs] at hre
  exact hre

/-- Under `StandardizedLaw P`, `(p.1 - p.2)^2` is integrable under `pairLaw P`. -/
theorem StandardizedLaw.integrable_pairLaw_sub_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) (pairLaw P) := by
  unfold pairLaw
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * (1 : ℝ)) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    hP.integrable_sq.mul_prod (integrable_const 1)
  have h2 : Integrable (fun p : ℝ × ℝ => (-2 * p.1) * p.2) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_id.const_mul (-2)).mul_prod hP.integrable_id
  have h3 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * p.2 ^ 2) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (integrable_const 1).mul_prod hP.integrable_sq
  refine ((h1.add h2).add h3).congr (Filter.Eventually.of_forall fun p => ?_)
  dsimp; ring

/-- Symmetrized second moment `∫ (p.1 - p.2)^2 ∂pairLaw P = 2`. -/
theorem StandardizedLaw.integral_pairLaw_sub_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂pairLaw P) = 2 := by
  unfold pairLaw
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * (1 : ℝ)) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    hP.integrable_sq.mul_prod (integrable_const 1)
  have h2 : Integrable (fun p : ℝ × ℝ => (-2 * p.1) * p.2) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_id.const_mul (-2)).mul_prod hP.integrable_id
  have h3 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * p.2 ^ 2) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (integrable_const 1).mul_prod hP.integrable_sq
  have heq : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) =
      fun p : ℝ × ℝ => p.1 ^ 2 * 1 + (-2 * p.1) * p.2 + 1 * p.2 ^ 2 := by
    funext p; ring
  rw [heq, integral_add (h1.fun_add h2) h3, integral_add h1 h2,
    integral_prod_mul (f := fun x : ℝ => x ^ 2) (g := fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (f := fun x : ℝ => -2 * x) (g := fun y : ℝ => y),
    integral_prod_mul (f := fun _ : ℝ => (1 : ℝ)) (g := fun y : ℝ => y ^ 2),
    integral_const_mul]
  simp [probReal_univ, hP.mean_zero, hP.second_moment_one]
  norm_num

/-- Under `StandardizedLaw P` and finite fourth moment, `(p.1 - p.2)^4` is integrable
under `pairLaw P`. -/
theorem StandardizedLaw.integrable_pairLaw_sub_pow_four {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 4) (pairLaw P) := by
  unfold pairLaw
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 4 * (1 : ℝ)) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    h4.mul_prod (integrable_const 1)
  have h2 : Integrable (fun p : ℝ × ℝ => (-4 * p.1 ^ 3) * p.2) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_cube.const_mul (-4)).mul_prod hP.integrable_id
  have h3 : Integrable (fun p : ℝ × ℝ => (6 * p.1 ^ 2) * p.2 ^ 2) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_sq.const_mul 6).mul_prod hP.integrable_sq
  have h4' : Integrable (fun p : ℝ × ℝ => (-4 * p.1) * p.2 ^ 3) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_id.const_mul (-4)).mul_prod hP.integrable_cube
  have h5 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * p.2 ^ 4) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (integrable_const 1).mul_prod h4
  refine ((((h1.add h2).add h3).add h4').add h5).congr
    (Filter.Eventually.of_forall fun p => ?_)
  dsimp; ring

/-- Symmetrized fourth moment `∫ (p.1 - p.2)^4 ∂pairLaw P = 2 * fourthMoment P + 6`
(`sections/fourier.tex`, line 2045). -/
theorem StandardizedLaw.integral_pairLaw_sub_pow_four {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 ∂pairLaw P) = 2 * fourthMoment P + 6 := by
  unfold pairLaw
  have h1 : Integrable (fun p : ℝ × ℝ => p.1 ^ 4 * (1 : ℝ)) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    h4.mul_prod (integrable_const 1)
  have h2 : Integrable (fun p : ℝ × ℝ => (-4 * p.1 ^ 3) * p.2) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_cube.const_mul (-4)).mul_prod hP.integrable_id
  have h3 : Integrable (fun p : ℝ × ℝ => (6 * p.1 ^ 2) * p.2 ^ 2) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_sq.const_mul 6).mul_prod hP.integrable_sq
  have h4' : Integrable (fun p : ℝ × ℝ => (-4 * p.1) * p.2 ^ 3) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (hP.integrable_id.const_mul (-4)).mul_prod hP.integrable_cube
  have h5 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * p.2 ^ 4) ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    (integrable_const 1).mul_prod h4
  have h12 : Integrable (fun p : ℝ × ℝ => p.1 ^ 4 * 1 + (-4 * p.1 ^ 3) * p.2)
      ((P : Measure ℝ).prod (P : Measure ℝ)) := h1.add h2
  have h123 : Integrable
      (fun p : ℝ × ℝ => p.1 ^ 4 * 1 + (-4 * p.1 ^ 3) * p.2 + (6 * p.1 ^ 2) * p.2 ^ 2)
      ((P : Measure ℝ).prod (P : Measure ℝ)) := h12.add h3
  have h1234 : Integrable
      (fun p : ℝ × ℝ =>
        p.1 ^ 4 * 1 + (-4 * p.1 ^ 3) * p.2 + (6 * p.1 ^ 2) * p.2 ^ 2 + (-4 * p.1) * p.2 ^ 3)
      ((P : Measure ℝ).prod (P : Measure ℝ)) := h123.add h4'
  have heq : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 4) =
      fun p : ℝ × ℝ =>
        p.1 ^ 4 * 1 + (-4 * p.1 ^ 3) * p.2 + (6 * p.1 ^ 2) * p.2 ^ 2 +
          (-4 * p.1) * p.2 ^ 3 + 1 * p.2 ^ 4 := by
    funext p; ring
  rw [heq, integral_add h1234 h5, integral_add h123 h4', integral_add h12 h3, integral_add h1 h2,
    integral_prod_mul (f := fun x : ℝ => x ^ 4) (g := fun _ : ℝ => (1 : ℝ)),
    integral_prod_mul (f := fun x : ℝ => -4 * x ^ 3) (g := fun y : ℝ => y),
    integral_prod_mul (f := fun x : ℝ => 6 * x ^ 2) (g := fun y : ℝ => y ^ 2),
    integral_prod_mul (f := fun x : ℝ => -4 * x) (g := fun y : ℝ => y ^ 3),
    integral_prod_mul (f := fun _ : ℝ => (1 : ℝ)) (g := fun y : ℝ => y ^ 4),
    integral_const_mul, integral_const_mul, integral_const_mul]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul,
    hP.mean_zero, hP.second_moment_one]
  unfold fourthMoment
  ring

/-- Global quartic modulus bound `‖f(t)‖^2 ≤ 1 - t^2 + (M + 3) t^4 / 12` for all `t : ℝ`
when `fourthMoment P ≤ M` (`sections/fourier.tex`, line 2046). -/
theorem StandardizedLaw.norm_marginalCharFun_sq_le_quartic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) (t : ℝ) :
    ‖marginalCharFun P t‖ ^ 2 ≤ 1 - t ^ 2 + (M + 3) * t ^ 4 / 12 := by
  rw [norm_marginalCharFun_sq_eq_integral_cos]
  have hi_cos : Integrable (fun p : ℝ × ℝ => Real.cos (t * (p.1 - p.2))) (pairLaw P) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hi_0 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (pairLaw P) := integrable_const 1
  have hi_2 : Integrable (fun p : ℝ × ℝ => (-(t ^ 2 / 2)) * (p.1 - p.2) ^ 2) (pairLaw P) :=
    hP.integrable_pairLaw_sub_sq.const_mul (-(t ^ 2 / 2))
  have hi_4 : Integrable (fun p : ℝ × ℝ => (t ^ 4 / 24) * (p.1 - p.2) ^ 4) (pairLaw P) :=
    (hP.integrable_pairLaw_sub_pow_four h4).const_mul (t ^ 4 / 24)
  have hi_maj : Integrable
      (fun p : ℝ × ℝ =>
        1 + (-(t ^ 2 / 2)) * (p.1 - p.2) ^ 2 + (t ^ 4 / 24) * (p.1 - p.2) ^ 4)
      (pairLaw P) :=
    (hi_0.fun_add hi_2).fun_add hi_4
  have hmono :
      (∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂pairLaw P) ≤
        ∫ p : ℝ × ℝ,
          (1 + (-(t ^ 2 / 2)) * (p.1 - p.2) ^ 2 + (t ^ 4 / 24) * (p.1 - p.2) ^ 4)
          ∂pairLaw P := by
    refine integral_mono hi_cos hi_maj fun p => ?_
    have hc := cos_le_one_sub_sq_div_two_add_pow_four_div_twenty_four (t * (p.1 - p.2))
    linarith [show (t * (p.1 - p.2)) ^ 2 = t ^ 2 * (p.1 - p.2) ^ 2 by ring,
      show (t * (p.1 - p.2)) ^ 4 = t ^ 4 * (p.1 - p.2) ^ 4 by ring]
  have hval :
      (∫ p : ℝ × ℝ,
          (1 + (-(t ^ 2 / 2)) * (p.1 - p.2) ^ 2 + (t ^ 4 / 24) * (p.1 - p.2) ^ 4)
          ∂pairLaw P) =
        1 - t ^ 2 + (fourthMoment P + 3) * t ^ 4 / 12 := by
    rw [integral_add (hi_0.fun_add hi_2) hi_4,
      integral_add hi_0 hi_2,
      integral_const_mul, integral_const_mul,
      hP.integral_pairLaw_sub_sq, hP.integral_pairLaw_sub_pow_four h4]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    ring
  have ht4 : 0 ≤ t ^ 4 := by positivity
  linarith [mul_le_mul_of_nonneg_right hM ht4]

/-- Scalar quadratic reduction on `0 ≤ t ≤ 1 / 2` when `-3 ≤ M`:
`1 - t^2 + (M + 3) t^4 / 12 ≤ 1 - (45 - M) t^2 / 48` (`sections/fourier.tex`, line 2046). -/
theorem quartic_charFun_majorant_le_quadratic {M t : ℝ}
    (hM3 : -3 ≤ M) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    1 - t ^ 2 + (M + 3) * t ^ 4 / 12 ≤ 1 - (45 - M) * t ^ 2 / 48 := by
  have hid :
      (1 - (45 - M) * t ^ 2 / 48) - (1 - t ^ 2 + (M + 3) * t ^ 4 / 12) =
        (M + 3) / 48 * t ^ 2 * (1 - 4 * t ^ 2) := by
    ring
  have h1 : 0 ≤ (M + 3) / 48 * t ^ 2 := by
    have hM_nn : 0 ≤ M + 3 := by linarith
    positivity
  have h2 : 0 ≤ 1 - 4 * t ^ 2 := by nlinarith
  nlinarith

/-- Measure-level corollary on `0 ≤ t ≤ 1 / 2`: `1 - t^2 + (M + 3) t^4 / 12 ≤ 1 - (45 - M) t^2 / 48`
whenever `fourthMoment P ≤ M` (`1 ≤ fourthMoment P` automatically supplies `-3 ≤ M`). -/
theorem StandardizedLaw.quartic_le_quadratic_on_half
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M t : ℝ} (hM : fourthMoment P ≤ M) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    1 - t ^ 2 + (M + 3) * t ^ 4 / 12 ≤ 1 - (45 - M) * t ^ 2 / 48 := by
  have h1M : 1 ≤ M := (hP.one_le_fourthMoment h4).trans hM
  exact quartic_charFun_majorant_le_quadratic (by linarith) ht0 ht_half

/-- Gaussian modulus bound `‖marginalCharFun P t‖ ≤ exp(-((45 - M) t^2 / 96))` on `0 ≤ t ≤ 1 / 2`
(`sections/fourier.tex`, line 2046; holds for all `M ≥ fourthMoment P`, in particular `M ≤ 45`). -/
theorem StandardizedLaw.norm_marginalCharFun_le_exp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M t : ℝ} (hM : fourthMoment P ≤ M) (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    ‖marginalCharFun P t‖ ≤ Real.exp (-((45 - M) * t ^ 2 / 96)) := by
  have hsq1 := hP.norm_marginalCharFun_sq_le_quartic h4 hM t
  have hsq2 := hP.quartic_le_quadratic_on_half h4 hM ht0 ht_half
  have hexp1 : 1 - (45 - M) * t ^ 2 / 48 ≤ Real.exp (-((45 - M) * t ^ 2 / 48)) := by
    have h := Real.add_one_le_exp (-((45 - M) * t ^ 2 / 48))
    linarith
  have hexp_sq :
      Real.exp (-((45 - M) * t ^ 2 / 48)) = Real.exp (-((45 - M) * t ^ 2 / 96)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsq_le : ‖marginalCharFun P t‖ ^ 2 ≤ Real.exp (-((45 - M) * t ^ 2 / 96)) ^ 2 := by
    linarith
  have hexp_pos : 0 ≤ Real.exp (-((45 - M) * t ^ 2 / 96)) := (Real.exp_pos _).le
  nlinarith [norm_nonneg (marginalCharFun P t)]

/-- Gaussian modulus bound `‖cubicGaussianCharFun P t‖ ≤ exp(-((45 - M) t^2 / 96))`
(`sections/fourier.tex`, line 2046; holds for all `t : ℝ` and all `M ≥ fourthMoment P`,
in particular `M ≤ 45`). -/
theorem StandardizedLaw.norm_cubicGaussianCharFun_le_exp
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {M : ℝ} (hM : fourthMoment P ≤ M) (t : ℝ) :
    ‖cubicGaussianCharFun P t‖ ≤ Real.exp (-((45 - M) * t ^ 2 / 96)) := by
  rw [norm_cubicGaussianCharFun, Real.exp_le_exp]
  have h1M : 1 ≤ M := (hP.one_le_fourthMoment h4).trans hM
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  nlinarith

/-! ## 5. General 2-term complex power telescoping (`2 ≤ n`) and Milestone A instantiation -/

/-- General second-order complex power telescoping bound (`2 ≤ n`):
for `u, v : ℂ` and `R ≥ 0` with `‖u‖ ≤ R` and `‖v‖ ≤ R`,
`‖u^n - v^n - n (u - v) v^(n - 1)‖ ≤ (1 / 2) n (n - 1) ‖u - v‖^2 R^(n - 2)`. -/
theorem norm_pow_sub_pow_sub_linear_le {n : ℕ} (hn : 2 ≤ n) (u v : ℂ) {R : ℝ}
    (hR : 0 ≤ R) (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖u ^ n - v ^ n - (n : ℂ) * (u - v) * v ^ (n - 1)‖ ≤
      (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * ‖u - v‖ ^ 2 * R ^ (n - 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    rw [show 0 + 2 = 2 from rfl]
    norm_num
    have hid : u ^ 2 - v ^ 2 - 2 * (u - v) * v = (u - v) ^ 2 := by ring
    rw [hid, norm_pow]
  | succ k ih =>
    have ih' := ih (by omega : 2 ≤ k + 2)
    have hsub1 : k + 1 + 2 - 1 = k + 2 := by omega
    have hsub2 : k + 1 + 2 - 2 = k + 1 := by omega
    have hsub0 : k + 2 - 1 = k + 1 := by omega
    have hsub0' : k + 2 - 2 = k := by omega
    rw [hsub1, hsub2]
    rw [hsub0, hsub0'] at ih'
    have hrec :
        u ^ (k + 1 + 2) - v ^ (k + 1 + 2) - ((k + 1 + 2 : ℕ) : ℂ) * (u - v) * v ^ (k + 2) =
          u * (u ^ (k + 2) - v ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * (u - v) * v ^ (k + 1)) +
            ((k + 2 : ℕ) : ℂ) * (u - v) ^ 2 * v ^ (k + 1) := by
      push_cast
      ring
    rw [hrec]
    have ht1 :
        ‖u * (u ^ (k + 2) - v ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * (u - v) * v ^ (k + 1))‖ ≤
          (1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            ‖u - v‖ ^ 2 * R ^ (k + 1) := by
      rw [norm_mul]
      calc
        ‖u‖ * ‖u ^ (k + 2) - v ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * (u - v) * v ^ (k + 1)‖ ≤
            R * ((1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
              ‖u - v‖ ^ 2 * R ^ k) :=
          mul_le_mul hu ih' (norm_nonneg _) hR
        _ = (1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
              ‖u - v‖ ^ 2 * R ^ (k + 1) := by
          rw [pow_succ]
          ring
    have ht2 :
        ‖((k + 2 : ℕ) : ℂ) * (u - v) ^ 2 * v ^ (k + 1)‖ ≤
          ((k + 2 : ℕ) : ℝ) * ‖u - v‖ ^ 2 * R ^ (k + 1) := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg v) hv (k + 1)) (by positivity)
    calc
      ‖u * (u ^ (k + 2) - v ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * (u - v) * v ^ (k + 1)) +
          ((k + 2 : ℕ) : ℂ) * (u - v) ^ 2 * v ^ (k + 1)‖ ≤
        ‖u * (u ^ (k + 2) - v ^ (k + 2) - ((k + 2 : ℕ) : ℂ) * (u - v) * v ^ (k + 1))‖ +
          ‖((k + 2 : ℕ) : ℂ) * (u - v) ^ 2 * v ^ (k + 1)‖ := norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * ((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1) *
            ‖u - v‖ ^ 2 * R ^ (k + 1) +
          ((k + 2 : ℕ) : ℝ) * ‖u - v‖ ^ 2 * R ^ (k + 1) := add_le_add ht1 ht2
      _ = (1 / 2 : ℝ) * ((k + 1 + 2 : ℕ) : ℝ) * (((k + 1 + 2 : ℕ) : ℝ) - 1) *
            ‖u - v‖ ^ 2 * R ^ (k + 1) := by
        push_cast
        ring

/-- **Milestone A second-order characteristic-power remainder bound on `[0, 1 / 2]`**
(`sections/fourier.tex`, line 2047; valid for all `2 ≤ n` and `M ≥ fourthMoment P`,
in particular `M ≤ 111 / 10`):
`‖f(t)^n - h(t)^n - n (f(t) - h(t)) h(t)^(n - 1)‖ ≤ (1 / 2) n (n - 1) B^2 t^8 exp(-((n - 2)(45 - M) / 96) t^2)`. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_sub_cubicGaussianCharFun_pow_sub_linear_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {n : ℕ} (hn : 2 ≤ n)
    {M A Z M₆ g t : ℝ} (hM : fourthMoment P ≤ M)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hM6 : sixthMoment P ≤ M₆)
    (hA : |fourierCoeffA P| ≤ A) (hZ : |fourierCoeffZ P| ≤ Z)
    (ht0 : 0 ≤ t) (ht_half : t ≤ 1 / 2) :
    ‖marginalCharFun P t ^ n - cubicGaussianCharFun P t ^ n -
        (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
          cubicGaussianCharFun P t ^ (n - 1)‖ ≤
      (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 * t ^ 8 *
        Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2) := by
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) := integrable_fourth_of_sixth h6
  set R := Real.exp (-((45 - M) * t ^ 2 / 96))
  have hR : 0 ≤ R := (Real.exp_pos _).le
  have hu : ‖marginalCharFun P t‖ ≤ R :=
    hP.norm_marginalCharFun_le_exp h4 hM ht0 ht_half
  have hv : ‖cubicGaussianCharFun P t‖ ≤ R :=
    hP.norm_cubicGaussianCharFun_le_exp h4 hM t
  have htel := norm_pow_sub_pow_sub_linear_le hn (marginalCharFun P t) (cubicGaussianCharFun P t)
    hR hu hv
  have hdiff := hP.norm_marginalCharFun_sub_cubicGaussianCharFun_le h6 hg hg_hi hM6 hA hZ
    ht0 ht_half
  have hdiff_sq :
      ‖marginalCharFun P t - cubicGaussianCharFun P t‖ ^ 2 ≤ pairedLowB A Z M₆ g ^ 2 * t ^ 8 := by
    calc
      ‖marginalCharFun P t - cubicGaussianCharFun P t‖ ^ 2 ≤
          (pairedLowB A Z M₆ g * t ^ 4) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hdiff 2
      _ = pairedLowB A Z M₆ g ^ 2 * t ^ 8 := by ring
  have hR_pow :
      R ^ (n - 2) = Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2) := by
    dsimp [R]
    rw [← Real.exp_nat_mul, Nat.cast_sub hn]
    congr 1
    push_cast
    ring
  have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hn1_sub : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn1
    positivity
  calc
    ‖marginalCharFun P t ^ n - cubicGaussianCharFun P t ^ n -
        (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
          cubicGaussianCharFun P t ^ (n - 1)‖ ≤
      (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) *
        ‖marginalCharFun P t - cubicGaussianCharFun P t‖ ^ 2 * R ^ (n - 2) := htel
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) *
          (pairedLowB A Z M₆ g ^ 2 * t ^ 8) * R ^ (n - 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_sq hcoeff_nn) (pow_nonneg hR _)
    _ = (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 * t ^ 8 *
          Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2) := by
      rw [hR_pow]
      ring

/-- `Set.Icc (0 : ℝ) (1 / 2)` packaging of the second-order characteristic-power remainder bound,
matching the pointwise telescoping hypothesis of `j:fourier:low-common`. -/
theorem StandardizedLaw.norm_marginalCharFun_pow_sub_on_Icc
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {n : ℕ} (hn : 2 ≤ n)
    {M A Z M₆ g : ℝ} (hM : fourthMoment P ≤ M)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hM6 : sixthMoment P ≤ M₆)
    (hA : |fourierCoeffA P| ≤ A) (hZ : |fourierCoeffZ P| ≤ Z) :
    ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      ‖marginalCharFun P t ^ n - cubicGaussianCharFun P t ^ n -
          (n : ℂ) * (marginalCharFun P t - cubicGaussianCharFun P t) *
            cubicGaussianCharFun P t ^ (n - 1)‖ ≤
        (1 / 2 : ℝ) * (n : ℝ) * ((n : ℝ) - 1) * pairedLowB A Z M₆ g ^ 2 * t ^ 8 *
          Real.exp (-(((n : ℝ) - 2) * (45 - M) / 96) * t ^ 2) :=
  fun _ ht =>
    hP.norm_marginalCharFun_pow_sub_cubicGaussianCharFun_pow_sub_linear_le
      h6 hn hM hg hg_hi hM6 hA hZ ht.1 ht.2

end BerryEsseen
