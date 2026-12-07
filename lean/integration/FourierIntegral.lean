module

public import integration.FourierIntegrand
public import BerryEsseen.Analysis.EdgeworthPayoff

/-! Integrate the six terms of the low-frequency majorant. The positive
half-line Gaussian moments are evaluated after extending their domain.
The true Fourier integral retains the original cutoff and threshold. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.LowFrequency

def lowIntegralAt (n : ℕ) (P : ProbabilityMeasure ℝ) (H : ℝ) : ℝ :=
  ∫ t in Ioc (0:ℝ) (cutoff:ℝ),
    |(Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))*compensatedCharDiff P n t).im|/t^3

private def halfMoment (j : ℕ) (rate : ℝ) : ℝ :=
  ∫ t in Ioi (0:ℝ), gaussianTerm j rate t

private theorem integrated {n : ℕ} (hn : 2 < n) {A Z E B rate g H : ℝ}
    (ha : 0 ≤ A) (hz : 0 ≤ Z) (he : 0 ≤ E) (hg : 0 ≤ g) (hr : 0 < rate) :
    (∫ t in Ioc (0:ℝ) (cutoff:ℝ), integrandMajorantAt n A Z E B rate g H t) ≤
      (n:ℝ)*(Z+A*|H|)*halfMoment 2 (((n:ℝ)-1)/2) + ((n:ℝ)*(n-1)/6)*A*g*halfMoment 4 (((n:ℝ)-1)/2) +
      (n:ℝ)*E*halfMoment 3 (((n:ℝ)-1)/2) + ((n:ℝ)*(n-1)/2)*B^2*halfMoment 5 (((n:ℝ)-2)*rate) +
      (n:ℝ)^3*g^3/1296*halfMoment 6 ((n:ℝ)/2) + |H| * (n:ℝ)^2*g^2/72*halfMoment 4 ((n:ℝ)/2) := by
  have hn₂ : 0 < (n:ℝ)-2 := sub_pos.mpr (by exact_mod_cast hn)
  have hn₁ : 0 < (n:ℝ)-1 := by linarith only [hn₂]
  have term (j : ℕ) {r : ℝ} (pos : 0 < r) (c : ℝ) :
      IntegrableOn (fun t => c*gaussianTerm j r t) (Ioi 0) :=
    (integrableOn_pow_mul_exp_neg_mul_sq j pos).const_mul c
  have i₁ := term 2 (by positivity : (0:ℝ) < (((n:ℝ)-1)/2)) ((n:ℝ)*(Z+A*|H|))
  have i₂ := term 4 (by positivity : (0:ℝ) < (((n:ℝ)-1)/2)) (((n:ℝ)*(n-1)/6)*A*g)
  have i₃ := term 3 (by positivity : (0:ℝ) < (((n:ℝ)-1)/2)) ((n:ℝ)*E)
  have i₄ := term 5 (by positivity : 0 < ((n:ℝ)-2)*rate) (((n:ℝ)*(n-1)/2)*B^2)
  have i₅ := term 6 (by positivity : (0:ℝ) < (n:ℝ)/2) ((n:ℝ)^3*g^3/1296)
  have i₆ := term 4 (by positivity : (0:ℝ) < (n:ℝ)/2) (|H| * (n:ℝ)^2*g^2/72)
  have i₁₂ := i₁.fun_add i₂
  have i₁₃ := i₁₂.fun_add i₃
  have i₁₄ := i₁₃.fun_add i₄
  have i₁₅ := i₁₄.fun_add i₅
  have allterms := i₁₅.fun_add i₆
  calc
    _ ≤ ∫ t in Ioi (0:ℝ), integrandMajorantAt n A Z E B rate g H t := by
      apply setIntegral_mono_set allterms _ Ioc_subset_Ioi_self.eventuallyLE
      filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
      have t₀ := ht.le
      change 0 ≤ integrandMajorantAt n A Z E B rate g H t
      unfold integrandMajorantAt gaussianTerm; positivity
    _ = _ := by
      unfold integrandMajorantAt halfMoment
      rw [integral_add i₁₅ i₆, integral_add i₁₄ i₅, integral_add i₁₃ i₄,
        integral_add i₁₂ i₃, integral_add i₁ i₂]
      simp only [integral_const_mul]

private theorem physical_integral {n : ℕ} (hn : 2 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {H A Z E B rate g : ℝ}
    (pointwise : ∀ t ∈ Ioc (0:ℝ) (cutoff:ℝ),
      |(Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))*compensatedCharDiff P n t).im|/t^3 ≤
        integrandMajorantAt n A Z E B rate g H t) :
    lowIntegralAt n P H ≤ ∫ t in Ioc (0:ℝ) (cutoff:ℝ), integrandMajorantAt n A Z E B rate g H t := by
  unfold lowIntegralAt
  apply setIntegral_mono_on _ _ measurableSet_Ioc pointwise
  · have full := integrableOn_compensatedCharDiff_im_div_cube law (n:=n) (by omega) H
    refine IntegrableOn.congr_fun (full.mono_set Ioc_subset_Ioi_self).norm (fun t ht => ?_) measurableSet_Ioc
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos ht.1 3)]
  · apply integrableOn_Ioc_of_continuous
    · unfold integrandMajorantAt gaussianTerm; fun_prop
    · norm_num [cutoff]

private theorem half_even {j : ℕ} {r c : ℝ} (hr : 0 < r)
    (unit : (∫ x in Ioi (0:ℝ), x^j*Real.exp (-(x^2/2))) = c) :
    halfMoment j r = c/Real.sqrt (2*r)^(j+1) :=
  (integral_Ioi_zero_pow_mul_exp_neg_mul_sq j hr).trans (by rw [unit])

/-- Evaluate the six Gaussian moments. The power remainder uses
n·(n−1) ≤ n². -/
private theorem evaluate {n : ℕ} (hn : 2 < n) {A Z E B rate g H v : ℝ} (hr : 0 < rate)
    (bound : v ≤ (n:ℝ)*(Z+A*|H|)*halfMoment 2 (((n:ℝ)-1)/2) + ((n:ℝ)*(n-1)/6)*A*g*halfMoment 4 (((n:ℝ)-1)/2) +
      (n:ℝ)*E*halfMoment 3 (((n:ℝ)-1)/2) + ((n:ℝ)*(n-1)/2)*B^2*halfMoment 5 (((n:ℝ)-2)*rate) +
      (n:ℝ)^3*g^3/1296*halfMoment 6 ((n:ℝ)/2) + |H| * (n:ℝ)^2*g^2/72*halfMoment 4 ((n:ℝ)/2)) :
    let I := Real.sqrt (Real.pi/2)
    let f := ((n:ℝ)/((n:ℝ)-1):ℝ)*Real.sqrt ((n:ℝ)/((n:ℝ)-1))
    Real.sqrt (n:ℝ)*v ≤ f*I*(Z+A*|H|+A*g/2) + (15*I/1296)*g^3 + (3*I/72)*|H| * g^2 +
      (E/(2*(((n:ℝ)-1)/(2*(n:ℝ)))^2)+B^2/(2*((1-2/(n:ℝ))*rate)^3))/Real.sqrt (n:ℝ) := by
  intro I f
  let N : ℝ := n
  let m := N-1
  let u := N-2
  have u₀ : 0 < u := sub_pos.mpr (by dsimp only [N]; exact_mod_cast hn)
  have m₀ : 0 < m := by dsimp only [m,u] at u₀ ⊢; linarith only [u₀]
  have N₀ : 0 < N := by dsimp only [m] at m₀; linarith only [m₀]
  let s := Real.sqrt m
  let q := Real.sqrt N
  have s₀ : 0 < s := Real.sqrt_pos.mpr m₀
  have q₀ : 0 < q := Real.sqrt_pos.mpr N₀
  have s₂ : s^2 = m := Real.sq_sqrt m₀.le
  have q₂ : q^2 = N := Real.sq_sqrt N₀.le
  have odd : halfMoment 5 (u*rate) = 1/(u*rate)^3 := by
    rw [half_even (by positivity) integral_Ioi_zero_pow5_mul_exp,
      show Real.sqrt (2*(u*rate))^(5+1) = (Real.sqrt (2*(u*rate))^2)^3 by ring,
      Real.sq_sqrt (by positivity)]
    field_simp
    ring
  change v ≤ N*(Z+A*|H|)*halfMoment 2 (m/2) + (N*m/6)*A*g*halfMoment 4 (m/2) +
    N*E*halfMoment 3 (m/2) + (N*m/2)*B^2*halfMoment 5 (u*rate) +
    N^3*g^3/1296*halfMoment 6 (N/2) + |H| * N^2*g^2/72*halfMoment 4 (N/2) at bound
  rw [half_even (by positivity) integral_Ioi_zero_sq_mul_exp,
    half_even (by positivity) integral_Ioi_zero_pow4_mul_exp,
    half_even (by positivity) integral_Ioi_zero_pow3_mul_exp,odd,
    half_even (by positivity) integral_Ioi_zero_pow6_mul_exp,
    half_even (by positivity) integral_Ioi_zero_pow4_mul_exp,
    show 2*(m/2)=m by ring, show 2*(N/2)=N by ring] at bound
  change v ≤ N*(Z+A*|H|)*(I/s^3)+(N*m/6)*A*g*(3*I/s^5) +
    N*E*(2/s^4)+(N*m/2)*B^2*(1/(u*rate)^3) +
    N^3*g^3/1296*(15*I/q^7) + |H| * N^2*g^2/72*(3*I/q^5) at bound
  have oddPower (x : ℝ) (j : ℕ) : x^(2*j+1) = (x^2)^j*x := by rw [pow_succ,pow_mul]
  rw [show s^3=m*s by rw [pow_succ,s₂],
    show s^5=m^2*s by simpa [s₂] using oddPower s 2,
    show s^4=m^2 by rw [show s^4=(s^2)^2 by ring,s₂],
    show q^7=N^3*q by simpa [q₂] using oddPower q 3,
    show q^5=N^2*q by simpa [q₂] using oddPower q 2] at bound
  have fval : f = (N/m)*(q/s) := by
    change N/m*Real.sqrt (N/m) = _
    rw [Real.sqrt_div N₀.le]
  rw [fval]
  change q*v ≤ (N/m)*(q/s)*I*(Z+A*|H|+A*g/2) + (15*I/1296)*g^3 +
    (3*I/72)*|H| * g^2 + (E/(2*(m/(2*N))^2)+B^2/(2*((1-2/N)*rate)^3))/q
  have edge : N*m/2 ≤ N^2/2 := by dsimp [m]; nlinarith only [N₀]
  have power := mul_le_mul_of_nonneg_right edge (show 0 ≤ B^2*(1/(u*rate)^3) by positivity)
  have coarse : v ≤ N*(Z+A*|H|)*(I/(m*s)) + N*m/6*A*g*(3*I/(m^2*s)) +
      N*E*(2/m^2) + N^2/2*B^2*(1/(u*rate)^3) +
      N^3*g^3/1296*(15*I/(N^3*q)) + |H| * N^2*g^2/72*(3*I/(N^2*q)) := by
    linarith only [bound,power]
  apply (mul_le_mul_of_nonneg_left coarse q₀.le).trans_eq
  rw [show 1-2/N=u/N by dsimp [u]; field_simp]
  field_simp
  ring_nf
  rw [q₂]
  ring

/-- Integrating the pointwise envelope gives the analytic three-term
estimate for the original law, including its raw threshold dependence. -/
theorem gaussian_integral_at {n : ℕ} (hn : 2 < n) {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {H A Z E B rate g : ℝ} (ha : 0 ≤ A) (hz : 0 ≤ Z) (he : 0 ≤ E)
    (hg : 0 ≤ g) (hr : 0 < rate)
    (pointwise : ∀ t ∈ Ioc (0:ℝ) (cutoff:ℝ),
      |(Complex.exp (-Complex.I*(t:ℂ)*(H:ℂ))*compensatedCharDiff P n t).im|/t^3 ≤
        integrandMajorantAt n A Z E B rate g H t) :
    let I := Real.sqrt (Real.pi/2)
    let f := ((n:ℝ)/((n:ℝ)-1):ℝ)*Real.sqrt ((n:ℝ)/((n:ℝ)-1))
    Real.sqrt (n:ℝ)*lowIntegralAt n P H ≤ f*I*(Z+A*|H|+A*g/2) +
      (15*I/1296)*g^3 + (3*I/72)*|H| * g^2 +
      (E/(2*(((n:ℝ)-1)/(2*(n:ℝ)))^2)+B^2/(2*((1-2/(n:ℝ))*rate)^3))/Real.sqrt (n:ℝ) :=
  evaluate hn hr ((physical_integral hn law pointwise).trans (integrated hn ha hz he hg hr))

abbrev lowIntegral := lowIntegralAt 15

end Sharp.LowFrequency
