module

public import BerryEsseen.Analysis.HankelAndCubicLoss
public import BerryEsseen.Analysis.RadialFourthMoment

/-!
# Signed moment cells before central-gap acquisition

The same actual law supplies rho, beta, gamma, and the fourth moment. Gram
positivity therefore restricts which signed cells are possible. The K1
enclosure retains its center `-3*rho*beta` instead of symmetrizing it away.
Neither argument assumes a central support gap or a phase-density floor.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Radius of the existing radial K1 cancellation interval. -/
def k1CancellationRadius (r : ℝ) : ℝ := (96 - 18*r)*(r-1)/13

/-- Lower product endpoint for nonnegative rho and a signed beta interval. -/
def signedRhoBetaLower (r₀ r₁ b₀ : ℝ) : ℝ := min (r₀*b₀) (r₁*b₀)

/-- Upper product endpoint for nonnegative rho and a signed beta interval. -/
def signedRhoBetaUpper (r₀ r₁ b₁ : ℝ) : ℝ := max (r₀*b₁) (r₁*b₁)

/-- Distance from zero to an interval, set to zero when it crosses zero. -/
def intervalAbsLower (a b : ℝ) : ℝ := max 0 (max a (-b))

theorem intervalAbsLower_nonneg (a b : ℝ) : 0 ≤ intervalAbsLower a b :=
  le_max_left _ _

/-- An interval enclosure supplies a lower bound for the absolute value,
including singleton intervals and intervals crossing zero. -/
theorem intervalAbsLower_le_abs {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    intervalAbsLower a b ≤ |x| := by
  unfold intervalAbsLower
  exact max_le (abs_nonneg _) (max_le (ha.trans (le_abs_self _))
    ((neg_le_neg hb).trans (neg_le_abs _)))

/-- Because rho is nonnegative, its product with a signed beta interval is
bounded by the appropriate two endpoints of the full rectangle. -/
theorem mul_mem_Icc_signedRhoBeta {r₀ r₁ b₀ b₁ r b : ℝ}
    (hr₀ : 0 ≤ r₀) (hr : r ∈ Icc r₀ r₁) (hb : b ∈ Icc b₀ b₁) :
    r*b ∈ Icc (signedRhoBetaLower r₀ r₁ b₀) (signedRhoBetaUpper r₀ r₁ b₁) := by
  have hr0 : 0 ≤ r := hr₀.trans hr.1
  have hlo : signedRhoBetaLower r₀ r₁ b₀ ≤ r*b₀ := by
    unfold signedRhoBetaLower
    rcases le_total 0 b₀ with hpos | hneg
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hr.1 hpos)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hr.2 hneg)
  have hup : r*b₁ ≤ signedRhoBetaUpper r₀ r₁ b₁ := by
    unfold signedRhoBetaUpper
    rcases le_total 0 b₁ with hpos | hneg
    · exact (mul_le_mul_of_nonneg_right hr.2 hpos).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_right hr.1 hneg).trans (le_max_left _ _)
  exact ⟨hlo.trans (mul_le_mul_of_nonneg_left hb.1 hr0),
    (mul_le_mul_of_nonneg_left hb.2 hr0).trans hup⟩

theorem k1CancellationRadius_nonneg {r : ℝ} (hr : r ∈ Icc (1 : ℝ) (37/20)) :
    0 ≤ k1CancellationRadius r := by
  unfold k1CancellationRadius
  exact div_nonneg (mul_nonneg (by linarith [hr.2]) (by linarith [hr.1]))
    (by norm_num)

/-- The cancellation radius is increasing throughout the proven rho range. -/
theorem k1CancellationRadius_mono {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ 37/20) :
    k1CancellationRadius a ≤ k1CancellationRadius b := by
  have hprod : 0 ≤ (b-a)*(114-18*(a+b)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold k1CancellationRadius
  nlinarith only [hprod]

/-- Signed K1 cancellation at the actual rho and beta. -/
theorem StandardizedLaw.k1Moment_mem_Icc_cancellation {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 6)
    (hr : thirdAbsoluteMoment P ≤ 37/20) :
    k1Moment P ∈ Icc
      (-3*thirdAbsoluteMoment P*signedSecondMoment P-k1CancellationRadius (thirdAbsoluteMoment P))
      (-3*thirdAbsoluteMoment P*signedSecondMoment P+k1CancellationRadius (thirdAbsoluteMoment P)) := by
  have h := abs_le.mp (hP.abs_k1Moment_add_three_mul_le hR hr)
  change _ ∈ Icc _ _
  dsimp only [Set.mem_Icc, k1CancellationRadius]
  constructor <;> linarith [h.1, h.2]

/-- Outward K1 enclosure for one signed rho/beta cell. Support and cell
membership remain actual-law hypotheses; no numerical cover is asserted. -/
theorem StandardizedLaw.k1Moment_mem_Icc_of_signed_cell {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {r₀ r₁ b₀ b₁ : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 6)
    (hr₀ : 0 ≤ r₀) (hrlo : r₀ ≤ thirdAbsoluteMoment P)
    (hrup : thirdAbsoluteMoment P ≤ r₁) (hu : r₁ ≤ 37/20)
    (hb₀ : b₀ ≤ signedSecondMoment P) (hb₁ : signedSecondMoment P ≤ b₁) :
    k1Moment P ∈ Icc
      (-3*signedRhoBetaUpper r₀ r₁ b₁-k1CancellationRadius r₁)
      (-3*signedRhoBetaLower r₀ r₁ b₀+k1CancellationRadius r₁) := by
  have hk := hP.k1Moment_mem_Icc_cancellation hR (hrup.trans hu)
  have hp := mul_mem_Icc_signedRhoBeta hr₀ ⟨hrlo, hrup⟩ ⟨hb₀, hb₁⟩
  have hd := k1CancellationRadius_mono hrup hu
  constructor <;> nlinarith only [hk.1, hk.2, hp.1, hp.2, hd]

/-- Division-free form of the Gram projection inequality. The denominator
clearing is justified by the actual strict inequality `|beta|<1`. -/
theorem StandardizedLaw.gram_residual_sq_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ)) :
    (thirdSignedMoment P-thirdAbsoluteMoment P*signedSecondMoment P)^2 ≤
      (1-signedSecondMoment P^2)*(fourthMoment P-thirdAbsoluteMoment P^2) := by
  have hb := hP.abs_signedSecondMoment_lt_one
  have hden : 0 < 1-signedSecondMoment P^2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  have hgram := hP.fourthMoment_ge_gram_projection h4
  have hdiv : (thirdSignedMoment P-thirdAbsoluteMoment P*signedSecondMoment P)^2 /
      (1-signedSecondMoment P^2) ≤ fourthMoment P-thirdAbsoluteMoment P^2 := by linarith
  have h := (div_le_iff₀ hden).mp hdiv
  nlinarith only [h]

/-- The fourth-moment excess in the Gram inequality is nonnegative. -/
theorem StandardizedLaw.fourthMoment_sub_rho_sq_nonneg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ)) :
    0 ≤ fourthMoment P-thirdAbsoluteMoment P^2 := by
  have hb := hP.abs_signedSecondMoment_lt_one
  have hden : 0 < 1-signedSecondMoment P^2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  have h := hP.gram_residual_sq_le h4
  exact nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h) hden

/-- Bounded support turns radial fourth-moment pricing into a joint constraint
on the three signed moments. The right side tends to zero at rho=1. -/
theorem StandardizedLaw.gram_residual_sq_le_radial {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    (thirdSignedMoment P-thirdAbsoluteMoment P*signedSecondMoment P)^2 ≤
      (1-signedSecondMoment P^2)*
        (1+((R+1)^2/(R+1/2))*(thirdAbsoluteMoment P-1)-thirdAbsoluteMoment P^2) := by
  have hb := hP.abs_signedSecondMoment_lt_one
  have hden : 0 ≤ 1-signedSecondMoment P^2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  exact (hP.gram_residual_sq_le (integrable_fourth_of_ae_abs_le hR)).trans
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (hP.fourthMoment_le_radial hR) _) hden)

/-- Necessary Gram inequality for an entire signed moment cell. The interval
distance on the left retains the sign relation between gamma and rho*beta.
It can be used as an exact exclusion test; it does not assert feasibility. -/
theorem StandardizedLaw.signedMomentCell_gram_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    {r₀ r₁ b₀ b₁ g₀ g₁ M : ℝ}
    (hr₀ : 0 ≤ r₀) (hr : thirdAbsoluteMoment P ∈ Icc r₀ r₁)
    (hb : signedSecondMoment P ∈ Icc b₀ b₁)
    (hg : thirdSignedMoment P ∈ Icc g₀ g₁) (hM : fourthMoment P ≤ M) :
    intervalAbsLower (g₀-signedRhoBetaUpper r₀ r₁ b₁)
        (g₁-signedRhoBetaLower r₀ r₁ b₀)^2 ≤
      (1-intervalAbsLower b₀ b₁^2)*(M-r₀^2) := by
  have hprod := mul_mem_Icc_signedRhoBeta hr₀ hr hb
  have hd := intervalAbsLower_le_abs
    (show g₀-signedRhoBetaUpper r₀ r₁ b₁ ≤
      thirdSignedMoment P-thirdAbsoluteMoment P*signedSecondMoment P by linarith [hg.1, hprod.2])
    (show thirdSignedMoment P-thirdAbsoluteMoment P*signedSecondMoment P ≤
      g₁-signedRhoBetaLower r₀ r₁ b₀ by linarith [hg.2, hprod.1])
  have hbabs := intervalAbsLower_le_abs hb.1 hb.2
  have hbsq : intervalAbsLower b₀ b₁^2 ≤ signedSecondMoment P^2 := by
    nlinarith only [hbabs, intervalAbsLower_nonneg b₀ b₁, sq_abs (signedSecondMoment P)]
  have hb_lt := hP.abs_signedSecondMoment_lt_one
  have hbden : 0 ≤ 1-signedSecondMoment P^2 := by
    nlinarith [sq_abs (signedSecondMoment P), abs_nonneg (signedSecondMoment P)]
  have hrho0 : 0 ≤ thirdAbsoluteMoment P := hr₀.trans hr.1
  have hrhosq : r₀^2 ≤ thirdAbsoluteMoment P^2 := by nlinarith only [hr.1, hr₀, hrho0]
  have hMnonneg := hP.fourthMoment_sub_rho_sq_nonneg h4
  have hprodle := mul_le_mul (show 1-signedSecondMoment P^2 ≤
      1-intervalAbsLower b₀ b₁^2 by linarith only [hbsq])
    (show fourthMoment P-thirdAbsoluteMoment P^2 ≤ M-r₀^2 by linarith only [hM, hrhosq])
    hMnonneg (by linarith only [hbden, hbsq] : 0 ≤ 1-intervalAbsLower b₀ b₁^2)
  have hgram := (hP.gram_residual_sq_le h4).trans hprodle
  have hdist0 := intervalAbsLower_nonneg (g₀-signedRhoBetaUpper r₀ r₁ b₁)
    (g₁-signedRhoBetaLower r₀ r₁ b₀)
  nlinarith only [hgram, hdist0, hd, sq_abs (thirdSignedMoment P-thirdAbsoluteMoment P*signedSecondMoment P)]

/-- A strict reversal of the necessary cell inequality excludes an actual
standardized law from that entire closed cell. -/
theorem StandardizedLaw.not_mem_signedMomentCell_of_gram {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P : Measure ℝ))
    {r₀ r₁ b₀ b₁ g₀ g₁ M : ℝ} (hr₀ : 0 ≤ r₀) (hM : fourthMoment P ≤ M)
    (hfail : (1-intervalAbsLower b₀ b₁^2)*(M-r₀^2) <
      intervalAbsLower (g₀-signedRhoBetaUpper r₀ r₁ b₁)
        (g₁-signedRhoBetaLower r₀ r₁ b₀)^2) :
    ¬(thirdAbsoluteMoment P ∈ Icc r₀ r₁ ∧ signedSecondMoment P ∈ Icc b₀ b₁ ∧
      thirdSignedMoment P ∈ Icc g₀ g₁) := by
  rintro ⟨hr, hb, hg⟩
  exact (not_lt_of_ge (hP.signedMomentCell_gram_le h4 hr₀ hr hb hg hM)) hfail

end BerryEsseen
