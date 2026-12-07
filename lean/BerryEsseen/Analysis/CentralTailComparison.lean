module

public import BerryEsseen.Probability.QuarticScoreComparison

/-!
# Explicit Quadratic Noise-Loss Estimate for the Uniform Central Tail (`Section dc:tail`)

This module formalizes **Section `dc:tail`, Subsection `A quadratic estimate for the noise loss`**
(`main.tex`, lines 1446–1513, `sections/tail.tex`) and connects it end-to-end to the
actual standardized iid law `P`:

1. **Monotonicity of `rayRepair` and `matchedSlopeEta` (`lines 1464–1471`):**
   On the central-tail slope band `[1 - 931 / 250000, (1 - 931 / 250000)⁻¹]` with
   `c ≥ 19987 / 20000` and `R₀ ≤ 20039 / 20000`, one has
   `99 / 100 ≤ a^2 ≤ 126 / 125` and `matchedSlopeEta a c R₀ ≤ 11 / 1000`.
2. **Completion of the square for `quarticTailLoss` (`eq. dc:tail-loss-elementary`, lines 1473–1498):**
   With `C₀ = 489 / 1000`, `M = 126 / 125`, `T₀ = 321 / 4000`, and `A ≤ 11 / 20`,
   completing the square in `h = |u| ≤ 1 / 2` with
   `K = C₀ - 3 M T₀ - M / 8 = 30081 / 250000 > 0` yields
   `J = C₀ - M (11/20)^2 / 2 - 3 M T₀ / 2 - M^2 (11/20)^2 T₀ / K = 51182367 / 5013500000 > 51 / 5000`,
   so `quarticTailLoss a c R₀ A t u ≥ (99 / 100) * (51 / 5000) * t ≥ (5033853 / 500000000) * λ ≥ λ / 100`
   (and strictly `> λ / 100` for `λ > 0`).
3. **Actual-law central-tail score inequality (`eq. dc:tail-final-elementary`, lines 1503–1512):**
   Combining the exact repair identity `ρ_B (C - C_B) = b_k (Q / π_k - f(u)) + R` with
   `standardized_closedCDF_sub_le_quarticLoss` proves
   `ρ_B (C - C_B) ≤ -(3803 / 500000) * λ` for every `n ≥ 1000`, strictly excluding
   `C ≥ esseenConstant` whenever `C_B ≤ esseenConstant` and `λ > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-! ## 1. Monotonicity of `rayRepair` and central-tail slope/repair bounds -/

/-- Lower phase-derivative bound `a_- = 1 - 931 / 250000 = 249069 / 250000` in Section `dc:tail`. -/
def centralTailSlopeLower : ℝ := 1 - 931 / 250000

/-- Upper phase-derivative bound `a_+ = (1 - 931 / 250000)⁻¹ = 250000 / 249069` in Section `dc:tail`. -/
def centralTailSlopeUpper : ℝ := centralTailSlopeLower⁻¹

/-- `rayRepair t r` is antitone in `t > 0` and monotone in `r`. -/
theorem rayRepair_anti_left_mono_right {t₁ t₂ r₁ r₂ : ℝ}
    (ht₁ : 0 < t₁) (htt : t₁ ≤ t₂) (hrr : r₁ ≤ r₂) :
    rayRepair t₂ r₁ ≤ rayRepair t₁ r₂ := by
  have ht₂ : 0 < t₂ := ht₁.trans_le htt
  unfold rayRepair
  have h1 : max 0 ((1 - t₂ ^ 2) / 2) ≤ max 0 ((1 - t₁ ^ 2) / 2) := by
    apply max_le_max le_rfl
    nlinarith [ht₁, htt]
  have hmax_mono : max 0 (r₁ - 1) ≤ max 0 (r₂ - 1) :=
    max_le_max le_rfl (by linarith)
  have h2 : max 0 (r₁ - 1) / t₂ ≤ max 0 (r₂ - 1) / t₁ := by
    calc
      max 0 (r₁ - 1) / t₂ ≤ max 0 (r₁ - 1) / t₁ :=
        div_le_div_of_nonneg_left (le_max_left 0 _) ht₁ htt
      _ ≤ max 0 (r₂ - 1) / t₁ :=
        div_le_div_of_nonneg_right hmax_mono ht₁.le
  linarith

/-- Upper bound on `matchedSlopeEta a c R₀` from a lower bound on `a * c` and an upper bound on `R₀`. -/
theorem matchedSlopeEta_le_of_bounds {a c R₀ ac₁ R₁ : ℝ}
    (hac₁ : 0 < ac₁) (hac : ac₁ ≤ a * c) (hR : R₀ ≤ R₁) (hR₁ : 0 ≤ R₁) :
    matchedSlopeEta a c R₀ ≤ rayRepair ac₁ (R₁ / ac₁) := by
  have hac_pos : 0 < a * c := hac₁.trans_le hac
  have hratio : R₀ / (a * c) ≤ R₁ / ac₁ := by
    rcases le_or_gt R₀ 0 with hR₀ | hR₀
    · exact (div_nonpos_of_nonpos_of_nonneg hR₀ hac_pos.le).trans (div_nonneg hR₁ hac₁.le)
    · exact (div_le_div_of_nonneg_left hR₀.le hac₁ hac).trans
        (div_le_div_of_nonneg_right hR hac₁.le)
  exact rayRepair_anti_left_mono_right hac₁ hac hratio

/-- On `[centralTailSlopeLower, centralTailSlopeUpper]`, `0 < a` and `99 / 100 ≤ a^2 ≤ 126 / 125`
(`main.tex`, eq. 1465). -/
theorem centralTail_slope_sq_bounds {a : ℝ}
    (ha : a ∈ Icc centralTailSlopeLower centralTailSlopeUpper) :
    0 < a ∧ (99 / 100 : ℝ) ≤ a ^ 2 ∧ a ^ 2 ≤ 126 / 125 := by
  have hlo : (249069 / 250000 : ℝ) ≤ a := by
    unfold centralTailSlopeLower at ha
    norm_num at ha
    exact ha.1
  have hhi : a ≤ 250000 / 249069 := by
    unfold centralTailSlopeUpper centralTailSlopeLower at ha
    norm_num at ha
    exact ha.2
  have ha_pos : 0 < a := by linarith
  refine ⟨ha_pos, ?_, ?_⟩
  · have hsq : (99 / 100 : ℝ) ≤ (249069 / 250000) ^ 2 := by norm_num
    nlinarith
  · have hsq : ((250000 / 249069 : ℝ)) ^ 2 ≤ 126 / 125 := by norm_num
    nlinarith

/-- Both branches of `phaseSlope aLow aHigh u` lie in `[centralTailSlopeLower, centralTailSlopeUpper]`
whenever `centralTailSlopeLower ≤ aLow ≤ aHigh ≤ centralTailSlopeUpper`. -/
theorem phaseSlope_mem_centralTail_Icc {aLow aHigh : ℝ}
    (hlo : centralTailSlopeLower ≤ aLow) (hle : aLow ≤ aHigh)
    (hhi : aHigh ≤ centralTailSlopeUpper) (u : ℝ) :
    phaseSlope aLow aHigh u ∈ Icc centralTailSlopeLower centralTailSlopeUpper := by
  unfold phaseSlope
  split
  · exact ⟨hlo, hle.trans hhi⟩
  · exact ⟨hlo.trans hle, hhi⟩

/-- On the central-tail parameter domain (`a ≥ centralTailSlopeLower`, `c ≥ 19987 / 20000`,
`R₀ ≤ 20039 / 20000`), `matchedSlopeEta a c R₀ ≤ 11 / 1000` (`main.tex`, eq. 1466). -/
theorem matchedSlopeEta_centralTail_le {a c R₀ : ℝ}
    (ha : centralTailSlopeLower ≤ a) (hc : (19987 / 20000 : ℝ) ≤ c)
    (hR₀ : R₀ ≤ 20039 / 20000) :
    matchedSlopeEta a c R₀ ≤ 11 / 1000 := by
  set ac₁ : ℝ := centralTailSlopeLower * (19987 / 20000)
  have ha_pos : 0 < centralTailSlopeLower := by unfold centralTailSlopeLower; norm_num
  have hac₁_pos : 0 < ac₁ := by dsimp [ac₁]; positivity
  have hac : ac₁ ≤ a * c :=
    mul_le_mul ha hc (by norm_num) (ha_pos.le.trans ha)
  have hle := matchedSlopeEta_le_of_bounds hac₁_pos hac hR₀ (by norm_num)
  refine hle.trans ?_
  dsimp [ac₁, centralTailSlopeLower, rayRepair]
  norm_num

/-! ## 2. Completion of the square for `quarticTailLoss` (`eq. dc:tail-loss-elementary`) -/

/-- Exact square-completion lower bound for `quarticTailLoss` (`main.tex`, lines 1473–1495):
under `99 / 100 ≤ a^2 ≤ 126 / 125`, `matchedSlopeEta a c R₀ ≤ 11 / 1000`, `0 ≤ A ≤ 11 / 20`,
`|u| ≤ 1 / 2`, and `0 ≤ t ≤ 321 / 4000`,
`quarticTailLoss a c R₀ A t u ≥ (99 / 100) * (51182367 / 5013500000) * t ≥ (99 / 100) * (51 / 5000) * t`. -/
theorem quarticTailLoss_ge_centralTail_variance {a c R₀ A t u : ℝ}
    (ha_lo : (99 / 100 : ℝ) ≤ a ^ 2) (ha_hi : a ^ 2 ≤ 126 / 125)
    (heta : matchedSlopeEta a c R₀ ≤ 11 / 1000)
    (hA_nn : 0 ≤ A) (hA_hi : A ≤ 11 / 20)
    (hu : |u| ≤ 1 / 2)
    (ht_nn : 0 ≤ t) (ht_hi : t ≤ 321 / 4000) :
    (99 / 100 : ℝ) * (51182367 / 5013500000) * t ≤ quarticTailLoss a c R₀ A t u ∧
      (99 / 100 : ℝ) * (51 / 5000) * t ≤ quarticTailLoss a c R₀ A t u := by
  set h : ℝ := |u|
  have hh_nn : 0 ≤ h := abs_nonneg u
  have hu2 : u ^ 2 = h ^ 2 := (sq_abs u).symm
  have hh4 : h ^ 4 ≤ h ^ 2 / 4 := by
    have hsq : h ^ 2 ≤ 1 / 4 := by nlinarith [hu, hh_nn]
    nlinarith [sq_nonneg h, hsq]
  have hA2 : A ^ 2 ≤ (11 / 20 : ℝ) ^ 2 := by nlinarith [hA_nn, hA_hi]
  set C₀ : ℝ := 489 / 1000
  set M : ℝ := 126 / 125
  set T₀ : ℝ := 321 / 4000
  set K : ℝ := 30081 / 250000
  set J : ℝ := 51182367 / 5013500000
  have hC₀_le : C₀ ≤ 1 / 2 - matchedSlopeEta a c R₀ := by dsimp [C₀]; linarith
  have hpoly_le :
      A ^ 2 * t + 3 * t ^ 2 + 4 * A * h * t + 6 * u ^ 2 * t + h ^ 4 ≤
        (11 / 20 : ℝ) ^ 2 * t + 3 * T₀ * t + 4 * (11 / 20 : ℝ) * h * t +
          6 * h ^ 2 * T₀ + h ^ 2 / 4 := by
    rw [hu2]
    have ht1 : A ^ 2 * t ≤ (11 / 20 : ℝ) ^ 2 * t := mul_le_mul_of_nonneg_right hA2 ht_nn
    have ht2 : 3 * t ^ 2 ≤ 3 * T₀ * t := by nlinarith [ht_nn, ht_hi]
    have ht3 : 4 * A * h * t ≤ 4 * (11 / 20 : ℝ) * h * t := by
      have hht : 0 ≤ h * t := mul_nonneg hh_nn ht_nn
      nlinarith [mul_le_mul_of_nonneg_right hA_hi hht]
    have ht4 : 6 * h ^ 2 * t ≤ 6 * h ^ 2 * T₀ := by
      nlinarith [sq_nonneg h, ht_hi]
    exact add_le_add (add_le_add (add_le_add (add_le_add ht1 ht2) ht3) ht4) hh4
  have hpoly_nn : 0 ≤ A ^ 2 * t + 3 * t ^ 2 + 4 * A * h * t + 6 * u ^ 2 * t + h ^ 4 := by
    positivity
  have ha4_term :
      a ^ 4 / 2 * (A ^ 2 * t + 3 * t ^ 2 + 4 * A * h * t + 6 * u ^ 2 * t + h ^ 4) ≤
        a ^ 2 * ((M / 2) * ((11 / 20 : ℝ) ^ 2 * t + 3 * T₀ * t +
          4 * (11 / 20 : ℝ) * h * t + 6 * h ^ 2 * T₀ + h ^ 2 / 4)) := by
    have ha4 : a ^ 4 / 2 = a ^ 2 * (a ^ 2 / 2) := by ring
    rw [ha4, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
    exact mul_le_mul (by dsimp [M] at ha_hi ⊢; linarith) hpoly_le hpoly_nn (by dsimp [M]; norm_num)
  have ha2_lead :
      a ^ 2 * (C₀ * (t + h ^ 2)) ≤
        a ^ 2 * (1 / 2 - matchedSlopeEta a c R₀) * (t + h ^ 2) := by
    have hth : 0 ≤ t + h ^ 2 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hC₀_le hth
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg a)
    linarith
  have hbracket_ge :
      J * t ≤ C₀ * (t + h ^ 2) -
        (M / 2) * ((11 / 20 : ℝ) ^ 2 * t + 3 * T₀ * t +
          4 * (11 / 20 : ℝ) * h * t + 6 * h ^ 2 * T₀ + h ^ 2 / 4) := by
    have hsq_comp :
        0 ≤ K * (h - M * (11 / 20 : ℝ) * t / K) ^ 2 := by
      dsimp [K]
      positivity
    have ht_quad : t ^ 2 ≤ T₀ * t := by nlinarith [ht_nn, ht_hi]
    have hid :
        C₀ * (t + h ^ 2) -
          (M / 2) * ((11 / 20 : ℝ) ^ 2 * t + 3 * T₀ * t +
            4 * (11 / 20 : ℝ) * h * t + 6 * h ^ 2 * T₀ + h ^ 2 / 4) - J * t =
          K * (h - M * (11 / 20 : ℝ) * t / K) ^ 2 +
            (M ^ 2 * (11 / 20 : ℝ) ^ 2 / K) * (T₀ * t - t ^ 2) := by
      dsimp [C₀, M, T₀, K, J]
      ring
    have hrem_nn : 0 ≤ (M ^ 2 * (11 / 20 : ℝ) ^ 2 / K) * (T₀ * t - t ^ 2) :=
      mul_nonneg (by dsimp [M, K]; norm_num) (by linarith)
    linarith
  have hmain : (99 / 100 : ℝ) * J * t ≤ quarticTailLoss a c R₀ A t u := by
    unfold quarticTailLoss
    change _ ≤ a ^ 2 * (1 / 2 - matchedSlopeEta a c R₀) * (t + h ^ 2) -
      a ^ 4 / 2 * (A ^ 2 * t + 3 * t ^ 2 + 4 * A * h * t + 6 * u ^ 2 * t + h ^ 4)
    have hJt_nn : 0 ≤ J * t := mul_nonneg (by dsimp [J]; norm_num) ht_nn
    have hmul1 : (99 / 100 : ℝ) * (J * t) ≤ a ^ 2 * (J * t) :=
      mul_le_mul_of_nonneg_right ha_lo hJt_nn
    have hmul2 : a ^ 2 * (J * t) ≤
        a ^ 2 * (C₀ * (t + h ^ 2) -
          (M / 2) * ((11 / 20 : ℝ) ^ 2 * t + 3 * T₀ * t +
            4 * (11 / 20 : ℝ) * h * t + 6 * h ^ 2 * T₀ + h ^ 2 / 4)) :=
      mul_le_mul_of_nonneg_left hbracket_ge (sq_nonneg a)
    linarith
  refine ⟨hmain, le_trans ?_ hmain⟩
  apply mul_le_mul_of_nonneg_right _ ht_nn
  dsimp [J]
  norm_num

/-- Variance-budget comparison and `(1 / 100) * λ` lower bound (`eq. dc:tail-loss-elementary`,
`main.tex` lines 1461–1498). -/
theorem quarticTailLoss_ge_centralTail_budget {a c R₀ A t u lam : ℝ}
    (ha : a ∈ Icc centralTailSlopeLower centralTailSlopeUpper)
    (hc : (19987 / 20000 : ℝ) ≤ c) (hR₀ : R₀ ≤ 20039 / 20000)
    (hA_nn : 0 ≤ A) (hA_hi : A ≤ 11 / 20)
    (hu : |u| ≤ 1 / 2)
    (hlam_nn : 0 ≤ lam) (hlam_hi : lam ≤ 2 / 25)
    (ht_lo : (1 - 1067 / 398000 : ℝ) * lam ≤ t)
    (ht_hi : t ≤ (1 + 1067 / 398000 : ℝ) * lam) :
    (997 / 1000 : ℝ) * lam ≤ t ∧
      t ≤ 321 / 4000 ∧
      (5033853 / 500000000 : ℝ) * lam ≤ quarticTailLoss a c R₀ A t u ∧
      lam / 100 ≤ quarticTailLoss a c R₀ A t u := by
  have ht_997 : (997 / 1000 : ℝ) * lam ≤ t := by
    have hcoeff : (997 / 1000 : ℝ) ≤ 1 - 1067 / 398000 := by norm_num
    exact (mul_le_mul_of_nonneg_right hcoeff hlam_nn).trans ht_lo
  have ht_321 : t ≤ 321 / 4000 := by
    have hprod : (1 + 1067 / 398000 : ℝ) * (2 / 25) ≤ 321 / 4000 := by norm_num
    exact ht_hi.trans ((mul_le_mul_of_nonneg_left hlam_hi (by norm_num)).trans hprod)
  have ht_nn : 0 ≤ t := (mul_nonneg (by norm_num) hlam_nn).trans ht_997
  obtain ⟨_, ha_lo, ha_hi⟩ := centralTail_slope_sq_bounds ha
  have heta := matchedSlopeEta_centralTail_le ha.1 hc hR₀
  have hloss_t := (quarticTailLoss_ge_centralTail_variance ha_lo ha_hi heta hA_nn hA_hi hu ht_nn ht_321).2
  have hloss_exact : (5033853 / 500000000 : ℝ) * lam ≤ quarticTailLoss a c R₀ A t u := by
    have hmul := mul_le_mul_of_nonneg_left ht_997 (by norm_num : (0 : ℝ) ≤ (99 / 100) * (51 / 5000))
    have heq : (99 / 100 : ℝ) * (51 / 5000) * ((997 / 1000 : ℝ) * lam) =
        (5033853 / 500000000 : ℝ) * lam := by ring
    linarith
  refine ⟨ht_997, ht_321, hloss_exact, le_trans ?_ hloss_exact⟩
  have h100 : (1 / 100 : ℝ) ≤ 5033853 / 500000000 := by norm_num
  linarith [mul_le_mul_of_nonneg_right h100 hlam_nn]

/-- Strict inequality `λ / 100 < quarticTailLoss a c R₀ A t u` for positive noise `0 < λ`
(`main.tex`, eq. 1497). -/
theorem quarticTailLoss_gt_budget_div_100 {a c R₀ A t u lam : ℝ}
    (ha : a ∈ Icc centralTailSlopeLower centralTailSlopeUpper)
    (hc : (19987 / 20000 : ℝ) ≤ c) (hR₀ : R₀ ≤ 20039 / 20000)
    (hA_nn : 0 ≤ A) (hA_hi : A ≤ 11 / 20)
    (hu : |u| ≤ 1 / 2)
    (hlam_pos : 0 < lam) (hlam_hi : lam ≤ 2 / 25)
    (ht_lo : (1 - 1067 / 398000 : ℝ) * lam ≤ t)
    (ht_hi : t ≤ (1 + 1067 / 398000 : ℝ) * lam) :
    lam / 100 < quarticTailLoss a c R₀ A t u := by
  have h := (quarticTailLoss_ge_centralTail_budget ha hc hR₀ hA_nn hA_hi hu
    hlam_pos.le hlam_hi ht_lo ht_hi).2.2.1
  have hstrict : lam / 100 < (5033853 / 500000000 : ℝ) * lam := by linarith
  exact hstrict.trans_le h

/-! ## 3. Actual-law repair identity and central-tail exclusion (`eq. dc:tail-final-elementary`) -/

/-- The combined normal-variance and third-moment shift `R` in `main.tex` line 1448 / eq. 4350:
`√n (Φ(δ / √(n v)) - Φ(δ / √(n w))) + C (ρ_B - ρ)`. -/
def centralTailRepair (P : ProbabilityMeasure ℝ) (n k : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) *
      (gaussianCDF (Mixture.binaryPhaseThreshold P n k) -
        gaussianCDF (Mixture.signPhaseThreshold P n k 0)) +
    Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) *
      (rhoB (P (Set.Ioi 0) : ℝ) - thirdAbsoluteMoment P)

/-- Exact score-difference identity (`main.tex`, eq. 1505):
`ρ_B (C - C_B) = b_k (Q / π_k - f(u)) + centralTailRepair P n k u`. -/
theorem rhoB_mul_score_sub_eq_discrepancy_add_repair
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P) (n k : ℕ) (hk : k ≤ n) (u : ℝ) :
    let δ := (k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)
    let h := Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P)
    let π_k := Mixture.signCountMass P n k
    let x := Mixture.signPhaseThreshold P n k u
    rhoB (P (Set.Ioi 0) : ℝ) *
        (Mixture.positiveCdfScore P n x - Mixture.binomialReferenceScore P n k) =
      (Real.sqrt (n : ℝ) * π_k) *
        ((closedCDF (normalizedSumLaw P n) x - Mixture.signCountCDF P n k) / π_k -
          gaussianPhase δ h π_k u) +
        centralTailRepair P n k u := by
  dsimp only
  have hrho_ne : thirdAbsoluteMoment P ≠ 0 := hP.thirdAbsoluteMoment_pos.ne'
  have hrhoB_ne : rhoB (P (Set.Ioi 0) : ℝ) ≠ 0 := (Mixture.sign_rhoB_pos hP).ne'
  have hπ_pos : 0 < Mixture.signCountMass P n k := by
    unfold Mixture.signCountMass
    exact Mixture.sign_binomialWeight_pos hP n k hk
  unfold centralTailRepair Mixture.positiveCdfScore Mixture.binomialReferenceScore
    gaussianPhase Mixture.signPhaseThreshold
  simp only [add_zero]
  field_simp [hrho_ne, hrhoB_ne, hπ_pos.ne']
  ring

/-- **Equation `dc:tail-final-elementary` (`main.tex`, lines 1504–1509):**
for any `StandardizedLaw P`, `1000 ≤ n`, `k ≤ n`, and `u ∈ [-1/2, 1/2]` satisfying the
acquired central-tail bounds (`λ ≤ 2 / 25`, `A ≤ 11 / 20`, `c ≥ 19987 / 20000`,
`R₀ ≤ 20039 / 20000`, phase derivative in `[centralTailSlopeLower, centralTailSlopeUpper]`,
`√n * π_k ≥ 4011 / 5000`, variance band, and `centralTailRepair ≤ 52 λ / (125 n)`),
`ρ_B(p) * (C - C_B) ≤ -(3803 / 500000) * λ`. -/
theorem centralTail_rhoB_mul_score_sub_le
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 1000 ≤ n) (hk : k ≤ n)
    {a₀ a₁ d₀ c R₀ A aLow aHigh u : ℝ}
    (hc : (19987 / 20000 : ℝ) ≤ c)
    (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀)
    (hR₀_nn : 0 ≤ R₀) (hR₀_hi : R₀ ≤ 20039 / 20000)
    (hratio : ∀ j, k < j → j ≤ n →
      Mixture.signCountMass P n j ≤ R₀ * Mixture.signCountMass P n k)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hA_nn : 0 ≤ A) (hA_hi : A ≤ 11 / 20)
    (hAbs₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, |x| ≤ A)
    (hAbs₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, |x| ≤ A)
    (haLow : centralTailSlopeLower ≤ aLow) (haLe : aLow ≤ aHigh)
    (haHigh : aHigh ≤ centralTailSlopeUpper)
    (hderiv : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      aLow ≤ deriv (gaussianPhase ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ))
        (Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P))
        (Mixture.signCountMass P n k)) x ∧
      deriv (gaussianPhase ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ))
        (Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P))
        (Mixture.signCountMass P n k)) x ≤ aHigh)
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hlam_hi : (n : ℝ) * Mixture.signNoiseBudget P ≤ 2 / 25)
    (ht_lo : (1 - 1067 / 398000 : ℝ) * ((n : ℝ) * Mixture.signNoiseBudget P) ≤
      Mixture.signCountVariance P n k)
    (ht_hi : Mixture.signCountVariance P n k ≤
      (1 + 1067 / 398000 : ℝ) * ((n : ℝ) * Mixture.signNoiseBudget P))
    (hbk : (4011 / 5000 : ℝ) ≤ Real.sqrt (n : ℝ) * Mixture.signCountMass P n k)
    (hrep : centralTailRepair P n k u ≤
      52 * ((n : ℝ) * Mixture.signNoiseBudget P) / (125 * (n : ℝ))) :
    rhoB (P (Set.Ioi 0) : ℝ) *
        (Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) -
          Mixture.binomialReferenceScore P n k) ≤
      -(3803 / 500000 : ℝ) * ((n : ℝ) * Mixture.signNoiseBudget P) := by
  have hn_pos : 0 < n := by omega
  have hc_pos : 0 < c := by linarith
  have haLow_pos : 0 < aLow := lt_of_lt_of_le (by unfold centralTailSlopeLower; norm_num) haLow
  have haHigh_pos : 0 < aHigh := haLow_pos.trans_le haLe
  set δ : ℝ := (k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ)
  set h : ℝ := Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P)
  set π_k : ℝ := Mixture.signCountMass P n k
  set lam : ℝ := (n : ℝ) * Mixture.signNoiseBudget P
  have hlam_nn : 0 ≤ lam :=
    mul_nonneg (Nat.cast_nonneg n) (Mixture.signNoiseBudget_nonneg P)
  have hu_half : u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    exact ⟨by linarith [hu.1], hu.2⟩
  have hcdf := Mixture.standardized_closedCDF_sub_le_quarticLoss P hP n k hn_pos hk
    a₀ a₁ d₀ c R₀ A aLow aHigh u (1 / 2) (gaussianPhase δ h π_k)
    hc_pos hinward hgap hR₀_nn hratio hBound₀ hBound₁ hA_nn hAbs₀ hAbs₁
    haLow_pos haHigh_pos (by norm_num) hu_half
    (continuous_gaussianPhase δ h π_k).continuousOn
    (differentiable_gaussianPhase δ h π_k).differentiableOn
    (fun x hx => hderiv x ⟨by linarith [hx.1], hx.2⟩)
    (gaussianPhase_zero δ h π_k)
  dsimp only at hcdf
  rw [Mixture.sign_normalized_threshold hP n hn_pos,
    Mixture.sign_commonNoise_second_moment hP n k hk] at hcdf
  change (closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
      Mixture.signCountCDF P n k) / π_k ≤
    gaussianPhase δ h π_k u -
      quarticTailLoss (phaseSlope aLow aHigh u) c R₀ A (Mixture.signCountVariance P n k) u at hcdf
  have ha_mem := phaseSlope_mem_centralTail_Icc haLow haLe haHigh u
  have habs_u : |u| ≤ 1 / 2 := abs_le.mpr hu_half
  have hloss_ge := (quarticTailLoss_ge_centralTail_budget ha_mem hc hR₀_hi hA_nn hA_hi
    habs_u hlam_nn hlam_hi ht_lo ht_hi).2.2.2
  have hdisc_le :
      (closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
          Mixture.signCountCDF P n k) / π_k - gaussianPhase δ h π_k u ≤
        -(lam / 100) := by
    linarith
  have hbk_nn : 0 ≤ Real.sqrt (n : ℝ) * π_k := by linarith
  have hterm1 :
      (Real.sqrt (n : ℝ) * π_k) *
        ((closedCDF (normalizedSumLaw P n) (Mixture.signPhaseThreshold P n k u) -
            Mixture.signCountCDF P n k) / π_k - gaussianPhase δ h π_k u) ≤
        -(4011 / 5000 : ℝ) * (lam / 100) := by
    have hm1 := mul_le_mul_of_nonneg_left hdisc_le hbk_nn
    have hm2 : (4011 / 5000 : ℝ) * (lam / 100) ≤ (Real.sqrt (n : ℝ) * π_k) * (lam / 100) :=
      mul_le_mul_of_nonneg_right hbk (by positivity)
    linarith
  have hrep_1000 : centralTailRepair P n k u ≤ (52 / 125000 : ℝ) * lam := by
    refine hrep.trans ?_
    have hnR_ge : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hnR_pos : 0 < (n : ℝ) := by linarith
    rw [div_le_iff₀ (by positivity : 0 < 125 * (n : ℝ))]
    nlinarith [hlam_nn, hnR_ge]
  rw [rhoB_mul_score_sub_eq_discrepancy_add_repair P hP n k hk u]
  linarith

/-- **Uniform central-tail positive-noise exclusion (`main.tex`, lines 1510–1512):**
under the hypotheses of `centralTail_rhoB_mul_score_sub_le`, if `0 < signNoiseBudget P`
and `binomialReferenceScore P n k ≤ T`, then `positiveCdfScore P n (signPhaseThreshold P n k u) < T`. -/
theorem centralTail_positiveCdfScore_lt_of_pos_noise
    (P : ProbabilityMeasure ℝ) (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 1000 ≤ n) (hk : k ≤ n)
    {a₀ a₁ d₀ c R₀ A aLow aHigh u T : ℝ}
    (hc : (19987 / 20000 : ℝ) ≤ c)
    (hinward : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀)
    (hR₀_nn : 0 ≤ R₀) (hR₀_hi : R₀ ≤ 20039 / 20000)
    (hratio : ∀ j, k < j → j ≤ n →
      Mixture.signCountMass P n j ≤ R₀ * Mixture.signCountMass P n k)
    (hBound₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, x ≤ a₀)
    (hBound₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, -a₁ ≤ x)
    (hA_nn : 0 ≤ A) (hA_hi : A ≤ 11 / 20)
    (hAbs₀ : ∀ᵐ x ∂Mixture.negativeSignNoise P, |x| ≤ A)
    (hAbs₁ : ∀ᵐ x ∂Mixture.positiveSignNoise P, |x| ≤ A)
    (haLow : centralTailSlopeLower ≤ aLow) (haLe : aLow ≤ aHigh)
    (haHigh : aHigh ≤ centralTailSlopeUpper)
    (hderiv : ∀ x ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      aLow ≤ deriv (gaussianPhase ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ))
        (Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P))
        (Mixture.signCountMass P n k)) x ∧
      deriv (gaussianPhase ((k : ℝ) - (n : ℝ) * (P (Set.Ioi 0) : ℝ))
        (Real.sqrt ((n : ℝ) * Mixture.signTotalVariance P))
        (Mixture.signCountMass P n k)) x ≤ aHigh)
    (hu : u ∈ Icc (-1 / 2 : ℝ) (1 / 2))
    (hnoise_pos : 0 < Mixture.signNoiseBudget P)
    (hlam_hi : (n : ℝ) * Mixture.signNoiseBudget P ≤ 2 / 25)
    (ht_lo : (1 - 1067 / 398000 : ℝ) * ((n : ℝ) * Mixture.signNoiseBudget P) ≤
      Mixture.signCountVariance P n k)
    (ht_hi : Mixture.signCountVariance P n k ≤
      (1 + 1067 / 398000 : ℝ) * ((n : ℝ) * Mixture.signNoiseBudget P))
    (hbk : (4011 / 5000 : ℝ) ≤ Real.sqrt (n : ℝ) * Mixture.signCountMass P n k)
    (hrep : centralTailRepair P n k u ≤
      52 * ((n : ℝ) * Mixture.signNoiseBudget P) / (125 * (n : ℝ)))
    (hCB : Mixture.binomialReferenceScore P n k ≤ T) :
    Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) < T := by
  have hmain := centralTail_rhoB_mul_score_sub_le P hP hn hk hc hinward hgap hR₀_nn hR₀_hi
    hratio hBound₀ hBound₁ hA_nn hA_hi hAbs₀ hAbs₁ haLow haLe haHigh hderiv hu
    hlam_hi ht_lo ht_hi hbk hrep
  have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlam_pos : 0 < (n : ℝ) * Mixture.signNoiseBudget P := mul_pos hn_pos hnoise_pos
  have hneg : rhoB (P (Set.Ioi 0) : ℝ) *
      (Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) -
        Mixture.binomialReferenceScore P n k) < 0 :=
    hmain.trans_lt (by linarith)
  have hrhoB_pos : 0 < rhoB (P (Set.Ioi 0) : ℝ) := Mixture.sign_rhoB_pos hP
  have hsub_neg :
      Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) -
        Mixture.binomialReferenceScore P n k < 0 := by
    by_contra hge
    have hnn : 0 ≤ Mixture.positiveCdfScore P n (Mixture.signPhaseThreshold P n k u) -
        Mixture.binomialReferenceScore P n k := not_lt.mp hge
    linarith [mul_nonneg hrhoB_pos.le hnn]
  linarith

end BerryEsseen
