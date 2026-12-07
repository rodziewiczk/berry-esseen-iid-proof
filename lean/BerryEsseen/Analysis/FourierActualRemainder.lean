module

public import BerryEsseen.Analysis.EdgeworthPayoff
public import BerryEsseen.Analysis.FourierLowFrequency
public import BerryEsseen.Analysis.FourierPairedLeading
public import BerryEsseen.Analysis.FourierHighFrequency
public import BerryEsseen.Analysis.PairedCancellationNorm
public import BerryEsseen.Certificates.FourierAndPearsonCerts

/-!
# Actual-Law Smooth-Payoff Fourier Remainder Assembly (`j:fourier:conclusion`, `j:local:entry:remainder`)

This module completes Milestone E of the actual-law smooth-payoff Fourier remainder campaign,
assembling the compensated-inversion ledger (`EdgeworthPayoff`), the direct Taylor and paired
oscillatory low-frequency bounds (`FourierLowFrequency`, `FourierPairedLeading`), the complete
high-frequency half-line bounds (`FourierHighFrequency`), and the scalar floor-transfer linear cap
(`PairedCancellationNorm`, `FourierAndPearsonCerts`) into unconditional bounds on the actual
smooth-payoff remainder `fourierRemainderE P n H` (`sections/fourier.tex`, lines 2212–2218;
`sections/acquisition.tex`, lines 533–536):

1. **Scaled LOW helper and nonnegativity of LOW/HIGH envelopes:**
   - `sqrt_mul_fourierLowIntegral_le_of_triple`: scales a LOW triple bound on
     `fourierLowIntegral P n H` by `√n` to `L₀ + L₂ / √n + L_H |H|`.
   - Nonnegativity lemmas for `pairedLowE`, `pairedLowB`, `finiteLowL2`, `pairedLowL2`,
     `triangleLowL0`, `triangleLowLH`, `pairedLowL0`, `pairedLowLH`, `highTerm1`–`highTerm6`,
     `highTerm1Opt`, `highTerm4Opt`, `highRefinedSum`, and `highBasicSum` (together with
     `0 < 45 - M` from `0 < b₀ ≤ (45 - M) (1 - 2 / N) / 96` and `2 < N`), discharging all
     nonnegativity side conditions of `fourier_remainder_linear_cap` internally.

2. **Ledger-to-linear-cap assembly (`j:fourier:conclusion`, eq. 2215–2216):**
   - `StandardizedLaw.abs_fourierRemainderE_le_of_low_high`: derives the exact index-`n` bound
     `|fourierRemainderE P n H| ≤ (2 / π) (L₀ + K_H + L₂ / √n + L_H |H|)`, supplying the analytic
     premise `hEn` of `fourier_remainder_linear_cap` for the actual `fourierRemainderE P n H`.
   - Floor-`N` (`0 < N ≤ n`) conclusions with `2 / π`, `212 / 333` (`C66`), and `16 / 25`
     (`j:fourier:conclusion`, eq. 2216), plus companion bounds directly on
     `|smoothPayoffError P n H|`.

3. **Unconditional actual-law endpoints (`StandardizedLaw`):**
   - Derives BOTH the LOW triple bound and the HIGH half-line bound directly from
     `hP : StandardizedLaw P` (deriving fourth-moment integrability internally from finite sixth
     moment via `integrable_fourth_of_sixth`, and keeping each admissible LOW triple intact without
     coordinatewise mixing):
     * Fixed-`n` (`2 ≤ n`) endpoints (`_finite_basic`, `_finite_refined`, and `_of_ae_abs_le`).
     * Uniform floor-`N` (`2 < N ≤ n`) triangle endpoints (`_uniform_triangle_basic` and
       `_uniform_triangle_refined`, with `2 / π`, `212 / 333`, `16 / 25`, and `_of_ae_abs_le`).
     * Uniform floor-`N` (`2 < N ≤ n`) paired endpoints (`_uniform_paired_basic`,
       `_uniform_paired_refined`, `_basic_cert`, and `_refined_cert` at `I_u = 251 / 200`, with
       `2 / π`, `212 / 333`, `16 / 25`, and `_of_ae_abs_le`).
     * End-to-end bounded-support positive-rectangle paired LOW + strict-opposite-sign HIGH
       endpoints (`_uniform_paired_rect_refined_of_no_zero_atom`, retaining `(P : Measure ℝ) {0} = 0`,
       and `_of_central_gap`, discharging `(P : Measure ℝ) {0} = 0` and `hd_ae` automatically from
       `0 < A_gap`, `0 < B_gap`, `∀ᵐ x ∂P, x ≤ -A_gap ∨ B_gap ≤ x`).
     * Compact-attaining optimizer wrappers (`_of_attains`) discharging finite sixth moment
       automatically via `integrable_sixth_of_attains`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Real

namespace BerryEsseen

/-! ## 1. Scaled LOW helper and nonnegativity of LOW and HIGH envelopes -/

/-- Scaling a LOW triple bound `fourierLowIntegral P n H ≤ (L₀ + L_H |H|) / √n + L₂ / n` by `√n`
(`0 < n`) yields `√n * fourierLowIntegral P n H ≤ L₀ + L₂ / √n + L_H |H|`. -/
theorem sqrt_mul_fourierLowIntegral_le_of_triple
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n) (H : ℝ)
    {L₀ L_H L₂ : ℝ}
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ)) :
    Real.sqrt (n : ℝ) * fourierLowIntegral P n H ≤
      L₀ + L₂ / Real.sqrt (n : ℝ) + L_H * |H| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
  have hid1 : Real.sqrt (n : ℝ) * ((L₀ + L_H * |H|) / Real.sqrt (n : ℝ)) = L₀ + L_H * |H| :=
    mul_div_cancel₀ _ hsqrt_pos.ne'
  have hid2 : Real.sqrt (n : ℝ) * (L₂ / (n : ℝ)) = L₂ / Real.sqrt (n : ℝ) := by
    rw [eq_div_iff hsqrt_pos.ne']
    calc
      Real.sqrt (n : ℝ) * (L₂ / (n : ℝ)) * Real.sqrt (n : ℝ) =
          Real.sqrt (n : ℝ) ^ 2 * (L₂ / (n : ℝ)) := by ring
      _ = (n : ℝ) * (L₂ / (n : ℝ)) := by rw [hsq]
      _ = L₂ := mul_div_cancel₀ L₂ hn_pos.ne'
  calc
    Real.sqrt (n : ℝ) * fourierLowIntegral P n H ≤
        Real.sqrt (n : ℝ) * ((L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hlow hsqrt_pos.le
    _ = Real.sqrt (n : ℝ) * ((L₀ + L_H * |H|) / Real.sqrt (n : ℝ)) +
          Real.sqrt (n : ℝ) * (L₂ / (n : ℝ)) := mul_add _ _ _
    _ = L₀ + L₂ / Real.sqrt (n : ℝ) + L_H * |H| := by
      rw [hid1, hid2]
      ring

/-- Nonnegativity of `pairedLowE M₆ g` whenever `0 ≤ M₆`. -/
theorem pairedLowE_nonneg {M₆ : ℝ} (hM6 : 0 ≤ M₆) (g : ℝ) :
    0 ≤ pairedLowE M₆ g := by
  unfold pairedLowE
  positivity

/-- Nonnegativity of `pairedLowB aStar Z M₆ g` whenever `0 ≤ aStar`, `0 ≤ Z`, and `0 ≤ M₆`. -/
theorem pairedLowB_nonneg {aStar Z M₆ : ℝ}
    (ha : 0 ≤ aStar) (hZ : 0 ≤ Z) (hM6 : 0 ≤ M₆) (g : ℝ) :
    0 ≤ pairedLowB aStar Z M₆ g := by
  unfold pairedLowB
  have hE := pairedLowE_nonneg hM6 g
  positivity

/-- Nonnegativity of `finiteLowL2` directly from `0 ≤ M₆` (`1 ≤ n`). -/
theorem finiteLowL2_nonneg_of_M6 {n : ℕ} (hn : 1 ≤ n) (A Z M : ℝ) {M₆ : ℝ}
    (hM6 : 0 ≤ M₆) (g : ℝ) :
    0 ≤ finiteLowL2 n A Z M M₆ g :=
  finiteLowL2_nonneg hn A Z M (pairedLowE_nonneg hM6 g)

/-- Nonnegativity of `pairedLowL2` directly from `0 ≤ M₆` and `0 < a₀, b₀`. -/
theorem pairedLowL2_nonneg_of_M6 (A Z : ℝ) {M₆ : ℝ} (hM6 : 0 ≤ M₆) (g : ℝ)
    {a₀ b₀ : ℝ} (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) :
    0 ≤ pairedLowL2 A Z M₆ g a₀ b₀ :=
  pairedLowL2_nonneg A Z (pairedLowE_nonneg hM6 g) ha₀ hb₀

/-- Strict positivity `0 < lowLambda N` for `1 < N`. -/
theorem lowLambda_pos {N : ℝ} (hN1 : 1 < N) : 0 < lowLambda N := by
  have hN0 : 0 < N := by linarith
  have hN_sub : 0 < N - 1 := by linarith
  unfold lowLambda
  exact mul_pos (Real.sqrt_pos.mpr (by positivity))
    (Real.rpow_pos_of_pos (div_pos hN0 hN_sub) _)

/-- Nonnegativity of `triangleLowL0 c₀ c₁ Z A g` from `1 < N`, `lowLambda N ≤ c₀`,
`lowLambda N / 2 ≤ c₁`, and `0 ≤ Z, A, g`. -/
theorem triangleLowL0_nonneg_of_lowLambda {N c₀ c₁ Z A g : ℝ}
    (hN1 : 1 < N) (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hg : 0 ≤ g) :
    0 ≤ triangleLowL0 c₀ c₁ Z A g := by
  have hlam : 0 < lowLambda N := lowLambda_pos hN1
  exact triangleLowL0_nonneg (hlam.le.trans hc₀) ((half_pos hlam).le.trans hc₁) hZ hA hg

/-- Nonnegativity of `triangleLowLH c₀ A g` from `1 < N`, `lowLambda N ≤ c₀`, and `0 ≤ A`. -/
theorem triangleLowLH_nonneg_of_lowLambda {N c₀ A : ℝ}
    (hN1 : 1 < N) (hc₀ : lowLambda N ≤ c₀) (hA : 0 ≤ A) (g : ℝ) :
    0 ≤ triangleLowLH c₀ A g :=
  triangleLowLH_nonneg ((lowLambda_pos hN1).le.trans hc₀) hA g

/-- Nonnegativity of `pairedLowL0` directly from the uniform paired envelope bounds. -/
theorem pairedLowL0_nonneg_of_bounds {P : ProbabilityMeasure ℝ}
    {N F_N J_u I_u aStar Z g : ℝ}
    (hN1 : 1 < N)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha : 0 ≤ aStar) (hZ : 0 ≤ Z) (hg : 0 ≤ g) :
    0 ≤ pairedLowL0 F_N J_u I_u aStar Z g N := by
  have hN0 : 0 ≤ N := by linarith
  have hN_sub : 0 ≤ N - 1 := by linarith
  have hF0 : 0 ≤ F_N := (Real.rpow_nonneg (div_nonneg hN0 hN_sub) _).trans hF_N
  have hJ0 : 0 ≤ J_u := (pairedCancelNorm_nonneg _ _).trans hJ_u
  have hI0 : 0 ≤ I_u := (Real.sqrt_nonneg _).trans hI_u
  exact pairedLowL0_nonneg hN1 hF0 hJ0 hI0 ha hZ hg

/-- Nonnegativity of `pairedLowLH` directly from the uniform paired envelope bounds. -/
theorem pairedLowLH_nonneg_of_bounds
    {N F_N I_u aStar Z g : ℝ}
    (hN1 : 1 < N)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha : 0 ≤ aStar) (hZ : 0 ≤ Z) (hg : 0 ≤ g) :
    0 ≤ pairedLowLH F_N I_u aStar Z g N := by
  have hN0 : 0 ≤ N := by linarith
  have hN_sub : 0 ≤ N - 1 := by linarith
  have hF0 : 0 ≤ F_N := (Real.rpow_nonneg (div_nonneg hN0 hN_sub) _).trans hF_N
  have hI0 : 0 ≤ I_u := (Real.sqrt_nonneg _).trans hI_u
  exact pairedLowLH_nonneg hN1 hF0 hI0 ha hZ hg

/-- Strict positivity `0 < 45 - M` (`M < 45`) entailed automatically by `2 < N` and
`0 < b₀ ≤ (45 - M) * (1 - 2 / N) / 96`. -/
theorem forty_five_sub_pos_of_b0 {N M b₀ : ℝ}
    (hN2 : 2 < N) (hb₀_pos : 0 < b₀)
    (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96) :
    0 < 45 - M := by
  have hN_pos : 0 < N := by linarith
  have h1m2N : 0 < 1 - 2 / N := by
    rw [sub_pos, div_lt_one hN_pos]
    exact hN2
  have hprod_pos : 0 < (45 - M) * (1 - 2 / N) / 96 := hb₀_pos.trans_le hb₀
  exact pos_of_mul_pos_left (by linarith) h1m2N.le

/-- Nonnegativity of `highTerm1 M v`. -/
theorem highTerm1_nonneg (M v : ℝ) : 0 ≤ highTerm1 M v := by
  unfold highTerm1
  positivity

/-- Nonnegativity of `highTerm1Opt M v` when `0 ≤ highChordSlope M` and `0 ≤ v`. -/
theorem highTerm1Opt_nonneg {M v : ℝ} (hs : 0 ≤ highChordSlope M) (hv : 0 ≤ v) :
    0 ≤ highTerm1Opt M v := by
  unfold highTerm1Opt
  have hL : 0 < highTailRationalL (v * highChordSlope M / 4) :=
    highTailRationalL_pos (by positivity)
  positivity

/-- Nonnegativity of `highTerm2 α r M_E v` for `0 < α`, `0 < r ≤ 1 / 4`, `0 ≤ M_E`, and `0 ≤ v`. -/
theorem highTerm2_nonneg {α r M_E v : ℝ}
    (hα : 0 < α) (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hME : 0 ≤ M_E) (hv : 0 ≤ v) :
    0 ≤ highTerm2 α r M_E v := by
  unfold highTerm2
  dsimp only
  have hh : 0 < highCoreSineSlope r := highCoreSineSlope_pos hr0 hr
  have hS3 : 0 < highSeriesS3 := highSeriesS3_pos
  have hS5 : 0 < highSeriesS5 r := highSeriesS5_pos hr
  have hpi : 0 < Real.pi ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
  positivity

/-- Nonnegativity of `highTerm3 α r M_E v` when `0 ≤ M_E`. -/
theorem highTerm3_nonneg (α r : ℝ) {M_E : ℝ} (hME : 0 ≤ M_E) (v : ℝ) :
    0 ≤ highTerm3 α r M_E v := by
  unfold highTerm3
  dsimp only
  positivity

/-- Nonnegativity of `highTerm4 α d v` when `0 ≤ α`. -/
theorem highTerm4_nonneg {α : ℝ} (hα : 0 ≤ α) (d v : ℝ) :
    0 ≤ highTerm4 α d v := by
  unfold highTerm4 highHalfPeriodKappa
  dsimp only
  positivity

/-- Nonnegativity of `highTerm4Opt α d v` when `0 ≤ α` and `0 ≤ v`. -/
theorem highTerm4Opt_nonneg {α : ℝ} (hα : 0 ≤ α) (d : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ highTerm4Opt α d v := by
  unfold highTerm4Opt
  dsimp only
  have hκ : 0 ≤ highHalfPeriodKappa α d := by unfold highHalfPeriodKappa; positivity
  have hL : 0 < highTailRationalL (v * highHalfPeriodKappa α d * highCutoffB ^ 2) :=
    highTailRationalL_pos (by positivity)
  positivity

/-- Nonnegativity of `highTerm5 α v`. -/
theorem highTerm5_nonneg (α v : ℝ) : 0 ≤ highTerm5 α v := by
  unfold highTerm5
  positivity

/-- Nonnegativity of `highTerm6 M v` when `0 ≤ v` (for `StandardizedLaw P` with
`fourthMoment P ≤ M`, `1 ≤ M` also holds via `StandardizedLaw.abs_thirdSignedMoment_le_sqrt_sub_one`). -/
theorem highTerm6_nonneg (M : ℝ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ highTerm6 M v := by
  unfold highTerm6
  have hL : 0 < highTailRationalL (v / 8) := highTailRationalL_pos (by positivity)
  positivity

/-- Nonnegativity of `highRefinedSum M α d r M_E v` under `0 < α`, `0 < r ≤ 1 / 4`,
`0 ≤ M_E`, and `0 ≤ v`. -/
theorem highRefinedSum_nonneg (M : ℝ) {α : ℝ} (hα : 0 < α) (d : ℝ)
    {r M_E v : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hME : 0 ≤ M_E) (hv : 0 ≤ v) :
    0 ≤ highRefinedSum M α d r M_E v := by
  unfold highRefinedSum
  have h1 : 0 ≤ if 0 < highChordSlope M then min (highTerm1 M v) (highTerm1Opt M v)
      else highTerm1 M v := by
    split_ifs with hs
    · exact le_min (highTerm1_nonneg M v) (highTerm1Opt_nonneg hs.le hv)
    · exact highTerm1_nonneg M v
  have h2 := highTerm2_nonneg hα hr0 hr hME hv
  have h3 := highTerm3_nonneg α r hME v
  have h4 : 0 ≤ min (highTerm4 α d v) (highTerm4Opt α d v) :=
    le_min (highTerm4_nonneg hα.le d v) (highTerm4Opt_nonneg hα.le d hv)
  have h5 := highTerm5_nonneg α v
  have h6 := highTerm6_nonneg M hv
  linarith

/-- Nonnegativity of `highBasicSum M α d r M_E v` under `0 < α`, `0 < r ≤ 1 / 4`,
`0 ≤ M_E`, and `0 ≤ v`. -/
theorem highBasicSum_nonneg (M : ℝ) {α : ℝ} (hα : 0 < α) (d : ℝ)
    {r M_E v : ℝ} (hr0 : 0 < r) (hr : r ≤ 1 / 4) (hME : 0 ≤ M_E) (hv : 0 ≤ v) :
    0 ≤ highBasicSum M α d r M_E v :=
  (highRefinedSum_nonneg M hα d hr0 hr hME hv).trans (highRefinedSum_le_highBasicSum M α d r M_E v)

/-! ## 2. Ledger-to-linear-cap assembly (`j:fourier:conclusion` and `j:local:entry:remainder`) -/

/-- **Pre-floor index-`n` assembly (`j:fourier:ledger` + LOW triple + HIGH bound):**
combines `abs_fourierRemainderE_le_ledger` with any LOW triple bound on `fourierLowIntegral P n H`
and any HIGH bound `√n * fourierHighIntegral P n ≤ K_H` (`0 < n`), directly discharging the
analytic premise `hEn` of `fourier_remainder_linear_cap` for the actual `fourierRemainderE P n H`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_of_low_high
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 0 < n) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) * (L₀ + K_H + L₂ / Real.sqrt (n : ℝ) + L_H * |H|) := by
  have hled := abs_fourierRemainderE_le_ledger hP hn H
  have hlow_scaled := sqrt_mul_fourierLowIntegral_le_of_triple P hn H hlow
  have hrew :
      (2 * Real.sqrt (n : ℝ) / Real.pi) *
          (fourierLowIntegral P n H + fourierHighIntegral P n) =
        (2 / Real.pi) *
          (Real.sqrt (n : ℝ) * fourierLowIntegral P n H +
            Real.sqrt (n : ℝ) * fourierHighIntegral P n) := by ring
  rw [hrew] at hled
  exact hled.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **Exact `2 / π` floor-`N` bound (`j:fourier:conclusion`, eq. 2215):**
for `0 < N ≤ n` and `0 ≤ L₂`,
`|fourierRemainderE P n H| ≤ (2 / π) * (L₀ + K_H + L₂ / √N + L_H * |H|)`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_floor_two_div_pi
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ} (hL₂ : 0 ≤ L₂)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) * (L₀ + K_H + L₂ / Real.sqrt N + L_H * |H|) := by
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := hN.trans_le hNn
  have hn : 0 < n := by exact_mod_cast hn_pos_real
  have hstep := hP.abs_fourierRemainderE_le_of_low_high hn H hlow hhigh
  have hdiv : L₂ / Real.sqrt (n : ℝ) ≤ L₂ / Real.sqrt N :=
    div_le_div_of_nonneg_left hL₂ (Real.sqrt_pos.mpr hN) (Real.sqrt_le_sqrt hNn)
  exact hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

/-- **General floor-`N` linear cap (`j:local:entry:remainder`):**
applies `fourier_remainder_linear_cap` directly to the actual `fourierRemainderE P n H` for any
rational/real upper bound `2 / π ≤ c_π` and floor `0 < N ≤ n`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_linear_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N c_π : ℝ} {n : ℕ} (hc_π : 2 / Real.pi ≤ c_π)
    (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |fourierRemainderE P n H| ≤
      c_π * (L₀ + K_H + L₂ / Real.sqrt N) + c_π * L_H * |H| := by
  have hn_pos_real : (0 : ℝ) < (n : ℝ) := hN.trans_le hNn
  have hn : 0 < n := by exact_mod_cast hn_pos_real
  exact fourier_remainder_linear_cap
    (hP.abs_fourierRemainderE_le_of_low_high hn H hlow hhigh)
    hc_π hN hNn hL₀ hKH hL₂ hLH

/-- **Sharp `C66` (`212 / 333`) floor-`N` linear cap (`j:local:entry:remainder`):**
instantiates `fourier_remainder_linear_cap` with `certConstTwoOverPi_upper.le`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_floor_212_333
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) * (L₀ + K_H + L₂ / Real.sqrt N) + (212 / 333 : ℝ) * L_H * |H| :=
  hP.abs_fourierRemainderE_le_linear_cap certConstTwoOverPi_upper.le
    hN hNn H hL₀ hKH hL₂ hLH hlow hhigh

/-- **Manuscript `16 / 25` floor-`N` linear cap (expanded linear-in-`|H|` form):**
instantiates `fourier_remainder_linear_cap` with `two_div_pi_lt_sixteen_div_twenty_five.le`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_floor_16_25_linear
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) * (L₀ + K_H + L₂ / Real.sqrt N) + (16 / 25 : ℝ) * L_H * |H| :=
  hP.abs_fourierRemainderE_le_linear_cap two_div_pi_lt_sixteen_div_twenty_five.le
    hN hNn H hL₀ hKH hL₂ hLH hlow hhigh

/-- **Manuscript `16 / 25` floor-`N` bound (`j:fourier:conclusion`, eq. 2216):**
`|fourierRemainderE P n H| ≤ (16 / 25) * (L₀ + K_H + L₂ / √N + L_H * |H|)`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_floor_16_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) * (L₀ + K_H + L₂ / Real.sqrt N + L_H * |H|) := by
  refine (hP.abs_fourierRemainderE_le_floor_16_25_linear
    hN hNn H hL₀ hKH hL₂ hLH hlow hhigh).trans_eq ?_
  ring

/-- **Full two-step inequality chain of `j:fourier:conclusion` (`sections/fourier.tex`,
eq. 2215–2216):**
`|E_n| ≤ (2 / π) (L₀ + K_H + L₂ / √N + L_H |H|) ≤ (16 / 25) (L₀ + K_H + L₂ / √N + L_H |H|)`. -/
theorem StandardizedLaw.fourier_conclusion_chain
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |fourierRemainderE P n H| ≤
        (2 / Real.pi) * (L₀ + K_H + L₂ / Real.sqrt N + L_H * |H|) ∧
      (2 / Real.pi) * (L₀ + K_H + L₂ / Real.sqrt N + L_H * |H|) ≤
        (16 / 25 : ℝ) * (L₀ + K_H + L₂ / Real.sqrt N + L_H * |H|) := by
  have hsum_nn : 0 ≤ L₀ + K_H + L₂ / Real.sqrt N + L_H * |H| := by positivity
  exact ⟨hP.abs_fourierRemainderE_le_floor_two_div_pi hN hNn H hL₂ hlow hhigh,
    mul_le_mul_of_nonneg_right two_div_pi_lt_sixteen_div_twenty_five.le hsum_nn⟩

/-- Exact inverse scaling `|smoothPayoffError P n H| = (2 / (n √n)) * |fourierRemainderE P n H|`
for `0 < n`. -/
theorem abs_smoothPayoffError_eq_div_fourierRemainderE
    (P : ProbabilityMeasure ℝ) {n : ℕ} (hn : 0 < n) (H : ℝ) :
    |smoothPayoffError P n H| =
      (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) * |fourierRemainderE P n H| := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  rw [abs_fourierRemainderE]
  set E := |smoothPayoffError P n H|
  field_simp [hn_pos.ne', hsqrt_pos.ne']

/-- Transfers any upper bound `|fourierRemainderE P n H| ≤ B` directly to
`|smoothPayoffError P n H| ≤ (2 / (n √n)) * B` (`0 < n`, in particular `2 ≤ n`). -/
theorem abs_smoothPayoffError_le_of_fourierRemainderE_le
    {P : ProbabilityMeasure ℝ} {n : ℕ} (hn : 0 < n) {H B : ℝ}
    (hB : |fourierRemainderE P n H| ≤ B) :
    |smoothPayoffError P n H| ≤ (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) * B := by
  rw [abs_smoothPayoffError_eq_div_fourierRemainderE P hn H]
  exact mul_le_mul_of_nonneg_left hB (by positivity)

/-- Companion index-`n` bound directly on `|smoothPayoffError P n H|` (`2 ≤ n`). -/
theorem StandardizedLaw.abs_smoothPayoffError_le_of_low_high
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |smoothPayoffError P n H| ≤
      (4 / (Real.pi * (n : ℝ) * Real.sqrt (n : ℝ))) *
        (L₀ + K_H + L₂ / Real.sqrt (n : ℝ) + L_H * |H|) := by
  have hn0 : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn0
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hstep := abs_smoothPayoffError_le_of_fourierRemainderE_le hn0
    (hP.abs_fourierRemainderE_le_of_low_high hn0 H hlow hhigh)
  refine hstep.trans_eq ?_
  set S := L₀ + K_H + L₂ / Real.sqrt (n : ℝ) + L_H * |H|
  field_simp [Real.pi_ne_zero, hn_pos.ne', hsqrt_pos.ne']
  ring

/-- Companion `2 / π` floor-`N` bound directly on `|smoothPayoffError P n H|` (`2 ≤ n`). -/
theorem StandardizedLaw.abs_smoothPayoffError_le_floor_two_div_pi
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hn : 2 ≤ n) (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ} (hL₂ : 0 ≤ L₂)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |smoothPayoffError P n H| ≤
      (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
        ((2 / Real.pi) * (L₀ + K_H + L₂ / Real.sqrt N + L_H * |H|)) :=
  abs_smoothPayoffError_le_of_fourierRemainderE_le (by omega)
    (hP.abs_fourierRemainderE_le_floor_two_div_pi hN hNn H hL₂ hlow hhigh)

/-- Companion `212 / 333` floor-`N` linear cap directly on `|smoothPayoffError P n H|` (`2 ≤ n`). -/
theorem StandardizedLaw.abs_smoothPayoffError_le_floor_212_333
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hn : 2 ≤ n) (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |smoothPayoffError P n H| ≤
      (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
        ((212 / 333 : ℝ) * (L₀ + K_H + L₂ / Real.sqrt N) + (212 / 333 : ℝ) * L_H * |H|) :=
  abs_smoothPayoffError_le_of_fourierRemainderE_le (by omega)
    (hP.abs_fourierRemainderE_le_floor_212_333 hN hNn H hL₀ hKH hL₂ hLH hlow hhigh)

/-- Companion `16 / 25` floor-`N` bound directly on `|smoothPayoffError P n H|` (`2 ≤ n`). -/
theorem StandardizedLaw.abs_smoothPayoffError_le_floor_16_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hn : 2 ≤ n) (hN : 0 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {L₀ L_H L₂ K_H : ℝ}
    (hL₀ : 0 ≤ L₀) (hKH : 0 ≤ K_H) (hL₂ : 0 ≤ L₂) (hLH : 0 ≤ L_H)
    (hlow : fourierLowIntegral P n H ≤
      (L₀ + L_H * |H|) / Real.sqrt (n : ℝ) + L₂ / (n : ℝ))
    (hhigh : Real.sqrt (n : ℝ) * fourierHighIntegral P n ≤ K_H) :
    |smoothPayoffError P n H| ≤
      (2 / ((n : ℝ) * Real.sqrt (n : ℝ))) *
        ((16 / 25 : ℝ) * (L₀ + K_H + L₂ / Real.sqrt N + L_H * |H|)) :=
  abs_smoothPayoffError_le_of_fourierRemainderE_le (by omega)
    (hP.abs_fourierRemainderE_le_floor_16_25 hN hNn H hL₀ hKH hL₂ hLH hlow hhigh)

/-! ## 3. Unconditional actual-law endpoints (`StandardizedLaw`) -/

/-! ### 3A. Fixed-`n` (`2 ≤ n`) actual-law endpoints (`j:fourier:low`(i) + `j:fourier:high`) -/

/-- **Unconditional fixed-`n` basic actual-law bound (`2 ≤ n`):**
derives BOTH `fourierLowIntegral_le_finite_triple` (`j:fourier:low`(i)) and
`sqrt_mul_fourierHighIntegral_le_basic` (`j:fourier:high`) directly from `hP : StandardizedLaw P`
and `hint6` (inferring fourth-moment integrability internally via `integrable_fourth_of_sixth`). -/
theorem StandardizedLaw.abs_fourierRemainderE_le_finite_basic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (finiteLowL0 n Z A g + highBasicSum M α d r M_E (n : ℝ) +
          finiteLowL2 n A Z M M₆ g / Real.sqrt (n : ℝ) +
          finiteLowLH n A g * |H|) :=
  hP.abs_fourierRemainderE_le_of_low_high (by omega) H
    (hP.fourierLowIntegral_le_finite_triple hint6 hn H ha hz hM hM6 hg hg_hi)
    (hP.sqrt_mul_fourierHighIntegral_le_basic (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME (by omega))

/-- **Unconditional fixed-`n` refined actual-law bound (`2 ≤ n`):**
combines `fourierLowIntegral_le_finite_triple` (`j:fourier:low`(i)) and
`sqrt_mul_fourierHighIntegral_le_refined` (`j:fourier:high`) directly from `hP : StandardizedLaw P`
and `hint6`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_finite_refined
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (finiteLowL0 n Z A g + highRefinedSum M α d r M_E (n : ℝ) +
          finiteLowL2 n A Z M M₆ g / Real.sqrt (n : ℝ) +
          finiteLowLH n A g * |H|) :=
  hP.abs_fourierRemainderE_le_of_low_high (by omega) H
    (hP.fourierLowIntegral_le_finite_triple hint6 hn H ha hz hM hM6 hg hg_hi)
    (hP.sqrt_mul_fourierHighIntegral_le_refined (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME (by omega))

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_finite_basic`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_finite_basic_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (finiteLowL0 n Z A g + highBasicSum M α d r M_E (n : ℝ) +
          finiteLowL2 n A Z M M₆ g / Real.sqrt (n : ℝ) +
          finiteLowLH n A g * |H|) :=
  hP.abs_fourierRemainderE_le_finite_basic (integrable_sixth_of_ae_abs_le hsupp)
    hn H ha hz hM hM6 hg hg_hi h𝓔 hα_pos hα hd hd_ae hr0 hr hME

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_finite_refined`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_finite_refined_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {n : ℕ} (hn : 2 ≤ n) (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (finiteLowL0 n Z A g + highRefinedSum M α d r M_E (n : ℝ) +
          finiteLowL2 n A Z M M₆ g / Real.sqrt (n : ℝ) +
          finiteLowLH n A g * |H|) :=
  hP.abs_fourierRemainderE_le_finite_refined (integrable_sixth_of_ae_abs_le hsupp)
    hn H ha hz hM hM6 hg hg_hi h𝓔 hα_pos hα hd hd_ae hr0 hr hME

/-! ### 3B. Uniform floor-`N` TRIANGLE actual-law endpoints (`2 < N ≤ (n : ℝ)`) -/

/-- **Unconditional uniform floor-`N` triangle + basic HIGH bound (`2 / π` form,
`j:fourier:conclusion` eq. 2215):**
keeps the triangle LOW triple `(triangleLowL0, pairedLowL2, triangleLowLH)` intact across
`n ≥ N > 2`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (triangleLowL0 c₀ c₁ Z A g + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) :=
  hP.abs_fourierRemainderE_le_floor_two_div_pi (by linarith) hNn H
    (pairedLowL2_nonneg_of_M6 A Z ((sixthMoment_nonneg P).trans hM6) g ha₀_pos hb₀_pos)
    (hP.fourierLowIntegral_le_uniform_triangle hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_basic_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6)

/-- **Unconditional uniform floor-`N` triangle + basic HIGH linear cap (`212 / 333` form, `C66`):**
discharges all nonnegativity premises internally. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic_212_333
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * triangleLowLH c₀ A g * |H| := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hME_0 : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact hP.abs_fourierRemainderE_le_floor_212_333 hN0 hNn H
    (triangleLowL0_nonneg_of_lowLambda hN1 hc₀ hc₁ hZ0 hA0 hg0)
    (highBasicSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 A Z hM6_0 g ha₀_pos hb₀_pos)
    (triangleLowLH_nonneg_of_lowLambda hN1 hc₀ hA0 g)
    (hP.fourierLowIntegral_le_uniform_triangle hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_basic_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6)

/-- **Unconditional uniform floor-`N` triangle + basic HIGH bound (`16 / 25` form,
`j:fourier:conclusion` eq. 2216):**
`|fourierRemainderE P n H| ≤ (16 / 25) * (triangleLowL0 + highBasicSum + pairedLowL2 / √N + triangleLowLH |H|)`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic_16_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hME_0 : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact hP.abs_fourierRemainderE_le_floor_16_25 hN0 hNn H
    (triangleLowL0_nonneg_of_lowLambda hN1 hc₀ hc₁ hZ0 hA0 hg0)
    (highBasicSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 A Z hM6_0 g ha₀_pos hb₀_pos)
    (triangleLowLH_nonneg_of_lowLambda hN1 hc₀ hA0 g)
    (hP.fourierLowIntegral_le_uniform_triangle hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_basic_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6)

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (triangleLowL0 c₀ c₁ Z A g + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_triangle_basic (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic_212_333`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic_212_333_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * triangleLowLH c₀ A g * |H| :=
  hP.abs_fourierRemainderE_le_uniform_triangle_basic_212_333 (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic_16_25`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_basic_16_25_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_triangle_basic_16_25 (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6

/-- **Unconditional uniform floor-`N` triangle + refined HIGH bound (`2 / π` form,
`j:fourier:conclusion` eq. 2215):**
keeps the triangle LOW triple `(triangleLowL0, pairedLowL2, triangleLowLH)` intact across
`n ≥ N > 2`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) :=
  hP.abs_fourierRemainderE_le_floor_two_div_pi (by linarith) hNn H
    (pairedLowL2_nonneg_of_M6 A Z ((sixthMoment_nonneg P).trans hM6) g ha₀_pos hb₀_pos)
    (hP.fourierLowIntegral_le_uniform_triangle hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- **Unconditional uniform floor-`N` triangle + refined HIGH linear cap (`212 / 333` form, `C66`).** -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_212_333
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * triangleLowLH c₀ A g * |H| := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hME_0 : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact hP.abs_fourierRemainderE_le_floor_212_333 hN0 hNn H
    (triangleLowL0_nonneg_of_lowLambda hN1 hc₀ hc₁ hZ0 hA0 hg0)
    (highRefinedSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 A Z hM6_0 g ha₀_pos hb₀_pos)
    (triangleLowLH_nonneg_of_lowLambda hN1 hc₀ hA0 g)
    (hP.fourierLowIntegral_le_uniform_triangle hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- **Unconditional uniform floor-`N` triangle + refined HIGH bound (`16 / 25` form,
`j:fourier:conclusion` eq. 2216).** -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_16_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hME_0 : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact hP.abs_fourierRemainderE_le_floor_16_25 hN0 hNn H
    (triangleLowL0_nonneg_of_lowLambda hN1 hc₀ hc₁ hZ0 hA0 hg0)
    (highRefinedSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 A Z hM6_0 g ha₀_pos hb₀_pos)
    (triangleLowLH_nonneg_of_lowLambda hN1 hc₀ hA0 g)
    (hP.fourierLowIntegral_le_uniform_triangle hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_triangle_refined (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_212_333`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_212_333_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * triangleLowLH c₀ A g * |H| :=
  hP.abs_fourierRemainderE_le_uniform_triangle_refined_212_333 (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_16_25`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_16_25_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_triangle_refined_16_25 (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-! ### 3C. Uniform floor-`N` PAIRED actual-law endpoints (`2 < N ≤ (n : ℝ)`) -/

/-- **Unconditional uniform floor-`N` paired + basic HIGH bound (`2 / π` form,
`j:local:fourier:paired` + `j:fourier:conclusion`):**
keeps the paired LOW triple `(pairedLowL0, pairedLowL2, pairedLowLH)` intact across `n ≥ N > 2`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u I_u A Z g N + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N I_u A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_floor_two_div_pi (by linarith) hNn H
    (pairedLowL2_nonneg_of_M6 A Z ((sixthMoment_nonneg P).trans hM6) g ha₀_pos hb₀_pos)
    (hP.fourierLowIntegral_le_uniform_paired hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_basic_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6)

/-- **Unconditional uniform floor-`N` paired + basic HIGH linear cap (`212 / 333` form, `C66`).** -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_212_333
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (pairedLowL0 F_N J_u I_u A Z g N + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * pairedLowLH F_N I_u A Z g N * |H| := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hME_0 : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact hP.abs_fourierRemainderE_le_floor_212_333 hN0 hNn H
    (pairedLowL0_nonneg_of_bounds hN1 hF_N hJ_u hI_u hA0 hZ0 hg0)
    (highBasicSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 A Z hM6_0 g ha₀_pos hb₀_pos)
    (pairedLowLH_nonneg_of_bounds hN1 hF_N hI_u hA0 hZ0 hg0)
    (hP.fourierLowIntegral_le_uniform_paired hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_basic_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6)

/-- **Unconditional uniform floor-`N` paired + basic HIGH bound (`16 / 25` form,
`j:fourier:conclusion` eq. 2216).** -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_16_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (pairedLowL0 F_N J_u I_u A Z g N + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N I_u A Z g N * |H|) := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hME_0 : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact hP.abs_fourierRemainderE_le_floor_16_25 hN0 hNn H
    (pairedLowL0_nonneg_of_bounds hN1 hF_N hJ_u hI_u hA0 hZ0 hg0)
    (highBasicSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 A Z hM6_0 g ha₀_pos hb₀_pos)
    (pairedLowLH_nonneg_of_bounds hN1 hF_N hI_u hA0 hZ0 hg0)
    (hP.fourierLowIntegral_le_uniform_paired hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_basic_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6)

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u I_u A Z g N + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N I_u A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_basic (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6

/-- **Unconditional uniform floor-`N` paired + refined HIGH bound (`2 / π` form,
`j:local:fourier:paired` + `j:fourier:conclusion`):**
keeps the paired LOW triple `(pairedLowL0, pairedLowL2, pairedLowLH)` intact across `n ≥ N > 2`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u I_u A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N I_u A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_floor_two_div_pi (by linarith) hNn H
    (pairedLowL2_nonneg_of_M6 A Z ((sixthMoment_nonneg P).trans hM6) g ha₀_pos hb₀_pos)
    (hP.fourierLowIntegral_le_uniform_paired hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- **Unconditional uniform floor-`N` paired + refined HIGH linear cap (`212 / 333` form, `C66`).** -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_212_333
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (pairedLowL0 F_N J_u I_u A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * pairedLowLH F_N I_u A Z g N * |H| := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hME_0 : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact hP.abs_fourierRemainderE_le_floor_212_333 hN0 hNn H
    (pairedLowL0_nonneg_of_bounds hN1 hF_N hJ_u hI_u hA0 hZ0 hg0)
    (highRefinedSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 A Z hM6_0 g ha₀_pos hb₀_pos)
    (pairedLowLH_nonneg_of_bounds hN1 hF_N hI_u hA0 hZ0 hg0)
    (hP.fourierLowIntegral_le_uniform_paired hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- **Unconditional uniform floor-`N` paired + refined HIGH bound (`16 / 25` form,
`j:fourier:conclusion` eq. 2216).** -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_16_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (pairedLowL0 F_N J_u I_u A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N I_u A Z g N * |H|) := by
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have hA0 : 0 ≤ A := (abs_nonneg _).trans ha
  have hZ0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ M₆ := (sixthMoment_nonneg P).trans hM6
  have hME_0 : 0 ≤ M_E := (pairCondSqDist_nonneg P 𝓔).trans hME
  exact hP.abs_fourierRemainderE_le_floor_16_25 hN0 hNn H
    (pairedLowL0_nonneg_of_bounds hN1 hF_N hJ_u hI_u hA0 hZ0 hg0)
    (highRefinedSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 A Z hM6_0 g ha₀_pos hb₀_pos)
    (pairedLowLH_nonneg_of_bounds hN1 hF_N hI_u hA0 hZ0 hg0)
    (hP.fourierLowIntegral_le_uniform_paired hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
      hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor (integrable_fourth_of_sixth hint6)
      hM h𝓔 hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined`
under `|x| ≤ R` a.e. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u I_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (hI_u : Real.sqrt (Real.pi / 2) ≤ I_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u I_u A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N I_u A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_refined (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u hI_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- Certified specialization (`I_u = 251 / 200`) of
`StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic` (`2 / π` form). -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_cert
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_basic hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
    hF_N hJ_u certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6

/-- Certified specialization (`I_u = 251 / 200`, `212 / 333` linear cap) of
`StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_212_333`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_cert_212_333
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * pairedLowLH F_N (251 / 200) A Z g N * |H| :=
  hP.abs_fourierRemainderE_le_uniform_paired_basic_212_333 hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
    hF_N hJ_u certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6

/-- Certified specialization (`I_u = 251 / 200`, `16 / 25` `j:fourier:conclusion` form) of
`StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_16_25`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_cert_16_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_basic_16_25 hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
    hF_N hJ_u certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_cert`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_basic_cert_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ)) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highBasicSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_basic_cert (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6

/-- Certified specialization (`I_u = 251 / 200`) of
`StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined` (`2 / π` form). -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_refined hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
    hF_N hJ_u certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- Certified specialization (`I_u = 251 / 200`, `212 / 333` linear cap) of
`StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_212_333`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_212_333
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * pairedLowLH F_N (251 / 200) A Z g N * |H| :=
  hP.abs_fourierRemainderE_le_uniform_paired_refined_212_333 hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
    hF_N hJ_u certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- Certified specialization (`I_u = 251 / 200`, `16 / 25` `j:fourier:conclusion` form) of
`StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_16_25`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_16_25
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hint6 : Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ))
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_refined_16_25 hint6 hN2 hNn H ha hz hM hM6 hg hg_hi
    hF_N hJ_u certFourierConstSqrtPi2_upper.le ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- Bounded-support wrapper for `StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_refined_cert (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- Bounded-support wrapper for
`StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_212_333`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_212_333_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * pairedLowLH F_N (251 / 200) A Z g N * |H| :=
  hP.abs_fourierRemainderE_le_uniform_paired_refined_cert_212_333
    (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- Bounded-support wrapper for
`StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_16_25`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_16_25_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) :=
  hP.abs_fourierRemainderE_le_uniform_paired_refined_cert_16_25
    (integrable_sixth_of_ae_abs_le hsupp)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-! ### 3D. End-to-end bounded-support positive-rectangle PAIRED + strict-opposite-sign HIGH -/

/-- **End-to-end positive-rectangle paired LOW + strict-opposite-sign refined HIGH bound (`2 / π` form):**
combines `fourierLowIntegral_le_uniform_paired_rect_cert` with
`sqrt_mul_fourierHighIntegral_le_refined_floor_of_no_zero_atom`, retaining the explicit zero-atom
hypothesis `(P : Measure ℝ) ({0} : Set ℝ) = 0`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_rect_refined_of_no_zero_atom
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R M E₅ γ_l g F_N J_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {α d r M_E : ℝ}
    (hα_pos : 0 < α)
    (hα : α ≤ 2 * (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0)))
    (hd : 0 < d)
    (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0}, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P)
      ((P : Measure ℝ).real (Set.Ioi 0)) ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u (251 / 200) aStar Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 aStar Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) aStar Z g N * |H|) := by
  dsimp only
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_sixth (integrable_sixth_of_ae_abs_le hsupp)
  obtain ⟨_, _, _, hm6, _⟩ :=
    hP.paired_rectangle_exists_sign hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g
  have hM6_0 : 0 ≤ pairedRectM6 R M E₅ γ_l g := (sixthMoment_nonneg P).trans hm6
  exact hP.abs_fourierRemainderE_le_floor_two_div_pi (by linarith) hNn H
    (pairedLowL2_nonneg_of_M6 _ _ hM6_0 g ha₀_pos hb₀_pos)
    (hP.fourierLowIntegral_le_uniform_paired_rect_cert hN2 hNn H hsupp hM hM3 hE5
      hγl0 hγl hg hg2 hR2g hF_N hJ_corners ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor_of_no_zero_atom h0 h4 hM
      hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- **End-to-end positive-rectangle paired LOW + strict-opposite-sign refined HIGH linear cap
(`212 / 333` form, `C66`):**
retains `(P : Measure ℝ) ({0} : Set ℝ) = 0` and discharges all nonnegativity premises internally. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_rect_refined_212_333_of_no_zero_atom
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R M E₅ γ_l g F_N J_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {α d r M_E : ℝ}
    (hα_pos : 0 < α)
    (hα : α ≤ 2 * (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0)))
    (hd : 0 < d)
    (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0}, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P)
      ((P : Measure ℝ).real (Set.Ioi 0)) ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) aStar Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 aStar Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * pairedLowLH F_N (251 / 200) aStar Z g N * |H| := by
  dsimp only
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_sixth (integrable_sixth_of_ae_abs_le hsupp)
  obtain ⟨_, ha, hz, hm6, _⟩ :=
    hP.paired_rectangle_exists_sign hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g
  have ha0 : 0 ≤ pairedRectAStar γ_l := (abs_nonneg _).trans ha
  have hz0 : 0 ≤ pairedRectZ R M E₅ g := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ pairedRectM6 R M E₅ γ_l g := (sixthMoment_nonneg P).trans hm6
  have hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u :=
    (hP.pairedCancelNorm_le_rect_corners hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g).trans hJ_corners
  obtain ⟨_, _, hcond⟩ := hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0
  have hME_0 : 0 ≤ M_E := by
    have hnn := pairCondSqDist_nonneg P {q : ℝ × ℝ | q.1 * q.2 < 0}
    linarith
  exact hP.abs_fourierRemainderE_le_floor_212_333 hN0 hNn H
    (pairedLowL0_nonneg_of_bounds hN1 hF_N hJ_u certFourierConstSqrtPi2_upper.le ha0 hz0 hg0)
    (highRefinedSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 _ _ hM6_0 g ha₀_pos hb₀_pos)
    (pairedLowLH_nonneg_of_bounds hN1 hF_N certFourierConstSqrtPi2_upper.le ha0 hz0 hg0)
    (hP.fourierLowIntegral_le_uniform_paired_rect_cert hN2 hNn H hsupp hM hM3 hE5
      hγl0 hγl hg hg2 hR2g hF_N hJ_corners ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor_of_no_zero_atom h0 h4 hM
      hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- **End-to-end positive-rectangle paired LOW + strict-opposite-sign refined HIGH bound
(`16 / 25` form, `j:fourier:conclusion` eq. 2216):**
retains `(P : Measure ℝ) ({0} : Set ℝ) = 0`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_rect_refined_16_25_of_no_zero_atom
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R M E₅ γ_l g F_N J_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {α d r M_E : ℝ}
    (hα_pos : 0 < α)
    (hα : α ≤ 2 * (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0)))
    (hd : 0 < d)
    (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0}, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P)
      ((P : Measure ℝ).real (Set.Ioi 0)) ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) aStar Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 aStar Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) aStar Z g N * |H|) := by
  dsimp only
  have hN1 : 1 < N := by linarith
  have hN0 : 0 < N := by linarith
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_sixth (integrable_sixth_of_ae_abs_le hsupp)
  obtain ⟨_, ha, hz, hm6, _⟩ :=
    hP.paired_rectangle_exists_sign hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g
  have ha0 : 0 ≤ pairedRectAStar γ_l := (abs_nonneg _).trans ha
  have hz0 : 0 ≤ pairedRectZ R M E₅ g := (abs_nonneg _).trans hz
  have hg0 : 0 ≤ g := (abs_nonneg _).trans hg
  have hM6_0 : 0 ≤ pairedRectM6 R M E₅ γ_l g := (sixthMoment_nonneg P).trans hm6
  have hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u :=
    (hP.pairedCancelNorm_le_rect_corners hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g).trans hJ_corners
  obtain ⟨_, _, hcond⟩ := hP.pairCondSqDist_strict_oppSign_of_no_zero_atom h0
  have hME_0 : 0 ≤ M_E := by
    have hnn := pairCondSqDist_nonneg P {q : ℝ × ℝ | q.1 * q.2 < 0}
    linarith
  exact hP.abs_fourierRemainderE_le_floor_16_25 hN0 hNn H
    (pairedLowL0_nonneg_of_bounds hN1 hF_N hJ_u certFourierConstSqrtPi2_upper.le ha0 hz0 hg0)
    (highRefinedSum_nonneg M hα_pos d hr0 hr hME_0 hN0.le)
    (pairedLowL2_nonneg_of_M6 _ _ hM6_0 g ha₀_pos hb₀_pos)
    (pairedLowLH_nonneg_of_bounds hN1 hF_N certFourierConstSqrtPi2_upper.le ha0 hz0 hg0)
    (hP.fourierLowIntegral_le_uniform_paired_rect_cert hN2 hNn H hsupp hM hM3 hE5
      hγl0 hγl hg hg2 hR2g hF_N hJ_corners ha₀_pos ha₀ hb₀_pos hb₀)
    (hP.sqrt_mul_fourierHighIntegral_le_refined_floor_of_no_zero_atom h0 h4 hM
      hα_pos hα hd hd_ae hr0 hr hME hNn hg1 hg3 hg5 hg6 hg1_opt hg4_opt)

/-- **End-to-end central-gap positive-rectangle paired LOW + strict-opposite-sign refined HIGH bound
(`2 / π` form):**
discharges BOTH `(P : Measure ℝ) ({0} : Set ℝ) = 0` and `hd_ae` automatically from a strict central
support gap `0 < A_gap`, `0 < B_gap`, `∀ᵐ x ∂P, x ≤ -A_gap ∨ B_gap ≤ x` (`0 < d ≤ A_gap + B_gap`)
via `no_zero_atom_of_central_gap` and `ae_dist_ge_of_central_gap_strict_oppSign`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_rect_refined_of_central_gap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R A_gap B_gap M E₅ γ_l g F_N J_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hA_gap : 0 < A_gap) (hB_gap : 0 < B_gap)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A_gap ∨ B_gap ≤ x)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {α d r M_E : ℝ}
    (hα_pos : 0 < α)
    (hα : α ≤ 2 * (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0)))
    (hd : 0 < d) (hd_gap : d ≤ A_gap + B_gap)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P)
      ((P : Measure ℝ).real (Set.Ioi 0)) ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u (251 / 200) aStar Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 aStar Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) aStar Z g N * |H|) := by
  have h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0 :=
    no_zero_atom_of_central_gap hA_gap hB_gap hgap
  have hd_ae : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0}, d ≤ |p.1 - p.2| :=
    (ae_dist_ge_of_central_gap_strict_oppSign hA_gap.le hB_gap.le hgap).mono
      fun _ hp => hd_gap.trans hp
  exact hP.abs_fourierRemainderE_le_uniform_paired_rect_refined_of_no_zero_atom
    h0 hN2 hNn H hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g hF_N hJ_corners ha₀_pos ha₀ hb₀_pos hb₀
    hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- **End-to-end central-gap positive-rectangle paired LOW + strict-opposite-sign refined HIGH
linear cap (`212 / 333` form, `C66`).** -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_rect_refined_212_333_of_central_gap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R A_gap B_gap M E₅ γ_l g F_N J_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hA_gap : 0 < A_gap) (hB_gap : 0 < B_gap)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A_gap ∨ B_gap ≤ x)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {α d r M_E : ℝ}
    (hα_pos : 0 < α)
    (hα : α ≤ 2 * (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0)))
    (hd : 0 < d) (hd_gap : d ≤ A_gap + B_gap)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P)
      ((P : Measure ℝ).real (Set.Ioi 0)) ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) aStar Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 aStar Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * pairedLowLH F_N (251 / 200) aStar Z g N * |H| := by
  have h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0 :=
    no_zero_atom_of_central_gap hA_gap hB_gap hgap
  have hd_ae : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0}, d ≤ |p.1 - p.2| :=
    (ae_dist_ge_of_central_gap_strict_oppSign hA_gap.le hB_gap.le hgap).mono
      fun _ hp => hd_gap.trans hp
  exact hP.abs_fourierRemainderE_le_uniform_paired_rect_refined_212_333_of_no_zero_atom
    h0 hN2 hNn H hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g hF_N hJ_corners ha₀_pos ha₀ hb₀_pos hb₀
    hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- **End-to-end central-gap positive-rectangle paired LOW + strict-opposite-sign refined HIGH
bound (`16 / 25` form, `j:fourier:conclusion` eq. 2216).** -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_rect_refined_16_25_of_central_gap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) (H : ℝ)
    {R A_gap B_gap M E₅ γ_l g F_N J_u a₀ b₀ : ℝ}
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hA_gap : 0 < A_gap) (hB_gap : 0 < B_gap)
    (hgap : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -A_gap ∨ B_gap ≤ x)
    (hM : fourthMoment P ≤ M) (hM3 : M < 3)
    (hE5 : fifthAbsoluteMoment P ≤ E₅)
    (hγl0 : 0 ≤ γ_l) (hγl : γ_l ≤ |thirdSignedMoment P|) (hg : |thirdSignedMoment P| ≤ g)
    (hg2 : g ^ 2 < 2) (hR2g : 2 * g < R)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_corners :
      max (max (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZL R M E₅ γ_l g) (pairedRectCU γ_l g)))
          (max (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCL M γ_l))
               (pairedCancelNorm (pairedRectZU R M E₅ g) (pairedRectCU γ_l g))) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {α d r M_E : ℝ}
    (hα_pos : 0 < α)
    (hα : α ≤ 2 * (P : Measure ℝ).real (Set.Ioi 0) * (1 - (P : Measure ℝ).real (Set.Ioi 0)))
    (hd : 0 < d) (hd_gap : d ≤ A_gap + B_gap)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : oppSignCondVarFormula (halfAbsMean P) (signedSecondMoment P)
      ((P : Measure ℝ).real (Set.Ioi 0)) ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    let aStar := pairedRectAStar γ_l
    let Z := pairedRectZ R M E₅ g
    let M₆ := pairedRectM6 R M E₅ γ_l g
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) aStar Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 aStar Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) aStar Z g N * |H|) := by
  have h0 : (P : Measure ℝ) ({0} : Set ℝ) = 0 :=
    no_zero_atom_of_central_gap hA_gap hB_gap hgap
  have hd_ae : ∀ᵐ p ∂(pairLaw P).restrict {p : ℝ × ℝ | p.1 * p.2 < 0}, d ≤ |p.1 - p.2| :=
    (ae_dist_ge_of_central_gap_strict_oppSign hA_gap.le hB_gap.le hgap).mono
      fun _ hp => hd_gap.trans hp
  exact hP.abs_fourierRemainderE_le_uniform_paired_rect_refined_16_25_of_no_zero_atom
    h0 hN2 hNn H hsupp hM hM3 hE5 hγl0 hγl hg hg2 hR2g hF_N hJ_corners ha₀_pos ha₀ hb₀_pos hb₀
    hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-! ### 3E. Compact-attaining optimizer wrappers (`integrable_sixth_of_attains`) -/

/-- **Fixed-`n` basic bound for a score-attaining standardized law (`2 ≤ n`):**
discharges `Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)` automatically from attainment of
`optimalConstant n` at `H_opt` via `integrable_sixth_of_attains`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_finite_basic_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 2 ≤ n) {H_opt : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H_opt - gaussianCDF (H_opt / Real.sqrt (n : ℝ))) = optimalConstant n)
    (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (finiteLowL0 n Z A g + highBasicSum M α d r M_E (n : ℝ) +
          finiteLowL2 n A Z M M₆ g / Real.sqrt (n : ℝ) +
          finiteLowLH n A g * |H|) :=
  hP.abs_fourierRemainderE_le_finite_basic (integrable_sixth_of_attains hP n (by omega) H_opt hmax)
    hn H ha hz hM hM6 hg hg_hi h𝓔 hα_pos hα hd hd_ae hr0 hr hME

/-- **Fixed-`n` refined bound for a score-attaining standardized law (`2 ≤ n`):**
discharges `Integrable (fun x : ℝ => x ^ 6) (P : Measure ℝ)` automatically via
`integrable_sixth_of_attains`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_finite_refined_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 2 ≤ n) {H_opt : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H_opt - gaussianCDF (H_opt / Real.sqrt (n : ℝ))) = optimalConstant n)
    (H : ℝ)
    {A Z M M₆ g : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (finiteLowL0 n Z A g + highRefinedSum M α d r M_E (n : ℝ) +
          finiteLowL2 n A Z M M₆ g / Real.sqrt (n : ℝ) +
          finiteLowLH n A g * |H|) :=
  hP.abs_fourierRemainderE_le_finite_refined (integrable_sixth_of_attains hP n (by omega) H_opt hmax)
    hn H ha hz hM hM6 hg hg_hi h𝓔 hα_pos hα hd hd_ae hr0 hr hME

/-- **Uniform floor-`N` triangle + refined HIGH bound (`2 / π` form) for a score-attaining
standardized law:** discharges `hint6` automatically via `integrable_sixth_of_attains`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) {H_opt : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H_opt - gaussianCDF (H_opt / Real.sqrt (n : ℝ))) = optimalConstant n)
    (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) := by
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  exact hP.abs_fourierRemainderE_le_uniform_triangle_refined
    (integrable_sixth_of_attains hP n hn H_opt hmax)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- **Uniform floor-`N` triangle + refined HIGH linear cap (`212 / 333` form, `C66`) for a
score-attaining standardized law:** discharges `hint6` automatically via
`integrable_sixth_of_attains`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_212_333_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) {H_opt : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H_opt - gaussianCDF (H_opt / Real.sqrt (n : ℝ))) = optimalConstant n)
    (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * triangleLowLH c₀ A g * |H| := by
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  exact hP.abs_fourierRemainderE_le_uniform_triangle_refined_212_333
    (integrable_sixth_of_attains hP n hn H_opt hmax)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- **Uniform floor-`N` triangle + refined HIGH bound (`16 / 25` `j:fourier:conclusion` form) for a
score-attaining standardized law:** discharges `hint6` automatically via
`integrable_sixth_of_attains`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_triangle_refined_16_25_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) {H_opt : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H_opt - gaussianCDF (H_opt / Real.sqrt (n : ℝ))) = optimalConstant n)
    (H : ℝ)
    {A Z M M₆ g c₀ c₁ a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hc₀ : lowLambda N ≤ c₀) (hc₁ : lowLambda N / 2 ≤ c₁)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (triangleLowL0 c₀ c₁ Z A g + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          triangleLowLH c₀ A g * |H|) := by
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  exact hP.abs_fourierRemainderE_le_uniform_triangle_refined_16_25
    (integrable_sixth_of_attains hP n hn H_opt hmax)
    hN2 hNn H ha hz hM hM6 hg hg_hi hc₀ hc₁ ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- **Uniform floor-`N` certified paired (`I_u = 251 / 200`) + refined HIGH bound (`2 / π` form)
for a score-attaining standardized law:** discharges `hint6` automatically via
`integrable_sixth_of_attains`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) {H_opt : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H_opt - gaussianCDF (H_opt / Real.sqrt (n : ℝ))) = optimalConstant n)
    (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (2 / Real.pi) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) := by
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  exact hP.abs_fourierRemainderE_le_uniform_paired_refined_cert
    (integrable_sixth_of_attains hP n hn H_opt hmax)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- **Uniform floor-`N` certified paired (`I_u = 251 / 200`) + refined HIGH linear cap
(`212 / 333` form, `C66`) for a score-attaining standardized law:** discharges `hint6`
automatically via `integrable_sixth_of_attains`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_212_333_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) {H_opt : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H_opt - gaussianCDF (H_opt / Real.sqrt (n : ℝ))) = optimalConstant n)
    (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (212 / 333 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N) +
        (212 / 333 : ℝ) * pairedLowLH F_N (251 / 200) A Z g N * |H| := by
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  exact hP.abs_fourierRemainderE_le_uniform_paired_refined_cert_212_333
    (integrable_sixth_of_attains hP n hn H_opt hmax)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

/-- **Uniform floor-`N` certified paired (`I_u = 251 / 200`) + refined HIGH bound
(`16 / 25` `j:fourier:conclusion` form) for a score-attaining standardized law:** discharges
`hint6` automatically via `integrable_sixth_of_attains`. -/
theorem StandardizedLaw.abs_fourierRemainderE_le_uniform_paired_refined_cert_16_25_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℝ} {n : ℕ} (hN2 : 2 < N) (hNn : N ≤ (n : ℝ)) {H_opt : ℝ}
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H_opt - gaussianCDF (H_opt / Real.sqrt (n : ℝ))) = optimalConstant n)
    (H : ℝ)
    {A Z M M₆ g F_N J_u a₀ b₀ : ℝ}
    (ha : |fourierCoeffA P| ≤ A) (hz : |fourierCoeffZ P| ≤ Z)
    (hM : fourthMoment P ≤ M) (hM6 : sixthMoment P ≤ M₆)
    (hg : |thirdSignedMoment P| ≤ g) (hg_hi : g ≤ 37 / 20)
    (hF_N : (N / (N - 1)) ^ ((3 : ℝ) / 2) ≤ F_N)
    (hJ_u : pairedCancelNorm (fourierCoeffZ P) (pairedCancelCoeffC P) ≤ J_u)
    (ha₀_pos : 0 < a₀) (ha₀ : a₀ ≤ (N - 1) / (2 * N))
    (hb₀_pos : 0 < b₀) (hb₀ : b₀ ≤ (45 - M) * (1 - 2 / N) / 96)
    {𝓔 : Set (ℝ × ℝ)} (h𝓔 : MeasurableSet 𝓔)
    {α d r M_E : ℝ} (hα_pos : 0 < α) (hα : α ≤ (pairLaw P).real 𝓔)
    (hd : 0 < d) (hd_ae : ∀ᵐ p ∂(pairLaw P).restrict 𝓔, d ≤ |p.1 - p.2|)
    (hr0 : 0 < r) (hr : r ≤ 1 / 4)
    (hME : pairCondSqDist P 𝓔 ≤ M_E)
    (hg1 : 1 ≤ 2 * N * highCStar M)
    (hg3 : 1 ≤ 2 * N * (α * highCoreSineSlope r ^ 2 * r ^ 2))
    (hg5 : 1 ≤ 2 * N * (α * (23 / 48 : ℝ) ^ 2))
    (hg6 : 1 ≤ 2 * N * (1 / 8 : ℝ))
    (hg1_opt : 0 < highChordSlope M → 1 ≤ 2 * N * highChordCq M)
    (hg4_opt : (1 / 4 : ℝ) ≤ N * highHalfPeriodKappa α d * highCutoffB ^ 2) :
    |fourierRemainderE P n H| ≤
      (16 / 25 : ℝ) *
        (pairedLowL0 F_N J_u (251 / 200) A Z g N + highRefinedSum M α d r M_E N +
          pairedLowL2 A Z M₆ g a₀ b₀ / Real.sqrt N +
          pairedLowLH F_N (251 / 200) A Z g N * |H|) := by
  have hn : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < (n : ℝ))
  exact hP.abs_fourierRemainderE_le_uniform_paired_refined_cert_16_25
    (integrable_sixth_of_attains hP n hn H_opt hmax)
    hN2 hNn H ha hz hM hM6 hg hg_hi hF_N hJ_u ha₀_pos ha₀ hb₀_pos hb₀
    h𝓔 hα_pos hα hd hd_ae hr0 hr hME hg1 hg3 hg5 hg6 hg1_opt hg4_opt

end BerryEsseen
