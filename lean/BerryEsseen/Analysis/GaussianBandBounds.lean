module

public import BerryEsseen.Analysis.GaussianFrozenEnvelope

/-!
# Index-band bounds for the Gaussian support envelope

Positive numerator signs and positive variances are explicit. Increasing
variance decreases B, D and the Taylor error. A positive rational lower
bound for the square root yields an outward error bound; a positive upper
bound for the support scale is certified by squaring.
-/

@[expose] public section
noncomputable section
open ProbabilityTheory

namespace BerryEsseen

/-- Rational outward B coefficient using a positive lower square-root bound. -/
def gaussianBandB (ell u : ℝ) : ℝ := (u^4-6*u^2+3)/(24*ell)

theorem gaussianFifthB_le_bandB {v0 v ell u : ℝ} (hv0 : 0 < v0)
    (hv : v0 ≤ v) (hl : 0 < ell) (hl2 : ell^2 ≤ v0)
    (hu : 0 ≤ u^4-6*u^2+3) : gaussianFifthB v u ≤ gaussianBandB ell u := by
  have hvpos : 0 < v := hv0.trans_le hv
  have hs := Real.sq_sqrt hvpos.le
  have hs0 := Real.sqrt_nonneg v
  have hls : ell ≤ Real.sqrt v := by nlinarith
  unfold gaussianFifthB gaussianBandB
  exact div_le_div_of_nonneg_left hu (by positivity)
    (mul_le_mul_of_nonneg_left hls (by norm_num))

theorem gaussianFifthB_nonneg {v u : ℝ} (hv : 0 < v)
    (hu : 0 ≤ u^4 - 6*u^2 + 3) : 0 ≤ gaussianFifthB v u := by
  unfold gaussianFifthB
  exact div_nonneg hu (by positivity)

theorem gaussianFifthD_nonneg {v u : ℝ} (hv : 0 < v)
    (hu : 0 ≤ u^5 - 15*u) : 0 ≤ gaussianFifthD v u := by
  unfold gaussianFifthD
  exact div_nonneg hu (by positivity)

/-- B decreases with positive variance when its numerator is nonnegative. -/
theorem gaussianFifthB_antitone_variance {v w u : ℝ} (hv : 0 < v)
    (hvw : v ≤ w) (hu : 0 ≤ u^4 - 6*u^2 + 3) :
    gaussianFifthB w u ≤ gaussianFifthB v u := by
  unfold gaussianFifthB
  exact div_le_div_of_nonneg_left hu (by positivity)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvw) (by norm_num))

/-- D decreases with positive variance when its numerator is nonnegative. -/
theorem gaussianFifthD_antitone_variance {v w u : ℝ} (hv : 0 < v)
    (hvw : v ≤ w) (hu : 0 ≤ u^5 - 15*u) :
    gaussianFifthD w u ≤ gaussianFifthD v u := by
  unfold gaussianFifthD
  exact div_le_div_of_nonneg_left hu (by positivity)
    (mul_le_mul_of_nonneg_left hvw (by norm_num))

/-- Outward Taylor error at the left variance endpoint v, using ell ≤ sqrt(v).
All inputs may be rational; the definition contains no radical. -/
def gaussianBandError (v ell u : ℝ) : ℝ :=
  51*u^6/(14400*(v*ell)) + 51*(3*u^2-2)/(960*(v*ell)) + u/(8*v^2)

theorem gaussianBandError_nonneg {v ell u : ℝ} (hv : 0 < v)
    (hl : 0 < ell) (hu : 0 ≤ u) (hu2 : 1 ≤ u^2) :
    0 ≤ gaussianBandError v ell u := by
  have hnum : 0 ≤ 3*u^2-2 := by linarith
  unfold gaussianBandError
  positivity

/-- The same outward error covers every variance to the right of v0. -/
theorem gaussianFifthError_le_bandError {v0 v ell u : ℝ}
    (hv0 : 0 < v0) (hv : v0 ≤ v) (hl : 0 < ell) (hl2 : ell^2 ≤ v0)
    (hu : 0 ≤ u) (hu2 : 1 ≤ u^2) :
    gaussianFifthError v u ≤ gaussianBandError v0 ell u := by
  have hvpos : 0 < v := hv0.trans_le hv
  have hs := Real.sq_sqrt hvpos.le
  have hs0 := Real.sqrt_nonneg v
  have hls : ell ≤ Real.sqrt v := by nlinarith
  have hden : v0*ell ≤ v*Real.sqrt v :=
    mul_le_mul hv hls hl.le hvpos.le
  have hnum : 0 ≤ 3*u^2-2 := by linarith
  have hsquare : v0^2 ≤ v^2 := by nlinarith
  unfold gaussianFifthError gaussianBandError
  apply add_le_add
  · apply add_le_add
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden (by norm_num))
    · exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hden (by norm_num))
  · exact div_le_div_of_nonneg_left hu (by positivity)
      (mul_le_mul_of_nonneg_left hsquare (by norm_num))

/-- The support scale decreases on (1,∞). No monotonicity of C_n is used. -/
theorem supportScale_antitone {x y : ℝ} (hx : 1 < x) (hxy : x ≤ y) :
    supportScale y ≤ supportScale x := by
  unfold supportScale
  apply Real.sqrt_le_sqrt
  apply (div_le_div_iff₀ (by linarith : 0 < y-1) (by linarith : 0 < x-1)).mpr
  nlinarith

/-- A nonnegative rational S can be checked by squaring at the first index. -/
theorem supportScale_le_of_band_sq {N n S : ℝ} (hN : 1 < N) (hNn : N ≤ n)
    (hS : 0 ≤ S) (hS2 : N/(N-1) ≤ S^2) : supportScale n ≤ S := by
  have hs : supportScale N ≤ S := by
    have hsq := supportScale_sq hN
    have hpos := supportScale_pos hN
    nlinarith
  exact (supportScale_antitone hN hNn).trans hs

/-- Signs needed by all support cells to the right of u=3. This does not
claim they follow merely from u>sqrt(3). -/
theorem gaussianFifth_coefficients_nonneg_of_three_le {u : ℝ} (hu : 3 ≤ u) :
    0 ≤ gaussianFifthA u ∧ 0 ≤ u^4-6*u^2+3 ∧ 0 ≤ u^5-15*u := by
  have hu0 : 0 ≤ u := by linarith
  have hu2 : 9 ≤ u^2 := by nlinarith
  have hu4 : 81 ≤ u^4 := by nlinarith [sq_nonneg (u^2-9)]
  constructor
  · unfold gaussianFifthA
    nlinarith [mul_nonneg hu0 (show 0 ≤ u^2-3 by linarith)]
  constructor
  · nlinarith [sq_nonneg (u^2-3)]
  · nlinarith [mul_nonneg hu0 (show 0 ≤ u^4-15 by linarith)]

/-- The completed-square target for the whole band, with an explicitly
chosen lower D coefficient (zero on an unbounded band). -/
def gaussianBandTarget (v ell Dminus u : ℝ) : ℝ :=
  gaussianFrozenT (gaussianFifthA u) (gaussianBandB ell u) Dminus (gaussianFifthD v u)

/-- Fully rational outward Gaussian bound once N,ell,S,Dminus,u are rational. -/
def gaussianBandBound (N ell S Dminus u : ℝ) : ℝ :=
  S^3*((2/5)*gaussianBandTarget (N-1) ell Dminus u + gaussianBandError (N-1) ell u)

/-- Bound the original Gaussian term uniformly over an index band. The lower
D endpoint is explicit, permitting either a finite right endpoint or zero.
The frozen target's guard is checked directly, not transferred to T_actual. -/
theorem predecessorGaussianTerm_le_bandBound
    (N n : ℕ) (hN : 2 ≤ N) (hNn : N ≤ n)
    (H t ell S Dminus : ℝ) (hu : 3 ≤ |t|)
    (hl : 0 < ell) (hl2 : ell^2 ≤ (N : ℝ)-1)
    (hS : 0 ≤ S) (hS2 : (N : ℝ)/((N : ℝ)-1) ≤ S^2)
    (hDm : 0 ≤ Dminus) (hDlo : Dminus ≤ gaussianFifthD ((n : ℝ)-1) |t|)
    (hW : 0 < gaussianFifthA |t| - 15*gaussianFifthD ((N : ℝ)-1) |t|/2)
    (hT : gaussianFifthA |t|/2 + 2*gaussianBandB ell |t| +
      3*gaussianFifthD ((N : ℝ)-1) |t| ≤
      gaussianBandTarget ((N : ℝ)-1) ell Dminus |t|) :
    predecessorGaussianTerm n H t ≤ gaussianBandBound (N : ℝ) ell S Dminus |t| := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNnr : (N : ℝ) ≤ n := by exact_mod_cast hNn
  have hv0 : (0 : ℝ) < (N : ℝ)-1 := by linarith
  have hv : (0 : ℝ) < (n : ℝ)-1 := by linarith
  have hvle : (N : ℝ)-1 ≤ (n : ℝ)-1 := by linarith
  obtain ⟨hA, hBn, hDn⟩ := gaussianFifth_coefficients_nonneg_of_three_le hu
  have hB0 := gaussianFifthB_nonneg hv hBn
  have hB := gaussianFifthB_le_bandB hv0 hvle hl hl2 hBn
  have hDp := gaussianFifthD_nonneg hv0 hDn
  have hDhi := gaussianFifthD_antitone_variance hv0 hvle hDn
  have hBplus : 0 ≤ gaussianBandB ell |t| := hB0.trans hB
  have ht2 : 1 ≤ t^2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hu2 : 1 ≤ |t|^2 := by simpa only [sq_abs] using ht2
  have htarget : 0 ≤ gaussianBandTarget ((N : ℝ)-1) ell Dminus |t| := by
    linarith only [hT, hA, hBplus, hDp]
  have henv := predecessorGaussianTerm_le_frozen_envelope n (by omega) H t
    (gaussianBandB ell |t|) Dminus (gaussianFifthD ((N : ℝ)-1) |t|)
    ht2 hA hB0 hB hDm hDlo hDhi hW hT
  change predecessorGaussianTerm n H t ≤ supportScale (n : ℝ)^3 *
    (gaussianPDFReal 0 1 0 * gaussianBandTarget ((N : ℝ)-1) ell Dminus |t| +
      gaussianFifthError ((n : ℝ)-1) |t|) at henv
  have herr := gaussianFifthError_le_bandError hv0 hvle hl hl2 (abs_nonneg t) hu2
  have herr0 := gaussianBandError_nonneg hv0 hl (abs_nonneg t) hu2
  have hscale := supportScale_le_of_band_sq hNr hNnr hS hS2
  have hscale0 : 0 ≤ supportScale (n : ℝ) := Real.sqrt_nonneg _
  have hphi : gaussianPDFReal 0 1 0 ≤ (2/5 : ℝ) := gaussianPDFReal_zero_lt_two_fifths.le
  have hinner : gaussianPDFReal 0 1 0 *
      gaussianBandTarget ((N : ℝ)-1) ell Dminus |t| +
      gaussianFifthError ((n : ℝ)-1) |t| ≤
      (2/5)*gaussianBandTarget ((N : ℝ)-1) ell Dminus |t| +
      gaussianBandError ((N : ℝ)-1) ell |t| :=
    add_le_add (mul_le_mul_of_nonneg_right hphi htarget) herr
  refine henv.trans ((mul_le_mul_of_nonneg_left hinner (pow_nonneg hscale0 3)).trans ?_)
  unfold gaussianBandBound
  apply mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hscale0 hscale 3)
  positivity

/-- The infinite band uses Dminus=0; there is no fictitious largest index. -/
theorem predecessorGaussianTerm_le_unbounded_band
    (N n : ℕ) (hN : 2 ≤ N) (hNn : N ≤ n)
    (H t ell S : ℝ) (hu : 3 ≤ |t|)
    (hl : 0 < ell) (hl2 : ell^2 ≤ (N : ℝ)-1)
    (hS : 0 ≤ S) (hS2 : (N : ℝ)/((N : ℝ)-1) ≤ S^2)
    (hW : 0 < gaussianFifthA |t| - 15*gaussianFifthD ((N : ℝ)-1) |t|/2)
    (hT : gaussianFifthA |t|/2 + 2*gaussianBandB ell |t| +
      3*gaussianFifthD ((N : ℝ)-1) |t| ≤
      gaussianBandTarget ((N : ℝ)-1) ell 0 |t|) :
    predecessorGaussianTerm n H t ≤ gaussianBandBound (N : ℝ) ell S 0 |t| := by
  apply predecessorGaussianTerm_le_bandBound N n hN hNn H t ell S 0 hu hl hl2 hS hS2
    (by norm_num) _ hW hT
  apply gaussianFifthD_nonneg
  · exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  · exact (gaussianFifth_coefficients_nonneg_of_three_le hu).2.2

/-- On a finite closed band, the favorable D term uses the right endpoint L.
Both endpoints are included; the adverse terms still use the left endpoint N. -/
theorem predecessorGaussianTerm_le_finite_band
    (N n L : ℕ) (hN : 2 ≤ N) (hNn : N ≤ n) (hnL : n ≤ L)
    (H t ell S : ℝ) (hu : 3 ≤ |t|)
    (hl : 0 < ell) (hl2 : ell^2 ≤ (N : ℝ)-1)
    (hS : 0 ≤ S) (hS2 : (N : ℝ)/((N : ℝ)-1) ≤ S^2)
    (hW : 0 < gaussianFifthA |t| - 15*gaussianFifthD ((N : ℝ)-1) |t|/2)
    (hT : gaussianFifthA |t|/2 + 2*gaussianBandB ell |t| +
      3*gaussianFifthD ((N : ℝ)-1) |t| ≤
      gaussianBandTarget ((N : ℝ)-1) ell (gaussianFifthD ((L : ℝ)-1) |t|) |t|) :
    predecessorGaussianTerm n H t ≤
      gaussianBandBound (N : ℝ) ell S (gaussianFifthD ((L : ℝ)-1) |t|) |t| := by
  have hnum := (gaussianFifth_coefficients_nonneg_of_three_le hu).2.2
  apply predecessorGaussianTerm_le_bandBound N n hN hNn H t ell S
    (gaussianFifthD ((L : ℝ)-1) |t|) hu hl hl2 hS hS2 _ _ hW hT
  · apply gaussianFifthD_nonneg _ hnum
    exact sub_pos.mpr (by exact_mod_cast (show 1 < L by omega))
  · apply gaussianFifthD_antitone_variance _ _ hnum
    · exact sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
    · exact sub_le_sub_right (by exact_mod_cast hnL) 1

end BerryEsseen
