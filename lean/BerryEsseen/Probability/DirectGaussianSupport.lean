module

public import BerryEsseen.Analysis.BetaMomentCap
public import BerryEsseen.Analysis.GaussianSupportEnvelope
public import BerryEsseen.Analysis.GaussianTailBounds
public import BerryEsseen.Probability.TwoThreeSupport

/-!
# Direct Gaussian Support Criterion (`j:finite:direct-gaussian-support-criterion`)

Formalizes Lemma `j:finite:direct-gaussian-support-criterion` and its companion
threshold chord and tail bounds (`main.tex`, lines 2759–2798):

1. **Reflection symmetry (`predecessorGaussianTerm_neg_right`):**
   `G_n(H, -R) = -G_n(-H, R)` for all `n : ℕ` and `H, R : ℝ`.
2. **Spatial `t`-derivative bound (`abs_deriv_t_predecessorGaussianTerm_le`):**
   Using `∂_s[s φ(s y)] = -φ''(s y)` and first-order Taylor expansion of `φ`,
   `|∂_t G_n(H, t)| ≤ φ(0) * (t^2 / 2 + 1 / 2 + e_n) < (2 / 5) * (t^2 / 2 + 1 / 2 + e)`.
3. **Ray-gate criterion (`direct_gaussian_support_exclusion_pos`,
   `direct_gaussian_support_exclusion_neg`, `direct_gaussian_support_abs_lt`):**
   Excludes `[R, ∞)` and `(-∞, -R]` from `(P : Measure ℝ).support` for any attained
   positive closed-event ratio maximizer `(P, H)` at `n ≥ 2`.
4. **Threshold `H`-curvature, chord interpolation, and `5σ` tail bounds
   (`abs_deriv2_H_predecessorGaussianTerm_le`, `chord_upper_of_abs_deriv2_le`,
   `abs_predecessorGaussianTerm_le_tail`):**
   Bounds `|∂_H^2 G_n(H, R)| ≤ directSupportCurvM n R` everywhere on `ℝ`, bounds
   interior cell maxima via `+ M * (b - a)^2 / 8`, and bounds exterior rays `|H| ≥ H_0`
   via `certConstPhiNeg5Tail` (`C29`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Polynomials and Curvature Constant -/

/-- Cubic polynomial `Q_η(v) = -v^3 + (3/2) r v^2 + 3 B v + r e`
(`j:finite:direct-gaussian-support-criterion`). -/
def directSupportPolyQ (r B e v : ℝ) : ℝ :=
  -v ^ 3 + (3 / 2 : ℝ) * r * v ^ 2 + 3 * B * v + r * e

/-- First derivative `Q_η'(v) = -3 v^2 + 3 r v + 3 B`. -/
def directSupportPolyQ1 (r B v : ℝ) : ℝ :=
  -3 * v ^ 2 + 3 * r * v + 3 * B

/-- Second derivative `Q_η''(v) = -6 v + 3 r`. -/
def directSupportPolyQ2 (r v : ℝ) : ℝ :=
  -6 * v + 3 * r

/-- Ray derivative majorant `L_η(v) = (2/5)(v^2 / 2 + 1/2 + e) + c Q_η'(v)`. -/
def directSupportPolyL (c r B e v : ℝ) : ℝ :=
  (2 / 5 : ℝ) * (v ^ 2 / 2 + 1 / 2 + e) + c * directSupportPolyQ1 r B v

/-- First derivative `L_η'(v) = (2/5) v + c Q_η''(v)`. -/
def directSupportPolyL1 (c r v : ℝ) : ℝ :=
  (2 / 5 : ℝ) * v + c * directSupportPolyQ2 r v

/-- Uniform `H`-second-derivative bound `M_{n, R}` (`main.tex`, line 2790). -/
def directSupportCurvM (n : ℕ) (R : ℝ) : ℝ :=
  Real.sqrt (n : ℝ) / 4 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ) + 1) +
    (2 / 5 : ℝ) * R + 2 * |R ^ 2 - 1| / (5 * Real.sqrt (n : ℝ))

theorem hasDerivAt_directSupportPolyQ (r B e v : ℝ) :
    HasDerivAt (directSupportPolyQ r B e) (directSupportPolyQ1 r B v) v := by
  unfold directSupportPolyQ directSupportPolyQ1
  have h1 := (hasDerivAt_pow 3 v).neg
  have h2 := (hasDerivAt_pow 2 v).const_mul ((3 / 2 : ℝ) * r)
  have h3 := (hasDerivAt_id v).const_mul (3 * B)
  have h4 := hasDerivAt_const v (r * e)
  convert ((h1.add h2).add h3).add h4 using 1
  · ext x; simp
  · ring

/-- Negativity of `Q_η(v)` across `[R, ∞)` under the first three ray gates. -/
theorem directSupportPolyQ_lt_zero_of_gates {r B e R v : ℝ}
    (hQ : directSupportPolyQ r B e R < 0)
    (hQ1 : directSupportPolyQ1 r B R ≤ 0)
    (hQ2 : directSupportPolyQ2 r R ≤ 0)
    (hv : R ≤ v) :
    directSupportPolyQ r B e v < 0 := by
  set s : ℝ := v - R
  have hs : 0 ≤ s := sub_nonneg.mpr hv
  have hid :
      directSupportPolyQ r B e v =
        directSupportPolyQ r B e R + directSupportPolyQ1 r B R * s +
          (1 / 2 : ℝ) * directSupportPolyQ2 r R * s ^ 2 - s ^ 3 := by
    dsimp [s]
    unfold directSupportPolyQ directSupportPolyQ1 directSupportPolyQ2
    ring
  have hs1 : directSupportPolyQ1 r B R * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hQ1 hs
  have hs2 : (1 / 2 : ℝ) * directSupportPolyQ2 r R * s ^ 2 ≤ 0 := by
    have hnn : 0 ≤ s ^ 2 := sq_nonneg s
    nlinarith
  have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs 3
  linarith

/-- Negativity of `L_η(v)` across `[R, ∞)` under the `L` ray gates. -/
theorem directSupportPolyL_lt_zero_of_gates {c r B e R v : ℝ}
    (hL : directSupportPolyL c r B e R < 0)
    (hL1 : directSupportPolyL1 c r R ≤ 0)
    (hc : (1 / 5 : ℝ) - 3 * c ≤ 0)
    (hv : R ≤ v) :
    directSupportPolyL c r B e v < 0 := by
  set s : ℝ := v - R
  have hs : 0 ≤ s := sub_nonneg.mpr hv
  have hid :
      directSupportPolyL c r B e v =
        directSupportPolyL c r B e R + directSupportPolyL1 c r R * s +
          ((1 / 5 : ℝ) - 3 * c) * s ^ 2 := by
    dsimp [s]
    unfold directSupportPolyL directSupportPolyL1 directSupportPolyQ1 directSupportPolyQ2
    ring
  have hs1 : directSupportPolyL1 c r R * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hL1 hs
  have hs2 : ((1 / 5 : ℝ) - 3 * c) * s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg s)
  linarith

/-! ## 2. Reflection Symmetry and `t`-Derivative of `predecessorGaussianTerm` -/

theorem gaussianPDFReal_std_neg (x : ℝ) :
    gaussianPDFReal 0 1 (-x) = gaussianPDFReal 0 1 x := by
  rw [gaussianPDFReal_std_eq (-x), gaussianPDFReal_std_eq x, neg_sq]

/-- Exact odd-reflection identity `G_n(H, -R) = -G_n(-H, R)` (`main.tex`, line 2783). -/
theorem predecessorGaussianTerm_neg_right (n : ℕ) (H R : ℝ) :
    predecessorGaussianTerm n H (-R) = -predecessorGaussianTerm n (-H) R := by
  unfold predecessorGaussianTerm
  have hw : (-H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ) =
      -((H - -R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) := by ring
  have hz : -H / Real.sqrt (n : ℝ) = -(H / Real.sqrt (n : ℝ)) := by ring
  rw [hw, hz, gaussianCDF_neg, gaussianCDF_neg, gaussianPDFReal_std_neg, neg_sq]
  ring

/-- Derivative with respect to `t` of `predecessorGaussianTerm n H`. -/
def predecessorGaussianDerivT (n : ℕ) (H t : ℝ) : ℝ :=
  -(n : ℝ) * supportScale (n : ℝ) *
      gaussianPDFReal 0 1 ((H - t) / Real.sqrt ((n - 1 : ℕ) : ℝ)) +
    (n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
    H * t * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))

theorem hasDerivAt_predecessorGaussianTerm_t {n : ℕ} (hn : 2 ≤ n) (H t : ℝ) :
    HasDerivAt (predecessorGaussianTerm n H) (predecessorGaussianDerivT n H t) t := by
  have hn1 : 1 < n := by omega
  have hnm1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hw_inner : HasDerivAt (fun u : ℝ => (H - u) / Real.sqrt ((n - 1 : ℕ) : ℝ))
      (-1 / Real.sqrt ((n - 1 : ℕ) : ℝ)) t :=
    (((hasDerivAt_const t H).sub (hasDerivAt_id t)).div_const
      (Real.sqrt ((n - 1 : ℕ) : ℝ))).congr_deriv (by ring)
  have hcdf :
      HasDerivAt
        (fun u : ℝ =>
          gaussianCDF ((H - u) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
            gaussianCDF (H / Real.sqrt (n : ℝ)))
        (gaussianPDFReal 0 1 ((H - t) / Real.sqrt ((n - 1 : ℕ) : ℝ)) *
          (-1 / Real.sqrt ((n - 1 : ℕ) : ℝ))) t :=
    (HasDerivAt.comp (h₂ := gaussianCDF) t
      (hasDerivAt_gaussianCDF _) hw_inner).sub_const
      (gaussianCDF (H / Real.sqrt (n : ℝ)))
  have h1 := hcdf.const_mul ((n : ℝ) * Real.sqrt (n : ℝ))
  have h2 : HasDerivAt
      (fun u : ℝ => (n : ℝ) * u * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)))
      ((n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))) t :=
    (((hasDerivAt_id t).const_mul (n : ℝ)).mul_const
      (gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)))).congr_deriv (by ring)
  have h3 : HasDerivAt
      (fun u : ℝ => H / 2 * (u ^ 2 - 1) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)))
      (H * t * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ))) t :=
    ((((hasDerivAt_pow 2 t).sub_const 1).const_mul (H / 2)).mul_const
      (gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)))).congr_deriv (by ring)
  have hfn :
      predecessorGaussianTerm n H =
        fun u : ℝ =>
          (n : ℝ) * Real.sqrt (n : ℝ) *
              (gaussianCDF ((H - u) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
                gaussianCDF (H / Real.sqrt (n : ℝ))) +
            (n : ℝ) * u * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
            H / 2 * (u ^ 2 - 1) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) := rfl
  rw [hfn]
  refine ((h1.add h2).add h3).congr_deriv ?_
  unfold predecessorGaussianDerivT
  rw [supportScale_nat_eq_sqrt_div n hn1]
  field_simp [hnm1_pos.ne']

private theorem hasDerivAt_scale_mul_gaussianPDFReal (y s : ℝ) :
    HasDerivAt (fun u : ℝ => u * gaussianPDFReal 0 1 (u * y))
      (-gaussianDensityD2 (s * y)) s := by
  have hinner : HasDerivAt (fun u : ℝ => u * y) y s := by
    simpa using (hasDerivAt_id s).mul_const y
  have hpdf : HasDerivAt (fun u : ℝ => gaussianPDFReal 0 1 (u * y))
      (gaussianDensityD1 (s * y) * y) s :=
    HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) s
      (hasDerivAt_gaussianPDFReal_std (s * y)) hinner
  refine ((hasDerivAt_id s).mul hpdf).congr_deriv ?_
  simp only [id_eq, gaussianDensityD1, gaussianDensityD2]
  ring

private theorem abs_gaussianPDFReal_first_order_le (z y : ℝ) :
    |gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 z -
        (y - z) * gaussianDensityD1 z| ≤
      gaussianPDFReal 0 1 0 * (y - z) ^ 2 / 2 := by
  rcases le_total z y with hzy | hyz
  · exact abs_first_order_remainder_le hzy
      (fun u _ => hasDerivAt_gaussianPDFReal_std u)
      (fun u _ => hasDerivAt_gaussianDensityD1 u)
      (fun u _ => abs_gaussianDensityD2_le u)
  · have h := abs_first_order_remainder_right_le hyz
      (fun u _ => hasDerivAt_gaussianPDFReal_std u)
      (fun u _ => hasDerivAt_gaussianDensityD1 u)
      (fun u _ => abs_gaussianDensityD2_le u)
    have heq :
        gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 z - (y - z) * gaussianDensityD1 z =
          -(gaussianPDFReal 0 1 z - gaussianPDFReal 0 1 y - (z - y) * gaussianDensityD1 z) := by
      ring
    have hsq : (z - y) ^ 2 = (y - z) ^ 2 := by ring
    rw [heq, abs_neg, ← hsq]
    exact h

/-- Sharp spatial `t`-derivative bound
`|∂_t G_n(H, t)| ≤ φ(0) * (t^2 / 2 + 1 / 2 + e_n)` (`main.tex`, line 2781). -/
theorem abs_deriv_t_predecessorGaussianTerm_le {n : ℕ} (hn : 2 ≤ n) (H t : ℝ) :
    |predecessorGaussianDerivT n H t| ≤
      gaussianPDFReal 0 1 0 * (t ^ 2 / 2 + 1 / 2 + supportScaleExcess (n : ℝ)) := by
  have hn1 : 1 < n := by omega
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hnm1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
  let z : ℝ := H / Real.sqrt (n : ℝ)
  let y : ℝ := (H - t) / Real.sqrt (n : ℝ)
  let sn : ℝ := supportScale (n : ℝ)
  have hsn_gt : 1 < sn := by
    have h := one_add_inv_two_mul_lt_supportScale hnR1
    have hpos : 0 < 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have hsny : sn * y = (H - t) / Real.sqrt ((n - 1 : ℕ) : ℝ) := by
    dsimp [sn, y]
    rw [supportScale_nat_eq_sqrt_div n hn1]
    field_simp [hsqrtn_pos.ne', hnm1_pos.ne']
  have hyz : y - z = -t / Real.sqrt (n : ℝ) := by
    dsimp [y, z]
    ring
  have hdecomp :
      predecessorGaussianDerivT n H t =
        (n : ℝ) * (-(gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 z -
            (y - z) * gaussianDensityD1 z)) +
          (n : ℝ) * (1 * gaussianPDFReal 0 1 (1 * y) - sn * gaussianPDFReal 0 1 (sn * y)) := by
    unfold predecessorGaussianDerivT gaussianDensityD1
    rw [← hsny, hyz]
    dsimp [z]
    field_simp [hsqrtn_pos.ne']
    rw [hsqn]
    ring
  have htaylor := abs_gaussianPDFReal_first_order_le z y
  have hyz_sq : (y - z) ^ 2 = t ^ 2 / (n : ℝ) := by
    rw [hyz, div_pow, neg_sq, hsqn]
  rw [hyz_sq] at htaylor
  have hscale :
      |1 * gaussianPDFReal 0 1 (1 * y) - sn * gaussianPDFReal 0 1 (sn * y)| ≤
        gaussianPDFReal 0 1 0 * (sn - 1) := by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u : ℝ => u * gaussianPDFReal 0 1 (u * y))
      (f' := fun u : ℝ => -gaussianDensityD2 (u * y))
      (s := univ)
      (fun u _ => (hasDerivAt_scale_mul_gaussianPDFReal y u).hasDerivWithinAt)
      (fun u _ => by
        rw [Real.norm_eq_abs, abs_neg]
        exact abs_gaussianDensityD2_le (u * y))
      convex_univ (mem_univ sn) (mem_univ 1)
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have h1sn : |1 - sn| = sn - 1 := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hsn_gt)]
    rwa [h1sn] at hmvt
  rw [hdecomp]
  have htri := abs_add_le
    ((n : ℝ) * (-(gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 z -
      (y - z) * gaussianDensityD1 z)))
    ((n : ℝ) * (1 * gaussianPDFReal 0 1 (1 * y) - sn * gaussianPDFReal 0 1 (sn * y)))
  rw [abs_mul, abs_mul, abs_of_pos hnR_pos, abs_neg] at htri
  have h1 :
      (n : ℝ) * |gaussianPDFReal 0 1 y - gaussianPDFReal 0 1 z -
          (y - z) * gaussianDensityD1 z| ≤
        gaussianPDFReal 0 1 0 * (t ^ 2 / 2) := by
    have hm := mul_le_mul_of_nonneg_left htaylor hnR_pos.le
    have hcancel : (n : ℝ) * (gaussianPDFReal 0 1 0 * (t ^ 2 / (n : ℝ)) / 2) =
        gaussianPDFReal 0 1 0 * (t ^ 2 / 2) := by
      field_simp [hnR_pos.ne']
    rwa [hcancel] at hm
  have h2 :
      (n : ℝ) * |1 * gaussianPDFReal 0 1 (1 * y) - sn * gaussianPDFReal 0 1 (sn * y)| ≤
        gaussianPDFReal 0 1 0 * (1 / 2 + supportScaleExcess (n : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hscale hnR_pos.le
    have hex : (n : ℝ) * (sn - 1) = 1 / 2 + supportScaleExcess (n : ℝ) := by
      unfold supportScaleExcess
      dsimp [sn]
      ring
    calc
      (n : ℝ) * |1 * gaussianPDFReal 0 1 (1 * y) - sn * gaussianPDFReal 0 1 (sn * y)| ≤
          (n : ℝ) * (gaussianPDFReal 0 1 0 * (sn - 1)) := hm
      _ = gaussianPDFReal 0 1 0 * ((n : ℝ) * (sn - 1)) := by ring
      _ = gaussianPDFReal 0 1 0 * (1 / 2 + supportScaleExcess (n : ℝ)) := by rw [hex]
  linarith

theorem abs_deriv_t_predecessorGaussianTerm_lt {n : ℕ} (hn : 2 ≤ n) {e : ℝ}
    (he : supportScaleExcess (n : ℝ) ≤ e) (H t : ℝ) :
    |predecessorGaussianDerivT n H t| < (2 / 5 : ℝ) * (t ^ 2 / 2 + 1 / 2 + e) := by
  have hnR1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hex_pos : 0 < supportScaleExcess (n : ℝ) := supportScaleExcess_pos hnR1
  have hterm_pos : 0 < t ^ 2 / 2 + 1 / 2 + supportScaleExcess (n : ℝ) := by
    nlinarith [sq_nonneg t]
  have hle := abs_deriv_t_predecessorGaussianTerm_le hn H t
  have hlt1 :
      gaussianPDFReal 0 1 0 * (t ^ 2 / 2 + 1 / 2 + supportScaleExcess (n : ℝ)) <
        (2 / 5 : ℝ) * (t ^ 2 / 2 + 1 / 2 + supportScaleExcess (n : ℝ)) :=
    mul_lt_mul_of_pos_right gaussianPDFReal_zero_lt_two_fifths hterm_pos
  have hle2 :
      (2 / 5 : ℝ) * (t ^ 2 / 2 + 1 / 2 + supportScaleExcess (n : ℝ)) ≤
        (2 / 5 : ℝ) * (t ^ 2 / 2 + 1 / 2 + e) := by linarith
  linarith

/-! ## 3. Lemma `j:finite:direct-gaussian-support-criterion` -/

/-- Positive-ray (`[R, ∞)`) direct Gaussian support exclusion
(`j:finite:direct-gaussian-support-criterion`, `η = +1`). -/
theorem direct_gaussian_support_exclusion_pos
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 2 ≤ n) {H A c r Bpos S e q R Upos : ℝ}
    (hA : optimalConstant (n - 1) ≤ A)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_pos : 0 < c) (hc : c ≤ optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hB : signedSecondMoment P ≤ Bpos)
    (hS : supportScale (n : ℝ) ≤ S)
    (he : supportScaleExcess (n : ℝ) ≤ e)
    (hq_nn : 0 ≤ q) (hq : (n : ℝ) * max 0 (A - optimalConstant n) ≤ q)
    (hR : 1 ≤ R)
    (hQ : directSupportPolyQ r Bpos e R < 0)
    (hQ1 : directSupportPolyQ1 r Bpos R < 0)
    (hQ2 : directSupportPolyQ2 r R < 0)
    (hL : directSupportPolyL c r Bpos e R < 0)
    (hL1 : directSupportPolyL1 c r R < 0)
    (hc_curv : (1 / 5 : ℝ) - 3 * c < 0)
    (hU : ∀ H' : ℝ, predecessorGaussianTerm n H' R ≤ Upos)
    (hmargin : Upos + c * directSupportPolyQ r Bpos e R + r * S * q < 0)
    {v : ℝ} (hv : R ≤ v) (hsupp : v ∈ (P : Measure ℝ).support) : False := by
  have hn1 : 1 < n := by omega
  have hv_pos : 0 < v := by linarith
  have hρ_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hr_pos : 0 < r := hρ_pos.trans_le hr
  have hsn_pos : 0 < supportScale (n : ℝ) := supportScale_pos (by exact_mod_cast hn1)
  -- Step 1: monotonicity of `u ↦ G_n(H, u) + c * Q_+(u)` on `[R, ∞)`.
  let F : ℝ → ℝ := fun u => predecessorGaussianTerm n H u + c * directSupportPolyQ r Bpos e u
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt F (predecessorGaussianDerivT n H u + c * directSupportPolyQ1 r Bpos u) u :=
    fun u => (hasDerivAt_predecessorGaussianTerm_t hn H u).add
      ((hasDerivAt_directSupportPolyQ r Bpos e u).const_mul c)
  have hanti : AntitoneOn F (Ici R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici R)
    · exact (Differentiable.continuous fun u => (hF_deriv u).differentiableAt).continuousOn
    · exact fun u _ => (hF_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hF_deriv u).deriv]
      have hd_lt := abs_deriv_t_predecessorGaussianTerm_lt hn he H u
      have hd_up : predecessorGaussianDerivT n H u < (2 / 5 : ℝ) * (u ^ 2 / 2 + 1 / 2 + e) :=
        (le_abs_self _).trans_lt hd_lt
      have hLu := directSupportPolyL_lt_zero_of_gates hL hL1.le hc_curv.le hu.le
      unfold directSupportPolyL at hLu
      linarith
  have hFv_le : F v ≤ F R := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv
  -- Step 2: predecessor contact at `v`.
  have hcontact := predecessor_contact_of_attains hP n hn1 H A hA hmax v hsupp
  have hpoly_le :
      -|v| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * v ^ 2 +
          3 * signedSecondMoment P * v + thirdAbsoluteMoment P * supportScaleExcess (n : ℝ) ≤
        directSupportPolyQ r Bpos e v := by
    rw [abs_of_pos hv_pos]
    unfold directSupportPolyQ
    have h1 : thirdAbsoluteMoment P * v ^ 2 ≤ r * v ^ 2 :=
      mul_le_mul_of_nonneg_right hr (sq_nonneg v)
    have h2 : signedSecondMoment P * v ≤ Bpos * v :=
      mul_le_mul_of_nonneg_right hB hv_pos.le
    have hex_pos : 0 < supportScaleExcess (n : ℝ) :=
      supportScaleExcess_pos (by exact_mod_cast hn1)
    have h3 : thirdAbsoluteMoment P * supportScaleExcess (n : ℝ) ≤ r * e :=
      mul_le_mul hr he hex_pos.le hr_pos.le
    linarith
  have hQv_neg : directSupportPolyQ r Bpos e v < 0 :=
    directSupportPolyQ_lt_zero_of_gates hQ hQ1.le hQ2.le hv
  have hC_poly :
      optimalConstant n * (-|v| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * v ^ 2 +
          3 * signedSecondMoment P * v + thirdAbsoluteMoment P * supportScaleExcess (n : ℝ)) ≤
        c * directSupportPolyQ r Bpos e v := by
    have hC_pos : 0 < optimalConstant n := hc_pos.trans_le hc
    calc
      optimalConstant n * (-|v| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * v ^ 2 +
          3 * signedSecondMoment P * v + thirdAbsoluteMoment P * supportScaleExcess (n : ℝ)) ≤
          optimalConstant n * directSupportPolyQ r Bpos e v :=
        mul_le_mul_of_nonneg_left hpoly_le hC_pos.le
      _ ≤ c * directSupportPolyQ r Bpos e v :=
        mul_le_mul_of_nonpos_right hc hQv_neg.le
  have hpred_le :
      thirdAbsoluteMoment P * supportScale (n : ℝ) * (n : ℝ) * (A - optimalConstant n) ≤
        r * S * q := by
    have hm1 : (n : ℝ) * (A - optimalConstant n) ≤ (n : ℝ) * max 0 (A - optimalConstant n) :=
      mul_le_mul_of_nonneg_left (le_max_right 0 _) (Nat.cast_nonneg n)
    have hm2 : (n : ℝ) * (A - optimalConstant n) ≤ q := hm1.trans hq
    have hrs : thirdAbsoluteMoment P * supportScale (n : ℝ) ≤ r * S :=
      mul_le_mul hr hS hsn_pos.le hr_pos.le
    calc
      thirdAbsoluteMoment P * supportScale (n : ℝ) * (n : ℝ) * (A - optimalConstant n) =
          (thirdAbsoluteMoment P * supportScale (n : ℝ)) * ((n : ℝ) * (A - optimalConstant n)) := by
        ring
      _ ≤ (thirdAbsoluteMoment P * supportScale (n : ℝ)) * q :=
        mul_le_mul_of_nonneg_left hm2 (mul_nonneg hρ_pos.le hsn_pos.le)
      _ ≤ (r * S) * q := mul_le_mul_of_nonneg_right hrs hq_nn
      _ = r * S * q := by ring
  have hFR_le : F R ≤ Upos + c * directSupportPolyQ r Bpos e R := by
    dsimp [F]
    linarith [hU H]
  dsimp [F] at hFv_le
  linarith

/-- Negative-ray (`(-∞, -R]`) direct Gaussian support exclusion
(`j:finite:direct-gaussian-support-criterion`, `η = -1`). -/
theorem direct_gaussian_support_exclusion_neg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 2 ≤ n) {H A c r Bneg S e q R Uneg : ℝ}
    (hA : optimalConstant (n - 1) ≤ A)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_pos : 0 < c) (hc : c ≤ optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hB : -signedSecondMoment P ≤ Bneg)
    (hS : supportScale (n : ℝ) ≤ S)
    (he : supportScaleExcess (n : ℝ) ≤ e)
    (hq_nn : 0 ≤ q) (hq : (n : ℝ) * max 0 (A - optimalConstant n) ≤ q)
    (hR : 1 ≤ R)
    (hQ : directSupportPolyQ r Bneg e R < 0)
    (hQ1 : directSupportPolyQ1 r Bneg R < 0)
    (hQ2 : directSupportPolyQ2 r R < 0)
    (hL : directSupportPolyL c r Bneg e R < 0)
    (hL1 : directSupportPolyL1 c r R < 0)
    (hc_curv : (1 / 5 : ℝ) - 3 * c < 0)
    (hU : ∀ H' : ℝ, -predecessorGaussianTerm n H' R ≤ Uneg)
    (hmargin : Uneg + c * directSupportPolyQ r Bneg e R + r * S * q < 0)
    {v : ℝ} (hv : R ≤ v) (hsupp : -v ∈ (P : Measure ℝ).support) : False := by
  have hn1 : 1 < n := by omega
  have hv_pos : 0 < v := by linarith
  have hρ_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  have hr_pos : 0 < r := hρ_pos.trans_le hr
  have hsn_pos : 0 < supportScale (n : ℝ) := supportScale_pos (by exact_mod_cast hn1)
  let F : ℝ → ℝ := fun u => predecessorGaussianTerm n H (-u) + c * directSupportPolyQ r Bneg e u
  have hF_deriv : ∀ u : ℝ,
      HasDerivAt F (-predecessorGaussianDerivT n H (-u) + c * directSupportPolyQ1 r Bneg u) u := by
    intro u
    have hg : HasDerivAt (fun w : ℝ => predecessorGaussianTerm n H (-w))
        (-predecessorGaussianDerivT n H (-u)) u :=
      (HasDerivAt.comp (h₂ := predecessorGaussianTerm n H) u
        (hasDerivAt_predecessorGaussianTerm_t hn H (-u))
        (hasDerivAt_id u).neg).congr_deriv (by ring)
    exact hg.add ((hasDerivAt_directSupportPolyQ r Bneg e u).const_mul c)
  have hanti : AntitoneOn F (Ici R) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici R)
    · exact (Differentiable.continuous fun u => (hF_deriv u).differentiableAt).continuousOn
    · exact fun u _ => (hF_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      rw [(hF_deriv u).deriv]
      have hd_lt := abs_deriv_t_predecessorGaussianTerm_lt hn he H (-u)
      have hd_up : -predecessorGaussianDerivT n H (-u) <
          (2 / 5 : ℝ) * (u ^ 2 / 2 + 1 / 2 + e) := by
        have h1 : -predecessorGaussianDerivT n H (-u) ≤ |predecessorGaussianDerivT n H (-u)| :=
          neg_le_abs _
        rw [neg_sq] at hd_lt
        exact h1.trans_lt hd_lt
      have hLu := directSupportPolyL_lt_zero_of_gates hL hL1.le hc_curv.le hu.le
      unfold directSupportPolyL at hLu
      linarith
  have hFv_le : F v ≤ F R := hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv
  have hcontact := predecessor_contact_of_attains hP n hn1 H A hA hmax (-v) hsupp
  have hpoly_le :
      -|-v| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * (-v) ^ 2 +
          3 * signedSecondMoment P * (-v) + thirdAbsoluteMoment P * supportScaleExcess (n : ℝ) ≤
        directSupportPolyQ r Bneg e v := by
    rw [abs_neg, abs_of_pos hv_pos, neg_sq]
    unfold directSupportPolyQ
    have h1 : thirdAbsoluteMoment P * v ^ 2 ≤ r * v ^ 2 :=
      mul_le_mul_of_nonneg_right hr (sq_nonneg v)
    have h2 : (-signedSecondMoment P) * v ≤ Bneg * v :=
      mul_le_mul_of_nonneg_right hB hv_pos.le
    have hex_pos : 0 < supportScaleExcess (n : ℝ) :=
      supportScaleExcess_pos (by exact_mod_cast hn1)
    have h3 : thirdAbsoluteMoment P * supportScaleExcess (n : ℝ) ≤ r * e :=
      mul_le_mul hr he hex_pos.le hr_pos.le
    linarith
  have hQv_neg : directSupportPolyQ r Bneg e v < 0 :=
    directSupportPolyQ_lt_zero_of_gates hQ hQ1.le hQ2.le hv
  have hC_poly :
      optimalConstant n * (-|-v| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * (-v) ^ 2 +
          3 * signedSecondMoment P * (-v) + thirdAbsoluteMoment P * supportScaleExcess (n : ℝ)) ≤
        c * directSupportPolyQ r Bneg e v := by
    have hC_pos : 0 < optimalConstant n := hc_pos.trans_le hc
    calc
      optimalConstant n * (-|-v| ^ 3 + 3 / 2 * thirdAbsoluteMoment P * (-v) ^ 2 +
          3 * signedSecondMoment P * (-v) + thirdAbsoluteMoment P * supportScaleExcess (n : ℝ)) ≤
          optimalConstant n * directSupportPolyQ r Bneg e v :=
        mul_le_mul_of_nonneg_left hpoly_le hC_pos.le
      _ ≤ c * directSupportPolyQ r Bneg e v :=
        mul_le_mul_of_nonpos_right hc hQv_neg.le
  have hpred_le :
      thirdAbsoluteMoment P * supportScale (n : ℝ) * (n : ℝ) * (A - optimalConstant n) ≤
        r * S * q := by
    have hm1 : (n : ℝ) * (A - optimalConstant n) ≤ (n : ℝ) * max 0 (A - optimalConstant n) :=
      mul_le_mul_of_nonneg_left (le_max_right 0 _) (Nat.cast_nonneg n)
    have hm2 : (n : ℝ) * (A - optimalConstant n) ≤ q := hm1.trans hq
    have hrs : thirdAbsoluteMoment P * supportScale (n : ℝ) ≤ r * S :=
      mul_le_mul hr hS hsn_pos.le hr_pos.le
    calc
      thirdAbsoluteMoment P * supportScale (n : ℝ) * (n : ℝ) * (A - optimalConstant n) =
          (thirdAbsoluteMoment P * supportScale (n : ℝ)) * ((n : ℝ) * (A - optimalConstant n)) := by
        ring
      _ ≤ (thirdAbsoluteMoment P * supportScale (n : ℝ)) * q :=
        mul_le_mul_of_nonneg_left hm2 (mul_nonneg hρ_pos.le hsn_pos.le)
      _ ≤ (r * S) * q := mul_le_mul_of_nonneg_right hrs hq_nn
      _ = r * S * q := by ring
  have hFR_le : F R ≤ Uneg + c * directSupportPolyQ r Bneg e R := by
    dsimp [F]
    rw [predecessorGaussianTerm_neg_right]
    linarith [hU (-H)]
  dsimp [F] at hFv_le
  linarith

/-- Symmetric two-sided specialization (`|signedSecondMoment P| ≤ b` and `q = 0` when
`optimalConstant (n - 1) ≤ A ≤ optimalConstant n`): implies `|y| < R` for every
`y ∈ (P : Measure ℝ).support`. -/
theorem direct_gaussian_support_abs_lt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : 2 ≤ n) {H A c r b e R Upos Uneg : ℝ}
    (hA : optimalConstant (n - 1) ≤ A)
    (hAC : A ≤ optimalConstant n)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hc_pos : 0 < c) (hc : c ≤ optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r)
    (hb : |signedSecondMoment P| ≤ b)
    (he : supportScaleExcess (n : ℝ) ≤ e)
    (hR : 1 ≤ R)
    (hQ : directSupportPolyQ r b e R < 0)
    (hQ1 : directSupportPolyQ1 r b R < 0)
    (hQ2 : directSupportPolyQ2 r R < 0)
    (hL : directSupportPolyL c r b e R < 0)
    (hL1 : directSupportPolyL1 c r R < 0)
    (hc_curv : (1 / 5 : ℝ) - 3 * c < 0)
    (hUpos : ∀ H' : ℝ, predecessorGaussianTerm n H' R ≤ Upos)
    (hUneg : ∀ H' : ℝ, -predecessorGaussianTerm n H' R ≤ Uneg)
    (hmargin_pos : Upos + c * directSupportPolyQ r b e R < 0)
    (hmargin_neg : Uneg + c * directSupportPolyQ r b e R < 0)
    {y : ℝ} (hy : y ∈ (P : Measure ℝ).support) :
    |y| < R := by
  obtain ⟨hb_neg, hb_pos⟩ := abs_le.mp hb
  have hq0 : (n : ℝ) * max 0 (A - optimalConstant n) ≤ 0 := by
    rw [max_eq_left (by linarith)]
    simp
  by_contra hge
  have habs : R ≤ |y| := le_of_not_gt hge
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0] at habs
    exact direct_gaussian_support_exclusion_pos hP hn hA hmax hc_pos hc hr hb_pos
      le_rfl he le_rfl hq0 hR hQ hQ1 hQ2 hL hL1 hc_curv hUpos
      (by simpa using hmargin_pos) habs hy
  · rw [abs_of_neg hy0] at habs
    have hsupp_neg : -(-y) ∈ (P : Measure ℝ).support := by simpa using hy
    exact direct_gaussian_support_exclusion_neg hP hn hA hmax hc_pos hc hr
      (by linarith : -signedSecondMoment P ≤ b)
      le_rfl he le_rfl hq0 hR hQ hQ1 hQ2 hL hL1 hc_curv hUneg
      (by simpa using hmargin_neg) habs hsupp_neg

/-! ## 4. Threshold `H`-Curvature, Chord Interpolation, and `5σ` Tail Bounds -/

/-- First `H`-derivative of `predecessorGaussianTerm n · R`. -/
def predecessorGaussianDerivH1 (n : ℕ) (R H : ℝ) : ℝ :=
  (n : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ) *
      gaussianPDFReal 0 1 ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
    (n : ℝ) * gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) +
    Real.sqrt (n : ℝ) * R * gaussianDensityD1 (H / Real.sqrt (n : ℝ)) -
    (R ^ 2 - 1) / 2 * gaussianDensityD2 (H / Real.sqrt (n : ℝ))

/-- Second `H`-derivative of `predecessorGaussianTerm n · R`. -/
def predecessorGaussianDerivH2 (n : ℕ) (R H : ℝ) : ℝ :=
  (n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) *
      gaussianDensityD1 ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
    Real.sqrt (n : ℝ) * gaussianDensityD1 (H / Real.sqrt (n : ℝ)) +
    R * gaussianDensityD2 (H / Real.sqrt (n : ℝ)) -
    (R ^ 2 - 1) / (2 * Real.sqrt (n : ℝ)) * gaussianDensityD3 (H / Real.sqrt (n : ℝ))

theorem hasDerivAt_predecessorGaussianTerm_H1 {n : ℕ} (hn : 2 ≤ n) (R H : ℝ) :
    HasDerivAt (fun u : ℝ => predecessorGaussianTerm n u R)
      (predecessorGaussianDerivH1 n R H) H := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hnm1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
  have hw_in : HasDerivAt (fun u : ℝ => (u - R) / Real.sqrt ((n - 1 : ℕ) : ℝ))
      (1 / Real.sqrt ((n - 1 : ℕ) : ℝ)) H :=
    (((hasDerivAt_id H).sub_const R).div_const (Real.sqrt ((n - 1 : ℕ) : ℝ))).congr_deriv rfl
  have hz_in : HasDerivAt (fun u : ℝ => u / Real.sqrt (n : ℝ))
      (1 / Real.sqrt (n : ℝ)) H :=
    ((hasDerivAt_id H).div_const (Real.sqrt (n : ℝ))).congr_deriv rfl
  have h1 := (((HasDerivAt.comp (h₂ := gaussianCDF) H
    (hasDerivAt_gaussianCDF _) hw_in).sub
    (HasDerivAt.comp (h₂ := gaussianCDF) H
      (hasDerivAt_gaussianCDF _) hz_in))).const_mul ((n : ℝ) * Real.sqrt (n : ℝ))
  have h2 := (HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) H
    (hasDerivAt_gaussianPDFReal_std _) hz_in).const_mul ((n : ℝ) * R)
  have h3 := (HasDerivAt.comp (h₂ := gaussianDensityD1) H
    (hasDerivAt_gaussianDensityD1 _) hz_in).const_mul
    (-((R ^ 2 - 1) * Real.sqrt (n : ℝ) / 2))
  convert (h1.add h2).add h3 using 1
  · ext u
    simp only [Function.comp_apply, Pi.add_apply, Pi.sub_apply,
      predecessorGaussianTerm, gaussianDensityD1]
    field_simp [hsqrtn_pos.ne']
  · unfold predecessorGaussianDerivH1
    field_simp [hsqrtn_pos.ne', hnm1_pos.ne']
    ring_nf
    rw [hsqn]

theorem hasDerivAt_predecessorGaussianTerm_H2 {n : ℕ} (hn : 2 ≤ n) (R H : ℝ) :
    HasDerivAt (predecessorGaussianDerivH1 n R)
      (predecessorGaussianDerivH2 n R H) H := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hnm1R_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnm1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hnm1R_pos
  have hsq_nm1 : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = ((n - 1 : ℕ) : ℝ) :=
    Real.sq_sqrt hnm1R_pos.le
  have hsq_n : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) :=
    Real.sq_sqrt hnR_pos.le
  have hw_in : HasDerivAt (fun u : ℝ => (u - R) / Real.sqrt ((n - 1 : ℕ) : ℝ))
      (1 / Real.sqrt ((n - 1 : ℕ) : ℝ)) H :=
    (((hasDerivAt_id H).sub_const R).div_const (Real.sqrt ((n - 1 : ℕ) : ℝ))).congr_deriv rfl
  have hz_in : HasDerivAt (fun u : ℝ => u / Real.sqrt (n : ℝ))
      (1 / Real.sqrt (n : ℝ)) H :=
    ((hasDerivAt_id H).div_const (Real.sqrt (n : ℝ))).congr_deriv rfl
  have h1 := (HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) H
    (hasDerivAt_gaussianPDFReal_std _) hw_in).const_mul
    ((n : ℝ) * Real.sqrt (n : ℝ) / Real.sqrt ((n - 1 : ℕ) : ℝ))
  have h2 := (HasDerivAt.comp (h₂ := gaussianPDFReal 0 1) H
    (hasDerivAt_gaussianPDFReal_std _) hz_in).const_mul (n : ℝ)
  have h3 := (HasDerivAt.comp (h₂ := gaussianDensityD1) H
    (hasDerivAt_gaussianDensityD1 _) hz_in).const_mul (Real.sqrt (n : ℝ) * R)
  have h4 := (HasDerivAt.comp (h₂ := gaussianDensityD2) H
    (hasDerivAt_gaussianDensityD2 _) hz_in).const_mul ((R ^ 2 - 1) / 2)
  convert ((h1.sub h2).add h3).sub h4 using 1
  · ext u
    unfold predecessorGaussianDerivH1
    rfl
  · unfold predecessorGaussianDerivH2
    field_simp [hsqrtn_pos.ne', hnm1_pos.ne', hnm1R_pos.ne']
    ring_nf
    rw [hsq_nm1, hsq_n]
    ring

/-- Uniform threshold `H`-curvature bound `|∂_H^2 G_n(H, R)| ≤ M_{n, R}` (`main.tex`, line 2790). -/
theorem abs_deriv2_H_predecessorGaussianTerm_le {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hR : 0 ≤ R) (H : ℝ) :
    |predecessorGaussianDerivH2 n R H| ≤ directSupportCurvM n R := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hnm1R_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let w : ℝ := (H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)
  let z : ℝ := H / Real.sqrt (n : ℝ)
  have hd1_w : |gaussianDensityD1 w| ≤ 1 / 4 := by
    unfold gaussianDensityD1
    rw [neg_mul, abs_neg]
    exact (abs_mul_gaussianPDFReal_lt_one_quarter w).le
  have hd1_z : |gaussianDensityD1 z| ≤ 1 / 4 := by
    unfold gaussianDensityD1
    rw [neg_mul, abs_neg]
    exact (abs_mul_gaussianPDFReal_lt_one_quarter z).le
  have hd2_z : |gaussianDensityD2 z| ≤ 2 / 5 := (abs_gaussianDensityD2_lt_two_fifths z).le
  have hd3_z : |gaussianDensityD3 z| ≤ 4 / 5 := by
    linarith [abs_gaussianDensityD3_lt_two_thirds z]
  unfold predecessorGaussianDerivH2 directSupportCurvM
  change |(n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * gaussianDensityD1 w -
      Real.sqrt (n : ℝ) * gaussianDensityD1 z + R * gaussianDensityD2 z -
      (R ^ 2 - 1) / (2 * Real.sqrt (n : ℝ)) * gaussianDensityD3 z| ≤ _
  -- Use `abs_add_le` / `abs_sub` on the 4 terms cleanly:
  have habs4 :
      |(n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * gaussianDensityD1 w -
          Real.sqrt (n : ℝ) * gaussianDensityD1 z + R * gaussianDensityD2 z -
          (R ^ 2 - 1) / (2 * Real.sqrt (n : ℝ)) * gaussianDensityD3 z| ≤
        |(n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * gaussianDensityD1 w| +
          |Real.sqrt (n : ℝ) * gaussianDensityD1 z| +
          |R * gaussianDensityD2 z| +
          |(R ^ 2 - 1) / (2 * Real.sqrt (n : ℝ)) * gaussianDensityD3 z| := by
    calc
      _ ≤ |(n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * gaussianDensityD1 w -
            Real.sqrt (n : ℝ) * gaussianDensityD1 z + R * gaussianDensityD2 z| +
          |(R ^ 2 - 1) / (2 * Real.sqrt (n : ℝ)) * gaussianDensityD3 z| :=
        abs_sub _ _
      _ ≤ (|(n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * gaussianDensityD1 w -
            Real.sqrt (n : ℝ) * gaussianDensityD1 z| + |R * gaussianDensityD2 z|) +
          |(R ^ 2 - 1) / (2 * Real.sqrt (n : ℝ)) * gaussianDensityD3 z| := by
        gcongr
        exact abs_add_le _ _
      _ ≤ (|(n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * gaussianDensityD1 w| +
            |Real.sqrt (n : ℝ) * gaussianDensityD1 z| + |R * gaussianDensityD2 z|) +
          |(R ^ 2 - 1) / (2 * Real.sqrt (n : ℝ)) * gaussianDensityD3 z| := by
        gcongr
        exact abs_sub _ _
      _ = _ := by ring
  have ht1 :
      |(n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * gaussianDensityD1 w| ≤
        (n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * (1 / 4) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left hd1_w (by positivity)
  have ht2 :
      |Real.sqrt (n : ℝ) * gaussianDensityD1 z| ≤ Real.sqrt (n : ℝ) * (1 / 4) := by
    rw [abs_mul, abs_of_pos hsqrtn_pos]
    exact mul_le_mul_of_nonneg_left hd1_z hsqrtn_pos.le
  have ht3 : |R * gaussianDensityD2 z| ≤ (2 / 5 : ℝ) * R := by
    rw [abs_mul, abs_of_nonneg hR]
    linarith [mul_le_mul_of_nonneg_left hd2_z hR]
  have ht4 :
      |(R ^ 2 - 1) / (2 * Real.sqrt (n : ℝ)) * gaussianDensityD3 z| ≤
        2 * |R ^ 2 - 1| / (5 * Real.sqrt (n : ℝ)) := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.sqrt (n : ℝ))]
    have hm := mul_le_mul_of_nonneg_left hd3_z
      (div_nonneg (abs_nonneg (R ^ 2 - 1)) (by positivity : 0 ≤ 2 * Real.sqrt (n : ℝ)))
    refine hm.trans (le_of_eq ?_)
    field_simp [hsqrtn_pos.ne']
    ring
  have hsum_id :
      (n : ℝ) * Real.sqrt (n : ℝ) / ((n - 1 : ℕ) : ℝ) * (1 / 4) +
          Real.sqrt (n : ℝ) * (1 / 4) =
        Real.sqrt (n : ℝ) / 4 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ) + 1) := by
    field_simp [hnm1R_pos.ne']
  linarith

/-- Classical chord interpolation bound `f(x) ≤ max(f(a), f(b)) + M * (b - a)^2 / 8`
(`Lemma j:cert:bernstein(iii)`). -/
theorem chord_upper_of_abs_deriv2_le {f f₁ f₂ : ℝ → ℝ} {a b M x : ℝ}
    (hab : a ≤ b) (hx : x ∈ Icc a b) (hM_nn : 0 ≤ M)
    (hf : ∀ u ∈ Icc a b, HasDerivAt f (f₁ u) u)
    (hf₁ : ∀ u ∈ Icc a b, HasDerivAt f₁ (f₂ u) u)
    (hM : ∀ u ∈ Icc a b, |f₂ u| ≤ M) :
    f x ≤ max (f a) (f b) + M * (b - a) ^ 2 / 8 := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hxa : x = a := le_antisymm hx.2 hx.1
    subst hxa
    have : M * (x - x) ^ 2 / 8 = 0 := by ring
    rw [max_self, this, add_zero]
  · have hba_pos : 0 < b - a := sub_pos.mpr hlt
    let t : ℝ := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hba_pos.le
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]
      rw [one_sub_div hba_pos.ne']
      have hnum : b - a - (x - a) = b - x := by ring
      rw [hnum]
      exact div_nonneg (sub_nonneg.mpr hx.2) hba_pos.le
    have hrem_a : |f a - f x - (a - x) * f₁ x| ≤ M * (x - a) ^ 2 / 2 := by
      have h := abs_first_order_remainder_right_le hx.1
        (fun u hu => hf u ⟨hu.1, hu.2.trans hx.2⟩)
        (fun u hu => hf₁ u ⟨hu.1, hu.2.trans hx.2⟩)
        (fun u hu => hM u ⟨hu.1, hu.2.trans hx.2⟩)
      have heq : f a - f x - (a - x) * f₁ x = -(f x - f a - (x - a) * f₁ x) := by ring
      rwa [heq, abs_neg]
    have hrem_b : |f b - f x - (b - x) * f₁ x| ≤ M * (b - x) ^ 2 / 2 :=
      abs_first_order_remainder_le hx.2
        (fun u hu => hf u ⟨hx.1.trans hu.1, hu.2⟩)
        (fun u hu => hf₁ u ⟨hx.1.trans hu.1, hu.2⟩)
        (fun u hu => hM u ⟨hx.1.trans hu.1, hu.2⟩)
    have hlow_a : -(M * (x - a) ^ 2 / 2) ≤ f a - f x - (a - x) * f₁ x :=
      (abs_le.mp hrem_a).1
    have hlow_b : -(M * (b - x) ^ 2 / 2) ≤ f b - f x - (b - x) * f₁ x :=
      (abs_le.mp hrem_b).1
    have hcomb1 := mul_le_mul_of_nonneg_left hlow_a ht1
    have hcomb2 := mul_le_mul_of_nonneg_left hlow_b ht0
    have hcancel_deriv :
        (1 - t) * (f a - f x - (a - x) * f₁ x) + t * (f b - f x - (b - x) * f₁ x) =
          (1 - t) * f a + t * f b - f x := by
      dsimp [t]
      field_simp [hba_pos.ne']
      ring
    have hquad_id :
        (1 - t) * (M * (x - a) ^ 2 / 2) + t * (M * (b - x) ^ 2 / 2) =
          M * (b - a) ^ 2 * (t * (1 - t)) / 2 := by
      dsimp [t]
      field_simp [hba_pos.ne']
      ring
    have ht_quarter : t * (1 - t) ≤ 1 / 4 := by
      nlinarith [sq_nonneg (t - 1 / 2)]
    have hquad_le :
        M * (b - a) ^ 2 * (t * (1 - t)) / 2 ≤ M * (b - a) ^ 2 / 8 := by
      have hm := mul_le_mul_of_nonneg_left ht_quarter
        (show 0 ≤ M * (b - a) ^ 2 by positivity)
      linarith
    have hconv_max : (1 - t) * f a + t * f b ≤ max (f a) (f b) := by
      have ha : (1 - t) * f a ≤ (1 - t) * max (f a) (f b) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ht1
      have hb : t * f b ≤ t * max (f a) (f b) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
      linarith
    linarith

/-- Exterior `5σ` tail bound on `|predecessorGaussianTerm n H R|` for `|H| ≥ H_0`
when `H_0 ≥ max(5 √n, R + 5 √(n - 1))` (`main.tex`, line 2796). -/
theorem abs_predecessorGaussianTerm_le_tail {n : ℕ} (hn : 2 ≤ n) {R H0 H : ℝ}
    (hR : 0 ≤ R)
    (hH0_n : 5 * Real.sqrt (n : ℝ) ≤ H0)
    (hH0_nm1 : R + 5 * Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ H0)
    (hH : H0 ≤ |H|) :
    |predecessorGaussianTerm n H R| ≤
      (n : ℝ) * Real.sqrt (n : ℝ) * (3 / 10000000 : ℝ) +
        ((n : ℝ) * R + (1 / 2 : ℝ) * H0 * |R ^ 2 - 1|) *
          gaussianPDFReal 0 1 (H0 / Real.sqrt (n : ℝ)) := by
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  have hnm1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  -- Step 1: `|Φ((H - R)/√(n-1)) - Φ(H/√n)| ≤ Φ(-5) < 3 / 10^7`.
  have hcdf_diff :
      |gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
          gaussianCDF (H / Real.sqrt (n : ℝ))| ≤ (3 / 10000000 : ℝ) := by
    have htail5 := certConstPhiNeg5Tail.2
    rcases le_abs.mp hH with hH_pos | hH_neg
    · -- `H0 ≤ H`
      have hz5 : 5 ≤ H / Real.sqrt (n : ℝ) :=
        (le_div_iff₀ hsqrtn_pos).mpr (by linarith)
      have hw5 : 5 ≤ (H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ) :=
        (le_div_iff₀ hnm1_pos).mpr (by linarith)
      have hphi5 : 1 - gaussianCDF (-5) = gaussianCDF 5 := by
        have h := gaussianCDF_neg 5
        linarith
      have hz_lo : 1 - gaussianCDF (-5) ≤ gaussianCDF (H / Real.sqrt (n : ℝ)) := by
        rw [hphi5]; exact gaussianCDF_mono hz5
      have hw_lo : 1 - gaussianCDF (-5) ≤
          gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
        rw [hphi5]; exact gaussianCDF_mono hw5
      have hz_hi : gaussianCDF (H / Real.sqrt (n : ℝ)) ≤ 1 := by
        have h1 := gaussianCDF_neg (H / Real.sqrt (n : ℝ))
        have h2 := gaussianCDF_nonneg (-(H / Real.sqrt (n : ℝ)))
        linarith
      have hw_hi : gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
        have h1 := gaussianCDF_neg ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ))
        have h2 := gaussianCDF_nonneg (-((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)))
        linarith
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · -- `H ≤ -H0`
      have hH_le : H ≤ -H0 := by linarith
      have hz5 : H / Real.sqrt (n : ℝ) ≤ -5 :=
        (div_le_iff₀ hsqrtn_pos).mpr (by linarith)
      have hw5 : (H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ -5 := by
        rw [div_le_iff₀ hnm1_pos]
        have h5nm1 : 5 * Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ H0 := by linarith
        linarith
      have hz_hi : gaussianCDF (H / Real.sqrt (n : ℝ)) ≤ gaussianCDF (-5) :=
        gaussianCDF_mono hz5
      have hw_hi : gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) ≤ gaussianCDF (-5) :=
        gaussianCDF_mono hw5
      have hz_lo : 0 ≤ gaussianCDF (H / Real.sqrt (n : ℝ)) := gaussianCDF_nonneg _
      have hw_lo : 0 ≤ gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) := gaussianCDF_nonneg _
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
  -- Step 2: monotonicity of `u ↦ φ(u)` on `[0, ∞)` and `u ↦ u φ(u)` on `[1, ∞)`.
  let z0 : ℝ := H0 / Real.sqrt (n : ℝ)
  let za : ℝ := |H| / Real.sqrt (n : ℝ)
  have hz0_ge5 : 5 ≤ z0 := (le_div_iff₀ hsqrtn_pos).mpr hH0_n
  have hz0_le_za : z0 ≤ za := div_le_div_of_nonneg_right hH hsqrtn_pos.le
  have hpdf_abs : gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) = gaussianPDFReal 0 1 za := by
    dsimp [za]
    rcases le_or_gt 0 H with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, neg_div, gaussianPDFReal_std_neg]
  have hpdf_le : gaussianPDFReal 0 1 za ≤ gaussianPDFReal 0 1 z0 := by
    rw [gaussianPDFReal_std_eq za, gaussianPDFReal_std_eq z0]
    apply mul_le_mul_of_nonneg_left _ (gaussianPDFReal_nonneg 0 1 0)
    rw [Real.exp_le_exp]
    have hz0_nn : 0 ≤ z0 := by linarith
    have hsq : z0 ^ 2 ≤ za ^ 2 := by nlinarith
    linarith
  have hmul_pdf_le : |H| * gaussianPDFReal 0 1 za ≤ H0 * gaussianPDFReal 0 1 z0 := by
    -- `u ↦ -gaussianDensityD1 u = u * φ(u)` has derivative `-gaussianDensityD2 u = (1 - u^2) φ(u) ≤ 0` on `[1, ∞)`.
    have hneg_deriv : ∀ u : ℝ,
        HasDerivAt (fun w : ℝ => -gaussianDensityD1 w) (-gaussianDensityD2 u) u :=
      fun u => (hasDerivAt_gaussianDensityD1 u).neg
    have hanti : AntitoneOn (fun u : ℝ => -gaussianDensityD1 u) (Ici 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 1)
      · exact continuous_gaussianDensityD1.neg.continuousOn
      · exact fun u _ => (hneg_deriv u).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ici, mem_Ioi] at hu
        rw [(hneg_deriv u).deriv]
        unfold gaussianDensityD2
        have hu2 : 0 ≤ u ^ 2 - 1 := by nlinarith
        exact neg_nonpos.mpr (mul_nonneg hu2 (gaussianPDFReal_nonneg 0 1 u))
    have h1z0 : (1 : ℝ) ≤ z0 := by linarith
    have hle_z := hanti (mem_Ici.mpr h1z0) (mem_Ici.mpr (h1z0.trans hz0_le_za)) hz0_le_za
    unfold gaussianDensityD1 at hle_z
    simp only [neg_mul, neg_neg] at hle_z
    have hm := mul_le_mul_of_nonneg_left hle_z hsqrtn_pos.le
    have hleft : Real.sqrt (n : ℝ) * (za * gaussianPDFReal 0 1 za) =
        |H| * gaussianPDFReal 0 1 za := by
      dsimp [za]
      field_simp [hsqrtn_pos.ne']
    have hright : Real.sqrt (n : ℝ) * (z0 * gaussianPDFReal 0 1 z0) =
        H0 * gaussianPDFReal 0 1 z0 := by
      dsimp [z0]
      field_simp [hsqrtn_pos.ne']
    rwa [hleft, hright] at hm
  -- Step 3: combine all three terms in `predecessorGaussianTerm n H R`.
  unfold predecessorGaussianTerm
  rw [hpdf_abs]
  have htri :
      |(n : ℝ) * Real.sqrt (n : ℝ) *
            (gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
              gaussianCDF (H / Real.sqrt (n : ℝ))) +
          (n : ℝ) * R * gaussianPDFReal 0 1 za +
          H / 2 * (R ^ 2 - 1) * gaussianPDFReal 0 1 za| ≤
        |(n : ℝ) * Real.sqrt (n : ℝ) *
            (gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
              gaussianCDF (H / Real.sqrt (n : ℝ)))| +
          |(n : ℝ) * R * gaussianPDFReal 0 1 za| +
          |H / 2 * (R ^ 2 - 1) * gaussianPDFReal 0 1 za| := by
    calc
      _ ≤ |(n : ℝ) * Real.sqrt (n : ℝ) *
              (gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
                gaussianCDF (H / Real.sqrt (n : ℝ))) +
            (n : ℝ) * R * gaussianPDFReal 0 1 za| +
          |H / 2 * (R ^ 2 - 1) * gaussianPDFReal 0 1 za| := abs_add_le _ _
      _ ≤ _ := by gcongr; exact abs_add_le _ _
  have hb1 :
      |(n : ℝ) * Real.sqrt (n : ℝ) *
          (gaussianCDF ((H - R) / Real.sqrt ((n - 1 : ℕ) : ℝ)) -
            gaussianCDF (H / Real.sqrt (n : ℝ)))| ≤
        (n : ℝ) * Real.sqrt (n : ℝ) * (3 / 10000000 : ℝ) := by
    rw [abs_mul, abs_of_pos (mul_pos hnR_pos hsqrtn_pos)]
    exact mul_le_mul_of_nonneg_left hcdf_diff (mul_nonneg hnR_pos.le hsqrtn_pos.le)
  have hb2 :
      |(n : ℝ) * R * gaussianPDFReal 0 1 za| ≤ (n : ℝ) * R * gaussianPDFReal 0 1 z0 := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hnR_pos.le hR) (gaussianPDFReal_nonneg 0 1 za))]
    exact mul_le_mul_of_nonneg_left hpdf_le (mul_nonneg hnR_pos.le hR)
  have hb3 :
      |H / 2 * (R ^ 2 - 1) * gaussianPDFReal 0 1 za| ≤
        (1 / 2 : ℝ) * H0 * |R ^ 2 - 1| * gaussianPDFReal 0 1 z0 := by
    have habs_eq :
        |H / 2 * (R ^ 2 - 1) * gaussianPDFReal 0 1 za| =
          (1 / 2 : ℝ) * |R ^ 2 - 1| * (|H| * gaussianPDFReal 0 1 za) := by
      rw [abs_mul, abs_mul, abs_div, show |(2 : ℝ)| = 2 by norm_num,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 za)]
      ring
    rw [habs_eq]
    have hm := mul_le_mul_of_nonneg_left hmul_pdf_le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (abs_nonneg (R ^ 2 - 1)))
    linarith
  dsimp [z0] at hb2 hb3
  linarith

end BerryEsseen
