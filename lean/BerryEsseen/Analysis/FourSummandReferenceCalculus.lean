module

public import BerryEsseen.Probability.FourSummandPhysicalAssembly

/-!
# Whole-Box Reference Calculus, Linear Residual Mesh, and Bernstein Cantelli Bounds (`n = 4`)

This module establishes the whole-rectangle analytic enclosures required to turn finite
grid/mesh checks into rigorous bounds across every point `(w, β)` of a geometry subcell
in `Proposition j:finite:n4numerical` (`main.tex`, lines 2690–2755):

1. **Parametric reference quantities (`n4ParamU`, `n4ParamR`, `n4ParamA`, `n4ParamB`)
   and identification with `StandardizedLaw P` (`n4Param_eq_of_standardized`):**
   Covers both sign orientations `0 ≤ signedSecondMoment P` (`sgn = 1`, `b = β`) and
   `signedSecondMoment P ≤ 0` (`sgn = -1`, `b = -β`) without reflecting `S_4`, preserving
   closed events `{S_4 ≤ H}` at arbitrary atoms.
2. **Box monotonicity and supporting tangent plane of `n4ParamR` (`n4ParamR_ge_tangent`):**
   Uses a 1D segment second-derivative sum-of-squares decomposition powered by `C28`
   (`certFiniteN4RefConvex : 0 < 9 + 9 b^2 + 15 b^4 - b^6`).
3. **1D segment Taylor calculus for `n4ParamCharFun` and whole-box `M_H` bound
   (`n4RefScoreC_sub_target_le_box`):**
   Exploits the sign-reflection symmetry `b ↦ -b` between the negative and positive
   reference atoms to prove exact first and second directional derivatives and bound
   `n4RefScoreC P hP N H - T * n4RefR P` across `[w_lo, w_hi] × [b_lo, b_hi]`.
4. **Whole-domain linear defect residual bound (`n4LinearResponse_le_of_mesh`):**
   Combines `norm_n4HermiteGenocchi_sub_sum_le`, `norm_n4HermiteGenocchi_sub_y_le`,
   `norm_n4HermiteGenocchi_sub_c_le`, and `re_sum_n4LinearResponse_le_priced` (`λ_+ = λ_- = 0`)
   on a uniform `K_y`-subinterval partition of `(0, R_*]`.
5. **Degree-4 Bernstein enclosure of the sign-count Cantelli mixture
   (`bernstein4_cantelli_le`, `rawSumCDF_four_le_bernstein4_cantelli`):**
   Exact polynomial change-of-basis identity bounding `∑_{j=0}^4 C(4, j) p^j (1 - p)^{4-j} T_j`
   across `p ∈ [p_a, p_b]`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Parametric Reference Quantities and `StandardizedLaw` Identification -/

/-- Parametric half-absolute-mean `u(w, b) = √(w (1 - b^2)) / 2`. -/
def n4ParamU (w b : ℝ) : ℝ :=
  Real.sqrt (w * (1 - b ^ 2)) / 2

/-- Parametric reference third moment `r(w, b) = (1 + b^2) / √(w (1 - b^2))`. -/
def n4ParamR (w b : ℝ) : ℝ :=
  (1 + b ^ 2) / Real.sqrt (w * (1 - b ^ 2))

/-- Partial derivative `∂_w r(w, b) = -r(w, b) / (2 w)`. -/
def n4ParamRW (w b : ℝ) : ℝ :=
  -n4ParamR w b / (2 * w)

/-- Partial derivative `∂_b r(w, b) = r(w, b) * b * (3 - b^2) / (1 - b^4)`. -/
def n4ParamRB (w b : ℝ) : ℝ :=
  n4ParamR w b * b * (3 - b ^ 2) / (1 - b ^ 4)

/-- Auxiliary ratio `α(b) = √((1 - b) / (1 + b))`. -/
def n4Alpha (b : ℝ) : ℝ :=
  Real.sqrt ((1 - b) / (1 + b))

/-- Parametric atom scale `a(w, b) = α(b) / √w = √((1 - b) / (w (1 + b)))`. -/
def n4ParamA (w b : ℝ) : ℝ :=
  n4Alpha b / Real.sqrt w

/-- Parametric atom scale `b_ref(w, b) = α(-b) / √w = √((1 + b) / (w (1 - b)))`. -/
def n4ParamB (w b : ℝ) : ℝ :=
  n4Alpha (-b) / Real.sqrt w

theorem n4ParamA_nonneg (w b : ℝ) : 0 ≤ n4ParamA w b := by
  unfold n4ParamA n4Alpha; positivity

theorem n4ParamB_nonneg (w b : ℝ) : 0 ≤ n4ParamB w b := by
  unfold n4ParamB n4Alpha; positivity

theorem n4ParamA_eq_sqrt {w b : ℝ} (_hw : 0 ≤ w) (hb1 : -1 < b) (hb2 : b ≤ 1) :
    n4ParamA w b = Real.sqrt ((1 - b) / (w * (1 + b))) := by
  unfold n4ParamA n4Alpha
  rw [← Real.sqrt_div (div_nonneg (by linarith) (by linarith)) w, div_div]
  congr 1
  ring

theorem n4ParamB_eq_sqrt {w b : ℝ} (_hw : 0 ≤ w) (hb1 : -1 ≤ b) (hb2 : b < 1) :
    n4ParamB w b = Real.sqrt ((1 + b) / (w * (1 - b))) := by
  unfold n4ParamB n4Alpha
  have h1 : 1 - -b = 1 + b := by ring
  have h2 : 1 + -b = 1 - b := by ring
  rw [h1, h2, ← Real.sqrt_div (div_nonneg (by linarith) (by linarith)) w, div_div]
  congr 1
  ring

/-- Identification of `(halfAbsMean P, n4RefR P, n4RefA P, n4RefB P)` with the parametric
functions at `w = n4RefW P` and `b = |signedSecondMoment P|` in both sign branches. -/
theorem n4Param_eq_of_standardized {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let w := n4RefW P
    let β := signedSecondMoment P
    let b := |β|
    halfAbsMean P = n4ParamU w b ∧
      n4RefR P = n4ParamR w b ∧
      (0 ≤ β →
        n4RefA P = n4ParamA w b ∧ n4RefB P = n4ParamB w b ∧
          halfAbsMean P / n4RefA P = w * (1 + b) / 2 ∧
          halfAbsMean P / n4RefB P = w * (1 - b) / 2) ∧
      (β ≤ 0 →
        n4RefA P = n4ParamB w b ∧ n4RefB P = n4ParamA w b ∧
          halfAbsMean P / n4RefA P = w * (1 - b) / 2 ∧
          halfAbsMean P / n4RefB P = w * (1 + b) / 2) := by
  dsimp only
  set w : ℝ := n4RefW P
  set β : ℝ := signedSecondMoment P
  set b : ℝ := |β|
  set u : ℝ := halfAbsMean P
  have hu_pos : 0 < u := hP.halfAbsMean_pos
  have hw_pos : 0 < w := hP.n4RefW_mem_Ioc.1
  have hβ_lt : b < 1 := hP.abs_signedSecondMoment_lt_one
  have hb_nn : 0 ≤ b := abs_nonneg β
  have hb2_eq : b ^ 2 = β ^ 2 := sq_abs β
  have h1mb2 : 0 < 1 - β ^ 2 := by nlinarith [hb2_eq, hb_nn]
  have hw_mul : w * (1 - b ^ 2) = (2 * u) ^ 2 := by
    rw [hb2_eq]
    change 4 * u ^ 2 / (1 - β ^ 2) * (1 - β ^ 2) = (2 * u) ^ 2
    rw [div_mul_cancel₀ _ h1mb2.ne']
    ring
  have hu_eq : u = n4ParamU w b := by
    unfold n4ParamU
    rw [hw_mul, Real.sqrt_sq (by positivity)]
    ring
  have hr_eq : n4RefR P = n4ParamR w b := by
    rw [hP.n4RefR_eq_div_two_mul_halfAbsMean]
    unfold n4ParamR
    rw [hw_mul, Real.sqrt_sq (by positivity), hb2_eq]
  have h4u2 : 4 * u ^ 2 = w * (1 - b) * (1 + b) := by
    calc
      4 * u ^ 2 = (2 * u) ^ 2 := by ring
      _ = w * (1 - b ^ 2) := hw_mul.symm
      _ = w * (1 - b) * (1 + b) := by ring
  have hv_pos : posSecondMoment P = (1 + β) / 2 := posSecondMoment_eq hP
  have hv_neg : negSecondMoment P = (1 - β) / 2 := negSecondMoment_eq hP
  refine ⟨hu_eq, hr_eq, ?_, ?_⟩
  · intro hβ0
    have hb_val : b = β := abs_of_nonneg hβ0
    have h1pb : 0 < 1 + b := by linarith
    have h1mb : 0 < 1 - b := by linarith
    have ha_eq : n4RefA P = n4ParamA w b := by
      unfold n4RefA
      rw [hv_neg, ← hb_val, n4ParamA_eq_sqrt hw_pos.le (by linarith) hβ_lt.le]
      have hsq : ((1 - b) / 2 / u) ^ 2 = (1 - b) / (w * (1 + b)) := by
        calc
          ((1 - b) / 2 / u) ^ 2 = (1 - b) ^ 2 / (4 * u ^ 2) := by ring
          _ = (1 - b) ^ 2 / (w * (1 - b) * (1 + b)) := by rw [h4u2]
          _ = (1 - b) / (w * (1 + b)) := by field_simp [hw_pos.ne', h1mb.ne', h1pb.ne']
      rw [← hsq, Real.sqrt_sq (div_nonneg (by positivity) hu_pos.le)]
    have hb_eq : n4RefB P = n4ParamB w b := by
      unfold n4RefB
      rw [hv_pos, ← hb_val, n4ParamB_eq_sqrt hw_pos.le (by linarith) hβ_lt]
      have hsq : ((1 + b) / 2 / u) ^ 2 = (1 + b) / (w * (1 - b)) := by
        calc
          ((1 + b) / 2 / u) ^ 2 = (1 + b) ^ 2 / (4 * u ^ 2) := by ring
          _ = (1 + b) ^ 2 / (w * (1 - b) * (1 + b)) := by rw [h4u2]
          _ = (1 + b) / (w * (1 - b)) := by field_simp [hw_pos.ne', h1mb.ne', h1pb.ne']
      rw [← hsq, Real.sqrt_sq (div_nonneg (by positivity) hu_pos.le)]
    have hwa : u / n4RefA P = w * (1 + b) / 2 := by
      unfold n4RefA
      rw [hv_neg, ← hb_val]
      field_simp [h1mb.ne']
      linear_combination h4u2
    have hwb : u / n4RefB P = w * (1 - b) / 2 := by
      unfold n4RefB
      rw [hv_pos, ← hb_val]
      field_simp [h1pb.ne']
      linear_combination h4u2
    exact ⟨ha_eq, hb_eq, hwa, hwb⟩
  · intro hβ0
    have hb_val : b = -β := abs_of_nonpos hβ0
    have hβ_eq : β = -b := by linarith
    have h1pb : 0 < 1 + b := by linarith
    have h1mb : 0 < 1 - b := by linarith
    have ha_eq : n4RefA P = n4ParamB w b := by
      unfold n4RefA
      rw [hv_neg, hβ_eq, show 1 - -b = 1 + b by ring,
        n4ParamB_eq_sqrt hw_pos.le (by linarith) hβ_lt]
      have hsq : ((1 + b) / 2 / u) ^ 2 = (1 + b) / (w * (1 - b)) := by
        calc
          ((1 + b) / 2 / u) ^ 2 = (1 + b) ^ 2 / (4 * u ^ 2) := by ring
          _ = (1 + b) ^ 2 / (w * (1 - b) * (1 + b)) := by rw [h4u2]
          _ = (1 + b) / (w * (1 - b)) := by field_simp [hw_pos.ne', h1mb.ne', h1pb.ne']
      rw [← hsq, Real.sqrt_sq (div_nonneg (by positivity) hu_pos.le)]
    have hb_eq : n4RefB P = n4ParamA w b := by
      unfold n4RefB
      rw [hv_pos, hβ_eq, show 1 + -b = 1 - b by ring,
        n4ParamA_eq_sqrt hw_pos.le (by linarith) hβ_lt.le]
      have hsq : ((1 - b) / 2 / u) ^ 2 = (1 - b) / (w * (1 + b)) := by
        calc
          ((1 - b) / 2 / u) ^ 2 = (1 - b) ^ 2 / (4 * u ^ 2) := by ring
          _ = (1 - b) ^ 2 / (w * (1 - b) * (1 + b)) := by rw [h4u2]
          _ = (1 - b) / (w * (1 + b)) := by field_simp [hw_pos.ne', h1mb.ne', h1pb.ne']
      rw [← hsq, Real.sqrt_sq (div_nonneg (by positivity) hu_pos.le)]
    have hwa : u / n4RefA P = w * (1 - b) / 2 := by
      unfold n4RefA
      rw [hv_neg, hβ_eq, show 1 - -b = 1 + b by ring]
      field_simp [h1pb.ne']
      linear_combination h4u2
    have hwb : u / n4RefB P = w * (1 + b) / 2 := by
      unfold n4RefB
      rw [hv_pos, hβ_eq, show 1 + -b = 1 - b by ring]
      field_simp [h1mb.ne']
      linear_combination h4u2
    exact ⟨ha_eq, hb_eq, hwa, hwb⟩

/-! ## 2. Monotonicity on Boxes and Supporting Tangent Plane of `n4ParamR` -/

theorem n4ParamU_bounds_on_box {w_lo w_hi b_lo b_hi w b : ℝ}
    (hw_pos : 0 < w_lo) (hw : w ∈ Icc w_lo w_hi)
    (hb0 : 0 ≤ b_lo) (hb1 : b_hi < 1) (hb : b ∈ Icc b_lo b_hi) :
    n4ParamU w_lo b_hi ≤ n4ParamU w b ∧ n4ParamU w b ≤ n4ParamU w_hi b_lo := by
  unfold n4ParamU
  have hb2_le : b_lo ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [hb0, hb.1]) hb.1
  have hb2_hi : b ^ 2 ≤ b_hi ^ 2 := sq_le_sq' (by linarith [hb0, hb.1, hb.2]) hb.2
  have h1mb_hi : 0 < 1 - b_hi ^ 2 := by nlinarith [hb0, hb.1, hb.2, hb1]
  have h1 : w_lo * (1 - b_hi ^ 2) ≤ w * (1 - b ^ 2) :=
    mul_le_mul hw.1 (by linarith) h1mb_hi.le (by linarith [hw_pos, hw.1])
  have h2 : w * (1 - b ^ 2) ≤ w_hi * (1 - b_lo ^ 2) :=
    mul_le_mul hw.2 (by linarith) (by linarith) (by linarith [hw_pos, hw.1, hw.2])
  exact ⟨div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h1) (by norm_num),
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt h2) (by norm_num)⟩

theorem n4ParamR_bounds_on_box {w_lo w_hi b_lo b_hi w b : ℝ}
    (hw_pos : 0 < w_lo) (hw : w ∈ Icc w_lo w_hi)
    (hb0 : 0 ≤ b_lo) (hb1 : b_hi < 1) (hb : b ∈ Icc b_lo b_hi) :
    n4ParamR w_hi b_lo ≤ n4ParamR w b ∧ n4ParamR w b ≤ n4ParamR w_lo b_hi := by
  obtain ⟨hu_lo, hu_hi⟩ := n4ParamU_bounds_on_box hw_pos hw hb0 hb1 hb
  unfold n4ParamU at hu_lo hu_hi
  unfold n4ParamR
  have hb2_le : b_lo ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [hb0, hb.1]) hb.1
  have hb2_hi : b ^ 2 ≤ b_hi ^ 2 := sq_le_sq' (by linarith [hb0, hb.1, hb.2]) hb.2
  have h1mb_hi : 0 < 1 - b_hi ^ 2 := by nlinarith [hb0, hb.1, hb.2, hb1]
  have hs_lo : 0 < Real.sqrt (w_lo * (1 - b_hi ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos hw_pos h1mb_hi)
  have hs_mid : 0 < Real.sqrt (w * (1 - b ^ 2)) := by linarith
  constructor
  · calc
      (1 + b_lo ^ 2) / Real.sqrt (w_hi * (1 - b_lo ^ 2))
        ≤ (1 + b ^ 2) / Real.sqrt (w_hi * (1 - b_lo ^ 2)) :=
          div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ (1 + b ^ 2) / Real.sqrt (w * (1 - b ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hs_mid (by linarith)
  · calc
      (1 + b ^ 2) / Real.sqrt (w * (1 - b ^ 2))
        ≤ (1 + b_hi ^ 2) / Real.sqrt (w * (1 - b ^ 2)) :=
          div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ ≤ (1 + b_hi ^ 2) / Real.sqrt (w_lo * (1 - b_hi ^ 2)) :=
          div_le_div_of_nonneg_left (by positivity) hs_lo (by linarith)

theorem n4ParamAB_bounds_on_box {w_lo w_hi b_lo b_hi w b : ℝ}
    (hw_pos : 0 < w_lo) (hw : w ∈ Icc w_lo w_hi)
    (hb0 : 0 ≤ b_lo) (hb1 : b_hi < 1) (hb : b ∈ Icc b_lo b_hi) :
    n4ParamA w_hi b_hi ≤ n4ParamA w b ∧ n4ParamA w b ≤ n4ParamA w_lo b_lo ∧
      n4ParamB w_hi b_lo ≤ n4ParamB w b ∧ n4ParamB w b ≤ n4ParamB w_lo b_hi := by
  have hw_mid : 0 < w := lt_of_lt_of_le hw_pos hw.1
  have hw_hi : 0 < w_hi := lt_of_lt_of_le hw_mid hw.2
  have h1pb_lo : 0 < 1 + b_lo := by linarith
  have h1pb_mid : 0 < 1 + b := by linarith [hb0, hb.1]
  have h1pb_hi : 0 < 1 + b_hi := by linarith [hb0, hb.1, hb.2]
  have h1mb_hi : 0 < 1 - b_hi := by linarith
  have h1mb_mid : 0 < 1 - b := by linarith [hb.2, hb1]
  have h1mb_lo : 0 < 1 - b_lo := by linarith [hb.1, hb.2, hb1]
  rw [n4ParamA_eq_sqrt hw_hi.le (by linarith) hb1.le,
    n4ParamA_eq_sqrt hw_mid.le (by linarith) (hb.2.trans hb1.le),
    n4ParamA_eq_sqrt hw_pos.le (by linarith) (hb.1.trans (hb.2.trans hb1.le)),
    n4ParamB_eq_sqrt hw_hi.le (by linarith) (lt_of_le_of_lt (hb.1.trans hb.2) hb1),
    n4ParamB_eq_sqrt hw_mid.le (by linarith) (lt_of_le_of_lt hb.2 hb1),
    n4ParamB_eq_sqrt hw_pos.le (by linarith) hb1]
  refine ⟨Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_, Real.sqrt_le_sqrt ?_⟩
  · calc
      (1 - b_hi) / (w_hi * (1 + b_hi)) ≤ (1 - b) / (w_hi * (1 + b_hi)) :=
        div_le_div_of_nonneg_right (by linarith [hb.2]) (by positivity)
      _ ≤ (1 - b) / (w * (1 + b)) :=
        div_le_div_of_nonneg_left h1mb_mid.le (by positivity)
          (mul_le_mul hw.2 (by linarith [hb.2]) h1pb_mid.le hw_hi.le)
  · calc
      (1 - b) / (w * (1 + b)) ≤ (1 - b_lo) / (w * (1 + b)) :=
        div_le_div_of_nonneg_right (by linarith [hb.1]) (by positivity)
      _ ≤ (1 - b_lo) / (w_lo * (1 + b_lo)) :=
        div_le_div_of_nonneg_left h1mb_lo.le (by positivity)
          (mul_le_mul hw.1 (by linarith [hb.1]) h1pb_lo.le hw_mid.le)
  · calc
      (1 + b_lo) / (w_hi * (1 - b_lo)) ≤ (1 + b) / (w_hi * (1 - b_lo)) :=
        div_le_div_of_nonneg_right (by linarith [hb.1]) (by positivity)
      _ ≤ (1 + b) / (w * (1 - b)) :=
        div_le_div_of_nonneg_left h1pb_mid.le (by positivity)
          (mul_le_mul hw.2 (by linarith [hb.1]) h1mb_mid.le hw_hi.le)
  · calc
      (1 + b) / (w * (1 - b)) ≤ (1 + b_hi) / (w * (1 - b)) :=
        div_le_div_of_nonneg_right (by linarith [hb.2]) (by positivity)
      _ ≤ (1 + b_hi) / (w_lo * (1 - b_hi)) :=
        div_le_div_of_nonneg_left h1pb_hi.le (by positivity)
          (mul_le_mul hw.1 (by linarith [hb.2]) h1mb_hi.le hw_mid.le)

private theorem hasDerivAt_inv_sqrt {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hpos : 0 < f x) :
    HasDerivAt (fun t => 1 / Real.sqrt (f t)) (-f' / (2 * f x * Real.sqrt (f x))) x := by
  have hs : HasDerivAt (fun t => Real.sqrt (f t)) (f' / (2 * Real.sqrt (f x))) x :=
    hf.sqrt hpos.ne'
  have hs_pos : 0 < Real.sqrt (f x) := Real.sqrt_pos.mpr hpos
  refine (hs.inv hs_pos.ne').congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [one_div])
    |>.congr_deriv ?_
  have hsq : Real.sqrt (f x) ^ 2 = f x := Real.sq_sqrt hpos.le
  rw [hsq]
  field_simp [hs_pos.ne', hpos.ne']

private theorem n4ParamR_seg_deriv1 {w₀ b₀ u v t : ℝ}
    (hw : 0 < w₀ + t * u) (hb : |b₀ + t * v| < 1) :
    let wt := w₀ + t * u
    let bt := b₀ + t * v
    HasDerivAt (fun s => n4ParamR (w₀ + s * u) (b₀ + s * v))
      (n4ParamRW wt bt * u + n4ParamRB wt bt * v) t := by
  dsimp only
  set wt : ℝ := w₀ + t * u
  set bt : ℝ := b₀ + t * v
  have h1mb2 : 0 < 1 - bt ^ 2 := by
    have := abs_lt.mp hb
    nlinarith
  have hprod_pos : 0 < wt * (1 - bt ^ 2) := mul_pos hw h1mb2
  have hdw : HasDerivAt (fun s => w₀ + s * u) u t := by
    simpa using ((hasDerivAt_id t).mul_const u).const_add w₀
  have hdb : HasDerivAt (fun s => b₀ + s * v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add b₀
  have hd_num : HasDerivAt (fun s => 1 + (b₀ + s * v) ^ 2) (2 * bt * v) t := by
    have hsq := (hdb.pow 2).const_add (1 : ℝ)
    simpa [bt, pow_one, mul_assoc, mul_comm, mul_left_comm] using hsq
  have hd_1mb2 : HasDerivAt (fun s => 1 - (b₀ + s * v) ^ 2) (-2 * bt * v) t := by
    convert (hdb.pow 2).const_sub (1 : ℝ) using 1
    dsimp [bt]; ring
  have hd_prod : HasDerivAt (fun s => (w₀ + s * u) * (1 - (b₀ + s * v) ^ 2))
      (u * (1 - bt ^ 2) - 2 * wt * bt * v) t := by
    convert hdw.mul hd_1mb2 using 1
    dsimp [wt, bt]; ring
  have hd_isqrt := hasDerivAt_inv_sqrt hd_prod hprod_pos
  have hd_tot : HasDerivAt
      (fun s => (1 + (b₀ + s * v) ^ 2) * (1 / Real.sqrt ((w₀ + s * u) * (1 - (b₀ + s * v) ^ 2))))
      (2 * bt * v * (1 / Real.sqrt (wt * (1 - bt ^ 2))) +
        (1 + bt ^ 2) * (-(u * (1 - bt ^ 2) - 2 * wt * bt * v) /
          (2 * (wt * (1 - bt ^ 2)) * Real.sqrt (wt * (1 - bt ^ 2))))) t :=
    hd_num.mul hd_isqrt
  have hfn : (fun s => n4ParamR (w₀ + s * u) (b₀ + s * v)) =
      fun s => (1 + (b₀ + s * v) ^ 2) *
        (1 / Real.sqrt ((w₀ + s * u) * (1 - (b₀ + s * v) ^ 2))) := by
    funext s; unfold n4ParamR; ring
  rw [hfn]
  refine hd_tot.congr_deriv ?_
  unfold n4ParamRW n4ParamRB n4ParamR
  have hs_ne : Real.sqrt (wt * (1 - bt ^ 2)) ≠ 0 := (Real.sqrt_pos.mpr hprod_pos).ne'
  have h1pb2_ne : 1 + bt ^ 2 ≠ 0 := by positivity
  have h1mb4 : 1 - bt ^ 4 = (1 - bt ^ 2) * (1 + bt ^ 2) := by ring
  have h1mb4_ne : 1 - bt ^ 4 ≠ 0 := by rw [h1mb4]; exact mul_ne_zero h1mb2.ne' h1pb2_ne
  field_simp [hw.ne', h1mb2.ne', hs_ne, h1mb4_ne]
  ring

private theorem n4ParamR_hessian_alg (r w b u v : ℝ)
    (hw : w ≠ 0) (h1m : 1 - b ^ 2 ≠ 0) (h1p : 1 + b ^ 2 ≠ 0) :
    ((-( -r / (2 * w) * u + r * b * (3 - b ^ 2) / (1 - b ^ 4) * v) * (2 * w) -
          -r * (2 * u)) / (2 * w) ^ 2 * u +
        ((-r / (2 * w) * u + r * b * (3 - b ^ 2) / (1 - b ^ 4) * v) *
            (b * (3 - b ^ 2) / (1 - b ^ 4)) +
          r * (((3 - 3 * b ^ 2) * (1 - b ^ 4) + 4 * b ^ 4 * (3 - b ^ 2)) * v /
            (1 - b ^ 4) ^ 2)) * v) =
      r * (3 / (4 * w ^ 2) * (u - 2 * w * b * (3 - b ^ 2) / (3 * (1 - b ^ 4)) * v) ^ 2 +
        (9 + 9 * b ^ 2 + 15 * b ^ 4 - b ^ 6) /
          (3 * (1 - b ^ 2) ^ 2 * (1 + b ^ 2) ^ 2) * v ^ 2) := by
  have h1mb4 : 1 - b ^ 4 = (1 - b ^ 2) * (1 + b ^ 2) := by ring
  rw [h1mb4]
  field_simp [hw, h1m, h1p]
  ring

private def n4ParamRSegD2 (w₀ b₀ u v t : ℝ) : ℝ :=
  let wt := w₀ + t * u
  let bt := b₀ + t * v
  n4ParamR wt bt *
    (3 / (4 * wt ^ 2) * (u - 2 * wt * bt * (3 - bt ^ 2) / (3 * (1 - bt ^ 4)) * v) ^ 2 +
      (9 + 9 * bt ^ 2 + 15 * bt ^ 4 - bt ^ 6) /
        (3 * (1 - bt ^ 2) ^ 2 * (1 + bt ^ 2) ^ 2) * v ^ 2)

private theorem n4ParamR_seg_deriv2_nonneg {w₀ b₀ u v t : ℝ}
    (hw : 0 < w₀ + t * u) (hb : |b₀ + t * v| < 1) :
    0 ≤ n4ParamRSegD2 w₀ b₀ u v t ∧
      HasDerivAt (fun s =>
        n4ParamRW (w₀ + s * u) (b₀ + s * v) * u +
          n4ParamRB (w₀ + s * u) (b₀ + s * v) * v) (n4ParamRSegD2 w₀ b₀ u v t) t := by
  set wt : ℝ := w₀ + t * u
  set bt : ℝ := b₀ + t * v
  have h1mb2 : 0 < 1 - bt ^ 2 := by
    have := abs_lt.mp hb
    nlinarith
  have h1pb2 : 0 < 1 + bt ^ 2 := by positivity
  have h1mb4 : 1 - bt ^ 4 = (1 - bt ^ 2) * (1 + bt ^ 2) := by ring
  have h1mb4_pos : 0 < 1 - bt ^ 4 := by rw [h1mb4]; positivity
  have hdr := n4ParamR_seg_deriv1 (u := u) (v := v) hw hb
  dsimp only at hdr
  have hdw : HasDerivAt (fun s => w₀ + s * u) u t := by
    simpa using ((hasDerivAt_id t).mul_const u).const_add w₀
  have hdb : HasDerivAt (fun s => b₀ + s * v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add b₀
  -- Derivative of `n4ParamRW * u = -n4ParamR * u / (2 * w)`:
  have hd_2w : HasDerivAt (fun s => 2 * (w₀ + s * u)) (2 * u) t :=
    (hdw.const_mul 2)
  have hd_rw : HasDerivAt (fun s => n4ParamRW (w₀ + s * u) (b₀ + s * v) * u)
      ((-(n4ParamRW wt bt * u + n4ParamRB wt bt * v) * (2 * wt) -
          (-n4ParamR wt bt) * (2 * u)) / (2 * wt) ^ 2 * u) t := by
    have hfn : (fun s => n4ParamRW (w₀ + s * u) (b₀ + s * v) * u) =
        fun s => (-n4ParamR (w₀ + s * u) (b₀ + s * v) / (2 * (w₀ + s * u))) * u := by
      funext s; unfold n4ParamRW; rfl
    rw [hfn]
    exact ((hdr.neg.div hd_2w (by positivity)).mul_const u)
  -- Derivative of `q(b) = b * (3 - b^2) / (1 - b^4)`:
  have hd_qnum : HasDerivAt (fun s => (b₀ + s * v) * (3 - (b₀ + s * v) ^ 2))
      ((3 - 3 * bt ^ 2) * v) t := by
    have hp1 := hdb
    have hp2 := (hdb.pow 2).const_sub (3 : ℝ)
    convert hp1.mul hp2 using 1
    dsimp [bt]; ring
  have hd_qden : HasDerivAt (fun s => 1 - (b₀ + s * v) ^ 4) (-4 * bt ^ 3 * v) t := by
    convert (hdb.pow 4).const_sub (1 : ℝ) using 1
    dsimp [bt]; ring
  have hd_q : HasDerivAt (fun s => (b₀ + s * v) * (3 - (b₀ + s * v) ^ 2) / (1 - (b₀ + s * v) ^ 4))
      (((3 - 3 * bt ^ 2) * (1 - bt ^ 4) + 4 * bt ^ 4 * (3 - bt ^ 2)) * v / (1 - bt ^ 4) ^ 2) t := by
    convert hd_qnum.div hd_qden h1mb4_pos.ne' using 1
    dsimp [bt]; ring
  have hd_rb : HasDerivAt (fun s => n4ParamRB (w₀ + s * u) (b₀ + s * v) * v)
      (((n4ParamRW wt bt * u + n4ParamRB wt bt * v) * (bt * (3 - bt ^ 2) / (1 - bt ^ 4)) +
          n4ParamR wt bt *
            (((3 - 3 * bt ^ 2) * (1 - bt ^ 4) + 4 * bt ^ 4 * (3 - bt ^ 2)) * v /
              (1 - bt ^ 4) ^ 2)) * v) t := by
    have hfn : (fun s => n4ParamRB (w₀ + s * u) (b₀ + s * v) * v) =
        fun s => (n4ParamR (w₀ + s * u) (b₀ + s * v) *
          ((b₀ + s * v) * (3 - (b₀ + s * v) ^ 2) / (1 - (b₀ + s * v) ^ 4))) * v := by
      funext s; unfold n4ParamRB; ring
    rw [hfn]
    exact (hdr.mul hd_q).mul_const v
  have hr_pos : 0 < n4ParamR wt bt := by
    unfold n4ParamR
    exact div_pos h1pb2 (Real.sqrt_pos.mpr (mul_pos hw h1mb2))
  have hc28 : 0 < 9 + 9 * bt ^ 2 + 15 * bt ^ 4 - bt ^ 6 :=
    certFiniteN4RefConvex ⟨(abs_lt.mp hb).1.le, (abs_lt.mp hb).2.le⟩
  have hid :
      ((-(n4ParamRW wt bt * u + n4ParamRB wt bt * v) * (2 * wt) -
            (-n4ParamR wt bt) * (2 * u)) / (2 * wt) ^ 2 * u +
          ((n4ParamRW wt bt * u + n4ParamRB wt bt * v) *
              (bt * (3 - bt ^ 2) / (1 - bt ^ 4)) +
            n4ParamR wt bt *
              (((3 - 3 * bt ^ 2) * (1 - bt ^ 4) + 4 * bt ^ 4 * (3 - bt ^ 2)) * v /
                (1 - bt ^ 4) ^ 2)) * v) =
        n4ParamRSegD2 w₀ b₀ u v t := by
    unfold n4ParamRSegD2 n4ParamRW n4ParamRB
    exact n4ParamR_hessian_alg (n4ParamR wt bt) wt bt u v hw.ne' h1mb2.ne' h1pb2.ne'
  refine ⟨?_, (hd_rw.fun_add hd_rb).congr_deriv hid⟩
  unfold n4ParamRSegD2
  dsimp only [wt, bt]
  exact mul_nonneg hr_pos.le (add_nonneg (by positivity)
    (mul_nonneg (div_nonneg hc28.le (by positivity)) (sq_nonneg v)))

/-- **Supporting tangent plane to convex `n4ParamR` (`main.tex`, line 2695, `C28`):**
for all `(w₀, b₀), (w, b) ∈ (0, ∞) × (-1, 1)`,
`n4ParamR w₀ b₀ + n4ParamRW w₀ b₀ * (w - w₀) + n4ParamRB w₀ b₀ * (b - b₀) ≤ n4ParamR w b`. -/
theorem n4ParamR_ge_tangent {w₀ b₀ w b : ℝ}
    (hw₀ : 0 < w₀) (hb₀ : |b₀| < 1) (hw : 0 < w) (hb : |b| < 1) :
    n4ParamR w₀ b₀ + n4ParamRW w₀ b₀ * (w - w₀) + n4ParamRB w₀ b₀ * (b - b₀) ≤
      n4ParamR w b := by
  let u := w - w₀
  let v := b - b₀
  let φ : ℝ → ℝ := fun t => n4ParamR (w₀ + t * u) (b₀ + t * v)
  let φ' : ℝ → ℝ := fun t =>
    n4ParamRW (w₀ + t * u) (b₀ + t * v) * u + n4ParamRB (w₀ + t * u) (b₀ + t * v) * v
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w₀ + t * u ∧ |b₀ + t * v| < 1 := by
    rintro t ⟨ht0, ht1⟩
    have hwt : w₀ + t * u = (1 - t) * w₀ + t * w := by dsimp [u]; ring
    have hbt : b₀ + t * v = (1 - t) * b₀ + t * b := by dsimp [v]; ring
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    refine ⟨?_, ?_⟩
    · rw [hwt]
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · linarith
      · linarith [mul_nonneg h1mt hw₀.le, mul_pos ht_pos hw]
    · rw [hbt]
      have hb0_lu := abs_lt.mp hb₀
      have hb_lu := abs_lt.mp hb
      rw [abs_lt]
      rcases eq_or_lt_of_le ht0 with rfl | ht_pos
      · simp [hb0_lu.1, hb0_lu.2]
      · constructor <;> nlinarith
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ' t) t :=
    fun t ht => n4ParamR_seg_deriv1 (hseg t ht).1 (hseg t ht).2
  have hmono : MonotoneOn φ' (Icc (0 : ℝ) 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := n4ParamRSegD2 w₀ b₀ u v) (convex_Icc 0 1)
    · exact fun t ht =>
        (n4ParamR_seg_deriv2_nonneg (hseg t ht).1 (hseg t ht).2).2.continuousAt.continuousWithinAt
    · exact fun t ht =>
        (n4ParamR_seg_deriv2_nonneg
          (hseg t (interior_subset ht)).1 (hseg t (interior_subset ht)).2).2.hasDerivWithinAt
    · exact fun t ht =>
        (n4ParamR_seg_deriv2_nonneg
          (hseg t (interior_subset ht)).1 (hseg t (interior_subset ht)).2).1
  obtain ⟨c, hc_ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' zero_lt_one
    (fun t ht => (hd1 t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd1 t (Ioo_subset_Icc_self ht))
  have h0_le_c : φ' 0 ≤ φ' c :=
    hmono (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hc_ioo) hc_ioo.1.le
  have hφ0 : φ 0 = n4ParamR w₀ b₀ := by dsimp [φ]; simp
  have hφ1 : φ 1 = n4ParamR w b := by dsimp [φ, u, v]; ring_nf
  have hφ'0 : φ' 0 = n4ParamRW w₀ b₀ * (w - w₀) + n4ParamRB w₀ b₀ * (b - b₀) := by
    dsimp [φ', u, v]; simp
  rw [sub_zero, div_one, hφ1, hφ0] at hc_eq
  linarith

/-! ## 3. Parametric Reference Characteristic Function and Whole-Box `M_H` Bound -/

/-- Single-atom building block `h(w, b, θ) = (w (1 + b) / 2) exp(i θ α(b) / √w)`. -/
private def n4AtomTerm (w b θ : ℝ) : ℂ :=
  ((w * (1 + b) / 2 : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((θ * n4Alpha b / Real.sqrt w : ℝ) : ℂ))

/-- Parametric 3-point reference characteristic function (`sgn = 1` for `β ≥ 0`,
`sgn = -1` for `β ≤ 0`). -/
def n4ParamCharFun (sgn w b q : ℝ) : ℂ :=
  ((1 - w : ℝ) : ℂ) +
    ((w * (1 + b) / 2 : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ)) +
    ((w * (1 - b) / 2 : ℝ) : ℂ) *
      Complex.exp (Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ))

private theorem n4ParamCharFun_eq_atoms (sgn w b q : ℝ) :
    n4ParamCharFun sgn w b q =
      ((1 - w : ℝ) : ℂ) + n4AtomTerm w b (-sgn * q) + n4AtomTerm w (-b) (sgn * q) := by
  unfold n4ParamCharFun n4AtomTerm n4ParamA n4ParamB
  have h1 : Complex.I * ((-sgn * q * n4Alpha b / Real.sqrt w : ℝ) : ℂ) =
      -Complex.I * (sgn : ℂ) * (q : ℂ) * ((n4Alpha b / Real.sqrt w : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : Complex.I * ((sgn * q * n4Alpha (-b) / Real.sqrt w : ℝ) : ℂ) =
      Complex.I * (sgn : ℂ) * (q : ℂ) * ((n4Alpha (-b) / Real.sqrt w : ℝ) : ℂ) := by
    push_cast; ring
  have h3 : ((w * (1 + -b) / 2 : ℝ) : ℂ) = ((w * (1 - b) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, h3]

/-- Identification of `marginalCharFun (n4ReferenceLaw P hP) q` with `n4ParamCharFun`. -/
theorem n4ParamCharFun_eq_marginalCharFun {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (q : ℝ) :
    let w := n4RefW P
    let β := signedSecondMoment P
    let b := |β|
    (0 ≤ β → marginalCharFun (n4ReferenceLaw P hP) q = n4ParamCharFun 1 w b q) ∧
      (β ≤ 0 → marginalCharFun (n4ReferenceLaw P hP) q = n4ParamCharFun (-1) w b q) := by
  dsimp only
  obtain ⟨_, _, hpos, hneg⟩ := n4Param_eq_of_standardized hP
  refine ⟨fun hβ => ?_, fun hβ => ?_⟩
  · obtain ⟨ha, hb, hwa, hwb⟩ := hpos hβ
    rw [marginalCharFun_n4ReferenceLaw hP q, hwa, hwb, ha, hb]
    unfold n4ParamCharFun
    simp only [Complex.ofReal_one, mul_one]
    push_cast
    ring
  · obtain ⟨ha, hb, hwa, hwb⟩ := hneg hβ
    rw [marginalCharFun_n4ReferenceLaw hP q, hwa, hwb, ha, hb]
    unfold n4ParamCharFun
    simp only [Complex.ofReal_neg, Complex.ofReal_one, mul_neg, mul_one, neg_mul, neg_neg]
    push_cast
    ring

theorem norm_n4ParamCharFun_le_one (sgn : ℝ) {w b : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hb : |b| ≤ 1) (q : ℝ) :
    ‖n4ParamCharFun sgn w b q‖ ≤ 1 := by
  unfold n4ParamCharFun
  have hb_lu := abs_le.mp hb
  have hc1 : 0 ≤ 1 - w := sub_nonneg.mpr hw1
  have hc2 : 0 ≤ w * (1 + b) / 2 := by nlinarith
  have hc3 : 0 ≤ w * (1 - b) / 2 := by nlinarith
  have he1 : ‖Complex.exp (-Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ))‖ = 1 := by
    have : -Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ) =
        ((-sgn * q * n4ParamA w b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have he2 : ‖Complex.exp (Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ))‖ = 1 := by
    have : Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ) =
        ((sgn * q * n4ParamB w b : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  calc
    ‖((1 - w : ℝ) : ℂ) +
        ((w * (1 + b) / 2 : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ)) +
        ((w * (1 - b) / 2 : ℝ) : ℂ) *
          Complex.exp (Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ))‖
      ≤ ‖((1 - w : ℝ) : ℂ)‖ +
          ‖((w * (1 + b) / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ))‖ +
          ‖((w * (1 - b) / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ))‖ := by
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ = (1 - w) + w * (1 + b) / 2 + w * (1 - b) / 2 := by
        rw [norm_mul, norm_mul, he1, he2, mul_one, mul_one,
          Complex.norm_real, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hc1, abs_of_nonneg hc2, abs_of_nonneg hc3]
    _ = 1 := by ring

/-- Exact `w`-partial derivative `∂_w n4ParamCharFun sgn w b q`. -/
def n4ParamCharFunW (sgn w b q : ℝ) : ℂ :=
  let z1 : ℂ := -Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ)
  let z2 : ℂ := Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ)
  (-1 : ℂ) +
    (((1 + b) / 2 : ℝ) : ℂ) * Complex.exp z1 * (1 - z1 / 2) +
    (((1 - b) / 2 : ℝ) : ℂ) * Complex.exp z2 * (1 - z2 / 2)

/-- Exact `b`-partial derivative `∂_b n4ParamCharFun sgn w b q`. -/
def n4ParamCharFunB (sgn w b q : ℝ) : ℂ :=
  let z1 : ℂ := -Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ)
  let z2 : ℂ := Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ)
  ((w / 2 : ℝ) : ℂ) * Complex.exp z1 * (1 - z1 / ((1 - b : ℝ) : ℂ)) +
    ((w / 2 : ℝ) : ℂ) * Complex.exp z2 * (-1 + z2 / ((1 + b : ℝ) : ℂ))

/-- Whole-box upper bound `D_w` on `‖∂_w n4ParamCharFun‖`. -/
def n4BoxDw (b_lo b_hi a_u b_u q : ℝ) : ℝ :=
  let z1 := q * a_u
  let z2 := q * b_u
  min ((3 / 4) * (1 + b_hi) * z1 + (3 / 4) * (1 - b_lo) * z2)
    (1 + ((1 + b_hi) / 2) * Real.sqrt (1 + z1 ^ 2 / 4) +
      ((1 - b_lo) / 2) * Real.sqrt (1 + z2 ^ 2 / 4))

/-- Whole-box upper bound `D_b` on `‖∂_b n4ParamCharFun‖`. -/
def n4BoxDb (w_hi b_lo b_hi a_u b_u q : ℝ) : ℝ :=
  let z1 := q * a_u
  let z2 := q * b_u
  min ((w_hi / 2) * (z1 + z2 + z1 / (1 - b_hi) + z2 / (1 + b_lo)))
    ((w_hi / 2) * (Real.sqrt (1 + (z1 / (1 - b_hi)) ^ 2) +
      Real.sqrt (1 + (z2 / (1 + b_lo)) ^ 2)))

/-- Whole-box upper bound `D_{ww}` on `‖∂_{ww} n4ParamCharFun‖`. -/
def n4BoxDww (w_lo b_lo b_hi a_u b_u q : ℝ) : ℝ :=
  let z1 := q * a_u
  let z2 := q * b_u
  (((1 + b_hi) / 2) * z1 * Real.sqrt (1 + z1 ^ 2) +
    ((1 - b_lo) / 2) * z2 * Real.sqrt (1 + z2 ^ 2)) / (4 * w_lo)

/-- Whole-box upper bound `D_{wb}` on `‖∂_{wb} n4ParamCharFun‖`. -/
def n4BoxDwb (b_lo b_hi a_u b_u q : ℝ) : ℝ :=
  let z1 := q * a_u
  let z2 := q * b_u
  (1 / 4) * (Real.sqrt (4 + z1 ^ 2) + z1 * Real.sqrt (1 + z1 ^ 2) / (1 - b_hi) +
    Real.sqrt (4 + z2 ^ 2) + z2 * Real.sqrt (1 + z2 ^ 2) / (1 + b_lo))

/-- Whole-box upper bound `D_{bb}` on `‖∂_{bb} n4ParamCharFun‖`. -/
def n4BoxDbb (w_hi b_lo b_hi a_u b_u q : ℝ) : ℝ :=
  let z1 := q * a_u
  let z2 := q * b_u
  (w_hi / 2) *
    (z1 * Real.sqrt (1 + z1 ^ 2) / ((1 + b_lo) * (1 - b_hi) ^ 2) +
      z2 * Real.sqrt (1 + z2 ^ 2) / ((1 - b_hi) * (1 + b_lo) ^ 2))

private theorem norm_add_mul_I (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  have hsq : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private theorem hasDerivAt_n4Alpha {b : ℝ} (hb : |b| < 1) :
    HasDerivAt n4Alpha (-n4Alpha b / (1 - b ^ 2)) b := by
  unfold n4Alpha
  have hb_lu := abs_lt.mp hb
  have h1mb : 0 < 1 - b := by linarith
  have h1pb : 0 < 1 + b := by linarith
  have hquot_pos : 0 < (1 - b) / (1 + b) := div_pos h1mb h1pb
  have hd_num : HasDerivAt (fun x => 1 - x) (-1) b := (hasDerivAt_id b).const_sub 1
  have hd_den : HasDerivAt (fun x => 1 + x) 1 b := (hasDerivAt_id b).const_add 1
  have hd_q : HasDerivAt (fun x => (1 - x) / (1 + x)) (-2 / (1 + b) ^ 2) b := by
    convert hd_num.div hd_den h1pb.ne' using 1
    ring
  refine (hd_q.sqrt hquot_pos.ne').congr_deriv ?_
  have hs_pos : 0 < Real.sqrt ((1 - b) / (1 + b)) := Real.sqrt_pos.mpr hquot_pos
  have hsq : Real.sqrt ((1 - b) / (1 + b)) * Real.sqrt ((1 - b) / (1 + b)) =
      (1 - b) / (1 + b) := Real.mul_self_sqrt hquot_pos.le
  have h1mb2_pos : 0 < 1 - b ^ 2 := by nlinarith
  rw [div_eq_div_iff (by positivity) h1mb2_pos.ne']
  calc
    -2 / (1 + b) ^ 2 * (1 - b ^ 2)
      = -2 / (1 + b) ^ 2 * ((1 - b) * (1 + b)) := by ring
    _ = -2 * ((1 - b) / (1 + b)) := by field_simp [h1pb.ne']
    _ = -2 * (Real.sqrt ((1 - b) / (1 + b)) * Real.sqrt ((1 - b) / (1 + b))) := by rw [hsq]
    _ = -Real.sqrt ((1 - b) / (1 + b)) * (2 * Real.sqrt ((1 - b) / (1 + b))) := by ring

private def atomD1 (w b θ u v : ℝ) : ℂ :=
  let φ := θ * n4Alpha b / Real.sqrt w
  let z : ℂ := Complex.I * (φ : ℂ)
  Complex.exp z *
    ((((1 + b) / 2 : ℝ) : ℂ) * (1 - z / 2) * (u : ℂ) +
      ((w / 2 : ℝ) : ℂ) * (1 - z / ((1 - b : ℝ) : ℂ)) * (v : ℂ))

private def atomD2 (w b θ u v : ℝ) : ℂ :=
  let φ := θ * n4Alpha b / Real.sqrt w
  let z : ℂ := Complex.I * (φ : ℂ)
  Complex.exp z *
    ((-(((1 + b) / (8 * w) : ℝ) : ℂ) * z * (1 - z)) * (u : ℂ) ^ 2 +
      ((1 / 2 : ℝ) : ℂ) * ((2 - z + z * (z - 1) / ((1 - b : ℝ) : ℂ))) * (u : ℂ) * (v : ℂ) +
      ((w / (2 * (1 + b) * (1 - b) ^ 2) : ℝ) : ℂ) * z * (z - 1) * (v : ℂ) ^ 2)

private theorem hasDerivAt_n4AtomTerm_twice {w₀ b₀ u v θ t : ℝ}
    (hw : 0 < w₀ + t * u) (hb : |b₀ + t * v| < 1) :
    let wt := w₀ + t * u
    let bt := b₀ + t * v
    HasDerivAt (fun s => n4AtomTerm (w₀ + s * u) (b₀ + s * v) θ) (atomD1 wt bt θ u v) t ∧
      HasDerivAt (fun s => atomD1 (w₀ + s * u) (b₀ + s * v) θ u v) (atomD2 wt bt θ u v) t := by
  dsimp only
  set wt : ℝ := w₀ + t * u
  set bt : ℝ := b₀ + t * v
  have hb_lu := abs_lt.mp hb
  have h1mb : 0 < 1 - bt := by linarith
  have h1pb : 0 < 1 + bt := by linarith
  have h1mb2 : 0 < 1 - bt ^ 2 := by nlinarith
  have hdw : HasDerivAt (fun s => w₀ + s * u) u t := by
    simpa using ((hasDerivAt_id t).mul_const u).const_add w₀
  have hdb : HasDerivAt (fun s => b₀ + s * v) v t := by
    simpa using ((hasDerivAt_id t).mul_const v).const_add b₀
  let φ_fn : ℝ → ℝ := fun s => θ * n4Alpha (b₀ + s * v) / Real.sqrt (w₀ + s * u)
  set φt : ℝ := φ_fn t
  have hd_alpha : HasDerivAt (fun s => n4Alpha (b₀ + s * v))
      (-n4Alpha bt / (1 - bt ^ 2) * v) t := by
    simpa [Function.comp_def, bt] using HasDerivAt.comp t (hasDerivAt_n4Alpha hb) hdb
  have hd_isqrt := hasDerivAt_inv_sqrt hdw hw
  have hd_φ : HasDerivAt φ_fn (-φt * (u / (2 * wt) + v / (1 - bt ^ 2))) t := by
    have hfn : φ_fn = fun s => (θ * n4Alpha (b₀ + s * v)) * (1 / Real.sqrt (w₀ + s * u)) := by
      funext s; dsimp [φ_fn]; ring
    rw [hfn]
    refine ((hd_alpha.const_mul θ).mul hd_isqrt).congr_deriv ?_
    dsimp [φt, φ_fn, wt, bt]
    have hs_ne : Real.sqrt wt ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
    field_simp [hw.ne', hs_ne, h1mb2.ne']
    ring
  let z_fn : ℝ → ℂ := fun s => Complex.I * (φ_fn s : ℂ)
  set zt : ℂ := z_fn t
  set φ't : ℝ := -φt * (u / (2 * wt) + v / (1 - bt ^ 2))
  have hd_z : HasDerivAt z_fn (-zt * (((u / (2 * wt) + v / (1 - bt ^ 2) : ℝ)) : ℂ)) t := by
    have hc : HasDerivAt (fun s => (φ_fn s : ℂ)) (φ't : ℂ) t := hd_φ.ofReal_comp
    refine (hc.const_mul Complex.I).congr_deriv ?_
    dsimp [zt, z_fn, φ't]
    push_cast
    ring
  have hd_exp : HasDerivAt (fun s => Complex.exp (z_fn s))
      (Complex.exp zt * (-zt * (((u / (2 * wt) + v / (1 - bt ^ 2) : ℝ)) : ℂ))) t := by
    simpa [Function.comp_def, mul_comm] using HasDerivAt.cexp hd_z
  have hd_wt_c : HasDerivAt (fun s => ((w₀ + s * u : ℝ) : ℂ)) (u : ℂ) t := hdw.ofReal_comp
  have hd_bt_c : HasDerivAt (fun s => ((b₀ + s * v : ℝ) : ℂ)) (v : ℂ) t := hdb.ofReal_comp
  have hd_pref : HasDerivAt
      (fun s => (((w₀ + s * u) * (1 + (b₀ + s * v)) / 2 : ℝ) : ℂ))
      ((((1 + bt) / 2 * u + wt / 2 * v : ℝ)) : ℂ) t := by
    have hr : HasDerivAt (fun s => (w₀ + s * u) * (1 + (b₀ + s * v)) / 2)
        ((1 + bt) / 2 * u + wt / 2 * v) t := by
      convert (hdw.mul (hdb.const_add 1)).div_const 2 using 1
      dsimp [wt, bt]; ring
    exact hr.ofReal_comp
  have h1mb_c : ((1 - bt : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mb.ne'
  have h1mb_c' : (1 : ℂ) - (bt : ℂ) ≠ 0 := by exact_mod_cast h1mb.ne'
  have h1pb_c' : (1 : ℂ) + (bt : ℂ) ≠ 0 := by exact_mod_cast h1pb.ne'
  have hwt_c : (wt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
  have hd1 : HasDerivAt (fun s => n4AtomTerm (w₀ + s * u) (b₀ + s * v) θ)
      (atomD1 wt bt θ u v) t := by
    unfold n4AtomTerm
    refine (hd_pref.fun_mul hd_exp).congr_deriv ?_
    unfold atomD1
    change (((1 + bt) / 2 * u + wt / 2 * v : ℝ) : ℂ) * Complex.exp zt +
        ((wt * (1 + bt) / 2 : ℝ) : ℂ) *
          (Complex.exp zt * (-zt * (((u / (2 * wt) + v / (1 - bt ^ 2) : ℝ)) : ℂ))) =
      Complex.exp zt *
        ((((1 + bt) / 2 : ℝ) : ℂ) * (1 - zt / 2) * (u : ℂ) +
          ((wt / 2 : ℝ) : ℂ) * (1 - zt / ((1 - bt : ℝ) : ℂ)) * (v : ℂ))
    rw [show (1 - bt ^ 2 : ℝ) = (1 - bt) * (1 + bt) by ring]
    push_cast
    field_simp [hwt_c, h1mb_c', h1pb_c']
    ring
  -- Second derivative: differentiate `exp(z_fn s) * inner(s)`!
  let inner : ℝ → ℂ := fun s =>
    (((1 + (b₀ + s * v)) / 2 : ℝ) : ℂ) * (1 - z_fn s / 2) * (u : ℂ) +
      (((w₀ + s * u) / 2 : ℝ) : ℂ) * (1 - z_fn s / ((1 - (b₀ + s * v) : ℝ) : ℂ)) * (v : ℂ)
  have hd_1mb_c : HasDerivAt (fun s => ((1 - (b₀ + s * v) : ℝ) : ℂ)) (-(v : ℂ)) t := by
    exact ((hdb.const_sub 1).ofReal_comp).congr_deriv (by push_cast; ring)
  have hd_z_div : HasDerivAt (fun s => z_fn s / ((1 - (b₀ + s * v) : ℝ) : ℂ))
      (((-zt * (((u / (2 * wt) + v / (1 - bt ^ 2) : ℝ)) : ℂ)) * ((1 - bt : ℝ) : ℂ) -
          zt * (-(v : ℂ))) / ((1 - bt : ℝ) : ℂ) ^ 2) t :=
    hd_z.div hd_1mb_c h1mb_c
  have hd_in1 : HasDerivAt
      (fun s => (((1 + (b₀ + s * v)) / 2 : ℝ) : ℂ) * (1 - z_fn s / 2) * (u : ℂ))
      ((((v / 2 : ℝ) : ℂ) * (1 - zt / 2) +
          (((1 + bt) / 2 : ℝ) : ℂ) *
            (-((-zt * (((u / (2 * wt) + v / (1 - bt ^ 2) : ℝ)) : ℂ)) / 2))) * (u : ℂ)) t := by
    have hp : HasDerivAt (fun s => (((1 + (b₀ + s * v)) / 2 : ℝ) : ℂ)) ((v / 2 : ℝ) : ℂ) t := by
      exact (((hdb.const_add 1).div_const 2).ofReal_comp)
    have hq : HasDerivAt (fun s => 1 - z_fn s / 2)
        (-((-zt * (((u / (2 * wt) + v / (1 - bt ^ 2) : ℝ)) : ℂ)) / 2)) t := by
      simpa using (hd_z.div_const 2).const_sub 1
    exact (hp.fun_mul hq).mul_const (u : ℂ)
  have hd_in2 : HasDerivAt
      (fun s => (((w₀ + s * u) / 2 : ℝ) : ℂ) *
        (1 - z_fn s / ((1 - (b₀ + s * v) : ℝ) : ℂ)) * (v : ℂ))
      ((((u / 2 : ℝ) : ℂ) * (1 - zt / ((1 - bt : ℝ) : ℂ)) +
          ((wt / 2 : ℝ) : ℂ) *
            (-(((-zt * (((u / (2 * wt) + v / (1 - bt ^ 2) : ℝ)) : ℂ)) * ((1 - bt : ℝ) : ℂ) -
              zt * (-(v : ℂ))) / ((1 - bt : ℝ) : ℂ) ^ 2))) * (v : ℂ)) t := by
    have hp : HasDerivAt (fun s => (((w₀ + s * u) / 2 : ℝ) : ℂ)) ((u / 2 : ℝ) : ℂ) t :=
      (hdw.div_const 2).ofReal_comp
    have hq := hd_z_div.const_sub 1
    exact ((hp.fun_mul hq).mul_const (v : ℂ)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun s => atomD1 (w₀ + s * u) (b₀ + s * v) θ u v)
      (atomD2 wt bt θ u v) t := by
    have hfn : (fun s => atomD1 (w₀ + s * u) (b₀ + s * v) θ u v) =
        fun s => Complex.exp (z_fn s) * inner s := by
      funext s; unfold atomD1; rfl
    rw [hfn]
    refine (hd_exp.fun_mul (hd_in1.fun_add hd_in2)).congr_deriv ?_
    unfold atomD2
    have hwt_def : w₀ + t * u = wt := rfl
    have hbt_def : b₀ + t * v = bt := rfl
    dsimp only [inner, zt, z_fn, φt, φ_fn]
    rw [hwt_def, hbt_def, show (1 - bt ^ 2 : ℝ) = (1 - bt) * (1 + bt) by ring]
    push_cast
    field_simp [hwt_c, h1mb_c', h1pb_c']
    ring
  exact ⟨hd1, hd2⟩

private theorem hasDerivAt_n4ParamCharFun_twice (sgn : ℝ) {w₀ b₀ u v q t : ℝ}
    (hw : 0 < w₀ + t * u) (hb : |b₀ + t * v| < 1) :
    let wt := w₀ + t * u
    let bt := b₀ + t * v
    HasDerivAt (fun s => n4ParamCharFun sgn (w₀ + s * u) (b₀ + s * v) q)
        (n4ParamCharFunW sgn wt bt q * (u : ℂ) + n4ParamCharFunB sgn wt bt q * (v : ℂ)) t ∧
      HasDerivAt (fun s =>
          n4ParamCharFunW sgn (w₀ + s * u) (b₀ + s * v) q * (u : ℂ) +
            n4ParamCharFunB sgn (w₀ + s * u) (b₀ + s * v) q * (v : ℂ))
        (atomD2 wt bt (-sgn * q) u v + atomD2 wt (-bt) (sgn * q) u (-v)) t := by
  dsimp only
  have hnb : |(-b₀) + t * (-v)| < 1 := by
    have : (-b₀) + t * (-v) = -(b₀ + t * v) := by ring
    rwa [this, abs_neg]
  obtain ⟨hd1_1, hd2_1⟩ := hasDerivAt_n4AtomTerm_twice (θ := -sgn * q) hw hb
  obtain ⟨hd1_2, hd2_2⟩ := hasDerivAt_n4AtomTerm_twice (θ := sgn * q) hw hnb
  have hd_1mw : HasDerivAt (fun s => ((1 - (w₀ + s * u) : ℝ) : ℂ)) (-(u : ℂ)) t := by
    have hr : HasDerivAt (fun s => 1 - (w₀ + s * u)) (-u) t := by
      simpa using (((hasDerivAt_id t).mul_const u).const_add w₀).const_sub 1
    exact hr.ofReal_comp.congr_deriv (by push_cast; ring)
  have hrew_g : (fun s => n4ParamCharFun sgn (w₀ + s * u) (b₀ + s * v) q) =
      fun s => ((1 - (w₀ + s * u) : ℝ) : ℂ) +
        n4AtomTerm (w₀ + s * u) (b₀ + s * v) (-sgn * q) +
        n4AtomTerm (w₀ + s * u) ((-b₀) + s * (-v)) (sgn * q) := by
    funext s
    rw [n4ParamCharFun_eq_atoms]
    have : -(b₀ + s * v) = (-b₀) + s * (-v) := by ring
    rw [this]
  have hrew_d1 : ∀ s : ℝ,
      n4ParamCharFunW sgn (w₀ + s * u) (b₀ + s * v) q * (u : ℂ) +
          n4ParamCharFunB sgn (w₀ + s * u) (b₀ + s * v) q * (v : ℂ) =
        -(u : ℂ) + atomD1 (w₀ + s * u) (b₀ + s * v) (-sgn * q) u v +
          atomD1 (w₀ + s * u) ((-b₀) + s * (-v)) (sgn * q) u (-v) := by
    intro s
    unfold n4ParamCharFunW n4ParamCharFunB atomD1 n4ParamA n4ParamB
    dsimp only
    have hnb_s : (-b₀) + s * (-v) = -(b₀ + s * v) := by ring
    rw [hnb_s]
    have hz1 : Complex.I * ((-sgn * q * n4Alpha (b₀ + s * v) / Real.sqrt (w₀ + s * u) : ℝ) : ℂ) =
        -Complex.I * (sgn : ℂ) * (q : ℂ) *
          ((n4Alpha (b₀ + s * v) / Real.sqrt (w₀ + s * u) : ℝ) : ℂ) := by
      push_cast; ring
    have hz2 : Complex.I * ((sgn * q * n4Alpha (-(b₀ + s * v)) / Real.sqrt (w₀ + s * u) : ℝ) : ℂ) =
        Complex.I * (sgn : ℂ) * (q : ℂ) *
          ((n4Alpha (-(b₀ + s * v)) / Real.sqrt (w₀ + s * u) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hz1, hz2]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hrew_g, hrew_d1 t]
    exact (hd_1mw.fun_add hd1_1).fun_add hd1_2
  · rw [funext hrew_d1]
    have hd_const := hasDerivAt_const t (-(u : ℂ))
    have hnb_t : -(b₀ + t * v) = (-b₀) + t * (-v) := by ring
    rw [hnb_t]
    simpa using (hd_const.fun_add hd2_1).fun_add hd2_2

private theorem norm_n4ParamCharFunW_le (sgn : ℝ) (hsgn : |sgn| = 1)
    {b_lo b_hi a_u b_u w b q : ℝ}
    (hw : 0 < w) (hb0 : 0 ≤ b_lo) (hb1 : b_hi < 1) (hb : b ∈ Icc b_lo b_hi)
    (hq : 0 ≤ q) (ha_u : n4ParamA w b ≤ a_u) (hb_u : n4ParamB w b ≤ b_u) :
    ‖n4ParamCharFunW sgn w b q‖ ≤ n4BoxDw b_lo b_hi a_u b_u q := by
  unfold n4BoxDw
  set x1 : ℝ := -sgn * q * n4ParamA w b
  set x2 : ℝ := sgn * q * n4ParamB w b
  have ha_nn : 0 ≤ n4ParamA w b := by
    rw [n4ParamA_eq_sqrt hw.le (by linarith [hb.1]) (hb.2.trans hb1.le)]; positivity
  have hb_nn : 0 ≤ n4ParamB w b := by
    rw [n4ParamB_eq_sqrt hw.le (by linarith [hb.1]) (lt_of_le_of_lt hb.2 hb1)]; positivity
  have hx1_le : |x1| ≤ q * a_u := by
    dsimp [x1]
    rw [abs_mul, abs_mul, abs_neg, hsgn, one_mul, abs_of_nonneg hq, abs_of_nonneg ha_nn]
    exact mul_le_mul_of_nonneg_left ha_u hq
  have hx2_le : |x2| ≤ q * b_u := by
    dsimp [x2]
    rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hq, abs_of_nonneg hb_nn]
    exact mul_le_mul_of_nonneg_left hb_u hq
  have hz1_eq : -Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ) =
      (x1 : ℂ) * Complex.I := by dsimp [x1]; push_cast; ring
  have hz2_eq : Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ) =
      (x2 : ℂ) * Complex.I := by dsimp [x2]; push_cast; ring
  have hc1 : 0 ≤ (1 + b) / 2 := by linarith [hb.1]
  have hc2 : 0 ≤ (1 - b) / 2 := by linarith [hb.2]
  apply le_min
  · -- Small-`q` bound `(3/4)(1 + b_hi) q a_u + (3/4)(1 - b_lo) q b_u`:
    unfold n4ParamCharFunW
    dsimp only
    rw [hz1_eq, hz2_eq]
    have hsplit : (-1 : ℂ) +
        (((1 + b) / 2 : ℝ) : ℂ) * Complex.exp ((x1 : ℂ) * Complex.I) * (1 - (x1 : ℂ) * Complex.I / 2) +
        (((1 - b) / 2 : ℝ) : ℂ) * Complex.exp ((x2 : ℂ) * Complex.I) * (1 - (x2 : ℂ) * Complex.I / 2) =
      (((1 + b) / 2 : ℝ) : ℂ) *
          ((Complex.exp ((x1 : ℂ) * Complex.I) - 1) -
            Complex.exp ((x1 : ℂ) * Complex.I) * ((x1 : ℂ) * Complex.I / 2)) +
        (((1 - b) / 2 : ℝ) : ℂ) *
          ((Complex.exp ((x2 : ℂ) * Complex.I) - 1) -
            Complex.exp ((x2 : ℂ) * Complex.I) * ((x2 : ℂ) * Complex.I / 2)) := by
      push_cast; ring
    rw [hsplit]
    have hb_term : ∀ x : ℝ,
        ‖(Complex.exp ((x : ℂ) * Complex.I) - 1) -
            Complex.exp ((x : ℂ) * Complex.I) * ((x : ℂ) * Complex.I / 2)‖ ≤
          (3 / 2) * |x| := by
      intro x
      have he1 : ‖Complex.exp ((x : ℂ) * Complex.I) - 1‖ ≤ |x| := by
        have h := norm_expImagTaylorRem_le 1 x
        unfold expImagTaylorRem at h
        rw [Finset.range_one, Finset.sum_singleton] at h
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one] at h
        have hc : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
        rw [hc] at h
        linarith
      have he2 : ‖Complex.exp ((x : ℂ) * Complex.I) * ((x : ℂ) * Complex.I / 2)‖ = |x| / 2 := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_ofNat]
      exact (norm_sub_le _ _).trans (by rw [he2]; linarith)
    calc
      _ ≤ ‖(((1 + b) / 2 : ℝ) : ℂ) * _‖ + ‖(((1 - b) / 2 : ℝ) : ℂ) * _‖ := norm_add_le _ _
      _ ≤ ((1 + b) / 2) * ((3 / 2) * |x1|) + ((1 - b) / 2) * ((3 / 2) * |x2|) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg hc1, abs_of_nonneg hc2]
          exact add_le_add (mul_le_mul_of_nonneg_left (hb_term x1) hc1)
            (mul_le_mul_of_nonneg_left (hb_term x2) hc2)
      _ ≤ (3 / 4) * (1 + b_hi) * (q * a_u) + (3 / 4) * (1 - b_lo) * (q * b_u) := by
          nlinarith [hb.1, hb.2, hx1_le, hx2_le, abs_nonneg x1, abs_nonneg x2]
  · -- Global norm bound `1 + ((1 + b_hi)/2) √(1 + z1^2/4) + ((1 - b_lo)/2) √(1 + z2^2/4)`:
    unfold n4ParamCharFunW
    dsimp only
    rw [hz1_eq, hz2_eq]
    have hn1 : ‖(1 : ℂ) - (x1 : ℂ) * Complex.I / 2‖ = Real.sqrt (1 + x1 ^ 2 / 4) := by
      have : (1 : ℂ) - (x1 : ℂ) * Complex.I / 2 = ((1 : ℝ) : ℂ) + ((-x1 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, norm_add_mul_I]
      congr 1; ring
    have hn2 : ‖(1 : ℂ) - (x2 : ℂ) * Complex.I / 2‖ = Real.sqrt (1 + x2 ^ 2 / 4) := by
      have : (1 : ℂ) - (x2 : ℂ) * Complex.I / 2 = ((1 : ℝ) : ℂ) + ((-x2 / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, norm_add_mul_I]
      congr 1; ring
    have hs1 : Real.sqrt (1 + x1 ^ 2 / 4) ≤ Real.sqrt (1 + (q * a_u) ^ 2 / 4) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_abs x1, hx1_le, abs_nonneg x1])
    have hs2 : Real.sqrt (1 + x2 ^ 2 / 4) ≤ Real.sqrt (1 + (q * b_u) ^ 2 / 4) :=
      Real.sqrt_le_sqrt (by nlinarith [sq_abs x2, hx2_le, abs_nonneg x2])
    calc
      _ ≤ ‖(-1 : ℂ)‖ +
          ‖(((1 + b) / 2 : ℝ) : ℂ) * Complex.exp ((x1 : ℂ) * Complex.I) *
            (1 - (x1 : ℂ) * Complex.I / 2)‖ +
          ‖(((1 - b) / 2 : ℝ) : ℂ) * Complex.exp ((x2 : ℂ) * Complex.I) *
            (1 - (x2 : ℂ) * Complex.I / 2)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = 1 + ((1 + b) / 2) * Real.sqrt (1 + x1 ^ 2 / 4) +
            ((1 - b) / 2) * Real.sqrt (1 + x2 ^ 2 / 4) := by
          rw [norm_neg, norm_one, norm_mul, norm_mul, norm_mul, norm_mul,
            Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
            hn1, hn2, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg hc1, abs_of_nonneg hc2]
      _ ≤ _ := by
          nlinarith [hb.1, hb.2, hs1, hs2, Real.sqrt_nonneg (1 + (q * a_u) ^ 2 / 4),
            Real.sqrt_nonneg (1 + (q * b_u) ^ 2 / 4)]

private theorem norm_n4ParamCharFunB_le (sgn : ℝ) (hsgn : |sgn| = 1)
    {w_hi b_lo b_hi a_u b_u w b q : ℝ}
    (hw0 : 0 < w) (hw_le : w ≤ w_hi) (hb0 : 0 ≤ b_lo) (hb1 : b_hi < 1) (hb : b ∈ Icc b_lo b_hi)
    (hq : 0 ≤ q) (ha_u : n4ParamA w b ≤ a_u) (hb_u : n4ParamB w b ≤ b_u) :
    ‖n4ParamCharFunB sgn w b q‖ ≤ n4BoxDb w_hi b_lo b_hi a_u b_u q := by
  unfold n4BoxDb
  set x1 : ℝ := -sgn * q * n4ParamA w b
  set x2 : ℝ := sgn * q * n4ParamB w b
  have ha_nn : 0 ≤ n4ParamA w b := by
    rw [n4ParamA_eq_sqrt hw0.le (by linarith [hb.1]) (hb.2.trans hb1.le)]; positivity
  have hb_nn : 0 ≤ n4ParamB w b := by
    rw [n4ParamB_eq_sqrt hw0.le (by linarith [hb.1]) (lt_of_le_of_lt hb.2 hb1)]; positivity
  have hx1_le : |x1| ≤ q * a_u := by
    dsimp [x1]
    rw [abs_mul, abs_mul, abs_neg, hsgn, one_mul, abs_of_nonneg hq, abs_of_nonneg ha_nn]
    exact mul_le_mul_of_nonneg_left ha_u hq
  have hx2_le : |x2| ≤ q * b_u := by
    dsimp [x2]
    rw [abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hq, abs_of_nonneg hb_nn]
    exact mul_le_mul_of_nonneg_left hb_u hq
  have hz1_eq : -Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamA w b : ℂ) =
      (x1 : ℂ) * Complex.I := by dsimp [x1]; push_cast; ring
  have hz2_eq : Complex.I * (sgn : ℂ) * (q : ℂ) * (n4ParamB w b : ℂ) =
      (x2 : ℂ) * Complex.I := by dsimp [x2]; push_cast; ring
  have h1mb_hi : 0 < 1 - b_hi := by linarith
  have h1mb_mid : 0 < 1 - b := by linarith [hb.2]
  have h1pb_lo : 0 < 1 + b_lo := by linarith
  have h1pb_mid : 0 < 1 + b := by linarith [hb.1]
  have hd1_le : |x1| / (1 - b) ≤ q * a_u / (1 - b_hi) := by
    calc
      |x1| / (1 - b) ≤ (q * a_u) / (1 - b) := div_le_div_of_nonneg_right hx1_le h1mb_mid.le
      _ ≤ (q * a_u) / (1 - b_hi) :=
        div_le_div_of_nonneg_left (mul_nonneg hq (ha_nn.trans ha_u)) h1mb_hi (by linarith [hb.2])
  have hd2_le : |x2| / (1 + b) ≤ q * b_u / (1 + b_lo) := by
    calc
      |x2| / (1 + b) ≤ (q * b_u) / (1 + b) := div_le_div_of_nonneg_right hx2_le h1pb_mid.le
      _ ≤ (q * b_u) / (1 + b_lo) :=
        div_le_div_of_nonneg_left (mul_nonneg hq (hb_nn.trans hb_u)) h1pb_lo (by linarith [hb.1])
  apply le_min
  · unfold n4ParamCharFunB
    dsimp only
    rw [hz1_eq, hz2_eq]
    have hsplit :
        ((w / 2 : ℝ) : ℂ) * Complex.exp ((x1 : ℂ) * Complex.I) *
            (1 - (x1 : ℂ) * Complex.I / ((1 - b : ℝ) : ℂ)) +
          ((w / 2 : ℝ) : ℂ) * Complex.exp ((x2 : ℂ) * Complex.I) *
            (-1 + (x2 : ℂ) * Complex.I / ((1 + b : ℝ) : ℂ)) =
        ((w / 2 : ℝ) : ℂ) *
          ((Complex.exp ((x1 : ℂ) * Complex.I) - 1) -
            (Complex.exp ((x2 : ℂ) * Complex.I) - 1) -
            Complex.exp ((x1 : ℂ) * Complex.I) * ((x1 : ℂ) * Complex.I / ((1 - b : ℝ) : ℂ)) +
            Complex.exp ((x2 : ℂ) * Complex.I) * ((x2 : ℂ) * Complex.I / ((1 + b : ℝ) : ℂ))) := by
      push_cast; ring
    rw [hsplit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have he1 : ‖Complex.exp ((x1 : ℂ) * Complex.I) - 1‖ ≤ |x1| := by
      have h := norm_expImagTaylorRem_le 1 x1
      unfold expImagTaylorRem at h
      rw [Finset.range_one, Finset.sum_singleton] at h
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one] at h
      rw [mul_comm Complex.I (x1 : ℂ)] at h; linarith
    have he2 : ‖Complex.exp ((x2 : ℂ) * Complex.I) - 1‖ ≤ |x2| := by
      have h := norm_expImagTaylorRem_le 1 x2
      unfold expImagTaylorRem at h
      rw [Finset.range_one, Finset.sum_singleton] at h
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Nat.factorial_one] at h
      rw [mul_comm Complex.I (x2 : ℂ)] at h; linarith
    have hq1 : ‖Complex.exp ((x1 : ℂ) * Complex.I) *
        ((x1 : ℂ) * Complex.I / ((1 - b : ℝ) : ℂ))‖ = |x1| / (1 - b) := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos h1mb_mid]
    have hq2 : ‖Complex.exp ((x2 : ℂ) * Complex.I) *
        ((x2 : ℂ) * Complex.I / ((1 + b : ℝ) : ℂ))‖ = |x2| / (1 + b) := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, norm_mul,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos h1pb_mid]
    have hinner :
        ‖(Complex.exp ((x1 : ℂ) * Complex.I) - 1) -
            (Complex.exp ((x2 : ℂ) * Complex.I) - 1) -
            Complex.exp ((x1 : ℂ) * Complex.I) * ((x1 : ℂ) * Complex.I / ((1 - b : ℝ) : ℂ)) +
            Complex.exp ((x2 : ℂ) * Complex.I) * ((x2 : ℂ) * Complex.I / ((1 + b : ℝ) : ℂ))‖ ≤
          q * a_u + q * b_u + q * a_u / (1 - b_hi) + q * b_u / (1 + b_lo) := by
      have ht1 := norm_add_le
        ((Complex.exp ((x1 : ℂ) * Complex.I) - 1) -
          (Complex.exp ((x2 : ℂ) * Complex.I) - 1) -
          Complex.exp ((x1 : ℂ) * Complex.I) * ((x1 : ℂ) * Complex.I / ((1 - b : ℝ) : ℂ)))
        (Complex.exp ((x2 : ℂ) * Complex.I) * ((x2 : ℂ) * Complex.I / ((1 + b : ℝ) : ℂ)))
      have ht2 := norm_sub_le
        ((Complex.exp ((x1 : ℂ) * Complex.I) - 1) - (Complex.exp ((x2 : ℂ) * Complex.I) - 1))
        (Complex.exp ((x1 : ℂ) * Complex.I) * ((x1 : ℂ) * Complex.I / ((1 - b : ℝ) : ℂ)))
      have ht3 := norm_sub_le (Complex.exp ((x1 : ℂ) * Complex.I) - 1)
        (Complex.exp ((x2 : ℂ) * Complex.I) - 1)
      rw [hq1] at ht2
      rw [hq2] at ht1
      linarith
    exact mul_le_mul (by linarith) hinner (norm_nonneg _) (by linarith)
  · unfold n4ParamCharFunB
    dsimp only
    rw [hz1_eq, hz2_eq]
    have hn1 : ‖(1 : ℂ) - (x1 : ℂ) * Complex.I / ((1 - b : ℝ) : ℂ)‖ =
        Real.sqrt (1 + (|x1| / (1 - b)) ^ 2) := by
      have : (1 : ℂ) - (x1 : ℂ) * Complex.I / ((1 - b : ℝ) : ℂ) =
          ((1 : ℝ) : ℂ) + ((-x1 / (1 - b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, norm_add_mul_I]
      congr 1; rw [div_pow, neg_sq, div_pow, sq_abs]; ring
    have hn2 : ‖(-1 : ℂ) + (x2 : ℂ) * Complex.I / ((1 + b : ℝ) : ℂ)‖ =
        Real.sqrt (1 + (|x2| / (1 + b)) ^ 2) := by
      have : (-1 : ℂ) + (x2 : ℂ) * Complex.I / ((1 + b : ℝ) : ℂ) =
          ((-1 : ℝ) : ℂ) + ((x2 / (1 + b) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, norm_add_mul_I]
      congr 1; rw [div_pow, div_pow, sq_abs]; ring
    have hs1 : Real.sqrt (1 + (|x1| / (1 - b)) ^ 2) ≤
        Real.sqrt (1 + (q * a_u / (1 - b_hi)) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hd1_le, div_nonneg (abs_nonneg x1) h1mb_mid.le])
    have hs2 : Real.sqrt (1 + (|x2| / (1 + b)) ^ 2) ≤
        Real.sqrt (1 + (q * b_u / (1 + b_lo)) ^ 2) :=
      Real.sqrt_le_sqrt (by nlinarith [hd2_le, div_nonneg (abs_nonneg x2) h1pb_mid.le])
    calc
      _ ≤ ‖((w / 2 : ℝ) : ℂ) * Complex.exp ((x1 : ℂ) * Complex.I) * _‖ +
          ‖((w / 2 : ℝ) : ℂ) * Complex.exp ((x2 : ℂ) * Complex.I) * _‖ := norm_add_le _ _
      _ = (w / 2) * (Real.sqrt (1 + (|x1| / (1 - b)) ^ 2) +
            Real.sqrt (1 + (|x2| / (1 + b)) ^ 2)) := by
          have hw2 : 0 ≤ w / 2 := by positivity
          simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, hn1, hn2,
            Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw2]
          ring
      _ ≤ _ := mul_le_mul (by linarith) (add_le_add hs1 hs2) (by positivity) (by linarith)

private theorem norm_n4ParamCharFun_d2_le (sgn : ℝ) (hsgn : |sgn| = 1)
    {w_lo w_hi b_lo b_hi a_u b_u w b u v q : ℝ}
    (hw_pos : 0 < w_lo) (hw : w ∈ Icc w_lo w_hi)
    (hb0 : 0 ≤ b_lo) (hb1 : b_hi < 1) (hb : b ∈ Icc b_lo b_hi)
    (hq : 0 ≤ q) (ha_u : n4ParamA w b ≤ a_u) (hb_u : n4ParamB w b ≤ b_u) :
    ‖atomD2 w b (-sgn * q) u v + atomD2 w (-b) (sgn * q) u (-v)‖ ≤
      n4BoxDww w_lo b_lo b_hi a_u b_u q * u ^ 2 +
        2 * n4BoxDwb b_lo b_hi a_u b_u q * |u| * |v| +
        n4BoxDbb w_hi b_lo b_hi a_u b_u q * v ^ 2 := by
  have hw0 : 0 < w := lt_of_lt_of_le hw_pos hw.1
  have h1mb_hi : 0 < 1 - b_hi := by linarith
  have h1mb : 0 < 1 - b := by linarith [hb.2]
  have h1pb_lo : 0 < 1 + b_lo := by linarith
  have h1pb : 0 < 1 + b := by linarith [hb.1]
  have ha_nn : 0 ≤ n4ParamA w b := by
    rw [n4ParamA_eq_sqrt hw0.le (by linarith [hb.1]) (hb.2.trans hb1.le)]; positivity
  have hb_nn : 0 ≤ n4ParamB w b := by
    rw [n4ParamB_eq_sqrt hw0.le (by linarith [hb.1]) (lt_of_le_of_lt hb.2 hb1)]; positivity
  set φ1 : ℝ := -sgn * q * n4Alpha b / Real.sqrt w
  set φ2 : ℝ := sgn * q * n4Alpha (-b) / Real.sqrt w
  have hφ1_abs : |φ1| ≤ q * a_u := by
    have : φ1 = -sgn * q * n4ParamA w b := by dsimp [φ1, n4ParamA]; ring
    rw [this, abs_mul, abs_mul, abs_neg, hsgn, one_mul, abs_of_nonneg hq, abs_of_nonneg ha_nn]
    exact mul_le_mul_of_nonneg_left ha_u hq
  have hφ2_abs : |φ2| ≤ q * b_u := by
    have : φ2 = sgn * q * n4ParamB w b := by dsimp [φ2, n4ParamB]; ring
    rw [this, abs_mul, abs_mul, hsgn, one_mul, abs_of_nonneg hq, abs_of_nonneg hb_nn]
    exact mul_le_mul_of_nonneg_left hb_u hq
  -- Helper norms for purely imaginary `z = i * φ`:
  have hzz1 : ∀ φ : ℝ, ‖Complex.I * (φ : ℂ) * (1 - Complex.I * (φ : ℂ))‖ =
      |φ| * Real.sqrt (1 + φ ^ 2) := by
    intro φ
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    congr 1
    have : (1 : ℂ) - Complex.I * (φ : ℂ) = ((1 : ℝ) : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, norm_add_mul_I, neg_sq]; ring_nf
  have hzz2 : ∀ φ : ℝ, ‖Complex.I * (φ : ℂ) * (Complex.I * (φ : ℂ) - 1)‖ =
      |φ| * Real.sqrt (1 + φ ^ 2) := by
    intro φ
    have : Complex.I * (φ : ℂ) * (Complex.I * (φ : ℂ) - 1) =
        -(Complex.I * (φ : ℂ) * (1 - Complex.I * (φ : ℂ))) := by ring
    rw [this, norm_neg, hzz1]
  have h2mz : ∀ φ : ℝ, ‖(2 : ℂ) - Complex.I * (φ : ℂ)‖ = Real.sqrt (4 + φ ^ 2) := by
    intro φ
    have : (2 : ℂ) - Complex.I * (φ : ℂ) = ((2 : ℝ) : ℂ) + ((-φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, norm_add_mul_I, neg_sq]; ring_nf
  have hexp_norm : ∀ φ : ℝ, ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    intro φ; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  -- Bound `‖atomD2 w b (-sgn*q) u v‖` and `‖atomD2 w (-b) (sgn*q) u (-v)‖` separately:
  have hmon_p : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → x * Real.sqrt (1 + x ^ 2) ≤ y * Real.sqrt (1 + y ^ 2) := by
    intro x y hx hxy
    exact mul_le_mul hxy (Real.sqrt_le_sqrt (by nlinarith)) (Real.sqrt_nonneg _) (hx.trans hxy)
  have hm1 := hmon_p (abs_nonneg φ1) hφ1_abs
  rw [sq_abs] at hm1
  have hm2 := hmon_p (abs_nonneg φ2) hφ2_abs
  rw [sq_abs] at hm2
  have hw_hi_pos : 0 < w_hi := lt_of_lt_of_le hw0 hw.2
  have hb_hi_nn : 0 ≤ 1 + b_hi := by linarith [hb0, hb.1, hb.2]
  have hb_lo_1m : 0 ≤ 1 - b_lo := by linarith [hb.1, hb.2, hb1]
  have hs4_1 : Real.sqrt (4 + φ1 ^ 2) ≤ Real.sqrt (4 + (q * a_u) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_abs φ1, hφ1_abs, abs_nonneg φ1])
  have hs4_2 : Real.sqrt (4 + φ2 ^ 2) ≤ Real.sqrt (4 + (q * b_u) ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [sq_abs φ2, hφ2_abs, abs_nonneg φ2])
  have hd_term1 :
      ‖atomD2 w b (-sgn * q) u v‖ ≤
        ((1 + b_hi) / 2 * (q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) / (4 * w_lo)) * u ^ 2 +
          (1 / 2) * (Real.sqrt (4 + (q * a_u) ^ 2) +
            (q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) / (1 - b_hi)) * |u| * |v| +
          (w_hi / 2 * ((q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) /
            ((1 + b_lo) * (1 - b_hi) ^ 2))) * v ^ 2 := by
    unfold atomD2
    dsimp only
    change ‖Complex.exp (Complex.I * (φ1 : ℂ)) * _‖ ≤ _
    rw [norm_mul, hexp_norm, one_mul]
    set z1 : ℂ := Complex.I * (φ1 : ℂ)
    have ht1 : ‖(-(((1 + b) / (8 * w) : ℝ) : ℂ) * z1 * (1 - z1)) * (u : ℂ) ^ 2‖ ≤
        ((1 + b_hi) / 2 * (q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) / (4 * w_lo)) * u ^ 2 := by
      have hassoc : (-(((1 + b) / (8 * w) : ℝ) : ℂ) * z1 * (1 - z1)) =
          -(((1 + b) / (8 * w) : ℝ) : ℂ) * (z1 * (1 - z1)) := by ring
      rw [hassoc, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), hzz1, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
      have h1 : (1 + b) / (8 * w) ≤ (1 + b_hi) / (8 * w_lo) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hb.2, hw.1]
      have h2 : (1 + b_hi) / (8 * w_lo) * ((q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2)) =
          (1 + b_hi) / 2 * (q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) / (4 * w_lo) := by ring
      rw [← h2]
      exact mul_le_mul h1 hm1 (by positivity) (by positivity)
    have ht2 :
        ‖((1 / 2 : ℝ) : ℂ) * (2 - z1 + z1 * (z1 - 1) / ((1 - b : ℝ) : ℂ)) * (u : ℂ) * (v : ℂ)‖ ≤
          (1 / 2) * (Real.sqrt (4 + (q * a_u) ^ 2) +
            (q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) / (1 - b_hi)) * |u| * |v| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (abs_nonneg u)) (abs_nonneg v)
      refine (norm_add_le _ _).trans ?_
      rw [h2mz, norm_div, hzz2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1mb]
      have hdiv : |φ1| * Real.sqrt (1 + φ1 ^ 2) / (1 - b) ≤
          (q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) / (1 - b_hi) := by
        calc
          |φ1| * Real.sqrt (1 + φ1 ^ 2) / (1 - b)
            ≤ (q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) / (1 - b) :=
              div_le_div_of_nonneg_right hm1 h1mb.le
          _ ≤ _ := div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg hq (ha_nn.trans ha_u)) (Real.sqrt_nonneg _))
              h1mb_hi (by linarith [hb.2])
      exact add_le_add hs4_1 hdiv
    have ht3 :
        ‖((w / (2 * (1 + b) * (1 - b) ^ 2) : ℝ) : ℂ) * z1 * (z1 - 1) * (v : ℂ) ^ 2‖ ≤
          (w_hi / 2 * ((q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) /
            ((1 + b_lo) * (1 - b_hi) ^ 2))) * v ^ 2 := by
      have hassoc : ((w / (2 * (1 + b) * (1 - b) ^ 2) : ℝ) : ℂ) * z1 * (z1 - 1) =
          ((w / (2 * (1 + b) * (1 - b) ^ 2) : ℝ) : ℂ) * (z1 * (z1 - 1)) := by ring
      rw [hassoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), hzz2, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg v)
      have hden_le : (1 + b_lo) * (1 - b_hi) ^ 2 ≤ (1 + b) * (1 - b) ^ 2 :=
        mul_le_mul (by linarith [hb.1]) (pow_le_pow_left₀ h1mb_hi.le (by linarith [hb.2]) 2)
          (by positivity) h1pb.le
      have hc_le : w / (2 * (1 + b) * (1 - b) ^ 2) ≤ w_hi / (2 * (1 + b_lo) * (1 - b_hi) ^ 2) := by
        calc
          w / (2 * (1 + b) * (1 - b) ^ 2) ≤ w_hi / (2 * (1 + b) * (1 - b) ^ 2) :=
            div_le_div_of_nonneg_right hw.2 (by positivity)
          _ ≤ w_hi / (2 * (1 + b_lo) * (1 - b_hi) ^ 2) :=
            div_le_div_of_nonneg_left (hw0.le.trans hw.2) (by positivity) (by linarith)
      have hrew : w_hi / (2 * (1 + b_lo) * (1 - b_hi) ^ 2) *
          ((q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2)) =
          w_hi / 2 * ((q * a_u) * Real.sqrt (1 + (q * a_u) ^ 2) /
            ((1 + b_lo) * (1 - b_hi) ^ 2)) := by
        field_simp [h1pb_lo.ne', h1mb_hi.ne']
      rw [← hrew]
      exact mul_le_mul hc_le hm1 (by positivity) (by positivity)
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ht1 ht2) ht3)
  have hd_term2 :
      ‖atomD2 w (-b) (sgn * q) u (-v)‖ ≤
        ((1 - b_lo) / 2 * (q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) / (4 * w_lo)) * u ^ 2 +
          (1 / 2) * (Real.sqrt (4 + (q * b_u) ^ 2) +
            (q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) / (1 + b_lo)) * |u| * |v| +
          (w_hi / 2 * ((q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) /
            ((1 - b_hi) * (1 + b_lo) ^ 2))) * v ^ 2 := by
    unfold atomD2
    dsimp only
    change ‖Complex.exp (Complex.I * (φ2 : ℂ)) * _‖ ≤ _
    rw [norm_mul, hexp_norm, one_mul]
    set z2 : ℂ := Complex.I * (φ2 : ℂ)
    have h1pnb : 1 + -b = 1 - b := by ring
    have h1mnb : 1 - -b = 1 + b := by ring
    rw [h1pnb, h1mnb]
    have ht1 : ‖(-(((1 - b) / (8 * w) : ℝ) : ℂ) * z2 * (1 - z2)) * (u : ℂ) ^ 2‖ ≤
        ((1 - b_lo) / 2 * (q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) / (4 * w_lo)) * u ^ 2 := by
      have hassoc : (-(((1 - b) / (8 * w) : ℝ) : ℂ) * z2 * (1 - z2)) =
          -(((1 - b) / (8 * w) : ℝ) : ℂ) * (z2 * (1 - z2)) := by ring
      rw [hassoc, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), hzz1, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg u)
      have h1 : (1 - b) / (8 * w) ≤ (1 - b_lo) / (8 * w_lo) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hb.1, hw.1]
      have h2 : (1 - b_lo) / (8 * w_lo) * ((q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2)) =
          (1 - b_lo) / 2 * (q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) / (4 * w_lo) := by ring
      rw [← h2]
      exact mul_le_mul h1 hm2 (by positivity) (by positivity)
    have ht2 :
        ‖((1 / 2 : ℝ) : ℂ) * (2 - z2 + z2 * (z2 - 1) / ((1 + b : ℝ) : ℂ)) * (u : ℂ) * ((-v : ℝ) : ℂ)‖ ≤
          (1 / 2) * (Real.sqrt (4 + (q * b_u) ^ 2) +
            (q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) / (1 + b_lo)) * |u| * |v| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num)]
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (abs_nonneg u)) (abs_nonneg v)
      refine (norm_add_le _ _).trans ?_
      rw [h2mz, norm_div, hzz2, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h1pb]
      have hdiv : |φ2| * Real.sqrt (1 + φ2 ^ 2) / (1 + b) ≤
          (q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) / (1 + b_lo) := by
        calc
          |φ2| * Real.sqrt (1 + φ2 ^ 2) / (1 + b)
            ≤ (q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) / (1 + b) :=
              div_le_div_of_nonneg_right hm2 h1pb.le
          _ ≤ _ := div_le_div_of_nonneg_left
              (mul_nonneg (mul_nonneg hq (hb_nn.trans hb_u)) (Real.sqrt_nonneg _))
              h1pb_lo (by linarith [hb.1])
      exact add_le_add hs4_2 hdiv
    have ht3 :
        ‖((w / (2 * (1 - b) * (1 + b) ^ 2) : ℝ) : ℂ) * z2 * (z2 - 1) * ((-v : ℝ) : ℂ) ^ 2‖ ≤
          (w_hi / 2 * ((q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) /
            ((1 - b_hi) * (1 + b_lo) ^ 2))) * v ^ 2 := by
      have hassoc : ((w / (2 * (1 - b) * (1 + b) ^ 2) : ℝ) : ℂ) * z2 * (z2 - 1) =
          ((w / (2 * (1 - b) * (1 + b) ^ 2) : ℝ) : ℂ) * (z2 * (z2 - 1)) := by ring
      rw [hassoc, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), hzz2, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_neg, sq_abs]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg v)
      have hden_le : (1 - b_hi) * (1 + b_lo) ^ 2 ≤ (1 - b) * (1 + b) ^ 2 :=
        mul_le_mul (by linarith [hb.2]) (pow_le_pow_left₀ h1pb_lo.le (by linarith [hb.1]) 2)
          (by positivity) h1mb.le
      have hc_le : w / (2 * (1 - b) * (1 + b) ^ 2) ≤ w_hi / (2 * (1 - b_hi) * (1 + b_lo) ^ 2) := by
        calc
          w / (2 * (1 - b) * (1 + b) ^ 2) ≤ w_hi / (2 * (1 - b) * (1 + b) ^ 2) :=
            div_le_div_of_nonneg_right hw.2 (by positivity)
          _ ≤ w_hi / (2 * (1 - b_hi) * (1 + b_lo) ^ 2) :=
            div_le_div_of_nonneg_left (hw0.le.trans hw.2) (by positivity) (by linarith)
      have hrew : w_hi / (2 * (1 - b_hi) * (1 + b_lo) ^ 2) *
          ((q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2)) =
          w_hi / 2 * ((q * b_u) * Real.sqrt (1 + (q * b_u) ^ 2) /
            ((1 - b_hi) * (1 + b_lo) ^ 2)) := by
        field_simp [h1mb_hi.ne', h1pb_lo.ne']
      rw [← hrew]
      exact mul_le_mul hc_le hm2 (by positivity) (by positivity)
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add ht1 ht2) ht3)
  refine (norm_add_le _ _).trans ((add_le_add hd_term1 hd_term2).trans (le_of_eq ?_))
  unfold n4BoxDww n4BoxDwb n4BoxDbb
  ring

/-- First-order Lipschitz bound on `n4ParamCharFun` across `[w_lo, w_hi] × [b_lo, b_hi]`
from any base point `(w₀, b₀)` in the box. -/
theorem norm_n4ParamCharFun_sub_le (sgn : ℝ) (hsgn : |sgn| = 1)
    {w_lo w_hi b_lo b_hi a_u b_u w₀ b₀ w b q : ℝ}
    (hw_pos : 0 < w_lo) (hw₀ : w₀ ∈ Icc w_lo w_hi) (hw : w ∈ Icc w_lo w_hi)
    (hb0 : 0 ≤ b_lo) (hb1 : b_hi < 1) (hb₀ : b₀ ∈ Icc b_lo b_hi) (hb : b ∈ Icc b_lo b_hi)
    (hq : 0 ≤ q) (ha_u : n4ParamA w_lo b_lo ≤ a_u) (hb_u : n4ParamB w_lo b_hi ≤ b_u) :
    ‖n4ParamCharFun sgn w b q - n4ParamCharFun sgn w₀ b₀ q‖ ≤
      n4BoxDw b_lo b_hi a_u b_u q * |w - w₀| +
        n4BoxDb w_hi b_lo b_hi a_u b_u q * |b - b₀| := by
  let u := w - w₀
  let v := b - b₀
  let γ : ℝ → ℂ := fun t => n4ParamCharFun sgn (w₀ + t * u) (b₀ + t * v) q
  let γ' : ℝ → ℂ := fun t =>
    n4ParamCharFunW sgn (w₀ + t * u) (b₀ + t * v) q * (u : ℂ) +
      n4ParamCharFunB sgn (w₀ + t * u) (b₀ + t * v) q * (v : ℂ)
  set C : ℝ := n4BoxDw b_lo b_hi a_u b_u q * |u| + n4BoxDb w_hi b_lo b_hi a_u b_u q * |v|
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      w₀ + t * u ∈ Icc w_lo w_hi ∧ b₀ + t * v ∈ Icc b_lo b_hi := by
    rintro t ⟨ht0, ht1⟩
    have hwt : w₀ + t * u = (1 - t) * w₀ + t * w := by dsimp [u]; ring
    have hbt : b₀ + t * v = (1 - t) * b₀ + t * b := by dsimp [v]; ring
    rw [hwt, hbt]
    exact ⟨⟨by nlinarith [hw₀.1, hw.1], by nlinarith [hw₀.2, hw.2]⟩,
      ⟨by nlinarith [hb₀.1, hb.1], by nlinarith [hb₀.2, hb.2]⟩⟩
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t := by
    intro t ht
    obtain ⟨hwt, hbt⟩ := hseg t ht
    exact (hasDerivAt_n4ParamCharFun_twice sgn (lt_of_lt_of_le hw_pos hwt.1)
      (by rw [abs_lt]; exact ⟨by linarith [hbt.1], lt_of_le_of_lt hbt.2 hb1⟩)).1
  have hnorm_d : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ' t‖ ≤ C := by
    intro t ht
    obtain ⟨hwt, hbt⟩ := hseg t ht
    obtain ⟨_, ha_le, _, hb_le⟩ := n4ParamAB_bounds_on_box hw_pos hwt hb0 hb1 hbt
    have hdw_le := norm_n4ParamCharFunW_le sgn hsgn (lt_of_lt_of_le hw_pos hwt.1)
      hb0 hb1 hbt hq (ha_le.trans ha_u) (hb_le.trans hb_u)
    have hdb_le := norm_n4ParamCharFunB_le sgn hsgn (lt_of_lt_of_le hw_pos hwt.1) hwt.2
      hb0 hb1 hbt hq (ha_le.trans ha_u) (hb_le.trans hb_u)
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_right hdw_le (abs_nonneg u))
      (mul_le_mul_of_nonneg_right hdb_le (abs_nonneg v))
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := γ) (f' := γ') (s := Icc (0 : ℝ) 1)
    (fun t ht => (hd t ht).hasDerivWithinAt) hnorm_d (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hγ0 : γ 0 = n4ParamCharFun sgn w₀ b₀ q := by dsimp [γ]; simp
  have hγ1 : γ 1 = n4ParamCharFun sgn w b q := by dsimp [γ, u, v]; ring_nf
  rw [hγ1, hγ0, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt
  exact hmvt

private theorem c2_taylor_unit_interval {f f' f'' : ℝ → ℝ} {M₂ : ℝ}
    (hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t)
    (hb2 : ∀ t ∈ Icc (0 : ℝ) 1, f'' t ≤ M₂) :
    f 1 ≤ f 0 + f' 0 + (1 / 2) * M₂ := by
  let g : ℝ → ℝ := fun t => f t - f 0 - f' 0 * t - (1 / 2) * M₂ * t ^ 2
  let g' : ℝ → ℝ := fun t => f' t - f' 0 - M₂ * t
  have hgd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    have h1 := ((hd1 t ht).sub_const (f 0)).fun_sub ((hasDerivAt_id t).const_mul (f' 0))
    have h2 : HasDerivAt (fun s : ℝ => (1 / 2) * M₂ * s ^ 2) (M₂ * t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul ((1 / 2) * M₂)) using 1
      ring
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hgd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g' (f'' t - M₂) t := by
    intro t ht
    exact ((hd2 t ht).sub_const (f' 0)).fun_sub
      (((hasDerivAt_id t).const_mul M₂).congr_deriv (by ring))
  have hg'_anti : AntitoneOn g' (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hgd2 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hgd2 t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => sub_nonpos.mpr (hb2 t (interior_subset ht))
  have hg'_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, g' t ≤ 0 := by
    intro t ht
    have h0 : g' 0 = 0 := by dsimp [g']; ring
    rw [← h0]
    exact hg'_anti (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hg_anti : AntitoneOn g (Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    · exact fun t ht => (hgd1 t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hgd1 t (interior_subset ht)).hasDerivWithinAt
    · exact fun t ht => hg'_nonpos t (interior_subset ht)
  have hle := hg_anti (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  dsimp [g] at hle
  linarith

/-- **Whole-box reference discrepancy bound (`M_H`, `main.tex`, lines 2691–2697):**
for any `StandardizedLaw P` with `w = n4RefW P ∈ [w_lo, w_hi] ⊆ (0, 1]` and
`b = |signedSecondMoment P| ∈ [b_lo, b_hi] ⊆ [0, 1)` (`sgn = 1` if `0 ≤ signedSecondMoment P`,
`sgn = -1` if `signedSecondMoment P ≤ 0`), expanding around `(w₀, b₀) ∈ [w_lo, w_hi] × [b_lo, b_hi]`
with radii `|w - w₀| ≤ dw` and `|b - b₀| ≤ db` bounds `n4RefScoreC P hP N H - T * n4RefR P`. -/
theorem n4RefScoreC_sub_target_le_box {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N : ℕ} (sgn : ℝ)
    (hsgn_branch : (sgn = 1 ∧ 0 ≤ signedSecondMoment P) ∨ (sgn = -1 ∧ signedSecondMoment P ≤ 0))
    {w_lo w_hi b_lo b_hi a_u b_u w₀ b₀ dw db T H : ℝ}
    (hw_pos : 0 < w_lo) (hw_hi1 : w_hi ≤ 1)
    (hw₀ : w₀ ∈ Icc w_lo w_hi) (hw : n4RefW P ∈ Icc w_lo w_hi)
    (hb0 : 0 ≤ b_lo) (hb1 : b_hi < 1)
    (hb₀ : b₀ ∈ Icc b_lo b_hi) (hb : |signedSecondMoment P| ∈ Icc b_lo b_hi)
    (hdw : |n4RefW P - w₀| ≤ dw) (hdb : |(|signedSecondMoment P| - b₀)| ≤ db)
    (hT : 0 ≤ T)
    (ha_u : n4ParamA w_lo b_lo ≤ a_u) (hb_u : n4ParamB w_lo b_hi ≤ b_u) :
    let κ : Fin N → ℂ := n4WeightKappa N H
    let q : Fin N → ℝ := n4NodeQ N
    let g0 : Fin N → ℂ := fun j => n4ParamCharFun sgn w₀ b₀ (q j)
    let gw0 : Fin N → ℂ := fun j => n4ParamCharFunW sgn w₀ b₀ (q j)
    let gb0 : Fin N → ℂ := fun j => n4ParamCharFunB sgn w₀ b₀ (q j)
    let CH0 : ℝ := 1 + 2 * (∑ j : Fin N, κ j * g0 j ^ 4).re - 2 * gaussianCDF (H / 2)
    let dCH_dw : ℝ := 8 * (∑ j : Fin N, κ j * g0 j ^ 3 * gw0 j).re
    let dCH_db : ℝ := 8 * (∑ j : Fin N, κ j * g0 j ^ 3 * gb0 j).re
    let Dw : Fin N → ℝ := fun j => n4BoxDw b_lo b_hi a_u b_u (q j)
    let Db : Fin N → ℝ := fun j => n4BoxDb w_hi b_lo b_hi a_u b_u (q j)
    let Dww : Fin N → ℝ := fun j => n4BoxDww w_lo b_lo b_hi a_u b_u (q j)
    let Dwb : Fin N → ℝ := fun j => n4BoxDwb b_lo b_hi a_u b_u (q j)
    let Dbb : Fin N → ℝ := fun j => n4BoxDbb w_hi b_lo b_hi a_u b_u (q j)
    let Cww : ℝ := 8 * ∑ j : Fin N, ‖κ j‖ * (3 * Dw j ^ 2 + Dww j)
    let Cwb : ℝ := 8 * ∑ j : Fin N, ‖κ j‖ * (3 * Dw j * Db j + Dwb j)
    let Cbb : ℝ := 8 * ∑ j : Fin N, ‖κ j‖ * (3 * Db j ^ 2 + Dbb j)
    n4RefScoreC P hP N H - T * n4RefR P ≤
      CH0 - T * n4ParamR w₀ b₀ +
        |dCH_dw - T * n4ParamRW w₀ b₀| * dw +
        |dCH_db - T * n4ParamRB w₀ b₀| * db +
        (1 / 2) * (Cww * dw ^ 2 + 2 * Cwb * dw * db + Cbb * db ^ 2) := by
  dsimp only
  set w : ℝ := n4RefW P
  set b : ℝ := |signedSecondMoment P|
  have hsgn_abs : |sgn| = 1 := by
    rcases hsgn_branch with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have hg_eq : ∀ j : Fin N,
      marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) =
        n4ParamCharFun sgn w b (n4NodeQ N j) := by
    intro j
    obtain ⟨hp, hn⟩ := n4ParamCharFun_eq_marginalCharFun hP (n4NodeQ N j)
    rcases hsgn_branch with ⟨rfl, hβ⟩ | ⟨rfl, hβ⟩
    · exact hp hβ
    · exact hn hβ
  have hr_eq : n4RefR P = n4ParamR w b := (n4Param_eq_of_standardized hP).2.1
  -- Supporting tangent plane on `-T * r(w, b)`:
  have htan := n4ParamR_ge_tangent (lt_of_lt_of_le hw_pos hw₀.1)
    (by rw [abs_lt]; exact ⟨by linarith [hb₀.1], lt_of_le_of_lt hb₀.2 hb1⟩)
    (lt_of_lt_of_le hw_pos hw.1)
    (by rw [abs_lt]; exact ⟨by linarith [hb.1], lt_of_le_of_lt hb.2 hb1⟩)
  -- Segment Taylor expansion of `C_H(w₀ + t u, b₀ + t v)`:
  let u := w - w₀
  let v := b - b₀
  let κ : Fin N → ℂ := n4WeightKappa N H
  let q : Fin N → ℝ := n4NodeQ N
  have hq_nn : ∀ j : Fin N, 0 ≤ q j := by
    intro j
    unfold q n4NodeQ
    linarith [(n4NodeT_mem_Ioo j).1]
  let γ : Fin N → ℝ → ℂ := fun j t => n4ParamCharFun sgn (w₀ + t * u) (b₀ + t * v) (q j)
  let γ1 : Fin N → ℝ → ℂ := fun j t =>
    n4ParamCharFunW sgn (w₀ + t * u) (b₀ + t * v) (q j) * (u : ℂ) +
      n4ParamCharFunB sgn (w₀ + t * u) (b₀ + t * v) (q j) * (v : ℂ)
  let γ2 : Fin N → ℝ → ℂ := fun j t =>
    atomD2 (w₀ + t * u) (b₀ + t * v) (-sgn * q j) u v +
      atomD2 (w₀ + t * u) (-(b₀ + t * v)) (sgn * q j) u (-v)
  let F : ℝ → ℝ := fun t => 1 + 2 * (∑ j : Fin N, κ j * γ j t ^ 4).re - 2 * gaussianCDF (H / 2)
  let F1 : ℝ → ℝ := fun t => 2 * (∑ j : Fin N, κ j * (4 * γ j t ^ 3 * γ1 j t)).re
  let F2 : ℝ → ℝ := fun t =>
    2 * (∑ j : Fin N, κ j * (12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t)).re
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      w₀ + t * u ∈ Icc w_lo w_hi ∧ b₀ + t * v ∈ Icc b_lo b_hi := by
    rintro t ⟨ht0, ht1⟩
    have hwt : w₀ + t * u = (1 - t) * w₀ + t * w := by dsimp [u]; ring
    have hbt : b₀ + t * v = (1 - t) * b₀ + t * b := by dsimp [v]; ring
    rw [hwt, hbt]
    exact ⟨⟨by nlinarith [hw₀.1, hw.1], by nlinarith [hw₀.2, hw.2]⟩,
      ⟨by nlinarith [hb₀.1, hb.1], by nlinarith [hb₀.2, hb.2]⟩⟩
  have hRe_deriv : ∀ {h : ℝ → ℂ} {d : ℂ} {t : ℝ}, HasDerivAt h d t →
      HasDerivAt (fun s => (h s).re) d.re t :=
    fun hh => Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hh
  have hd_F1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F (F1 t) t := by
    intro t ht
    obtain ⟨hwt, hbt⟩ := hseg t ht
    have hsum : HasDerivAt (fun s => ∑ j : Fin N, κ j * γ j s ^ 4)
        (∑ j : Fin N, κ j * (4 * γ j t ^ 3 * γ1 j t)) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hg1 := (hasDerivAt_n4ParamCharFun_twice sgn (q := q j)
        (lt_of_lt_of_le hw_pos hwt.1)
        (by rw [abs_lt]; exact ⟨by linarith [hbt.1], lt_of_le_of_lt hbt.2 hb1⟩)).1
      exact ((hg1.pow 4).const_mul (κ j)).congr_deriv (by push_cast; dsimp [γ, γ1])
    unfold F F1
    have h1 := ((hRe_deriv hsum).const_mul 2).const_add 1
    exact (h1.sub_const (2 * gaussianCDF (H / 2))).congr_deriv (by ring)
  have hd_F2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt F1 (F2 t) t := by
    intro t ht
    obtain ⟨hwt, hbt⟩ := hseg t ht
    have hsum : HasDerivAt (fun s => ∑ j : Fin N, κ j * (4 * γ j s ^ 3 * γ1 j s))
        (∑ j : Fin N, κ j * (12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t)) t := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      obtain ⟨hg1, hg2⟩ := hasDerivAt_n4ParamCharFun_twice sgn (q := q j)
        (lt_of_lt_of_le hw_pos hwt.1)
        (by rw [abs_lt]; exact ⟨by linarith [hbt.1], lt_of_le_of_lt hbt.2 hb1⟩)
      have hp3 : HasDerivAt (fun s => 4 * γ j s ^ 3) (12 * γ j t ^ 2 * γ1 j t) t :=
        ((hg1.pow 3).const_mul 4).congr_deriv (by push_cast; dsimp [γ, γ1]; ring)
      exact ((hp3.fun_mul hg2).const_mul (κ j)).congr_deriv (by ring)
    unfold F1 F2
    exact (hRe_deriv hsum).const_mul 2
  set Cww : ℝ := 8 * ∑ j : Fin N, ‖κ j‖ *
    (3 * n4BoxDw b_lo b_hi a_u b_u (q j) ^ 2 + n4BoxDww w_lo b_lo b_hi a_u b_u (q j))
  set Cwb : ℝ := 8 * ∑ j : Fin N, ‖κ j‖ *
    (3 * n4BoxDw b_lo b_hi a_u b_u (q j) * n4BoxDb w_hi b_lo b_hi a_u b_u (q j) +
      n4BoxDwb b_lo b_hi a_u b_u (q j))
  set Cbb : ℝ := 8 * ∑ j : Fin N, ‖κ j‖ *
    (3 * n4BoxDb w_hi b_lo b_hi a_u b_u (q j) ^ 2 + n4BoxDbb w_hi b_lo b_hi a_u b_u (q j))
  have hF2_le : ∀ t ∈ Icc (0 : ℝ) 1,
      F2 t ≤ Cww * dw ^ 2 + 2 * Cwb * dw * db + Cbb * db ^ 2 := by
    intro t ht
    obtain ⟨hwt, hbt⟩ := hseg t ht
    have hwt0 : 0 < w₀ + t * u := lt_of_lt_of_le hw_pos hwt.1
    obtain ⟨_, ha_le, _, hb_le⟩ := n4ParamAB_bounds_on_box hw_pos hwt hb0 hb1 hbt
    have hu_nn : 0 ≤ dw := (abs_nonneg u).trans hdw
    have hv_nn : 0 ≤ db := (abs_nonneg v).trans hdb
    have hre_le : F2 t ≤ 2 * ∑ j : Fin N,
        ‖κ j * (12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t)‖ := by
      unfold F2
      have h1 := Complex.re_le_norm (∑ j : Fin N,
        κ j * (12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t))
      have h2 := norm_sum_le (Finset.univ : Finset (Fin N))
        (fun j => κ j * (12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t))
      linarith
    refine hre_le.trans ?_
    have hterm_le : ∀ j : Fin N,
        2 * ‖κ j * (12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t)‖ ≤
          8 * ‖κ j‖ *
            ((3 * n4BoxDw b_lo b_hi a_u b_u (q j) ^ 2 +
                n4BoxDww w_lo b_lo b_hi a_u b_u (q j)) * dw ^ 2 +
              2 * (3 * n4BoxDw b_lo b_hi a_u b_u (q j) *
                n4BoxDb w_hi b_lo b_hi a_u b_u (q j) +
                n4BoxDwb b_lo b_hi a_u b_u (q j)) * dw * db +
              (3 * n4BoxDb w_hi b_lo b_hi a_u b_u (q j) ^ 2 +
                n4BoxDbb w_hi b_lo b_hi a_u b_u (q j)) * db ^ 2) := by
      intro j
      have hγ_norm : ‖γ j t‖ ≤ 1 :=
        norm_n4ParamCharFun_le_one sgn hwt0.le (hwt.2.trans hw_hi1)
          (by rw [abs_le]; exact ⟨by linarith [hbt.1], hbt.2.trans hb1.le⟩) (q j)
      have hdw_j := norm_n4ParamCharFunW_le sgn hsgn_abs hwt0 hb0 hb1 hbt (hq_nn j)
        (ha_le.trans ha_u) (hb_le.trans hb_u)
      have hdb_j := norm_n4ParamCharFunB_le sgn hsgn_abs hwt0 hwt.2 hb0 hb1 hbt (hq_nn j)
        (ha_le.trans ha_u) (hb_le.trans hb_u)
      have hγ1_norm : ‖γ1 j t‖ ≤
          n4BoxDw b_lo b_hi a_u b_u (q j) * dw +
            n4BoxDb w_hi b_lo b_hi a_u b_u (q j) * db := by
        dsimp [γ1]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        have h1 : ‖n4ParamCharFunW sgn (w₀ + t * u) (b₀ + t * v) (q j)‖ * |u| ≤
            n4BoxDw b_lo b_hi a_u b_u (q j) * dw :=
          mul_le_mul hdw_j hdw (abs_nonneg u) ((norm_nonneg _).trans hdw_j)
        have h2 : ‖n4ParamCharFunB sgn (w₀ + t * u) (b₀ + t * v) (q j)‖ * |v| ≤
            n4BoxDb w_hi b_lo b_hi a_u b_u (q j) * db :=
          mul_le_mul hdb_j hdb (abs_nonneg v) ((norm_nonneg _).trans hdb_j)
        exact add_le_add h1 h2
      have hγ2_norm : ‖γ2 j t‖ ≤
          n4BoxDww w_lo b_lo b_hi a_u b_u (q j) * dw ^ 2 +
            2 * n4BoxDwb b_lo b_hi a_u b_u (q j) * dw * db +
            n4BoxDbb w_hi b_lo b_hi a_u b_u (q j) * db ^ 2 := by
        have hd2_raw := norm_n4ParamCharFun_d2_le sgn hsgn_abs hw_pos hwt hb0 hb1 hbt
          (hq_nn j) (ha_le.trans ha_u) (hb_le.trans hb_u) (u := u) (v := v)
        refine hd2_raw.trans ?_
        have ha_nn : 0 ≤ a_u := (n4ParamA_nonneg w_lo b_lo).trans ha_u
        have hb_nn : 0 ≤ b_u := (n4ParamB_nonneg w_lo b_hi).trans hb_u
        have h1mblo : 0 ≤ 1 - b_lo := by linarith [hb₀.1, hb₀.2, hb1]
        have h1pblo : 0 < 1 + b_lo := by linarith
        have h1pbhi : 0 < 1 + b_hi := by linarith [hb₀.1, hb₀.2]
        have h1mbhi : 0 < 1 - b_hi := by linarith
        have hwhi_nn : 0 ≤ w_hi := hw_pos.le.trans (hw₀.1.trans hw₀.2)
        have hqj_nn : 0 ≤ q j := hq_nn j
        have hdww_nn : 0 ≤ n4BoxDww w_lo b_lo b_hi a_u b_u (q j) := by
          unfold n4BoxDww; dsimp only; positivity
        have hdwb_nn : 0 ≤ n4BoxDwb b_lo b_hi a_u b_u (q j) := by
          unfold n4BoxDwb; dsimp only; positivity
        have hdbb_nn : 0 ≤ n4BoxDbb w_hi b_lo b_hi a_u b_u (q j) := by
          unfold n4BoxDbb; dsimp only; positivity
        have hu2 : u ^ 2 ≤ dw ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg u) hdw 2
        have hv2 : v ^ 2 ≤ db ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg v) hdb 2
        have huv : |u| * |v| ≤ dw * db := mul_le_mul hdw hdb (abs_nonneg v) hu_nn
        have ht1 := mul_le_mul_of_nonneg_left hu2 hdww_nn
        have ht2 := mul_le_mul_of_nonneg_left huv (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hdwb_nn)
        have ht3 := mul_le_mul_of_nonneg_left hv2 hdbb_nn
        linarith
      rw [norm_mul]
      have hγ2_1 : ‖γ j t ^ 2‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hγ_norm
      have hγ3_1 : ‖γ j t ^ 3‖ ≤ 1 := by
        rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hγ_norm
      set B1 : ℝ := n4BoxDw b_lo b_hi a_u b_u (q j) * dw + n4BoxDb w_hi b_lo b_hi a_u b_u (q j) * db
      set B2 : ℝ := n4BoxDww w_lo b_lo b_hi a_u b_u (q j) * dw ^ 2 +
        2 * n4BoxDwb b_lo b_hi a_u b_u (q j) * dw * db +
        n4BoxDbb w_hi b_lo b_hi a_u b_u (q j) * db ^ 2
      have hin : ‖12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t‖ ≤
          12 * B1 ^ 2 + 4 * B2 := by
        refine (norm_add_le _ _).trans ?_
        have ha1 : ‖12 * γ j t ^ 2 * γ1 j t ^ 2‖ ≤ 12 * B1 ^ 2 := by
          rw [norm_mul, norm_mul, show ‖(12 : ℂ)‖ = 12 by norm_num]
          have hsq1 : ‖γ1 j t ^ 2‖ ≤ B1 ^ 2 := by
            rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hγ1_norm 2
          have hp := mul_le_mul hγ2_1 hsq1 (norm_nonneg _) zero_le_one
          linarith
        have ha2 : ‖4 * γ j t ^ 3 * γ2 j t‖ ≤ 4 * B2 := by
          rw [norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
          have hp := mul_le_mul hγ3_1 hγ2_norm (norm_nonneg _) zero_le_one
          linarith
        exact add_le_add ha1 ha2
      have hmul := mul_le_mul_of_nonneg_left hin
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (κ j)))
      rw [← mul_assoc]
      refine hmul.trans (le_of_eq ?_)
      dsimp [B1, B2]
      ring
    calc
      2 * ∑ j : Fin N, ‖κ j * (12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t)‖
        = ∑ j : Fin N, 2 * ‖κ j * (12 * γ j t ^ 2 * γ1 j t ^ 2 + 4 * γ j t ^ 3 * γ2 j t)‖ :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ j : Fin N, 8 * ‖κ j‖ *
            ((3 * n4BoxDw b_lo b_hi a_u b_u (q j) ^ 2 +
                n4BoxDww w_lo b_lo b_hi a_u b_u (q j)) * dw ^ 2 +
              2 * (3 * n4BoxDw b_lo b_hi a_u b_u (q j) *
                n4BoxDb w_hi b_lo b_hi a_u b_u (q j) +
                n4BoxDwb b_lo b_hi a_u b_u (q j)) * dw * db +
              (3 * n4BoxDb w_hi b_lo b_hi a_u b_u (q j) ^ 2 +
                n4BoxDbb w_hi b_lo b_hi a_u b_u (q j)) * db ^ 2) :=
          Finset.sum_le_sum fun j _ => hterm_le j
      _ = Cww * dw ^ 2 + 2 * Cwb * dw * db + Cbb * db ^ 2 := by
          dsimp [Cww, Cwb, Cbb]
          simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
  have hc2 := c2_taylor_unit_interval hd_F1 hd_F2 hF2_le
  have hF1_val : F 1 = n4RefScoreC P hP N H := by
    unfold F n4RefScoreC
    congr 2; congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [γ, u, v]
    have hw1 : w₀ + 1 * (w - w₀) = w := by ring
    have hb1' : b₀ + 1 * (b - b₀) = b := by ring
    rw [hw1, hb1', ← hg_eq j]
  have hF0_val : F 0 =
      1 + 2 * (∑ j : Fin N, κ j * n4ParamCharFun sgn w₀ b₀ (q j) ^ 4).re -
        2 * gaussianCDF (H / 2) := by
    unfold F; dsimp [γ]; simp
  have hF1_0 : F1 0 =
      (8 * (∑ j : Fin N, κ j * n4ParamCharFun sgn w₀ b₀ (q j) ^ 3 *
          n4ParamCharFunW sgn w₀ b₀ (q j)).re) * u +
        (8 * (∑ j : Fin N, κ j * n4ParamCharFun sgn w₀ b₀ (q j) ^ 3 *
          n4ParamCharFunB sgn w₀ b₀ (q j)).re) * v := by
    unfold F1
    dsimp [γ, γ1]
    simp only [zero_mul, add_zero]
    have hsum_split :
        (∑ j : Fin N, κ j * (4 * n4ParamCharFun sgn w₀ b₀ (q j) ^ 3 *
          (n4ParamCharFunW sgn w₀ b₀ (q j) * (u : ℂ) +
            n4ParamCharFunB sgn w₀ b₀ (q j) * (v : ℂ)))) =
        (4 * (u : ℂ)) * (∑ j : Fin N, κ j * n4ParamCharFun sgn w₀ b₀ (q j) ^ 3 *
            n4ParamCharFunW sgn w₀ b₀ (q j)) +
          (4 * (v : ℂ)) * (∑ j : Fin N, κ j * n4ParamCharFun sgn w₀ b₀ (q j) ^ 3 *
            n4ParamCharFunB sgn w₀ b₀ (q j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hsum_split, Complex.add_re]
    have hre_u : ∀ z : ℂ, ((4 * (u : ℂ)) * z).re = 4 * u * z.re := by
      intro z
      have : (4 * (u : ℂ)) * z = ((4 * u : ℝ) : ℂ) * z := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hre_v : ∀ z : ℂ, ((4 * (v : ℂ)) * z).re = 4 * v * z.re := by
      intro z
      have : (4 * (v : ℂ)) * z = ((4 * v : ℝ) : ℂ) * z := by push_cast; ring
      rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [hre_u, hre_v]
    ring
  rw [hF1_val, hF0_val, hF1_0] at hc2
  have hT_tan := mul_le_mul_of_nonneg_left htan hT
  rw [← hr_eq] at hT_tan
  set dCH_dw : ℝ := 8 * (∑ j : Fin N, κ j * n4ParamCharFun sgn w₀ b₀ (q j) ^ 3 *
    n4ParamCharFunW sgn w₀ b₀ (q j)).re
  set dCH_db : ℝ := 8 * (∑ j : Fin N, κ j * n4ParamCharFun sgn w₀ b₀ (q j) ^ 3 *
    n4ParamCharFunB sgn w₀ b₀ (q j)).re
  have hlin1 : (dCH_dw - T * n4ParamRW w₀ b₀) * u ≤ |dCH_dw - T * n4ParamRW w₀ b₀| * dw := by
    calc
      (dCH_dw - T * n4ParamRW w₀ b₀) * u
        ≤ |(dCH_dw - T * n4ParamRW w₀ b₀) * u| := le_abs_self _
      _ = |dCH_dw - T * n4ParamRW w₀ b₀| * |u| := abs_mul _ _
      _ ≤ |dCH_dw - T * n4ParamRW w₀ b₀| * dw :=
        mul_le_mul_of_nonneg_left hdw (abs_nonneg _)
  have hlin2 : (dCH_db - T * n4ParamRB w₀ b₀) * v ≤ |dCH_db - T * n4ParamRB w₀ b₀| * db := by
    calc
      (dCH_db - T * n4ParamRB w₀ b₀) * v
        ≤ |(dCH_db - T * n4ParamRB w₀ b₀) * v| := le_abs_self _
      _ = |dCH_db - T * n4ParamRB w₀ b₀| * |v| := abs_mul _ _
      _ ≤ |dCH_db - T * n4ParamRB w₀ b₀| * db :=
        mul_le_mul_of_nonneg_left hdb (abs_nonneg _)
  dsimp [u, v] at hlin1 hlin2 hc2
  linarith

/-! ## 4. Whole-Domain Linear Defect Residual Bound via Hermite–Genocchi Series & Mesh -/

/-- **Whole-domain priced linear response bound (`λ_+ = λ_- = 0`, `main.tex` lines 2443–2465):**
if on a uniform `K_y`-subinterval partition of `(0, Rstar]` (`K_y ≥ 1`, `Rstar > 0`), the
midpoint Hermite–Genocchi degree-`M` series plus truncation and `(g^3, c, y)` variation minus
`λ₀ / (c_u^2 * y_{k+1})` is at most `S_H` on both positive (`σ = +1`) and negative (`σ = -1`)
branches, then for any `StandardizedLaw P` with `∀ᵐ x ∂P, |x| ≤ Rstar` in the `(w, b)` box:
`Re ∑_{j ∈ ℒ} 4 κ_j g(q_j)^3 (ψ(q_j) - g(q_j)) ≤ (1 - w_lo) λ₀ + S_H (ρ - r)`. -/
theorem n4LinearResponse_le_of_mesh {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {N K_y M : ℕ} (hKy : 0 < K_y) (ℒ : Finset (Fin N))
    {Rstar w_lo H lam0 S_H cp_m cm_m cp_u cm_u dcp dcm : ℝ}
    (rad_g aj_m aj_u : Fin N → ℝ)
    (hR_pos : 0 < Rstar)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ Rstar)
    (hw_lo : w_lo ≤ n4RefW P)
    (hlam0 : 0 ≤ lam0)
    (hcp_m : 0 ≤ cp_m ∧ cp_m ≤ Rstar) (hcm_m : 0 ≤ cm_m ∧ cm_m ≤ Rstar)
    (hcp_u : n4RefB P ≤ cp_u) (hcm_u : n4RefA P ≤ cm_u)
    (hdcp : |n4RefB P - cp_m| ≤ dcp) (hdcm : |n4RefA P - cm_m| ≤ dcm)
    (g0 : Fin N → ℂ)
    (hg_rad : ∀ j ∈ ℒ, ‖marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) - g0 j‖ ≤ rad_g j)
    (haj_m : ∀ j ∈ ℒ, ‖g0 j‖ ≤ aj_m j)
    (haj_u : ∀ j ∈ ℒ, ‖marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j)‖ ≤ aj_u j)
    (hmesh_pos : ∀ k : Fin K_y,
      let y_mid := ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)
      let y_hi := ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ)
      let dy_half := Rstar / (2 * (K_y : ℝ))
      let poly_val := (∑ j ∈ ℒ, 4 * n4WeightKappa N H j * g0 j ^ 3 *
        ∑ m ∈ Finset.range (M + 1),
          Complex.I ^ (m + 3) * (n4HGPolyB (n4NodeQ N j) Rstar m : ℂ) *
            (n4HGPolyH Rstar cp_m y_mid m : ℂ)).re
      let err_p := ∑ j ∈ ℒ, 4 * ‖n4WeightKappa N H j‖ *
        (rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) * (n4NodeQ N j ^ 3 / 6) +
          aj_m j ^ 3 *
            (n4NodeQ N j ^ 4 / 12 * dcp + n4NodeQ N j ^ 4 / 24 * dy_half +
              n4NodeQ N j ^ 3 / 6 * (n4NodeQ N j * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)))
      poly_val + err_p - lam0 / (cp_u ^ 2 * y_hi) ≤ S_H)
    (hmesh_neg : ∀ k : Fin K_y,
      let y_mid := ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)
      let y_hi := ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ)
      let dy_half := Rstar / (2 * (K_y : ℝ))
      let poly_val := (∑ j ∈ ℒ, 4 * n4WeightKappa N H j * g0 j ^ 3 *
        ∑ m ∈ Finset.range (M + 1),
          (-Complex.I) ^ (m + 3) * (n4HGPolyB (n4NodeQ N j) Rstar m : ℂ) *
            (n4HGPolyH Rstar cm_m y_mid m : ℂ)).re
      let err_m := ∑ j ∈ ℒ, 4 * ‖n4WeightKappa N H j‖ *
        (rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) * (n4NodeQ N j ^ 3 / 6) +
          aj_m j ^ 3 *
            (n4NodeQ N j ^ 4 / 12 * dcm + n4NodeQ N j ^ 4 / 24 * dy_half +
              n4NodeQ N j ^ 3 / 6 * (n4NodeQ N j * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)))
      poly_val + err_m - lam0 / (cm_u ^ 2 * y_hi) ≤ S_H) :
    (∑ j ∈ ℒ, 4 * n4WeightKappa N H j *
        marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
        (marginalCharFun P (n4NodeQ N j) -
          marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j))).re ≤
      (1 - w_lo) * lam0 + S_H * (thirdAbsoluteMoment P - n4RefR P) := by
  have hKy_pos : (0 : ℝ) < (K_y : ℝ) := Nat.cast_pos.mpr hKy
  have hq_nn : ∀ j ∈ ℒ, 0 ≤ n4NodeQ N j := by
    intro j _
    unfold n4NodeQ
    linarith [(n4NodeT_mem_Ioo j).1]
  -- Cover `y ∈ (0, Rstar]` by a mesh bin `k : Fin K_y` with `|y - y_mid| ≤ dy_half` and `y ≤ y_hi`:
  have hbin : ∀ y : ℝ, 0 < y → y ≤ Rstar →
      ∃ k : Fin K_y,
        |y - ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)| ≤ Rstar / (2 * (K_y : ℝ)) ∧
          y ≤ ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ) := by
    intro y hy0 hyR
    let idx := min (K_y - 1) ⌊y * (K_y : ℝ) / Rstar⌋₊
    have hidx_lt : idx < K_y := by
      dsimp [idx]
      exact lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hKy zero_lt_one)
    set s : ℝ := y * (K_y : ℝ) / Rstar
    have hs_nn : 0 ≤ s := by dsimp [s]; positivity
    have hs_le : s ≤ (K_y : ℝ) := by
      dsimp [s]; rw [div_le_iff₀ hR_pos]; nlinarith
    have hy_eq : y = s * Rstar / (K_y : ℝ) := by
      dsimp [s]; field_simp [hR_pos.ne', hKy_pos.ne']
    have hidx_bounds : (idx : ℝ) ≤ s ∧ s ≤ (idx : ℝ) + 1 := by
      dsimp [idx]
      rcases le_or_gt (K_y - 1) ⌊s⌋₊ with hge | hlt
      · rw [min_eq_left hge, Nat.cast_sub hKy, Nat.cast_one]
        have hfl : ((K_y - 1 : ℕ) : ℝ) ≤ s := by
          exact (Nat.cast_le.mpr hge).trans (Nat.floor_le hs_nn)
        refine ⟨by simpa [Nat.cast_sub hKy] using hfl, by linarith⟩
      · rw [min_eq_right hlt.le]
        exact ⟨Nat.floor_le hs_nn, (Nat.lt_floor_add_one s).le⟩
    refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
    · dsimp only
      rw [hy_eq]
      have hdiff : s * Rstar / (K_y : ℝ) - ((idx : ℝ) + 1 / 2) * Rstar / (K_y : ℝ) =
          (s - ((idx : ℝ) + 1 / 2)) * (Rstar / (K_y : ℝ)) := by ring
      rw [hdiff, abs_mul, abs_of_pos (div_pos hR_pos hKy_pos)]
      have habs : |s - ((idx : ℝ) + 1 / 2)| ≤ 1 / 2 := by
        rw [abs_le]; exact ⟨by linarith [hidx_bounds.1], by linarith [hidx_bounds.2]⟩
      calc
        |s - ((idx : ℝ) + 1 / 2)| * (Rstar / (K_y : ℝ))
          ≤ (1 / 2) * (Rstar / (K_y : ℝ)) := mul_le_mul_of_nonneg_right habs (by positivity)
        _ = Rstar / (2 * (K_y : ℝ)) := by ring
    · dsimp only
      rw [hy_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hidx_bounds.2 hR_pos.le) hKy_pos.le
  -- Cubic difference helper `‖a^3 - b^3‖ ≤ ‖a - b‖ * (‖a‖^2 + ‖a‖ * ‖b‖ + ‖b‖^2)`:
  have hcube_diff : ∀ a b : ℂ,
      ‖a ^ 3 - b ^ 3‖ ≤ ‖a - b‖ * (‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2) := by
    intro a b
    have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
    rw [hfac, norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc
      ‖a ^ 2 + a * b + b ^ 2‖ ≤ ‖a ^ 2 + a * b‖ + ‖b ^ 2‖ := norm_add_le _ _
      _ ≤ ‖a ^ 2‖ + ‖a * b‖ + ‖b ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = ‖a‖ ^ 2 + ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
  -- Pointwise residual bound via `re_sum_n4LinearResponse_le_priced`:
  have hpriced := re_sum_n4LinearResponse_le_priced hP hsupp ℒ (n4WeightKappa N H) (n4NodeQ N)
    (lam0 := lam0) (lamPos := 0) (lamNeg := 0) (thetaPos := 0) (thetaNeg := 0) (SH := S_H)
    hlam0 le_rfl le_rfl ?_ ?_
  · refine hpriced.trans ?_
    have hw_le : (1 - n4RefW P) * lam0 ≤ (1 - w_lo) * lam0 :=
      mul_le_mul_of_nonneg_right (by linarith) hlam0
    linarith
  · -- Positive branch `0 < y ≤ Rstar`:
    intro y hy0 hyR _
    obtain ⟨k, hdist, hy_hi⟩ := hbin y hy0 hyR
    set y_mid : ℝ := ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)
    set y_hi : ℝ := ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ)
    set dy_half : ℝ := Rstar / (2 * (K_y : ℝ))
    have hy_mid0 : 0 ≤ y_mid := by dsimp [y_mid]; positivity
    have hy_midR : y_mid ≤ Rstar := by
      dsimp [y_mid]
      have hk1 : (k.val : ℝ) + 1 / 2 ≤ (K_y : ℝ) := by
        have : k.val + 1 ≤ K_y := k.isLt
        have hc : ((k.val + 1 : ℕ) : ℝ) ≤ (K_y : ℝ) := Nat.cast_le.mpr this
        push_cast at hc; linarith
      rw [div_le_iff₀ hKy_pos]; nlinarith
    let poly_term : Fin N → ℂ := fun j =>
      ∑ m ∈ Finset.range (M + 1),
        Complex.I ^ (m + 3) * (n4HGPolyB (n4NodeQ N j) Rstar m : ℂ) *
          (n4HGPolyH Rstar cp_m y_mid m : ℂ)
    have hdiff_j : ∀ j ∈ ℒ,
        ‖4 * n4WeightKappa N H j *
            marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
            n4HermiteGenocchi (1 * n4NodeQ N j) (n4RefB P) y -
          4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j‖ ≤
          4 * ‖n4WeightKappa N H j‖ *
            (rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) * (n4NodeQ N j ^ 3 / 6) +
              aj_m j ^ 3 *
                (n4NodeQ N j ^ 4 / 12 * dcp + n4NodeQ N j ^ 4 / 24 * dy_half +
                  n4NodeQ N j ^ 3 / 6 * (n4NodeQ N j * Rstar) ^ (M + 1) /
                    ((M + 1).factorial : ℝ))) := by
      intro j hj
      set g_j := marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j)
      set q_j := n4NodeQ N j
      set r1 := n4HermiteGenocchi (1 * q_j) (n4RefB P) y
      set r2 := n4HermiteGenocchi (1 * q_j) cp_m y
      set r3 := n4HermiteGenocchi (1 * q_j) cp_m y_mid
      have hsplit :
          4 * n4WeightKappa N H j * g_j ^ 3 * r1 - 4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j =
            (4 * n4WeightKappa N H j) *
              ((g_j ^ 3 - g0 j ^ 3) * r1 +
                g0 j ^ 3 * ((r1 - r2) + (r2 - r3) + (r3 - poly_term j))) := by ring
      rw [hsplit, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb_r1 : ‖r1‖ ≤ q_j ^ 3 / 6 := by
        dsimp only [r1, q_j]
        rw [one_mul]
        have h := norm_n4HermiteGenocchi_le (n4NodeQ N j) (n4RefB P) y
        rwa [abs_of_nonneg (hq_nn j hj)] at h
      have hb_c : ‖r1 - r2‖ ≤ q_j ^ 4 / 12 * dcp := by
        dsimp only [r1, r2, q_j]
        have h := norm_n4HermiteGenocchi_sub_c_le (1 * n4NodeQ N j) cp_m (n4RefB P) y
        have hq4 : (1 * n4NodeQ N j) ^ 4 = n4NodeQ N j ^ 4 := by ring
        rw [hq4] at h
        exact h.trans (mul_le_mul_of_nonneg_left hdcp (by positivity))
      have hb_y : ‖r2 - r3‖ ≤ q_j ^ 4 / 24 * dy_half := by
        dsimp only [r2, r3, q_j]
        have h := norm_n4HermiteGenocchi_sub_y_le (1 * n4NodeQ N j) cp_m y_mid y
        have hq4 : (1 * n4NodeQ N j) ^ 4 = n4NodeQ N j ^ 4 := by ring
        rw [hq4] at h
        exact h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      have hb_tr : ‖r3 - poly_term j‖ ≤
          q_j ^ 3 / 6 * (q_j * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
        dsimp only [r3, q_j]
        have h := norm_n4HermiteGenocchi_sub_sum_le hR_pos (hq_nn j hj)
          (σ := 1) (by norm_num) hcp_m.1 hcp_m.2 hy_mid0 hy_midR M
        have hpt : (∑ m ∈ Finset.range (M + 1),
            (Complex.I * ((1 : ℝ) : ℂ)) ^ (m + 3) * (n4HGPolyB (n4NodeQ N j) Rstar m : ℂ) *
              (n4HGPolyH Rstar cp_m y_mid m : ℂ)) = poly_term j := by
          dsimp [poly_term]
          refine Finset.sum_congr rfl fun m _ => by simp
        rw [hpt] at h
        exact h
      have hg3_le : ‖g_j ^ 3 - g0 j ^ 3‖ ≤
          rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) := by
        refine (hcube_diff g_j (g0 j)).trans ?_
        have h1 := hg_rad j hj
        have h2 := haj_u j hj
        have h3 := haj_m j hj
        have hquad : ‖g_j‖ ^ 2 + ‖g_j‖ * ‖g0 j‖ + ‖g0 j‖ ^ 2 ≤
            aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2 := by
          nlinarith [norm_nonneg g_j, norm_nonneg (g0 j)]
        exact mul_le_mul h1 hquad (by positivity) ((norm_nonneg _).trans h1)
      have hg0_3 : ‖g0 j ^ 3‖ ≤ aj_m j ^ 3 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (haj_m j hj) 3
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hp1 : ‖g_j ^ 3 - g0 j ^ 3‖ * ‖r1‖ ≤
          rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) * (q_j ^ 3 / 6) :=
        mul_le_mul hg3_le hb_r1 (norm_nonneg _) (by
          have : 0 ≤ rad_g j := (norm_nonneg _).trans (hg_rad j hj)
          have : 0 ≤ aj_u j := (norm_nonneg _).trans (haj_u j hj)
          have : 0 ≤ aj_m j := (norm_nonneg _).trans (haj_m j hj)
          positivity)
      have htri3 : ‖(r1 - r2) + (r2 - r3) + (r3 - poly_term j)‖ ≤
          q_j ^ 4 / 12 * dcp + q_j ^ 4 / 24 * dy_half +
            q_j ^ 3 / 6 * (q_j * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add hb_c hb_y) hb_tr)
      have hp2 : ‖g0 j ^ 3‖ * ‖(r1 - r2) + (r2 - r3) + (r3 - poly_term j)‖ ≤
          aj_m j ^ 3 * (q_j ^ 4 / 12 * dcp + q_j ^ 4 / 24 * dy_half +
            q_j ^ 3 / 6 * (q_j * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)) :=
        mul_le_mul hg0_3 htri3 (norm_nonneg _)
          (pow_nonneg ((norm_nonneg _).trans (haj_m j hj)) 3)
      exact add_le_add hp1 hp2
    have hre_bound :
        n4SignedLinearResponse hP ℒ (n4WeightKappa N H) (n4NodeQ N) 1 (n4RefB P) y ≤
          (∑ j ∈ ℒ, 4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j).re +
            ∑ j ∈ ℒ, 4 * ‖n4WeightKappa N H j‖ *
              (rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) * (n4NodeQ N j ^ 3 / 6) +
                aj_m j ^ 3 *
                  (n4NodeQ N j ^ 4 / 12 * dcp + n4NodeQ N j ^ 4 / 24 * dy_half +
                    n4NodeQ N j ^ 3 / 6 * (n4NodeQ N j * Rstar) ^ (M + 1) /
                      ((M + 1).factorial : ℝ))) := by
      unfold n4SignedLinearResponse
      have hsub_re :
          (∑ j ∈ ℒ, 4 * n4WeightKappa N H j *
              marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
              n4HermiteGenocchi (1 * n4NodeQ N j) (n4RefB P) y).re -
            (∑ j ∈ ℒ, 4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j).re =
          (∑ j ∈ ℒ, (4 * n4WeightKappa N H j *
              marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
              n4HermiteGenocchi (1 * n4NodeQ N j) (n4RefB P) y -
            4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j)).re := by
        rw [← Complex.sub_re, Finset.sum_sub_distrib]
      have hle1 := Complex.re_le_norm (∑ j ∈ ℒ, (4 * n4WeightKappa N H j *
          marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
          n4HermiteGenocchi (1 * n4NodeQ N j) (n4RefB P) y -
        4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j))
      have hle2 := (norm_sum_le ℒ _).trans (Finset.sum_le_sum hdiff_j)
      linarith
    have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
    have hcpu_pos : 0 < cp_u := lt_of_lt_of_le hb_pos hcp_u
    have hy_hi_pos : 0 < y_hi := lt_of_lt_of_le hy0 hy_hi
    have hk0_ge : lam0 / (cp_u ^ 2 * y_hi) ≤ lam0 / (n4RefB P ^ 2 * y) := by
      refine div_le_div_of_nonneg_left hlam0 (by positivity) ?_
      exact mul_le_mul (pow_le_pow_left₀ hb_pos.le hcp_u 2) hy_hi hy0.le (by positivity)
    have hm_k := hmesh_pos k
    dsimp only at hm_k
    simp only [zero_div, add_zero]
    linarith
  · -- Negative branch `0 < y ≤ Rstar`:
    intro y hy0 hyR _
    obtain ⟨k, hdist, hy_hi⟩ := hbin y hy0 hyR
    set y_mid : ℝ := ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)
    set y_hi : ℝ := ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ)
    set dy_half : ℝ := Rstar / (2 * (K_y : ℝ))
    have hy_mid0 : 0 ≤ y_mid := by dsimp [y_mid]; positivity
    have hy_midR : y_mid ≤ Rstar := by
      dsimp [y_mid]
      have hk1 : (k.val : ℝ) + 1 / 2 ≤ (K_y : ℝ) := by
        have : k.val + 1 ≤ K_y := k.isLt
        have hc : ((k.val + 1 : ℕ) : ℝ) ≤ (K_y : ℝ) := Nat.cast_le.mpr this
        push_cast at hc; linarith
      rw [div_le_iff₀ hKy_pos]; nlinarith
    let poly_term : Fin N → ℂ := fun j =>
      ∑ m ∈ Finset.range (M + 1),
        (-Complex.I) ^ (m + 3) * (n4HGPolyB (n4NodeQ N j) Rstar m : ℂ) *
          (n4HGPolyH Rstar cm_m y_mid m : ℂ)
    have hdiff_j : ∀ j ∈ ℒ,
        ‖4 * n4WeightKappa N H j *
            marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
            n4HermiteGenocchi (-1 * n4NodeQ N j) (n4RefA P) y -
          4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j‖ ≤
          4 * ‖n4WeightKappa N H j‖ *
            (rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) * (n4NodeQ N j ^ 3 / 6) +
              aj_m j ^ 3 *
                (n4NodeQ N j ^ 4 / 12 * dcm + n4NodeQ N j ^ 4 / 24 * dy_half +
                  n4NodeQ N j ^ 3 / 6 * (n4NodeQ N j * Rstar) ^ (M + 1) /
                    ((M + 1).factorial : ℝ))) := by
      intro j hj
      set g_j := marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j)
      set q_j := n4NodeQ N j
      set r1 := n4HermiteGenocchi (-1 * q_j) (n4RefA P) y
      set r2 := n4HermiteGenocchi (-1 * q_j) cm_m y
      set r3 := n4HermiteGenocchi (-1 * q_j) cm_m y_mid
      have hsplit :
          4 * n4WeightKappa N H j * g_j ^ 3 * r1 - 4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j =
            (4 * n4WeightKappa N H j) *
              ((g_j ^ 3 - g0 j ^ 3) * r1 +
                g0 j ^ 3 * ((r1 - r2) + (r2 - r3) + (r3 - poly_term j))) := by ring
      rw [hsplit, norm_mul, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hb_r1 : ‖r1‖ ≤ q_j ^ 3 / 6 := by
        have h := norm_n4HermiteGenocchi_le (-1 * q_j) (n4RefA P) y
        rwa [abs_mul, abs_neg, abs_one, one_mul, abs_of_nonneg (hq_nn j hj)] at h
      have hb_c : ‖r1 - r2‖ ≤ q_j ^ 4 / 12 * dcm := by
        dsimp only [r1, r2, q_j]
        have h := norm_n4HermiteGenocchi_sub_c_le (-1 * n4NodeQ N j) cm_m (n4RefA P) y
        have hq4 : (-1 * n4NodeQ N j) ^ 4 = n4NodeQ N j ^ 4 := by ring
        rw [hq4] at h
        exact h.trans (mul_le_mul_of_nonneg_left hdcm (by positivity))
      have hb_y : ‖r2 - r3‖ ≤ q_j ^ 4 / 24 * dy_half := by
        dsimp only [r2, r3, q_j]
        have h := norm_n4HermiteGenocchi_sub_y_le (-1 * n4NodeQ N j) cm_m y_mid y
        have hq4 : (-1 * n4NodeQ N j) ^ 4 = n4NodeQ N j ^ 4 := by ring
        rw [hq4] at h
        exact h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
      have hb_tr : ‖r3 - poly_term j‖ ≤
          q_j ^ 3 / 6 * (q_j * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
        dsimp only [r3, q_j]
        have h := norm_n4HermiteGenocchi_sub_sum_le hR_pos (hq_nn j hj)
          (σ := -1) (by norm_num) hcm_m.1 hcm_m.2 hy_mid0 hy_midR M
        have hpt : (∑ m ∈ Finset.range (M + 1),
            (Complex.I * ((-1 : ℝ) : ℂ)) ^ (m + 3) * (n4HGPolyB (n4NodeQ N j) Rstar m : ℂ) *
              (n4HGPolyH Rstar cm_m y_mid m : ℂ)) = poly_term j := by
          dsimp [poly_term]
          refine Finset.sum_congr rfl fun m _ => ?_
          have : Complex.I * ((-1 : ℝ) : ℂ) = -Complex.I := by push_cast; ring
          rw [this]
        rw [hpt] at h
        exact h
      have hg3_le : ‖g_j ^ 3 - g0 j ^ 3‖ ≤
          rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) := by
        refine (hcube_diff g_j (g0 j)).trans ?_
        have h1 := hg_rad j hj
        have h2 := haj_u j hj
        have h3 := haj_m j hj
        have hquad : ‖g_j‖ ^ 2 + ‖g_j‖ * ‖g0 j‖ + ‖g0 j‖ ^ 2 ≤
            aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2 := by
          nlinarith [norm_nonneg g_j, norm_nonneg (g0 j)]
        exact mul_le_mul h1 hquad (by positivity) ((norm_nonneg _).trans h1)
      have hg0_3 : ‖g0 j ^ 3‖ ≤ aj_m j ^ 3 := by
        rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (haj_m j hj) 3
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have hp1 : ‖g_j ^ 3 - g0 j ^ 3‖ * ‖r1‖ ≤
          rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) * (q_j ^ 3 / 6) :=
        mul_le_mul hg3_le hb_r1 (norm_nonneg _) (by
          have : 0 ≤ rad_g j := (norm_nonneg _).trans (hg_rad j hj)
          have : 0 ≤ aj_u j := (norm_nonneg _).trans (haj_u j hj)
          have : 0 ≤ aj_m j := (norm_nonneg _).trans (haj_m j hj)
          positivity)
      have htri3 : ‖(r1 - r2) + (r2 - r3) + (r3 - poly_term j)‖ ≤
          q_j ^ 4 / 12 * dcm + q_j ^ 4 / 24 * dy_half +
            q_j ^ 3 / 6 * (q_j * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) :=
        ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add hb_c hb_y) hb_tr)
      have hp2 : ‖g0 j ^ 3‖ * ‖(r1 - r2) + (r2 - r3) + (r3 - poly_term j)‖ ≤
          aj_m j ^ 3 * (q_j ^ 4 / 12 * dcm + q_j ^ 4 / 24 * dy_half +
            q_j ^ 3 / 6 * (q_j * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)) :=
        mul_le_mul hg0_3 htri3 (norm_nonneg _)
          (pow_nonneg ((norm_nonneg _).trans (haj_m j hj)) 3)
      exact add_le_add hp1 hp2
    have hre_bound :
        n4SignedLinearResponse hP ℒ (n4WeightKappa N H) (n4NodeQ N) (-1) (n4RefA P) y ≤
          (∑ j ∈ ℒ, 4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j).re +
            ∑ j ∈ ℒ, 4 * ‖n4WeightKappa N H j‖ *
              (rad_g j * (aj_u j ^ 2 + aj_u j * aj_m j + aj_m j ^ 2) * (n4NodeQ N j ^ 3 / 6) +
                aj_m j ^ 3 *
                  (n4NodeQ N j ^ 4 / 12 * dcm + n4NodeQ N j ^ 4 / 24 * dy_half +
                    n4NodeQ N j ^ 3 / 6 * (n4NodeQ N j * Rstar) ^ (M + 1) /
                      ((M + 1).factorial : ℝ))) := by
      unfold n4SignedLinearResponse
      have hsub_re :
          (∑ j ∈ ℒ, 4 * n4WeightKappa N H j *
              marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
              n4HermiteGenocchi (-1 * n4NodeQ N j) (n4RefA P) y).re -
            (∑ j ∈ ℒ, 4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j).re =
          (∑ j ∈ ℒ, (4 * n4WeightKappa N H j *
              marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
              n4HermiteGenocchi (-1 * n4NodeQ N j) (n4RefA P) y -
            4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j)).re := by
        rw [← Complex.sub_re, Finset.sum_sub_distrib]
      have hle1 := Complex.re_le_norm (∑ j ∈ ℒ, (4 * n4WeightKappa N H j *
          marginalCharFun (n4ReferenceLaw P hP) (n4NodeQ N j) ^ 3 *
          n4HermiteGenocchi (-1 * n4NodeQ N j) (n4RefA P) y -
        4 * n4WeightKappa N H j * g0 j ^ 3 * poly_term j))
      have hle2 := (norm_sum_le ℒ _).trans (Finset.sum_le_sum hdiff_j)
      linarith
    have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
    have hcmu_pos : 0 < cm_u := lt_of_lt_of_le ha_pos hcm_u
    have hy_hi_pos : 0 < y_hi := lt_of_lt_of_le hy0 hy_hi
    have hk0_ge : lam0 / (cm_u ^ 2 * y_hi) ≤ lam0 / (n4RefA P ^ 2 * y) := by
      refine div_le_div_of_nonneg_left hlam0 (by positivity) ?_
      exact mul_le_mul (pow_le_pow_left₀ ha_pos.le hcm_u 2) hy_hi hy0.le (by positivity)
    have hm_k := hmesh_neg k
    dsimp only at hm_k
    simp only [zero_div, add_zero]
    linarith

/-- **Whole-domain `λ₀`-priced single-frequency modulus radius (`main.tex`, lines 2573–2588):**
for any `StandardizedLaw P` with `∀ᵐ x ∂P, |x| ≤ Rstar` and `w_lo ≤ n4RefW P`, if on a uniform
`K_y`-subinterval partition of `(0, Rstar]` (`K_y ≥ 1`, `Rstar > 0`), the clipped midpoint
Hermite–Genocchi modulus enclosure minus `λ₀ / (c_u^2 * y_{k+1})` is at most `Sj` on both
branches (`cp_m` and `cm_m`), then
`‖marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q‖ ≤ (1 - w_lo) * lam0 + Sj * (ρ - r)`. -/
theorem n4ModulusRadius_le_of_mesh {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {K_y M : ℕ} (hKy : 0 < K_y)
    {Rstar w_lo q lam0 Sj cp_m cm_m cp_u cm_u dcp dcm : ℝ}
    (hR_pos : 0 < Rstar)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ Rstar)
    (hw_lo : w_lo ≤ n4RefW P)
    (hq_nn : 0 ≤ q)
    (hlam0 : 0 ≤ lam0)
    (hcp_m : 0 ≤ cp_m ∧ cp_m ≤ Rstar) (hcm_m : 0 ≤ cm_m ∧ cm_m ≤ Rstar)
    (hcp_u : n4RefB P ≤ cp_u) (hcm_u : n4RefA P ≤ cm_u)
    (hdcp : |n4RefB P - cp_m| ≤ dcp) (hdcm : |n4RefA P - cm_m| ≤ dcm)
    (hmesh_pos : ∀ k : Fin K_y,
      let y_mid := ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)
      let y_hi := ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ)
      let dy_half := Rstar / (2 * (K_y : ℝ))
      let poly_norm := ‖∑ m ∈ Finset.range (M + 1),
        Complex.I ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) *
          (n4HGPolyH Rstar cp_m y_mid m : ℂ)‖
      let pad_p := q ^ 4 / 12 * dcp + q ^ 4 / 24 * dy_half +
        q ^ 3 / 6 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)
      min (q ^ 3 / 6) (poly_norm + pad_p) - lam0 / (cp_u ^ 2 * y_hi) ≤ Sj)
    (hmesh_neg : ∀ k : Fin K_y,
      let y_mid := ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)
      let y_hi := ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ)
      let dy_half := Rstar / (2 * (K_y : ℝ))
      let poly_norm := ‖∑ m ∈ Finset.range (M + 1),
        Complex.I ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) *
          (n4HGPolyH Rstar cm_m y_mid m : ℂ)‖
      let pad_m := q ^ 4 / 12 * dcm + q ^ 4 / 24 * dy_half +
        q ^ 3 / 6 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ)
      min (q ^ 3 / 6) (poly_norm + pad_m) - lam0 / (cm_u ^ 2 * y_hi) ≤ Sj) :
    ‖marginalCharFun P q - marginalCharFun (n4ReferenceLaw P hP) q‖ ≤
      (1 - w_lo) * lam0 + Sj * (thirdAbsoluteMoment P - n4RefR P) := by
  have hKy_pos : (0 : ℝ) < (K_y : ℝ) := Nat.cast_pos.mpr hKy
  have hbin : ∀ y : ℝ, 0 < y → y ≤ Rstar →
      ∃ k : Fin K_y,
        |y - ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)| ≤ Rstar / (2 * (K_y : ℝ)) ∧
          y ≤ ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ) := by
    intro y hy0 hyR
    let idx := min (K_y - 1) ⌊y * (K_y : ℝ) / Rstar⌋₊
    have hidx_lt : idx < K_y :=
      lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hKy zero_lt_one)
    set s : ℝ := y * (K_y : ℝ) / Rstar
    have hs_nn : 0 ≤ s := by dsimp [s]; positivity
    have hs_le : s ≤ (K_y : ℝ) := by dsimp [s]; rw [div_le_iff₀ hR_pos]; nlinarith
    have hy_eq : y = s * Rstar / (K_y : ℝ) := by dsimp [s]; field_simp [hR_pos.ne', hKy_pos.ne']
    have hidx_bounds : (idx : ℝ) ≤ s ∧ s ≤ (idx : ℝ) + 1 := by
      dsimp [idx]
      rcases le_or_gt (K_y - 1) ⌊s⌋₊ with hge | hlt
      · rw [min_eq_left hge, Nat.cast_sub hKy, Nat.cast_one]
        have hfl : ((K_y - 1 : ℕ) : ℝ) ≤ s := (Nat.cast_le.mpr hge).trans (Nat.floor_le hs_nn)
        exact ⟨by simpa [Nat.cast_sub hKy] using hfl, by linarith⟩
      · rw [min_eq_right hlt.le]
        exact ⟨Nat.floor_le hs_nn, (Nat.lt_floor_add_one s).le⟩
    refine ⟨⟨idx, hidx_lt⟩, ?_, ?_⟩
    · dsimp only
      rw [hy_eq]
      have hdiff : s * Rstar / (K_y : ℝ) - ((idx : ℝ) + 1 / 2) * Rstar / (K_y : ℝ) =
          (s - ((idx : ℝ) + 1 / 2)) * (Rstar / (K_y : ℝ)) := by ring
      rw [hdiff, abs_mul, abs_of_pos (div_pos hR_pos hKy_pos)]
      have habs : |s - ((idx : ℝ) + 1 / 2)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hidx_bounds.1], by linarith [hidx_bounds.2]⟩
      calc
        |s - ((idx : ℝ) + 1 / 2)| * (Rstar / (K_y : ℝ))
          ≤ (1 / 2) * (Rstar / (K_y : ℝ)) := mul_le_mul_of_nonneg_right habs (by positivity)
        _ = Rstar / (2 * (K_y : ℝ)) := by ring
    · dsimp only
      rw [hy_eq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hidx_bounds.2 hR_pos.le) hKy_pos.le
  have hpriced := norm_marginalCharFun_sub_n4ReferenceLaw_le_priced hP hsupp q
    (lam0 := lam0) (lamPos := 0) (lamNeg := 0) (thetaPos := 0) (thetaNeg := 0) (Sj := Sj)
    hlam0 le_rfl le_rfl ?_ ?_
  · refine hpriced.trans ?_
    have hw_le : (1 - n4RefW P) * lam0 ≤ (1 - w_lo) * lam0 :=
      mul_le_mul_of_nonneg_right (by linarith) hlam0
    linarith
  · intro y hy0 hyR _
    obtain ⟨k, hdist, hy_hi⟩ := hbin y hy0 hyR
    set y_mid : ℝ := ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)
    set y_hi : ℝ := ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ)
    set dy_half : ℝ := Rstar / (2 * (K_y : ℝ))
    have hy_mid0 : 0 ≤ y_mid := by dsimp [y_mid]; positivity
    have hy_midR : y_mid ≤ Rstar := by
      dsimp [y_mid]
      have hk1 : (k.val : ℝ) + 1 / 2 ≤ (K_y : ℝ) := by
        have hc : ((k.val + 1 : ℕ) : ℝ) ≤ (K_y : ℝ) := Nat.cast_le.mpr k.isLt
        push_cast at hc; linarith
      rw [div_le_iff₀ hKy_pos]; nlinarith
    set pt : ℂ := ∑ m ∈ Finset.range (M + 1),
      Complex.I ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) * (n4HGPolyH Rstar cp_m y_mid m : ℂ)
    have hnorm_le : ‖n4HermiteGenocchi q (n4RefB P) y‖ ≤
        min (q ^ 3 / 6)
          (‖pt‖ + (q ^ 4 / 12 * dcp + q ^ 4 / 24 * dy_half +
            q ^ 3 / 6 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ))) := by
      refine le_min ?_ ?_
      · have h := norm_n4HermiteGenocchi_le q (n4RefB P) y
        rwa [abs_of_nonneg hq_nn] at h
      · set r1 := n4HermiteGenocchi q (n4RefB P) y
        set r2 := n4HermiteGenocchi q cp_m y
        set r3 := n4HermiteGenocchi q cp_m y_mid
        have hsplit : r1 = pt + ((r1 - r2) + (r2 - r3) + (r3 - pt)) := by ring
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        have hb_c : ‖r1 - r2‖ ≤ q ^ 4 / 12 * dcp :=
          (norm_n4HermiteGenocchi_sub_c_le q cp_m (n4RefB P) y).trans
            (mul_le_mul_of_nonneg_left hdcp (by positivity))
        have hb_y : ‖r2 - r3‖ ≤ q ^ 4 / 24 * dy_half :=
          (norm_n4HermiteGenocchi_sub_y_le q cp_m y_mid y).trans
            (mul_le_mul_of_nonneg_left hdist (by positivity))
        have hb_tr : ‖r3 - pt‖ ≤ q ^ 3 / 6 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
          have h := norm_n4HermiteGenocchi_sub_sum_le hR_pos hq_nn
            (σ := 1) (by norm_num) hcp_m.1 hcp_m.2 hy_mid0 hy_midR M
          rw [one_mul] at h
          have hpt : (∑ m ∈ Finset.range (M + 1),
              (Complex.I * ((1 : ℝ) : ℂ)) ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) *
                (n4HGPolyH Rstar cp_m y_mid m : ℂ)) = pt := by
            dsimp [pt]; exact Finset.sum_congr rfl fun m _ => by simp
          rwa [hpt] at h
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add hb_c hb_y) hb_tr)
    have hb_pos : 0 < n4RefB P := hP.n4RefB_pos
    have hk0_ge : lam0 / (cp_u ^ 2 * y_hi) ≤ lam0 / (n4RefB P ^ 2 * y) := by
      refine div_le_div_of_nonneg_left hlam0 (by positivity) ?_
      exact mul_le_mul (pow_le_pow_left₀ hb_pos.le hcp_u 2) hy_hi hy0.le (by positivity)
    have hm_k := hmesh_pos k
    dsimp only at hm_k
    simp only [zero_div, add_zero]
    linarith
  · intro y hy0 hyR _
    obtain ⟨k, hdist, hy_hi⟩ := hbin y hy0 hyR
    set y_mid : ℝ := ((k.val : ℝ) + 1 / 2) * Rstar / (K_y : ℝ)
    set y_hi : ℝ := ((k.val : ℝ) + 1) * Rstar / (K_y : ℝ)
    set dy_half : ℝ := Rstar / (2 * (K_y : ℝ))
    have hy_mid0 : 0 ≤ y_mid := by dsimp [y_mid]; positivity
    have hy_midR : y_mid ≤ Rstar := by
      dsimp [y_mid]
      have hk1 : (k.val : ℝ) + 1 / 2 ≤ (K_y : ℝ) := by
        have hc : ((k.val + 1 : ℕ) : ℝ) ≤ (K_y : ℝ) := Nat.cast_le.mpr k.isLt
        push_cast at hc; linarith
      rw [div_le_iff₀ hKy_pos]; nlinarith
    set pt_pos : ℂ := ∑ m ∈ Finset.range (M + 1),
      Complex.I ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) * (n4HGPolyH Rstar cm_m y_mid m : ℂ)
    set pt_neg : ℂ := ∑ m ∈ Finset.range (M + 1),
      (-Complex.I) ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) * (n4HGPolyH Rstar cm_m y_mid m : ℂ)
    have hpt_conj : pt_neg = star pt_pos := by
      change pt_neg = (starRingEnd ℂ) pt_pos
      dsimp only [pt_pos, pt_neg]
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp [map_mul, map_pow]
    have hpt_norm : ‖pt_neg‖ = ‖pt_pos‖ := by rw [hpt_conj, norm_star]
    have hnorm_le : ‖n4HermiteGenocchi (-q) (n4RefA P) y‖ ≤
        min (q ^ 3 / 6)
          (‖pt_pos‖ + (q ^ 4 / 12 * dcm + q ^ 4 / 24 * dy_half +
            q ^ 3 / 6 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ))) := by
      refine le_min ?_ ?_
      · have h := norm_n4HermiteGenocchi_le (-q) (n4RefA P) y
        rwa [abs_neg, abs_of_nonneg hq_nn] at h
      · rw [← hpt_norm]
        set r1 := n4HermiteGenocchi (-q) (n4RefA P) y
        set r2 := n4HermiteGenocchi (-q) cm_m y
        set r3 := n4HermiteGenocchi (-q) cm_m y_mid
        have hsplit : r1 = pt_neg + ((r1 - r2) + (r2 - r3) + (r3 - pt_neg)) := by ring
        rw [hsplit]
        refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
        have hb_c : ‖r1 - r2‖ ≤ q ^ 4 / 12 * dcm := by
          have h := norm_n4HermiteGenocchi_sub_c_le (-q) cm_m (n4RefA P) y
          have hq4 : (-q) ^ 4 = q ^ 4 := by ring
          rw [hq4] at h
          exact h.trans (mul_le_mul_of_nonneg_left hdcm (by positivity))
        have hb_y : ‖r2 - r3‖ ≤ q ^ 4 / 24 * dy_half := by
          have h := norm_n4HermiteGenocchi_sub_y_le (-q) cm_m y_mid y
          have hq4 : (-q) ^ 4 = q ^ 4 := by ring
          rw [hq4] at h
          exact h.trans (mul_le_mul_of_nonneg_left hdist (by positivity))
        have hb_tr : ‖r3 - pt_neg‖ ≤ q ^ 3 / 6 * (q * Rstar) ^ (M + 1) / ((M + 1).factorial : ℝ) := by
          have h := norm_n4HermiteGenocchi_sub_sum_le hR_pos hq_nn
            (σ := -1) (by norm_num) hcm_m.1 hcm_m.2 hy_mid0 hy_midR M
          have hnq : (-1 : ℝ) * q = -q := by ring
          rw [hnq] at h
          have hpt : (∑ m ∈ Finset.range (M + 1),
              (Complex.I * ((-1 : ℝ) : ℂ)) ^ (m + 3) * (n4HGPolyB q Rstar m : ℂ) *
                (n4HGPolyH Rstar cm_m y_mid m : ℂ)) = pt_neg := by
            dsimp [pt_neg]
            refine Finset.sum_congr rfl fun m _ => ?_
            have : Complex.I * ((-1 : ℝ) : ℂ) = -Complex.I := by push_cast; ring
            rw [this]
          rwa [hpt] at h
        exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
          (add_le_add (add_le_add hb_c hb_y) hb_tr)
    have ha_pos : 0 < n4RefA P := hP.n4RefA_pos
    have hk0_ge : lam0 / (cm_u ^ 2 * y_hi) ≤ lam0 / (n4RefA P ^ 2 * y) := by
      refine div_le_div_of_nonneg_left hlam0 (by positivity) ?_
      exact mul_le_mul (pow_le_pow_left₀ ha_pos.le hcm_u 2) hy_hi hy0.le (by positivity)
    have hm_k := hmesh_neg k
    dsimp only at hm_k
    simp only [zero_div, add_zero]
    linarith

/-! ## 5. Degree-4 Bernstein Enclosure of the Sign-Count Cantelli Mixture -/

/-- Exact degree-4 Bernstein coefficients of `∑_{j=0}^4 C(4, j) p^j (1 - p)^{4-j} T_j`
on `p ∈ [p_a, p_b]` (`main.tex`, line 2722). -/
def bernstein4CantelliCoeff (T : Fin 5 → ℝ) (p_a p_b : ℝ) : Fin 5 → ℝ :=
  let q_a := 1 - p_a
  let q_b := 1 - p_b
  ![q_a ^ 4 * T 0 + 4 * p_a * q_a ^ 3 * T 1 + 6 * p_a ^ 2 * q_a ^ 2 * T 2 +
      4 * p_a ^ 3 * q_a * T 3 + p_a ^ 4 * T 4,
    q_a ^ 3 * q_b * T 0 + (p_b * q_a ^ 3 + 3 * p_a * q_a ^ 2 * q_b) * T 1 +
      (3 * p_a * p_b * q_a ^ 2 + 3 * p_a ^ 2 * q_a * q_b) * T 2 +
      (3 * p_a ^ 2 * p_b * q_a + p_a ^ 3 * q_b) * T 3 + p_a ^ 3 * p_b * T 4,
    q_a ^ 2 * q_b ^ 2 * T 0 + (2 * p_b * q_a ^ 2 * q_b + 2 * p_a * q_a * q_b ^ 2) * T 1 +
      (p_b ^ 2 * q_a ^ 2 + 4 * p_a * p_b * q_a * q_b + p_a ^ 2 * q_b ^ 2) * T 2 +
      (2 * p_a * p_b ^ 2 * q_a + 2 * p_a ^ 2 * p_b * q_b) * T 3 + p_a ^ 2 * p_b ^ 2 * T 4,
    q_a * q_b ^ 3 * T 0 + (3 * p_b * q_a * q_b ^ 2 + p_a * q_b ^ 3) * T 1 +
      (3 * p_b ^ 2 * q_a * q_b + 3 * p_a * p_b * q_b ^ 2) * T 2 +
      (p_b ^ 3 * q_a + 3 * p_a * p_b ^ 2 * q_b) * T 3 + p_a * p_b ^ 3 * T 4,
    q_b ^ 4 * T 0 + 4 * p_b * q_b ^ 3 * T 1 + 6 * p_b ^ 2 * q_b ^ 2 * T 2 +
      4 * p_b ^ 3 * q_b * T 3 + p_b ^ 4 * T 4]

/-- **Degree-4 Bernstein upper bound on `[p_a, p_b]`:**
if every Bernstein coefficient `bernstein4CantelliCoeff T p_a p_b m` (`m = 0..4`) is at most `B`,
then `∑_{j : Fin 5} C(4, j) p^j (1 - p)^{4-j} T_j ≤ B` for every `p ∈ [p_a, p_b]`. -/
theorem bernstein4_cantelli_le {T : Fin 5 → ℝ} {p_a p_b p B : ℝ}
    (hp : p ∈ Icc p_a p_b)
    (hB : ∀ m : Fin 5, bernstein4CantelliCoeff T p_a p_b m ≤ B) :
    (∑ j : Fin 5,
      (Nat.choose 4 j.val : ℝ) * p ^ j.val * (1 - p) ^ (4 - j.val) * T j) ≤ B := by
  have hexpand :
      (∑ j : Fin 5,
        (Nat.choose 4 j.val : ℝ) * p ^ j.val * (1 - p) ^ (4 - j.val) * T j) =
        (1 - p) ^ 4 * T 0 + 4 * p * (1 - p) ^ 3 * T 1 + 6 * p ^ 2 * (1 - p) ^ 2 * T 2 +
          4 * p ^ 3 * (1 - p) * T 3 + p ^ 4 * T 4 := by
    rw [Fin.sum_univ_five]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl, Nat.choose]
    norm_num
  rw [hexpand]
  by_cases hab : p_a = p_b
  · have hp_eq : p = p_a := le_antisymm (hp.2.trans hab.symm.le) hp.1
    rw [hp_eq]
    have h0 := hB 0
    unfold bernstein4CantelliCoeff at h0
    simpa using h0
  · have hlt : p_a < p_b := lt_of_le_of_ne (hp.1.trans hp.2) hab
    have hden : 0 < p_b - p_a := sub_pos.mpr hlt
    let s : ℝ := (p - p_a) / (p_b - p_a)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hp.1) hden.le
    have hs1 : 0 ≤ 1 - s := by
      have : 1 - s = (p_b - p) / (p_b - p_a) := by dsimp [s]; field_simp [hden.ne']; ring
      rw [this]; exact div_nonneg (sub_nonneg.mpr hp.2) hden.le
    have hp_comb : p = (1 - s) * p_a + s * p_b := by
      dsimp [s]; field_simp [hden.ne']; ring
    have hid :
        (1 - p) ^ 4 * T 0 + 4 * p * (1 - p) ^ 3 * T 1 + 6 * p ^ 2 * (1 - p) ^ 2 * T 2 +
            4 * p ^ 3 * (1 - p) * T 3 + p ^ 4 * T 4 =
          (1 - s) ^ 4 * bernstein4CantelliCoeff T p_a p_b 0 +
            4 * s * (1 - s) ^ 3 * bernstein4CantelliCoeff T p_a p_b 1 +
            6 * s ^ 2 * (1 - s) ^ 2 * bernstein4CantelliCoeff T p_a p_b 2 +
            4 * s ^ 3 * (1 - s) * bernstein4CantelliCoeff T p_a p_b 3 +
            s ^ 4 * bernstein4CantelliCoeff T p_a p_b 4 := by
      rw [hp_comb]
      unfold bernstein4CantelliCoeff
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hsum1 : (1 - s) ^ 4 + 4 * s * (1 - s) ^ 3 + 6 * s ^ 2 * (1 - s) ^ 2 +
        4 * s ^ 3 * (1 - s) + s ^ 4 = 1 := by
      calc
        (1 - s) ^ 4 + 4 * s * (1 - s) ^ 3 + 6 * s ^ 2 * (1 - s) ^ 2 +
            4 * s ^ 3 * (1 - s) + s ^ 4 = ((1 - s) + s) ^ 4 := by ring
        _ = 1 := by ring
    rw [hid]
    have m0 := mul_le_mul_of_nonneg_left (hB 0) (by positivity : 0 ≤ (1 - s) ^ 4)
    have m1 := mul_le_mul_of_nonneg_left (hB 1) (by positivity : 0 ≤ 4 * s * (1 - s) ^ 3)
    have m2 := mul_le_mul_of_nonneg_left (hB 2) (by positivity : 0 ≤ 6 * s ^ 2 * (1 - s) ^ 2)
    have m3 := mul_le_mul_of_nonneg_left (hB 3) (by positivity : 0 ≤ 4 * s ^ 3 * (1 - s))
    have m4 := mul_le_mul_of_nonneg_left (hB 4) (by positivity : 0 ≤ s ^ 4)
    linear_combination m0 + m1 + m2 + m3 + m4 + B * hsum1

/-- **Monotone subinterval sign-count Cantelli bound (`main.tex`, lines 2716–2724):**
for `P` with `p = (P : Measure ℝ).real (Ici 0) ∈ [p_a, p_b]`, if for each `j < 5` we have
`μ_lo j ≤ n4CondMeanMu P j`, `n4CondVarV P j ≤ V_hi j`, and `T_hi j ≥ 1` (when `μ_lo j ≤ H_hi / 2`)
or `T_hi j ≥ V_hi j / (V_hi j + (μ_lo j - H_hi / 2)^2)` (when `H_hi / 2 < μ_lo j`), and the
five Bernstein coefficients `bernstein4CantelliCoeff T_hi p_a p_b m` are at most `B`, then for
every `H ≤ H_hi`, `rawSumCDF P 4 H ≤ B`. -/
theorem rawSumCDF_four_le_bernstein4_cantelli {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {p_a p_b H H_hi B : ℝ} {μ_lo V_hi T_hi : Fin 5 → ℝ}
    (hp : (P : Measure ℝ).real (Ici (0 : ℝ)) ∈ Icc p_a p_b)
    (hH_le : H ≤ H_hi)
    (hμ : ∀ j : Fin 5, μ_lo j ≤ n4CondMeanMu P j.val)
    (hV : ∀ j : Fin 5, n4CondVarV P j.val ≤ V_hi j)
    (hT : ∀ j : Fin 5,
      if μ_lo j ≤ H_hi / 2 then 1 ≤ T_hi j
      else V_hi j / (V_hi j + (μ_lo j - H_hi / 2) ^ 2) ≤ T_hi j)
    (hB : ∀ m : Fin 5, bernstein4CantelliCoeff T_hi p_a p_b m ≤ B) :
    rawSumCDF P 4 H ≤ B := by
  have hmono_cdf : rawSumCDF P 4 H ≤ rawSumCDF P 4 H_hi := by
    unfold rawSumCDF
    exact measureReal_mono fun ω hω => le_trans hω hH_le
  refine hmono_cdf.trans ((rawSumCDF_four_le_signCountCantelli hP H_hi).trans ?_)
  rw [← Fin.sum_univ_eq_sum_range]
  refine le_trans ?_ (bernstein4_cantelli_le hp hB)
  obtain ⟨_, hp_ioo⟩ := n4SignMass_mem_Icc hP
  set p : ℝ := (P : Measure ℝ).real (Ici (0 : ℝ))
  refine Finset.sum_le_sum fun jf _ => ?_
  let j : ℕ := jf.val
  have hbw_nn : 0 ≤ (Nat.choose 4 j : ℝ) * p ^ j * (1 - p) ^ (4 - j) := by
    have : 0 ≤ p := hp_ioo.1.le
    have : 0 ≤ 1 - p := sub_nonneg.mpr hp_ioo.2.le
    positivity
  refine mul_le_mul_of_nonneg_left ?_ hbw_nn
  have hVj_nn : 0 ≤ n4CondVarV P j := by
    unfold n4CondVarV
    have hpos_v : 0 ≤ posSecondMoment P / p - halfAbsMean P ^ 2 / p ^ 2 := by
      have hcs := hP.halfAbsMean_sq_le_pos_prob_mul_second
      have hp_ge : (P : Measure ℝ).real (Ioi 0) ≤ p := measureReal_mono Ioi_subset_Ici_self
      have hprod : halfAbsMean P ^ 2 ≤ p * posSecondMoment P :=
        hcs.trans (mul_le_mul_of_nonneg_right hp_ge (integral_nonneg fun _ => sq_nonneg _))
      rw [sub_nonneg, div_le_div_iff₀ (pow_pos hp_ioo.1 2) hp_ioo.1]
      nlinarith [hp_ioo.1]
    have hneg_v : 0 ≤ negSecondMoment P / (1 - p) - halfAbsMean P ^ 2 / (1 - p) ^ 2 := by
      have hcs := hP.halfAbsMean_sq_le_neg_prob_mul_second
      have hcompl : p + (P : Measure ℝ).real (Iio 0) = 1 := by
        dsimp [p]; rw [← compl_Ici, measureReal_compl measurableSet_Ici, probReal_univ]; ring
      have h1mp_eq : (P : Measure ℝ).real (Iio 0) = 1 - p := by linarith
      rw [h1mp_eq] at hcs
      have h1mp_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
      rw [sub_nonneg, div_le_div_iff₀ (pow_pos h1mp_pos 2) h1mp_pos]
      nlinarith [h1mp_pos]
    positivity
  have hVhi_nn : 0 ≤ V_hi jf := hVj_nn.trans (hV jf)
  have hTj := hT jf
  by_cases hlo_le : μ_lo jf ≤ H_hi / 2
  · simp only [hlo_le, ↓reduceIte] at hTj
    split
    · exact hTj
    · next hnot =>
      have hd_pos : 0 < (n4CondMeanMu P j - H_hi / 2) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr (lt_of_not_ge hnot))
      have hle1 : n4CondVarV P j / (n4CondVarV P j + (n4CondMeanMu P j - H_hi / 2) ^ 2) ≤ 1 :=
        (div_le_one (by positivity)).mpr (by linarith)
      exact hle1.trans hTj
  · simp only [hlo_le, ↓reduceIte] at hTj
    have hlo_gt : H_hi / 2 < μ_lo jf := lt_of_not_ge hlo_le
    have hmu_gt : H_hi / 2 < n4CondMeanMu P jf.val := lt_of_lt_of_le hlo_gt (hμ jf)
    split
    · next hle_mu => exact absurd hle_mu (not_le.mpr hmu_gt)
    · next _ =>
      have hd1_pos : 0 < (μ_lo jf - H_hi / 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hlo_gt)
      have hd2_pos : 0 < (n4CondMeanMu P j - H_hi / 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr hmu_gt)
      have hd_le : (μ_lo jf - H_hi / 2) ^ 2 ≤ (n4CondMeanMu P j - H_hi / 2) ^ 2 :=
        pow_le_pow_left₀ (sub_pos.mpr hlo_gt).le (sub_le_sub_right (hμ jf) _) 2
      have hstep1 :
          n4CondVarV P j / (n4CondVarV P j + (n4CondMeanMu P j - H_hi / 2) ^ 2) ≤
            n4CondVarV P j / (n4CondVarV P j + (μ_lo jf - H_hi / 2) ^ 2) :=
        div_le_div_of_nonneg_left hVj_nn (by positivity) (by linarith)
      have hstep2 :
          n4CondVarV P j / (n4CondVarV P j + (μ_lo jf - H_hi / 2) ^ 2) ≤
            V_hi jf / (V_hi jf + (μ_lo jf - H_hi / 2) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hV jf, hd1_pos]
      exact (hstep1.trans hstep2).trans hTj

end BerryEsseen

