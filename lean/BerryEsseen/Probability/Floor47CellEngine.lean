module

public import BerryEsseen.Probability.Floor40CentralCoarse
import all BerryEsseen.Probability.Floor40CentralCoarse

/-! Moment and threshold bounds for a probability cell with a specified support radius. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

namespace Floor47CellEngine

open Floor40CentralCoarse Floor40LeftResources

/-- Rational state for a probability cell `[pl, pu]` at radial support cap `R`. -/
structure Floor47Cell where
  pl : ℚ
  pu : ℚ
  D : ℚ
  theta : ℚ
  al : ℚ
  bl : ℚ
  R : ℚ
  deriving DecidableEq, Repr

/-- Validity check for `CentralSqrtCert` against a `Floor47Cell` at general radius `R ≥ 2`. -/
def sqrtValidAt (c : Floor47Cell) (s : CentralSqrtCert) : Bool :=
  let sLo' := min (c.pl * (1 - c.pl)) (c.pu * (1 - c.pu))
  let sHi' := max (c.pl * (1 - c.pl)) (max (c.pu * (1 - c.pu))
    (if c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu then (1 / 4 : ℚ) else 0))
  let vStar := max 1 (max s.vPos s.vNeg)
  let rB_pl := (1 - 2 * s.sLo) / s.sLo_lo
  let skewB := (1 - 2 * c.pl) / s.sLo_lo
  let L3 := c.R + 2 * vStar
  let L4 := c.R ^ 2 + 2 * c.R * vStar + 3 * vStar ^ 2
  let L5 := c.R ^ 3 + 2 * c.R ^ 2 * vStar + 3 * c.R * vStar ^ 2 + 4 * vStar ^ 3
  decide (s.sLo = sLo' ∧ s.sHi = sHi' ∧ 2 ≤ c.R ∧
    0 < c.pl ∧ c.pl ≤ c.pu ∧ c.pu < 1 ∧ (c.pu ≤ 1 / 2 ∨ 1 / 2 ≤ c.pl) ∧
    0 ≤ c.D ∧ 0 ≤ c.theta ∧ c.theta ≤ 1 / 3 ∧ 0 ≤ c.al ∧ 0 ≤ c.bl ∧ 0 < c.al + c.bl ∧
    0 < s.sLo_lo ∧ s.sLo_lo ^ 2 ≤ s.sLo ∧
    0 < s.sHi_hi ∧ s.sHi ≤ s.sHi_hi ^ 2 ∧
    0 ≤ s.vPos ∧ (1 - c.pl) / c.pl ≤ s.vPos ^ 2 ∧
    0 ≤ s.vNeg ∧ c.pu / (1 - c.pu) ≤ s.vNeg ^ 2 ∧
    0 ≤ s.mLo ∧ s.mLo ^ 2 ≤ (1 - c.theta) * s.sLo ∧
    0 ≤ s.thetaThreeHalves ∧ s.thetaThreeHalves ^ 2 ≤ (1 - c.theta) ^ 3 ∧
    (3 / 2 : ℚ) * rB_pl ≤ L3 ∧
    (c.pu ≤ 1 / 2 → (3 / 2 : ℚ) * skewB ≤ L3) ∧
    2 * (1 / s.sLo - 3) ≤ L4 ∧
    2 * ((1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo)) ≤ L5)

/-- General-`R` moment and residual-charge cell (without any `Rho ≤ 6 / 5` cap). -/
def momentCellAt (c : Floor47Cell) (s : CentralSqrtCert) : CentralMomentCell :=
  let vStar := max 1 (max s.vPos s.vNeg)
  let rB_pl := (1 - 2 * s.sLo) / s.sLo_lo
  let rB_pu := (1 - 2 * s.sHi) / s.sHi_hi
  let L3 := c.R + 2 * vStar
  let L4 := c.R ^ 2 + 2 * c.R * vStar + 3 * vStar ^ 2
  let L5 := c.R ^ 3 + 2 * c.R ^ 2 * vStar + 3 * c.R * vStar ^ 2 + 4 * vStar ^ 3
  let rmin := max 1 (rB_pu - max 0 ((3 / 2) * rB_pl - 3 * min c.al c.bl) * c.theta)
  let Rho := rB_pl + (L3 - (3 / 2 - c.theta / 2) * rB_pl) * c.theta
  let betaLo := 1 - 2 * c.pu - 2 * (1 - c.pl) * c.theta
  let betaHi := 1 - 2 * c.pl + 2 * c.pu * c.theta
  let glCond := if c.pu ≤ 1 / 2
    then (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pu) / s.sHi_hi) - (c.R + 2 * s.vNeg) * c.theta
    else ((1 - 2 * c.pu) / s.sLo_lo) - (c.R + 2 * s.vNeg) * c.theta
  let glDef := (316 / 100 : ℚ) * rmin - 3 - c.D
  let gl := max glCond glDef
  let guSkew := if c.pu ≤ 1 / 2
    then let skewB := (1 - 2 * c.pl) / s.sLo_lo
      skewB + (L3 - (3 / 2 - c.theta / 2) * skewB) * c.theta
    else (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pl) / s.sHi_hi) + (c.R + 2 * s.vPos) * c.theta
  let gu := min Rho guSkew
  let g := max (-gl) gu
  let radM4 := min (c.R * Rho) (1 + ((c.R + 1) ^ 2 / (c.R + 1 / 2)) * (Rho - 1))
  let M := min ((1 - c.theta) ^ 2 * (1 / s.sLo - 3) + L4 * c.theta) radM4
  let e5Bin := (1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo)
  let radM5 := min (c.R * radM4)
    (1 + ((c.R ^ 3 + 2 * c.R ^ 2 + 3 * c.R + 3 / 2) / (c.R + 1 / 2)) * (Rho - 1))
  let eta := min ((1 - c.theta) ^ 2 * e5Bin + L5 * c.theta) (min (c.R * M) radM5)
  let dist := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - c.pu)
    (c.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
  let P0 := (6 + 2 * (3162277660 / 1000000000 : ℚ)) * s.thetaThreeHalves / s.sHi_hi * dist ^ 2
  let resD := max 0 (c.D - P0)
  let charge := max 1 (max ((3162277661 / 1000000000 - 1) * s.vPos / (3 * (c.al + c.bl)))
    ((3162277661 / 1000000000 + 1) * s.vNeg / (3 * (c.al + c.bl))))
  let dout := resD * charge
  let ml := s.mLo
  let mu := s.sHi_hi
  let p1 (A B : ℚ) : ℚ := B ^ 3 / 3 + A * B ^ 2 / 2 - A ^ 3 / 6
  let j1_c_lo := min (p1 c.al c.bl) (p1 s.vNeg c.bl)
  let j1_c_hi := p1 (min (max s.vPos c.al) s.vNeg) s.vPos
  let outer_lo := min ((c.R / 4) * c.D) ((c.R / 2) * dout / (3162277660 / 1000000000 + 1))
  let outer_hi := min ((c.R / 4) * c.D) ((c.R / 2) * dout / (3162277660 / 1000000000 - 1))
  let j1_lo := max (-M / 6) (min (ml * j1_c_lo) (mu * j1_c_lo) - outer_lo)
  let j1_hi := min (M / 2) (max 0 (mu * j1_c_hi) + outer_hi)
  let gammaL := max 0 (max gl (-gu))
  let m4_lo := max (rmin ^ 2) (1 + gammaL ^ 2)
  let ulo := j1_lo + (m4_lo - 3) / 6
  let uhi := j1_hi + (M - 3) / 6
  ⟨Rho, betaLo, betaHi, M, g, eta, 0, 0, ulo, uhi, c.al + c.bl,
    rmin, gl, gu, ml, mu, s.vPos, s.vNeg, dout⟩

/-- General-`R` outer `J₁` and completed-square charge bound. -/
private theorem outer_gapJ1_and_completed_square_of_charge_at {P : ProbabilityMeasure ℝ}
    {ι_pos ι_neg : Type*} (hP : StandardizedLaw P) (g : BoundedSupportGap P)
    (hu : g.left < 0) (hv : 0 < g.right) {R : ℝ} (hR0 : 0 ≤ R)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (G_pos : GapFamily P ι_pos) (hG_pos : ∀ i, g.right ≤ G_pos.u i ∧ G_pos.v i ≤ R)
    (G_neg : GapFamily P ι_neg) (hG_neg : ∀ j, -R ≤ G_neg.u j ∧ G_neg.v j ≤ g.left)
    {D d_out : ℝ} (hD : supportGapDefect P ≤ D)
    (hdout : (Real.sqrt 10 - 1) * centralTPos P g.right +
      (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ d_out) :
    let J1_o := G_pos.J1 + G_neg.J1
    let J2_o := G_pos.J2 + G_neg.J2
    let ρ := thirdAbsoluteMoment P
    let sqrt10m1 : ℝ := 3162277660 / 1000000000 - 1
    let sqrt10p1 : ℝ := 3162277660 / 1000000000 + 1
    (-(R / 2) * min (D / 2) (d_out / sqrt10p1) ≤ J1_o ∧
      J1_o ≤ (R / 2) * min (D / 2) (d_out / sqrt10m1)) ∧
    3 * (ρ * J1_o - J2_o) ≤
      (3 / 8 : ℝ) * ((max (ρ - g.right) 0) ^ 2 * min (D / 2) (d_out / sqrt10m1) +
        (R - ρ) ^ 2 * min (D / sqrt10p1) (d_out / sqrt10p1)) := by
  dsimp only
  have hA0 : 0 ≤ -g.left := (neg_pos.mpr hu).le
  have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
    simpa only [neg_neg] using g.measure_gap
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas
  have hG_neg' : ∀ j, -R ≤ G_neg.u j ∧ G_neg.v j ≤ -(-g.left) := by
    intro j; simpa only [neg_neg] using hG_neg j
  obtain ⟨⟨hout_lo, hout_hi⟩, _, hout_sq⟩ := hP.countable_outer_gapJ1_and_completed_square_bounds
    hA0 hv.le hgap_meas hS G_pos hG_pos G_neg hG_neg'
  have hTp_nn : 0 ≤ centralTPos P g.right :=
    (hP.central_gap_moment_bounds hA0 hv.le hgap_ae).2.2.1
  have hTn_nn : 0 ≤ centralTNeg P (-g.left) :=
    (hP.central_gap_moment_bounds hA0 hv.le hgap_ae).2.2.2.1
  have hT_sum : centralTPos P g.right + centralTNeg P (-g.left) ≤ D / 2 :=
    (hP.central_support_gap_defect_bounds g hu hv).1.trans
      (div_le_div_of_nonneg_right hD (by norm_num))
  have hm1_pos : (0 : ℝ) < 3162277660 / 1000000000 - 1 := by norm_num
  have hp1_pos : (0 : ℝ) < 3162277660 / 1000000000 + 1 := by norm_num
  have hm1_le : (3162277660 / 1000000000 - 1 : ℝ) ≤ Real.sqrt 10 - 1 := by
    linarith only [certConstSqrt10_lower]
  have hp1_le : (3162277660 / 1000000000 + 1 : ℝ) ≤ Real.sqrt 10 + 1 := by
    linarith only [certConstSqrt10_lower]
  have hTp_d2 : centralTPos P g.right ≤ D / 2 := by linarith only [hT_sum, hTn_nn]
  have hTn_d2 : centralTNeg P (-g.left) ≤ D / 2 := by linarith only [hT_sum, hTp_nn]
  have hTn_Dp1 : centralTNeg P (-g.left) ≤ D / (3162277660 / 1000000000 + 1) := by
    have h1 := hP.sqrt10_add_one_mul_centralTNeg_le_defect g hu hv
    have h2 : (3162277660 / 1000000000 + 1 : ℝ) * centralTNeg P (-g.left) ≤ D :=
      (mul_le_mul_of_nonneg_right hp1_le hTn_nn).trans (h1.trans hD)
    exact (le_div_iff₀ hp1_pos).mpr (by linarith only [h2])
  have hTp_dout : centralTPos P g.right ≤ d_out / (3162277660 / 1000000000 - 1) := by
    have h1 : 0 ≤ (Real.sqrt 10 + 1) * centralTNeg P (-g.left) := mul_nonneg (by positivity) hTn_nn
    have h2 : (3162277660 / 1000000000 - 1 : ℝ) * centralTPos P g.right ≤ d_out := by
      have hm := mul_le_mul_of_nonneg_right hm1_le hTp_nn
      linarith only [hm, hdout, h1]
    exact (le_div_iff₀ hm1_pos).mpr (by linarith only [h2])
  have hTn_dout : centralTNeg P (-g.left) ≤ d_out / (3162277660 / 1000000000 + 1) := by
    have h1 : 0 ≤ (Real.sqrt 10 - 1) * centralTPos P g.right :=
      mul_nonneg (by linarith only [hm1_pos, hm1_le]) hTp_nn
    have h2 : (3162277660 / 1000000000 + 1 : ℝ) * centralTNeg P (-g.left) ≤ d_out := by
      have hm := mul_le_mul_of_nonneg_right hp1_le hTn_nn
      linarith only [hm, hdout, h1]
    exact (le_div_iff₀ hp1_pos).mpr (by linarith only [h2])
  have hTp_min : centralTPos P g.right ≤
      min (D / 2) (d_out / (3162277660 / 1000000000 - 1)) := le_min hTp_d2 hTp_dout
  have hTn_min2 : centralTNeg P (-g.left) ≤
      min (D / 2) (d_out / (3162277660 / 1000000000 + 1)) := le_min hTn_d2 hTn_dout
  have hTn_minp : centralTNeg P (-g.left) ≤
      min (D / (3162277660 / 1000000000 + 1)) (d_out / (3162277660 / 1000000000 + 1)) :=
    le_min hTn_Dp1 hTn_dout
  have hR2 : 0 ≤ R / 2 := by positivity
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hm := mul_le_mul_of_nonneg_left hTn_min2 hR2
    linarith only [hout_lo, hm, show -R * centralTNeg P (-g.left) / 2 =
      -(R / 2 * centralTNeg P (-g.left)) by ring]
  · have hm := mul_le_mul_of_nonneg_left hTp_min hR2
    linarith only [hout_hi, hm, show R * centralTPos P g.right / 2 =
      R / 2 * centralTPos P g.right by ring]
  · have hm1 := mul_le_mul_of_nonneg_left hTp_min (sq_nonneg (max (thirdAbsoluteMoment P - g.right) 0))
    have hm2 := mul_le_mul_of_nonneg_left hTn_minp (sq_nonneg (R - thirdAbsoluteMoment P))
    linarith only [hout_sq, hm1, hm2]

/-- Actual-law moment and residual-charge enclosure for `momentCellAt c s` (without `klo/khi`). -/
structure MomentEnclosesAt (m : CentralMomentCell) (P : ProbabilityMeasure ℝ) : Prop where
  rho : thirdAbsoluteMoment P ∈ Icc (m.rmin : ℝ) (m.Rho : ℝ)
  beta : signedSecondMoment P ∈ Icc (m.betaLo : ℝ) (m.betaHi : ℝ)
  fourth : fourthMoment P ≤ (m.M : ℝ)
  gamma : thirdSignedMoment P ∈ Icc (m.gl : ℝ) (m.gu : ℝ)
  abs_gamma : |thirdSignedMoment P| ≤ (m.g : ℝ)
  fifth : fifthAbsoluteMoment P ≤ (m.eta : ℝ)
  omega : supportGapOmega P ∈ Icc (m.ulo : ℝ) (m.uhi : ℝ)
  halfAbs : halfAbsMean P ∈ Icc (m.ml : ℝ) (m.mu : ℝ)
  gap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
    -g.left ≤ (m.vNeg : ℝ) ∧ g.right ≤ (m.vPos : ℝ) ∧
    (Real.sqrt 10 - 1) * centralTPos P g.right +
      (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ (m.dout : ℝ)

private theorem gap_endpoints_and_charge_at {c : Floor47Cell} {s : CentralSqrtCert}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAt c s = true)
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hD : supportGapDefect P ≤ (c.D : ℝ))
    (hθ_act : totalCondVariance P ≤ (c.theta : ℝ))
    (g : BoundedSupportGap P) (hgL : g.left < 0) (hgR : 0 < g.right)
    (hAg : (c.al : ℝ) ≤ -g.left) (hBg : (c.bl : ℝ) ≤ g.right) :
    -g.left ≤ (s.vNeg : ℝ) ∧ g.right ≤ (s.vPos : ℝ) ∧
    (Real.sqrt 10 - 1) * centralTPos P g.right +
      (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ ((momentCellAt c s).dout : ℝ) := by
  simp only [sqrtValidAt, decide_eq_true_eq] at hs
  obtain ⟨_, hsHi_eq, _, hpl0, _, hpu1, _, _, _, hθ13, _, _, hab_pos,
    _, _, hsHi0, hsHi_sq, hvPos0, hvPos_sq, hvNeg0, hvNeg_sq,
    _, _, hth32_0, hth32_sq, _, _, _, _⟩ := hs
  let p := (P (Ioi 0) : ℝ)
  have hplR : (0 : ℝ) < c.pl := by exact_mod_cast hpl0
  have hpu1R : (c.pu : ℝ) < 1 := by exact_mod_cast hpu1
  have hθ1R : (c.theta : ℝ) ≤ 1 :=
    (by simpa using (Rat.cast_le (K := ℝ)).2 hθ13 : (c.theta : ℝ) ≤ 1 / 3).trans (by norm_num)
  have hθ_nn := totalCondVariance_nonneg P
  have hs_le_real := rightExclusion_mul_one_sub_bounds hp
  have hs_le_hi : p * (1 - p) ≤ (s.sHi : ℝ) := by
    have h2 : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ))) (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
        (if (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]
      push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu
      · have hr : (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hr)]
        norm_num
      · have hr : ¬ ((c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ)) := fun ⟨h1, h2⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1), Rat.cast_le.mp (by rw [h12]; exact h2)⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hr)]
        norm_num
    rw [h2]; exact hs_le_real.2
  have hsqrtHi_le : Real.sqrt (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hsHi0.le)).2 (by exact_mod_cast hsHi_sq)
  have hvPos_r : Real.sqrt ((1 - (c.pl : ℝ)) / c.pl) ≤ (s.vPos : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hvPos0)).2 (by
      have := (Rat.cast_le (K := ℝ)).2 hvPos_sq; push_cast at this ⊢; exact this)
  have hvNeg_r : Real.sqrt ((c.pu : ℝ) / (1 - c.pu)) ≤ (s.vNeg : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hvNeg0)).2 (by
      have := (Rat.cast_le (K := ℝ)).2 hvNeg_sq; push_cast at this ⊢; exact this)
  have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
    simpa only [neg_neg] using g.measure_gap
  have hA0 : 0 ≤ -g.left := neg_nonneg.mpr hgL.le
  obtain ⟨_, _, hlu⟩ := hP.central_gap_endpoint_bounds hA0 hgR.le hgap_meas
  have hp_real : (P : Measure ℝ).real (Ioi 0) ∈ Icc (c.pl : ℝ) (c.pu : ℝ) := by
    rw [← probMeasure_coe_eq_measureReal]; exact hp
  obtain ⟨hB_end, hA_end⟩ := hlu (c.pl : ℝ) (c.pu : ℝ) hplR hpu1R hp_real
  have hA_le : -g.left ≤ (s.vNeg : ℝ) := (hA_end (Or.inr hgR)).trans hvNeg_r
  have hB_le : g.right ≤ (s.vPos : ℝ) := hB_end.trans hvPos_r
  have hm_pos_le : posSignMeanMag P ≤ (s.vPos : ℝ) := by
    have hid : posSignMeanMag P ^ 2 = (1 - totalCondVariance P) * (1 - p) / p := by
      have hw : 1 - totalCondVariance P = (Mixture.signGap P) ^ 2 * p * (1 - p) :=
        hP.one_sub_totalCondVariance_eq
      unfold posSignMeanMag; dsimp only [p] at hw ⊢; rw [hw]
      field_simp [(hplR.trans_le hp.1).ne']
    have hpos_le : posSignMeanMag P ^ 2 ≤ (1 - (c.pl : ℝ)) / (c.pl : ℝ) := by
      rw [hid]
      calc (1 - totalCondVariance P) * (1 - p) / p ≤ 1 * (1 - p) / p :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hθ_nn])
            (sub_nonneg.mpr (hp.2.trans hpu1R.le))) (hplR.trans_le hp.1).le
        _ ≤ (1 - (c.pl : ℝ)) / (c.pl : ℝ) := by
          rw [one_mul, div_le_div_iff₀ (hplR.trans_le hp.1) hplR]; nlinarith only [hp.1]
    exact (Real.le_sqrt_of_sq_le hpos_le).trans hvPos_r
  have hm_neg_le : negSignMeanMag P ≤ (s.vNeg : ℝ) := by
    have hid : negSignMeanMag P ^ 2 = (1 - totalCondVariance P) * p / (1 - p) := by
      have hw : 1 - totalCondVariance P = (Mixture.signGap P) ^ 2 * p * (1 - p) :=
        hP.one_sub_totalCondVariance_eq
      unfold negSignMeanMag; dsimp only [p] at hw ⊢; rw [hw]
      field_simp [(sub_pos.mpr (hp.2.trans_lt hpu1R)).ne']
    have hneg_le : negSignMeanMag P ^ 2 ≤ (c.pu : ℝ) / (1 - (c.pu : ℝ)) := by
      rw [hid]
      calc (1 - totalCondVariance P) * p / (1 - p) ≤ 1 * p / (1 - p) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hθ_nn])
            (hplR.le.trans hp.1)) (sub_pos.mpr (hp.2.trans_lt hpu1R)).le
        _ ≤ (c.pu : ℝ) / (1 - (c.pu : ℝ)) := by
          rw [one_mul, div_le_div_iff₀ (sub_pos.mpr (hp.2.trans_lt hpu1R)) (sub_pos.mpr hpu1R)]
          nlinarith only [hp.2]
    exact (Real.le_sqrt_of_sq_le hneg_le).trans hvNeg_r
  have hstar : (4 - 3162277661 / 1000000000 : ℝ) / 2 ≤ pstar ∧
      pstar ≤ (4 - 3162277660 / 1000000000 : ℝ) / 2 := by
    unfold pstar; constructor <;> linarith only [certConstSqrt10_lower, certConstSqrt10_upper]
  let dist : ℝ := max 0 (max ((4 - (3162277661 / 1000000000 : ℝ)) / 2 - (c.pu : ℝ))
    ((c.pl : ℝ) - (4 - (3162277660 / 1000000000 : ℝ)) / 2))
  have hdist_le : dist ≤ |p - pstar| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · linarith only [hstar.1, hp.2, neg_le_abs (p - pstar)]
    · linarith only [hstar.2, hp.1, le_abs_self (p - pstar)]
  have hθ32_r : (s.thetaThreeHalves : ℝ) ≤ (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) := by
    have hsq : (s.thetaThreeHalves : ℝ) ^ 2 ≤ (1 - (c.theta : ℝ)) ^ 3 := by exact_mod_cast hth32_sq
    have h1mc : 0 ≤ 1 - (c.theta : ℝ) := by linarith only [hθ1R]
    have hr := Real.le_sqrt_of_sq_le hsq
    rwa [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - (c.theta : ℝ)) 3,
      ← Real.rpow_mul h1mc, show ((3 : ℕ) : ℝ) * (1 / 2 : ℝ) = (3 / 2 : ℝ) by norm_num] at hr
  have hP0_le := bernoulli_reserve_with_theta_le hP hθ_act hθ1R hs_le_hi
    (by exact_mod_cast hsHi0) hsqrtHi_le (by exact_mod_cast hth32_0) hθ32_r
    (le_max_left _ _) hdist_le
  have hab_posR : 0 < (c.al : ℝ) + (c.bl : ℝ) := by exact_mod_cast hab_pos
  have hcharge := hP.outerMoment_residual_charge_bound g hgL hgR hAg hBg hab_posR
    hm_pos_le hm_neg_le hP0_le
  let P0Q : ℚ := (6 + 2 * (3162277660 / 1000000000 : ℚ)) * s.thetaThreeHalves / s.sHi_hi *
    (max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - c.pu)
      (c.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))) ^ 2
  let resDQ : ℚ := max 0 (c.D - P0Q)
  let chargeQ : ℚ := max 1 (max ((3162277661 / 1000000000 - 1) * s.vPos / (3 * (c.al + c.bl)))
    ((3162277661 / 1000000000 + 1) * s.vNeg / (3 * (c.al + c.bl))))
  have hresD : supportGapDefect P -
      (6 + 2 * (3162277660 / 1000000000 : ℝ)) * (s.thetaThreeHalves : ℝ) / (s.sHi_hi : ℝ) * dist ^ 2 ≤
      (resDQ : ℝ) := by
    have h1 : (P0Q : ℝ) = (6 + 2 * (3162277660 / 1000000000 : ℝ)) * (s.thetaThreeHalves : ℝ) /
        (s.sHi_hi : ℝ) * dist ^ 2 := by dsimp only [P0Q, dist]; push_cast; rfl
    dsimp only [resDQ]; push_cast
    exact le_max_of_le_right (by linarith only [hD, h1])
  have hch_le : max 1 (max ((Real.sqrt 10 - 1) * (s.vPos : ℝ) / (3 * ((c.al : ℝ) + (c.bl : ℝ))))
        ((Real.sqrt 10 + 1) * (s.vNeg : ℝ) / (3 * ((c.al : ℝ) + (c.bl : ℝ))))) ≤
      (chargeQ : ℝ) := by
    dsimp only [chargeQ]; push_cast
    refine max_le (le_max_left _ _) (max_le ?_ ?_)
    · refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      gcongr; linarith only [certConstSqrt10_upper]
    · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      gcongr; linarith only [certConstSqrt10_upper]
  have hdout_def : (momentCellAt c s).dout = resDQ * chargeQ := rfl
  refine ⟨hA_le, hB_le, ?_⟩
  rw [hdout_def, Rat.cast_mul]
  have hres_nn : 0 ≤ (resDQ : ℝ) := by dsimp only [resDQ]; push_cast; exact le_max_left _ _
  have hch_nn : 0 ≤ max 1 (max ((Real.sqrt 10 - 1) * (s.vPos : ℝ) / (3 * ((c.al : ℝ) + (c.bl : ℝ))))
      ((Real.sqrt 10 + 1) * (s.vNeg : ℝ) / (3 * ((c.al : ℝ) + (c.bl : ℝ))))) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  rcases le_total 0 (supportGapDefect P -
      (6 + 2 * (3162277660 / 1000000000 : ℝ)) * (s.thetaThreeHalves : ℝ) / (s.sHi_hi : ℝ) * dist ^ 2) with hnn | hnp
  · exact hcharge.trans (mul_le_mul hresD hch_le hch_nn hres_nn)
  · have hmul_np := mul_nonpos_of_nonpos_of_nonneg hnp hch_nn
    exact (hcharge.trans hmul_np).trans (mul_nonneg hres_nn (hch_nn.trans hch_le))

/-- Soundness of `momentCellAt` at arbitrary support radius `R ≥ 2` and `[pl, pu] ⊆ (0, 1)`. -/
theorem momentCellAt_encloses {c : Floor47Cell} {s : CentralSqrtCert}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAt c s = true)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (c.R : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hD : supportGapDefect P ≤ (c.D : ℝ))
    (hθ_act : totalCondVariance P ≤ (c.theta : ℝ))
    (hgap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (c.al : ℝ) ≤ -g.left ∧ (c.bl : ℝ) ≤ g.right) :
    MomentEnclosesAt (momentCellAt c s) P := by
  have hs_saved := hs
  simp only [sqrtValidAt, decide_eq_true_eq] at hs
  obtain ⟨hsLo_eq, hsHi_eq, hR2, hpl0, hplu, hpu1, hsplit, _, hθ0, hθ13, hal0, hbl0, _,
    hsLo0, hsLo_sq, hsHi0, hsHi_sq, hvPos0, hvPos_sq, hvNeg0, hvNeg_sq,
    hm0, hm_sq, _, _, hL3r, hL3g, hL4m, hL5e⟩ := hs
  let p := (P (Ioi 0) : ℝ)
  have hRR : (2 : ℝ) ≤ c.R := by exact_mod_cast hR2
  have hR0 : (0 : ℝ) ≤ c.R := by linarith only [hRR]
  have hplR : (0 : ℝ) < c.pl := by exact_mod_cast hpl0
  have hpluR : (c.pl : ℝ) ≤ c.pu := by exact_mod_cast hplu
  have hpu1R : (c.pu : ℝ) < 1 := by exact_mod_cast hpu1
  have hθ0R : 0 ≤ (c.theta : ℝ) := by exact_mod_cast hθ0
  have hθ23R : (c.theta : ℝ) ≤ 2 / 3 :=
    (by simpa using (Rat.cast_le (K := ℝ)).2 hθ13 : (c.theta : ℝ) ≤ 1 / 3).trans (by norm_num)
  have hθ1R : (c.theta : ℝ) ≤ 1 := hθ23R.trans (by norm_num)
  have hθ_nn := totalCondVariance_nonneg P
  have hs_le_real := rightExclusion_mul_one_sub_bounds hp
  have hs_le : (s.sLo : ℝ) ≤ p * (1 - p) ∧ p * (1 - p) ≤ (s.sHi : ℝ) := by
    have h1 : (s.sLo : ℝ) = min ((c.pl : ℝ) * (1 - (c.pl : ℝ))) ((c.pu : ℝ) * (1 - (c.pu : ℝ))) := by
      rw [hsLo_eq]; push_cast; rfl
    have h2 : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ))) (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
        (if (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]
      push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu
      · have hr : (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hr)]
        norm_num
      · have hr : ¬ ((c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ)) := fun ⟨h1', h2'⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1'), Rat.cast_le.mp (by rw [h12]; exact h2')⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hr)]
        norm_num
    rw [h1, h2]; exact hs_le_real
  have hsLo_pos : 0 < (s.sLo : ℝ) := by
    have h1 : 0 < (c.pl : ℝ) * (1 - (c.pl : ℝ)) := mul_pos hplR (by linarith only [hpluR, hpu1R])
    have h2 : 0 < (c.pu : ℝ) * (1 - (c.pu : ℝ)) := mul_pos (hplR.trans_le hpluR) (sub_pos.mpr hpu1R)
    have hmin : (s.sLo : ℝ) = min ((c.pl : ℝ) * (1 - (c.pl : ℝ))) ((c.pu : ℝ) * (1 - (c.pu : ℝ))) := by
      rw [hsLo_eq]; push_cast; rfl
    rw [hmin]; exact lt_min h1 h2
  have hsLo_le14 : (s.sLo : ℝ) ≤ 1 / 4 := hs_le.1.trans (by nlinarith only [sq_nonneg (p - 1 / 2)])
  have hsHi_le14 : (s.sHi : ℝ) ≤ 1 / 4 := by
    have h1 : (c.pl : ℝ) * (1 - (c.pl : ℝ)) ≤ 1 / 4 := by nlinarith only [sq_nonneg ((c.pl : ℝ) - 1 / 2)]
    have h2 : (c.pu : ℝ) * (1 - (c.pu : ℝ)) ≤ 1 / 4 := by nlinarith only [sq_nonneg ((c.pu : ℝ) - 1 / 2)]
    have h3 : (if c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu then (1 / 4 : ℝ) else 0) ≤ 1 / 4 := by split_ifs <;> norm_num
    have hmax : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ))) (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
        (if c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]; push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]; split_ifs <;> norm_num
    rw [hmax]; exact max_le h1 (max_le h2 h3)
  have hsqrtLo_ge : (s.sLo_lo : ℝ) ≤ Real.sqrt (s.sLo : ℝ) :=
    (Real.le_sqrt (by exact_mod_cast hsLo0.le) hsLo_pos.le).2 (by exact_mod_cast hsLo_sq)
  have hsqrtHi_le : Real.sqrt (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hsHi0.le)).2 (by exact_mod_cast hsHi_sq)
  have hrB := rhoB_mem_Icc_of_s_bounds hsLo_pos hs_le hsHi_le14
    (by exact_mod_cast hsLo0) hsqrtLo_ge hsqrtHi_le
  have hrB_p_ge : (((1 - 2 * s.sHi) / s.sHi_hi : ℚ) : ℝ) ≤ rhoB p := by push_cast; exact hrB.1
  have hrB_p_le : rhoB p ≤ (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) := by push_cast; exact hrB.2
  have hsLo_le_pl : (s.sLo : ℝ) ≤ (c.pl : ℝ) * (1 - (c.pl : ℝ)) := by rw [hsLo_eq]; push_cast; exact min_le_left _ _
  have hsLo_le_pu : (s.sLo : ℝ) ≤ (c.pu : ℝ) * (1 - (c.pu : ℝ)) := by rw [hsLo_eq]; push_cast; exact min_le_right _ _
  have hsHi_ge_pl : (c.pl : ℝ) * (1 - (c.pl : ℝ)) ≤ (s.sHi : ℝ) := by
    rw [hsHi_eq]; push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]; exact le_max_left _ _
  have hsHi_ge_pu : (c.pu : ℝ) * (1 - (c.pu : ℝ)) ≤ (s.sHi : ℝ) := by
    rw [hsHi_eq]; push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
    exact (le_max_left _ _).trans (le_max_right _ _)
  obtain ⟨g, hgL, hgR, hAg, hBg⟩ := hgap
  have hgap_meas : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by
    simpa only [neg_neg] using g.measure_gap
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hgap_meas
  have hr_gap := hP.thirdAbsoluteMoment_ge_of_centralGap (A := c.al) (B := c.bl)
    (hgap_ae.mono fun x hx hx0 => hx.elim (fun h => by linarith only [h, hgL, hx0]) (fun h => hBg.trans h))
    (hgap_ae.mono fun x hx hx0 => hx.elim (fun h => by linarith only [h, hAg]) (fun h => by linarith only [h, hgR, hx0]))
  have hpow_ge := one_sub_three_halves_mul_le_rpow ⟨hθ_nn, hP.totalCondVariance_lt_one.le⟩
  have hrho_min : ((momentCellAt c s).rmin : ℝ) ≤ thirdAbsoluteMoment P := by
    have hm_eq : (momentCellAt c s).rmin = max 1 ((1 - 2 * s.sHi) / s.sHi_hi -
        max 0 ((3 / 2) * ((1 - 2 * s.sLo) / s.sLo_lo) - 3 * min c.al c.bl) * c.theta) := rfl
    rw [hm_eq]; push_cast only [Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_min,
      Rat.cast_one, Rat.cast_ofNat]
    refine max_le hP.thirdAbsoluteMoment_ge_one ?_
    have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hplR.trans_le hp.1, hp.2.trans_lt hpu1R⟩
    have h1mp := mul_le_mul_of_nonneg_right hpow_ge (rhoB_pos_of_mem_Ioo hp_ioo).le
    have hcof_le : (3 / 2 : ℝ) * rhoB p - 3 * min (c.al : ℝ) c.bl ≤
        max 0 ((3 / 2 : ℝ) * (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) - 3 * min (c.al : ℝ) c.bl) :=
      le_max_of_le_right (by linarith only [hrB_p_le])
    have hmul_th := mul_le_mul_of_nonneg_right hcof_le hθ_nn
    have hmul_th2 := mul_le_mul_of_nonneg_left hθ_act
      (le_max_left (0 : ℝ) ((3 / 2 : ℝ) * (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) - 3 * min (c.al : ℝ) c.bl))
    push_cast at hmul_th hmul_th2 hrB_p_ge ⊢
    linarith only [hr_gap, h1mp, hrB_p_ge, hmul_th, hmul_th2]
  have hvPos_r : Real.sqrt ((1 - (c.pl : ℝ)) / c.pl) ≤ (s.vPos : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hvPos0)).2 (by
      have := (Rat.cast_le (K := ℝ)).2 hvPos_sq; push_cast at this ⊢; exact this)
  have hvNeg_r : Real.sqrt ((c.pu : ℝ) / (1 - c.pu)) ≤ (s.vNeg : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hvNeg0)).2 (by
      have := (Rat.cast_le (K := ℝ)).2 hvNeg_sq; push_cast at this ⊢; exact this)
  let vStarQ : ℚ := max 1 (max s.vPos s.vNeg)
  have hvStar_ae : ∀ x : ℝ, |signMean P x| ≤ (vStarQ : ℝ) := by
    intro x
    have hm := hP.abs_signMean_le_cellStar hplR hpu1R hp x
    have hv1 : Real.sqrt ((1 - (c.pl : ℝ)) / c.pl) ≤ (vStarQ : ℝ) := by
      dsimp only [vStarQ]; push_cast; exact hvPos_r.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hv2 : Real.sqrt ((c.pu : ℝ) / (1 - c.pu)) ≤ (vStarQ : ℝ) := by
      dsimp only [vStarQ]; push_cast; exact hvNeg_r.trans ((le_max_right _ _).trans (le_max_right _ _))
    exact hm.trans (max_le hv1 hv2)
  have hL3_eq : conditionalPricingCeiling 3 (vStarQ : ℝ) (c.R : ℝ) =
      ((c.R + 2 * vStarQ : ℚ) : ℝ) := by
    norm_num [conditionalPricingCeiling, conditionalPricingKernel, Finset.sum_range_succ]
  have hL4_eq : conditionalPricingCeiling 4 (vStarQ : ℝ) (c.R : ℝ) =
      ((c.R ^ 2 + 2 * c.R * vStarQ + 3 * vStarQ ^ 2 : ℚ) : ℝ) := by
    norm_num [conditionalPricingCeiling, conditionalPricingKernel, Finset.sum_range_succ]; ring
  have hL5_eq : conditionalPricingCeiling 5 (vStarQ : ℝ) (c.R : ℝ) =
      ((c.R ^ 3 + 2 * c.R ^ 2 * vStarQ + 3 * c.R * vStarQ ^ 2 + 4 * vStarQ ^ 3 : ℚ) : ℝ) := by
    norm_num [conditionalPricingCeiling, conditionalPricingKernel, Finset.sum_range_succ]; ring
  have hRho_ub : thirdAbsoluteMoment P ≤ ((momentCellAt c s).Rho : ℝ) := by
    have hRho_eq : (momentCellAt c s).Rho =
        (1 - 2 * s.sLo) / s.sLo_lo +
          ((c.R + 2 * vStarQ) - (3 / 2 - c.theta / 2) * ((1 - 2 * s.sLo) / s.sLo_lo)) * c.theta := rfl
    rw [hRho_eq]
    have h3 := hP.abs_integral_mul_abs_pow_sub_signMean_le (j := 3) (by norm_num)
      hR0 hS hvStar_ae (isSignClassConst_const 1) (by norm_num) (by norm_num)
    simp only [one_mul] at h3
    rw [integral_sub hP.integrable_abs_cube (integrable_signMean_pow P 3),
      hP.integral_abs_signMean_cube, hL3_eq] at h3
    have ha0 : (0 : ℝ) ≤ (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) := by
      push_cast; exact div_nonneg (by linarith only [hsLo_le14]) (by exact_mod_cast hsLo0.le)
    have htr := moment_transfer_upper hθ_nn hθ_act hθ1R ha0 hrB_p_le (le_of_abs_le h3)
    have hpos_sens : 0 ≤ ((c.R + 2 * vStarQ : ℚ) : ℝ) -
        (3 / 2 - (c.theta : ℝ) / 2) * (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) := by
      have hL3r_R : (3 / 2 : ℝ) * (((1 - 2 * s.sLo) / s.sLo_lo : ℚ) : ℝ) ≤
          ((c.R + 2 * vStarQ : ℚ) : ℝ) := by simpa [vStarQ] using (Rat.cast_le (K := ℝ)).2 hL3r
      nlinarith only [hL3r_R, hθ0R, ha0]
    have hmono := mul_le_mul_of_nonneg_left hθ_act hpos_sens
    push_cast at htr hmono ⊢
    exact htr.trans (by linarith only [hmono])
  have hRmin1 : (1 : ℝ) ≤ ((momentCellAt c s).rmin : ℝ) := by
    have h1 : (momentCellAt c s).rmin = max 1 _ := rfl
    rw [h1, Rat.cast_max, Rat.cast_one]; exact le_max_left _ _
  have hbeta : signedSecondMoment P ∈ Icc ((momentCellAt c s).betaLo : ℝ)
      ((momentCellAt c s).betaHi : ℝ) := by
    have hbLo_eq : (momentCellAt c s).betaLo = 1 - 2 * c.pu - 2 * (1 - c.pl) * c.theta := rfl
    have hbHi_eq : (momentCellAt c s).betaHi = 1 - 2 * c.pl + 2 * c.pu * c.theta := rfl
    rw [hbLo_eq, hbHi_eq]
    have hp0 : 0 ≤ p := hplR.le.trans hp.1
    have hp1 : p ≤ 1 := hp.2.trans hpu1R.le
    have hlu := mul_le_mul_of_nonneg_right (sub_le_sub_left hp.1 1) hθ0R
    have hll := mul_le_mul_of_nonneg_right hp.2 hθ0R
    have z1 := mul_le_mul_of_nonneg_left hθ_act (sub_nonneg.mpr hp1)
    have z2 := mul_le_mul_of_nonneg_left hθ_act hp0
    push_cast
    exact ⟨by linarith only [hP.signedSecondMoment_ge, z1, hlu, hp.2],
      by linarith only [hP.signedSecondMoment_le, z2, hll, hp.1]⟩
  have hhalfAbs : halfAbsMean P ∈ Icc ((momentCellAt c s).ml : ℝ)
      ((momentCellAt c s).mu : ℝ) := by
    have hml_eq : (momentCellAt c s).ml = s.mLo := rfl
    have hmu_eq : (momentCellAt c s).mu = s.sHi_hi := rfl
    rw [hml_eq, hmu_eq]
    have hps_pos : 0 < p * (1 - p) := mul_pos (hplR.trans_le hp.1) (sub_pos.mpr (hp.2.trans_lt hpu1R))
    have em := (eq_div_iff hps_pos.ne').mp hP.one_sub_totalCondVariance_eq_halfAbsMean_sq_div
    change (1 - totalCondVariance P) * (p * (1 - p)) = halfAbsMean P ^ 2 at em
    have hml_le : (s.mLo : ℝ) ≤ halfAbsMean P := by
      apply (sq_le_sq₀ (by exact_mod_cast hm0) hP.halfAbsMean_pos.le).1
      have hmsq : (s.mLo : ℝ) ^ 2 ≤ (1 - (c.theta : ℝ)) * (s.sLo : ℝ) := by exact_mod_cast hm_sq
      have hm1 := mul_le_mul (sub_le_sub_left hθ_act 1) hs_le.1 hsLo_pos.le
        (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)
      nlinarith only [em, hmsq, hm1]
    have hmu_ge : halfAbsMean P ≤ (s.sHi_hi : ℝ) := by
      apply (sq_le_sq₀ hP.halfAbsMean_pos.le (by exact_mod_cast hsHi0.le)).1
      have hssq : (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) ^ 2 := by exact_mod_cast hsHi_sq
      have h1m_le1 : 1 - totalCondVariance P ≤ 1 := by linarith only [hθ_nn]
      nlinarith only [em, h1m_le1, hs_le.2, hssq, hps_pos]
    exact ⟨hml_le, hmu_ge⟩
  have hgamma : thirdSignedMoment P ∈ Icc ((momentCellAt c s).gl : ℝ)
      ((momentCellAt c s).gu : ℝ) := by
    have hgl_def : (((316 / 100 : ℚ) * (momentCellAt c s).rmin - 3 - c.D : ℚ) : ℝ) ≤
        thirdSignedMoment P := by
      have hdef : supportGapDefect P =
          (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P - 3 * supportGapJ P := rfl
      have hJ_le : supportGapJ P ≤ 1 + thirdAbsoluteMoment P :=
        hP.supportGapJ_bounds.2.2.trans_eq (add_comm _ _)
      have hsq10 : (316 / 100 : ℝ) ≤ Real.sqrt 10 :=
        (by norm_num : (316 / 100 : ℝ) ≤ 3162277660 / 1000000000).trans certConstSqrt10_lower.le
      have hrho_mul := mul_le_mul hsq10 hrho_min (by linarith only [hRmin1]) (Real.sqrt_nonneg _)
      push_cast; linarith only [hdef, hJ_le, hrho_mul, hD]
    have hgl_cond : (((if c.pu ≤ 1 / 2
        then (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pu) / s.sHi_hi) - (c.R + 2 * s.vNeg) * c.theta
        else ((1 - 2 * c.pu) / s.sLo_lo) - (c.R + 2 * s.vNeg) * c.theta : ℚ) : ℝ)) ≤
        thirdSignedMoment P := by
      by_cases hpu_half : c.pu ≤ 1 / 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpu_half)]
        have hpu_halfR : (c.pu : ℝ) ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ)).2 hpu_half
        have hh := hP.thirdSignedMoment_ge_cellLower hp.2 hpu_halfR hR0 hS hθ_act hθ1R
        have hpow_le : 1 - (3 / 2 : ℝ) * c.theta ≤ (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) :=
          one_sub_three_halves_mul_le_rpow ⟨hθ0R, hθ1R⟩
        have h1m2pu : 0 ≤ 1 - 2 * (c.pu : ℝ) := by linarith only [hpu_halfR]
        have hpu_var_pos : 0 < (c.pu : ℝ) * (1 - (c.pu : ℝ)) :=
          mul_pos (hplR.trans_le hpluR) (sub_pos.mpr hpu1R)
        have hsqrtPu_le : Real.sqrt ((c.pu : ℝ) * (1 - (c.pu : ℝ))) ≤ (s.sHi_hi : ℝ) :=
          (Real.sqrt_le_sqrt hsHi_ge_pu).trans hsqrtHi_le
        have hdiv_le : (1 - 2 * (c.pu : ℝ)) / (s.sHi_hi : ℝ) ≤
            (1 - 2 * (c.pu : ℝ)) / Real.sqrt ((c.pu : ℝ) * (1 - (c.pu : ℝ))) :=
          div_le_div_of_nonneg_left h1m2pu (Real.sqrt_pos.mpr hpu_var_pos) hsqrtPu_le
        have hdiv_nn : 0 ≤ (1 - 2 * (c.pu : ℝ)) / (s.sHi_hi : ℝ) :=
          div_nonneg h1m2pu (by exact_mod_cast hsHi0.le)
        have hmain := mul_le_mul hpow_le hdiv_le hdiv_nn (Real.rpow_nonneg (sub_nonneg.mpr hθ1R) _)
        have hcost : ((c.R : ℝ) + 2 * Real.sqrt ((c.pu : ℝ) / (1 - c.pu))) * (c.theta : ℝ) ≤
            ((c.R : ℝ) + 2 * (s.vNeg : ℝ)) * c.theta :=
          mul_le_mul_of_nonneg_right (by linarith only [hvNeg_r]) hθ0R
        push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
        linarith only [hh, hmain, hcost]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpu_half)]
        have hpl_half : 1 / 2 ≤ c.pl := Or.resolve_left hsplit hpu_half
        have hpl_halfR : 1 / 2 ≤ (c.pl : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).2 hpl_half
        have hsLo_pu : (s.sLo_lo : ℝ) ≤ Real.sqrt ((c.pu : ℝ) * (1 - (c.pu : ℝ))) :=
          hsqrtLo_ge.trans (Real.sqrt_le_sqrt hsLo_le_pu)
        have hh := hP.thirdSignedMoment_ge_cellLower_of_ge_half hpl_halfR hp.1 hp.2 hpu1R
          hR0 hS hθ_act hθ1R (by exact_mod_cast hsLo0) hsLo_pu hvNeg_r
        push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
        exact hh
    have hgu_rho : thirdSignedMoment P ≤ ((momentCellAt c s).Rho : ℝ) :=
      (le_abs_self _).trans ((abs_thirdSignedMoment_le_thirdAbsoluteMoment P).trans hRho_ub)
    have hgu_skew : thirdSignedMoment P ≤ (((if c.pu ≤ 1 / 2
        then let skewB := (1 - 2 * c.pl) / s.sLo_lo
          skewB + (c.R + 2 * vStarQ - (3 / 2 - c.theta / 2) * skewB) * c.theta
        else (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pl) / s.sHi_hi) +
          (c.R + 2 * s.vPos) * c.theta : ℚ) : ℝ)) := by
      by_cases hpu_half : c.pu ≤ 1 / 2
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hpu_half)]
        have hpu_halfR : (c.pu : ℝ) ≤ 1 / 2 := by simpa using (Rat.cast_le (K := ℝ)).2 hpu_half
        have hsLo_pl : (s.sLo_lo : ℝ) ≤ Real.sqrt ((c.pl : ℝ) * (1 - (c.pl : ℝ))) :=
          hsqrtLo_ge.trans (Real.sqrt_le_sqrt hsLo_le_pl)
        have hmonoR : (3 / 2 : ℝ) * ((1 - 2 * (c.pl : ℝ)) / (s.sLo_lo : ℝ)) ≤
            (c.R : ℝ) + 2 * (vStarQ : ℝ) := by
          have hm := (Rat.cast_le (K := ℝ)).2 (hL3g hpu_half)
          dsimp only [vStarQ]; push_cast at hm ⊢; exact hm
        have hh := hP.thirdSignedMoment_le_cellUpper_of_le_half hplR hp.1 hp.2 hpu_halfR
          hR0 hS hvStar_ae hθ_act hθ1R (by exact_mod_cast hsLo0) hsLo_pl hmonoR
        dsimp only at hh
        push_cast only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        exact hh
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hpu_half)]
        have hpl_half : 1 / 2 ≤ c.pl := Or.resolve_left hsplit hpu_half
        have hpl_halfR : 1 / 2 ≤ (c.pl : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).2 hpl_half
        have hsHi_pl : Real.sqrt ((c.pl : ℝ) * (1 - (c.pl : ℝ))) ≤ (s.sHi_hi : ℝ) :=
          (Real.sqrt_le_sqrt hsHi_ge_pl).trans hsqrtHi_le
        have hh := hP.thirdSignedMoment_le_cellUpper_of_ge_half hpl_halfR hp.1 hp.2 hpu1R
          hR0 hS hθ_act hθ23R (by exact_mod_cast hsHi0) hsHi_pl hvPos_r
        push_cast only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        exact hh
    have hgl : ((momentCellAt c s).gl : ℝ) ≤ thirdSignedMoment P := by
      have hgl_eq : (momentCellAt c s).gl = max _ _ := rfl
      rw [hgl_eq, Rat.cast_max]; exact max_le hgl_cond hgl_def
    have hgu : thirdSignedMoment P ≤ ((momentCellAt c s).gu : ℝ) := by
      have hgu_eq : (momentCellAt c s).gu = min _ _ := rfl
      rw [hgu_eq, Rat.cast_min]; exact le_min hgu_rho hgu_skew
    exact ⟨hgl, hgu⟩
  have habs_gamma : |thirdSignedMoment P| ≤ ((momentCellAt c s).g : ℝ) := by
    have hg_eq : (momentCellAt c s).g = max (-(momentCellAt c s).gl) (momentCellAt c s).gu := rfl
    rw [hg_eq, Rat.cast_max, Rat.cast_neg]
    exact abs_le.mpr
      ⟨by linarith only [hgamma.1, le_max_left (-((momentCellAt c s).gl : ℝ)) ((momentCellAt c s).gu : ℝ)],
       hgamma.2.trans (le_max_right _ _)⟩
  have h4 := integrable_fourth_of_ae_abs_le hS
  have h5 := integrable_abs_pow_of_ae_abs_le hS 5
  have hM : fourthMoment P ≤ ((momentCellAt c s).M : ℝ) := by
    have hM_eq : (momentCellAt c s).M =
        min ((1 - c.theta) ^ 2 * (1 / s.sLo - 3) +
            (c.R ^ 2 + 2 * c.R * vStarQ + 3 * vStarQ ^ 2) * c.theta)
          (min (c.R * (momentCellAt c s).Rho)
            (1 + ((c.R + 1) ^ 2 / (c.R + 1 / 2)) * ((momentCellAt c s).Rho - 1))) := rfl
    rw [hM_eq, Rat.cast_min]
    refine le_min ?_ ?_
    · have hm4 : m4Binary (p * (1 - p)) ≤ ((1 / s.sLo - 3 : ℚ) : ℝ) := by
        unfold m4Binary; push_cast
        exact sub_le_sub_right (one_div_le_one_div_of_le hsLo_pos hs_le.1) 3
      have hceil4 : 2 * ((1 / s.sLo - 3 : ℚ) : ℝ) ≤
          conditionalPricingCeiling 4 (vStarQ : ℝ) (c.R : ℝ) := by
        rw [hL4_eq]; simpa [vStarQ] using (Rat.cast_le (K := ℝ)).2 hL4m
      have hcu := hP.fourthMoment_le_cellUpper hR0 hS hvStar_ae hm4 hceil4 hθ_act
      rw [hL4_eq] at hcu; push_cast at hcu ⊢; exact hcu
    · have hrad := hP.fourthMoment_le_compensatedRadialM4 hS hRho_ub
      unfold compensatedRadialM4 at hrad
      push_cast; exact hrad
  have heta : fifthAbsoluteMoment P ≤ ((momentCellAt c s).eta : ℝ) := by
    have heta_eq : (momentCellAt c s).eta =
        min ((1 - c.theta) ^ 2 * ((1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo)) +
            (c.R ^ 3 + 2 * c.R ^ 2 * vStarQ + 3 * c.R * vStarQ ^ 2 + 4 * vStarQ ^ 3) * c.theta)
          (min (c.R * (momentCellAt c s).M)
            (min (c.R * min (c.R * (momentCellAt c s).Rho)
                (1 + ((c.R + 1) ^ 2 / (c.R + 1 / 2)) * ((momentCellAt c s).Rho - 1)))
              (1 + ((c.R ^ 3 + 2 * c.R ^ 2 + 3 * c.R + 3 / 2) / (c.R + 1 / 2)) *
                ((momentCellAt c s).Rho - 1)))) := rfl
    rw [heta_eq, Rat.cast_min, Rat.cast_min]
    refine le_min ?_ (le_min ?_ ?_)
    · have hs_mem : p * (1 - p) ∈ Ioc (0 : ℝ) (1 / 4) :=
        ⟨hsLo_pos.trans_le hs_le.1, hs_le.2.trans hsHi_le14⟩
      have hsLo_mem : (s.sLo : ℝ) ∈ Ioc (0 : ℝ) (1 / 4) := ⟨hsLo_pos, hsLo_le14⟩
      have he5_anti := strictAntiOn_e5Binary.antitoneOn hsLo_mem hs_mem hs_le.1
      have he5_lo : e5Binary (s.sLo : ℝ) ≤
          (((1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo) : ℚ) : ℝ) := by
        unfold e5Binary; rw [rpow_three_halves_eq_mul_sqrt hsLo_pos.le]; push_cast
        exact div_le_div_of_nonneg_left (by nlinarith only [hsLo_pos, hsLo_le14])
          (mul_pos hsLo_pos (by exact_mod_cast hsLo0))
          (mul_le_mul_of_nonneg_left hsqrtLo_ge hsLo_pos.le)
      have hceil5 : 2 * (((1 - 4 * s.sLo + 2 * s.sLo ^ 2) / (s.sLo * s.sLo_lo) : ℚ) : ℝ) ≤
          conditionalPricingCeiling 5 (vStarQ : ℝ) (c.R : ℝ) := by
        rw [hL5_eq]; simpa [vStarQ] using (Rat.cast_le (K := ℝ)).2 hL5e
      have hcu := hP.fifthAbsoluteMoment_le_cellUpper hR0 hS hvStar_ae
        (he5_anti.trans he5_lo) hceil5 hθ_act
      rw [hL5_eq] at hcu; push_cast at hcu ⊢; exact hcu
    · have h5_le_4 : fifthAbsoluteMoment P ≤ (c.R : ℝ) * fourthMoment P := by
        unfold fifthAbsoluteMoment fourthMoment
        rw [← integral_const_mul]
        refine integral_mono_ae h5 (h4.const_mul _) ?_
        filter_upwards [hS] with x hx
        have hx5 : |x| ^ 5 = |x| * x ^ 4 := by
          rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, ← sq_abs x]; ring
        rw [hx5]; exact mul_le_mul_of_nonneg_right hx (by positivity)
      push_cast; exact h5_le_4.trans (mul_le_mul_of_nonneg_left hM hR0)
    · have hrad := hP.fifthAbsoluteMoment_le_compensatedRadialM5 hS hRho_ub
      unfold compensatedRadialM5 compensatedRadialM4 at hrad
      push_cast; exact hrad
  obtain ⟨hA_le, hB_le, hdout_le⟩ :=
    gap_endpoints_and_charge_at hP hs_saved hp hD hθ_act g hgL hgR hAg hBg
  have homega : supportGapOmega P ∈ Icc ((momentCellAt c s).ulo : ℝ)
      ((momentCellAt c s).uhi : ℝ) := by
    have hA0 : 0 ≤ -g.left := neg_nonneg.mpr hgL.le
    let gammaLQ : ℚ := max 0 (max (momentCellAt c s).gl (-(momentCellAt c s).gu))
    have h4_ge_gl : 1 + (gammaLQ : ℝ) ^ 2 ≤ fourthMoment P := by
      have h1g : 1 + thirdSignedMoment P ^ 2 ≤ fourthMoment P := by
        set γ := thirdSignedMoment P
        have hsq_nn : 0 ≤ ∫ x : ℝ, (x ^ 2 - γ * x - 1) ^ 2 ∂(P : Measure ℝ) :=
          integral_nonneg fun _ => sq_nonneg _
        have hi3 : Integrable (fun x : ℝ => x ^ 3) (P : Measure ℝ) := hP.integrable_cube
        have hi2 : Integrable (fun x : ℝ => x ^ 2) (P : Measure ℝ) := hP.integrable_sq
        have hi1 : Integrable (fun x : ℝ => x) (P : Measure ℝ) := hP.integrable_id
        have hi_10 : Integrable (fun x : ℝ => (2 * γ) * x + 1) (P : Measure ℝ) :=
          (hi1.const_mul _).add (integrable_const 1)
        have hi_21 : Integrable (fun x : ℝ => (γ ^ 2 - 2) * x ^ 2 + ((2 * γ) * x + 1)) (P : Measure ℝ) :=
          (hi2.const_mul _).add hi_10
        have hi_tail : Integrable (fun x : ℝ => (-2 * γ) * x ^ 3 +
            ((γ ^ 2 - 2) * x ^ 2 + ((2 * γ) * x + 1))) (P : Measure ℝ) :=
          (hi3.const_mul _).add hi_21
        have heq : (fun x : ℝ => (x ^ 2 - γ * x - 1) ^ 2) =
            fun x : ℝ => x ^ 4 + ((-2 * γ) * x ^ 3 + ((γ ^ 2 - 2) * x ^ 2 + ((2 * γ) * x + 1))) := by
          ext x; ring
        rw [heq, integral_add h4 hi_tail, integral_add (hi3.const_mul _) hi_21,
          integral_add (hi2.const_mul _) hi_10, integral_add (hi1.const_mul _) (integrable_const 1),
          integral_const_mul, integral_const_mul, integral_const_mul,
          integral_const, probReal_univ, smul_eq_mul, mul_one,
          hP.second_moment_one, hP.mean_zero] at hsq_nn
        change 0 ≤ fourthMoment P + ((-2 * γ) * γ + ((γ ^ 2 - 2) * 1 + ((2 * γ) * 0 + 1))) at hsq_nn
        linarith only [hsq_nn]
      have hγL_abs : (gammaLQ : ℝ) ≤ |thirdSignedMoment P| := by
        dsimp only [gammaLQ]; push_cast
        refine max_le (abs_nonneg _) (max_le ?_ ?_)
        · exact hgamma.1.trans (le_abs_self _)
        · exact (neg_le_neg hgamma.2).trans (neg_le_abs _)
      have hγL_nn : 0 ≤ (gammaLQ : ℝ) := by dsimp only [gammaLQ]; push_cast; exact le_max_left _ _
      have hsq : (gammaLQ : ℝ) ^ 2 ≤ thirdSignedMoment P ^ 2 := by
        rw [← sq_abs (thirdSignedMoment P)]
        exact (sq_le_sq₀ hγL_nn (abs_nonneg _)).2 hγL_abs
      linarith only [h1g, hsq]
    have h4_ge_rmin : ((momentCellAt c s).rmin : ℝ) ^ 2 ≤ fourthMoment P := by
      have hsq : ((momentCellAt c s).rmin : ℝ) ^ 2 ≤ thirdAbsoluteMoment P ^ 2 :=
        (sq_le_sq₀ (by linarith only [hRmin1]) hP.thirdAbsoluteMoment_pos.le).2 hrho_min
      linarith only [hsq, hP.fourthMoment_sub_rho_sq_nonneg h4]
    have hm4_lo : ((max ((momentCellAt c s).rmin ^ 2) (1 + gammaLQ ^ 2) : ℚ) : ℝ) ≤
        fourthMoment P := by push_cast; exact max_le h4_ge_rmin h4_ge_gl
    let G := boundedSupportGaps P
    let F := G.restrict {i | i ≠ g}
    let s_pos : Set {i | i ≠ g} := {i | g.right ≤ F.u i}
    have hsplit_sum : G.J1 = G.charge1 g + ((F.restrict s_pos).J1 + (F.restrict s_posᶜ).J1) :=
      split_gap_sum G.charge1 (G.summable_charge1 hP h4) g s_pos
    have hpos_i : ∀ i : s_pos, g.right ≤ (F.restrict s_pos).u i ∧ (F.restrict s_pos).v i ≤ (c.R : ℝ) :=
      fun i => ⟨i.property, (boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).2⟩
    have hneg_i : ∀ i : ↥(s_posᶜ), -(c.R : ℝ) ≤ (F.restrict s_posᶜ).u i ∧
        (F.restrict s_posᶜ).v i ≤ g.left := by
      intro i
      refine ⟨(boundedSupportGap_endpoints_of_ae_abs_le hS i.val.val).1, ?_⟩
      rcases G.other_gap_side (fun t => t.left_lt_right) i.val.property with hh | hh
      · exact hh
      · exact False.elim (i.property hh)
    have hout_charge := outer_gapJ1_and_completed_square_of_charge_at hP g hgL hgR hR0 hS
      (F.restrict s_pos) hpos_i (F.restrict s_posᶜ) hneg_i hD hdout_le
    dsimp only at hout_charge
    have hcent_eq : G.charge1 g = halfAbsMean P * centralGapP1 (-g.left) g.right := by
      simpa [G, GapFamily.charge1, GapFamily.tau, boundedSupportGaps] using
        (central_gap_J1_J2_eq hA0 hgR.le hgap_meas (thirdAbsoluteMoment P)).1
    have hAg_mem : -g.left ∈ Icc (c.al : ℝ) (s.vNeg : ℝ) := ⟨hAg, hA_le⟩
    have hBg_mem : g.right ∈ Icc (c.bl : ℝ) (s.vPos : ℝ) := ⟨hBg, hB_le⟩
    have halR : 0 ≤ (c.al : ℝ) := by exact_mod_cast hal0
    have hblR : 0 ≤ (c.bl : ℝ) := by exact_mod_cast hbl0
    have hP1_lo := centralGapP1_ge_rect_min halR hblR hAg_mem hBg_mem
    have hP1_hi := centralGapP1_le_clipped_max halR hblR hAg_mem hBg_mem
    let p1 (A B : ℚ) : ℚ := B ^ 3 / 3 + A * B ^ 2 / 2 - A ^ 3 / 6
    have hp1_eq : ∀ A B : ℚ, ((p1 A B : ℚ) : ℝ) = centralGapP1 (A : ℝ) (B : ℝ) := by
      intro A B; dsimp only [p1]; unfold centralGapP1; push_cast; ring
    let j1_c_loQ : ℚ := min (p1 c.al c.bl) (p1 s.vNeg c.bl)
    let j1_c_hiQ : ℚ := p1 (min (max s.vPos c.al) s.vNeg) s.vPos
    have hj1c_lo : (j1_c_loQ : ℝ) ≤ centralGapP1 (-g.left) g.right := by
      dsimp only [j1_c_loQ]; rw [Rat.cast_min, hp1_eq, hp1_eq]; exact hP1_lo
    have hj1c_hi : centralGapP1 (-g.left) g.right ≤ (j1_c_hiQ : ℝ) := by
      dsimp only [j1_c_hiQ]
      have : ((min (max s.vPos c.al) s.vNeg : ℚ) : ℝ) = min (max (s.vPos : ℝ) c.al) s.vNeg := by
        push_cast only [Rat.cast_min, Rat.cast_max]
      rw [hp1_eq, this]; exact hP1_hi
    have hm_nn : 0 ≤ halfAbsMean P := hP.halfAbsMean_pos.le
    have hml_eq : ((momentCellAt c s).ml : ℝ) = s.mLo := rfl
    have hmu_eq : ((momentCellAt c s).mu : ℝ) = s.sHi_hi := rfl
    have hcent_lo : min ((s.mLo : ℝ) * j1_c_loQ) ((s.sHi_hi : ℝ) * j1_c_loQ) ≤ G.charge1 g := by
      rw [hcent_eq]
      rcases le_total 0 (j1_c_loQ : ℝ) with hc0 | hc0
      · exact (min_le_left _ _).trans (mul_le_mul (by rw [← hml_eq]; exact hhalfAbs.1) hj1c_lo hc0 hm_nn)
      · exact (min_le_right _ _).trans
          ((mul_le_mul_of_nonpos_right (by rw [← hmu_eq]; exact hhalfAbs.2) hc0).trans
            (mul_le_mul_of_nonneg_left hj1c_lo hm_nn))
    have hcent_hi : G.charge1 g ≤ max 0 ((s.sHi_hi : ℝ) * j1_c_hiQ) := by
      rw [hcent_eq]
      rcases le_total 0 (centralGapP1 (-g.left) g.right) with hp10 | hp10
      · exact (mul_le_mul (by rw [← hmu_eq]; exact hhalfAbs.2) hj1c_hi hp10
          (by exact_mod_cast hsHi0.le)).trans (le_max_right _ _)
      · exact (mul_nonpos_of_nonneg_of_nonpos hm_nn hp10).trans (le_max_left _ _)
    have hJ1_def : supportGapJ1 P = G.J1 := rfl
    have hJ1_bd := hP.supportGapJ1_bounds h4
    have hJ1_lo : ((max (-(momentCellAt c s).M / 6)
        (min ((momentCellAt c s).ml * j1_c_loQ) ((momentCellAt c s).mu * j1_c_loQ) -
          min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
            (3162277660 / 1000000000 + 1))) : ℚ) : ℝ) ≤ supportGapJ1 P := by
      push_cast only [Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
        Rat.cast_neg, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat]
      refine max_le (by linarith only [hJ1_bd.1, hM]) ?_
      rw [hJ1_def, hsplit_sum, hml_eq, hmu_eq]
      have hmin_lo : ((c.R : ℝ) / 2) * min ((c.D : ℝ) / 2)
          (((momentCellAt c s).dout : ℝ) / (3162277660 / 1000000000 + 1)) =
          min (((c.R : ℝ) / 4) * (c.D : ℝ))
            (((c.R : ℝ) / 2) * ((momentCellAt c s).dout : ℝ) / (3162277660 / 1000000000 + 1)) := by
        rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (c.R : ℝ) / 2)]
        congr 1 <;> ring
      linarith only [hcent_lo, hout_charge.1.1, hmin_lo]
    have hJ1_hi : supportGapJ1 P ≤ ((min ((momentCellAt c s).M / 2)
        (max 0 ((momentCellAt c s).mu * j1_c_hiQ) +
          min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
            (3162277660 / 1000000000 - 1))) : ℚ) : ℝ) := by
      push_cast only [Rat.cast_min, Rat.cast_add, Rat.cast_max, Rat.cast_zero, Rat.cast_mul,
        Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_ofNat]
      refine le_min (by linarith only [hJ1_bd.2, hM]) ?_
      rw [hJ1_def, hsplit_sum, hmu_eq]
      have hmin_hi : ((c.R : ℝ) / 2) * min ((c.D : ℝ) / 2)
          (((momentCellAt c s).dout : ℝ) / (3162277660 / 1000000000 - 1)) =
          min (((c.R : ℝ) / 4) * (c.D : ℝ))
            (((c.R : ℝ) / 2) * ((momentCellAt c s).dout : ℝ) / (3162277660 / 1000000000 - 1)) := by
        rw [mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ (c.R : ℝ) / 2)]
        congr 1 <;> ring
      linarith only [hcent_hi, hout_charge.1.2, hmin_hi]
    have hO_eq : supportGapOmega P = supportGapJ1 P + (fourthMoment P - 3) / 6 := rfl
    have hulo_eq : (momentCellAt c s).ulo =
        max (-(momentCellAt c s).M / 6)
          (min ((momentCellAt c s).ml * j1_c_loQ) ((momentCellAt c s).mu * j1_c_loQ) -
            min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
              (3162277660 / 1000000000 + 1))) +
        (max ((momentCellAt c s).rmin ^ 2) (1 + gammaLQ ^ 2) - 3) / 6 := rfl
    have huhi_eq : (momentCellAt c s).uhi =
        min ((momentCellAt c s).M / 2)
          (max 0 ((momentCellAt c s).mu * j1_c_hiQ) +
            min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
              (3162277660 / 1000000000 - 1))) +
        ((momentCellAt c s).M - 3) / 6 := rfl
    have hulo_R : ((momentCellAt c s).ulo : ℝ) =
        ((max (-(momentCellAt c s).M / 6)
          (min ((momentCellAt c s).ml * j1_c_loQ) ((momentCellAt c s).mu * j1_c_loQ) -
            min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
              (3162277660 / 1000000000 + 1))) : ℚ) : ℝ) +
        (((max ((momentCellAt c s).rmin ^ 2) (1 + gammaLQ ^ 2) : ℚ) : ℝ) - 3) / 6 := by
      rw [hulo_eq, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofNat]
    have huhi_R : ((momentCellAt c s).uhi : ℝ) =
        ((min ((momentCellAt c s).M / 2)
          (max 0 ((momentCellAt c s).mu * j1_c_hiQ) +
            min ((c.R / 4) * c.D) ((c.R / 2) * (momentCellAt c s).dout /
              (3162277660 / 1000000000 - 1))) : ℚ) : ℝ) +
        (((momentCellAt c s).M : ℝ) - 3) / 6 := by
      rw [huhi_eq, Rat.cast_add, Rat.cast_div, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_ofNat]
    rw [hO_eq, hulo_R, huhi_R]
    exact ⟨by linarith only [hJ1_lo, hm4_lo], by linarith only [hJ1_hi, hM]⟩
  exact
    { rho := ⟨hrho_min, hRho_ub⟩
      beta := hbeta
      fourth := hM
      gamma := hgamma
      abs_gamma := habs_gamma
      fifth := heta
      omega := homega
      halfAbs := hhalfAbs
      gap := ⟨g, hgL, hgR, hA_le, hB_le, hdout_le⟩ }

/-- General-`R` exact rectangle `K₁` bounds (`-K₁(P) ≤ kNegExactAtQ` and `K₁(P) ≤ kPosExactAtQ`). -/
def kNegExactAtQ (c : Floor47Cell) (s : CentralSqrtCert) (gapLo : ℚ) (m : CentralMomentCell) : ℚ :=
  let aL := gapLo * c.pl
  let aU := (1 / s.sLo_lo) * c.pu
  let bL := gapLo * (1 - c.pu)
  let bU := (1 / s.sLo_lo) * (1 - c.pl)
  let skewMax := if c.pu ≤ 1 / 2
    then (1 - 2 * c.pl) / s.sLo_lo
    else (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pl) / s.sHi_hi)
  let L := min (kExactRectMinQ c.bl c.R bL bU (m.Rho + skewMax))
    (-kExactRectMaxQ c.al c.R aL aU (m.rmin - skewMax))
  let kv := if c.pu ≤ 1 / 2 then condMeanKQ c.pl 1 else condMeanKQ c.pl (1 - c.theta)
  kv - c.theta * min 0 L

def kPosExactAtQ (c : Floor47Cell) (s : CentralSqrtCert) (gapLo : ℚ) (m : CentralMomentCell) : ℚ :=
  let aL := gapLo * c.pl
  let aU := (1 / s.sLo_lo) * c.pu
  let bL := gapLo * (1 - c.pu)
  let bU := (1 / s.sLo_lo) * (1 - c.pl)
  let cg := if c.pu ≤ 1 / 2
    then (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pu) / s.sHi_hi)
    else (1 - 2 * c.pu) / s.sLo_lo
  let U := max (kExactRectMaxQ c.bl c.R bL bU (m.rmin + cg))
    (-kExactRectMinQ c.al c.R aL aU (m.Rho - cg))
  let kv := if c.pu ≤ 1 / 2 then condMeanKQ c.pu (1 - c.theta) else condMeanKQ c.pu 1
  (-kv) + c.theta * max 0 U

private theorem k1Moment_enclosure_at {c : Floor47Cell} {s : CentralSqrtCert} {gapLo kNegCap kPosCap : ℚ}
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hs : sqrtValidAt c s = true)
    (hgLo : 0 < gapLo ∧ gapLo ^ 2 * s.sHi ≤ 1 - c.theta)
    (hkCaps : kNegExactAtQ c s gapLo (momentCellAt c s) ≤ kNegCap ∧
      kPosExactAtQ c s gapLo (momentCellAt c s) ≤ kPosCap)
    (hS : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ (c.R : ℝ))
    (hp : (P (Ioi 0) : ℝ) ∈ Icc (c.pl : ℝ) (c.pu : ℝ))
    (hth : totalCondVariance P ≤ (c.theta : ℝ))
    (hgap : ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      (c.al : ℝ) ≤ -g.left ∧ (c.bl : ℝ) ≤ g.right)
    (hm : MomentEnclosesAt (momentCellAt c s) P) :
    -(kNegCap : ℝ) ≤ k1Moment P ∧ k1Moment P ≤ (kPosCap : ℝ) := by
  simp only [sqrtValidAt, decide_eq_true_eq] at hs
  obtain ⟨hsLo_eq, hsHi_eq, _, hpl0, hplu, hpu1, hsplit, _, hθ0, hθ13, hal0, hbl0, _,
    hsLo0, hsLo_sq, hsHi0, hsHi_sq_q, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hs
  let p : ℝ := (P (Ioi 0) : ℝ)
  let d : ℝ := Mixture.signGap P
  have hplR : (0 : ℝ) < c.pl := by exact_mod_cast hpl0
  have hpu1R : (c.pu : ℝ) < 1 := by exact_mod_cast hpu1
  have hps_le := rightExclusion_mul_one_sub_bounds hp
  have hsLo_le_ps : (s.sLo : ℝ) ≤ p * (1 - p) := by
    have h1 : (s.sLo : ℝ) = min ((c.pl : ℝ) * (1 - (c.pl : ℝ))) ((c.pu : ℝ) * (1 - (c.pu : ℝ))) := by
      rw [hsLo_eq]; push_cast; rfl
    rw [h1]; exact hps_le.1
  have hsHi_ge_ps : p * (1 - p) ≤ (s.sHi : ℝ) := by
    have h2 : (s.sHi : ℝ) = max ((c.pl : ℝ) * (1 - (c.pl : ℝ)))
        (max ((c.pu : ℝ) * (1 - (c.pu : ℝ)))
          (if (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) then (1 / 4 : ℝ) else 0)) := by
      rw [hsHi_eq]; push_cast only [Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_one]
      have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      by_cases hq : c.pl ≤ 1 / 2 ∧ 1 / 2 ≤ c.pu
      · have hr : (c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ) :=
          ⟨by rw [← h12]; exact Rat.cast_le.mpr hq.1, by rw [← h12]; exact Rat.cast_le.mpr hq.2⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true hq), ite_eq_left_of_eq_true _ _ (eq_true hr)]; norm_num
      · have hr : ¬ ((c.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (c.pu : ℝ)) := fun ⟨h1', h2'⟩ =>
          hq ⟨Rat.cast_le.mp (by rw [h12]; exact h1'), Rat.cast_le.mp (by rw [h12]; exact h2')⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hr)]; norm_num
    rw [h2]; exact hps_le.2
  have eq := hP.one_sub_totalCondVariance_eq
  change 1 - totalCondVariance P = d ^ 2 * p * (1 - p) at eq
  have d0 : 0 < d := Mixture.signGap_pos hP
  have hp_var_pos : 0 < p * (1 - p) := mul_pos (hplR.trans_le hp.1) (sub_pos.mpr (hp.2.trans_lt hpu1R))
  have hdL_le : (gapLo : ℝ) ≤ d := by
    have hprice : (gapLo : ℝ) ^ 2 * (s.sHi : ℝ) ≤ 1 - (c.theta : ℝ) := by
      simpa using (Rat.cast_le (K := ℝ)).2 hgLo.2
    apply (sq_le_sq₀ (by exact_mod_cast hgLo.1.le) d0.le).1
    apply le_of_mul_le_mul_right (a := p * (1 - p)) _ hp_var_pos
    have h1 := mul_le_mul_of_nonneg_left hsHi_ge_ps (sq_nonneg (gapLo : ℝ))
    nlinarith only [hprice, h1, hth, eq]
  have hsLoR_pos : 0 < (s.sLo_lo : ℝ) := by exact_mod_cast hsLo0
  have hdU_le : d ≤ 1 / (s.sLo_lo : ℝ) := by
    have hsq : (s.sLo_lo : ℝ) ^ 2 ≤ (s.sLo : ℝ) := by exact_mod_cast hsLo_sq
    have hinv : 1 ≤ (1 / (s.sLo_lo : ℝ)) ^ 2 * (p * (1 - p)) := by
      rw [one_div, inv_pow, inv_mul_eq_div, one_le_div (sq_pos_of_pos hsLoR_pos)]
      exact hsq.trans hsLo_le_ps
    apply (sq_le_sq₀ d0.le (by positivity)).1
    apply le_of_mul_le_mul_right (a := p * (1 - p)) _ hp_var_pos
    nlinarith only [hinv, totalCondVariance_nonneg P, eq]
  have hc_eq : Mixture.signCenter P = -d * p := Mixture.signCenter_eq_neg_gap_mul_prob hP
  let aL : ℚ := gapLo * c.pl
  let aU : ℚ := (1 / s.sLo_lo) * c.pu
  let bL : ℚ := gapLo * (1 - c.pu)
  let bU : ℚ := (1 / s.sLo_lo) * (1 - c.pl)
  have hmeanPos : |Mixture.signCenter P + Mixture.signGap P| ∈ Icc (bL : ℝ) (bU : ℝ) := by
    have e : Mixture.signCenter P + Mixture.signGap P = d * (1 - p) := by rw [hc_eq]; ring
    rw [e, abs_of_nonneg (mul_nonneg d0.le (sub_nonneg.mpr (hp.2.trans hpu1R.le)))]
    dsimp only [bL, bU]; push_cast
    exact ⟨mul_le_mul hdL_le (sub_le_sub_left hp.2 1) (sub_nonneg.mpr hpu1R.le) d0.le,
      mul_le_mul hdU_le (sub_le_sub_left hp.1 1) (sub_nonneg.mpr (hp.2.trans hpu1R.le)) (d0.le.trans hdU_le)⟩
  have hmeanNeg : |Mixture.signCenter P| ∈ Icc (aL : ℝ) (aU : ℝ) := by
    rw [hc_eq, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg d0.le (hplR.trans_le hp.1).le)]
    dsimp only [aL, aU]; push_cast
    exact ⟨mul_le_mul hdL_le hp.1 hplR.le d0.le,
      mul_le_mul hdU_le hp.2 (hplR.trans_le hp.1).le (d0.le.trans hdU_le)⟩
  obtain ⟨g, hgL, hgR, hAg, hBg⟩ := hgap
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ g.left ∨ g.right ≤ x := by
    have hg : (P : Measure ℝ) (Ioo (-(-g.left)) g.right) = 0 := by simpa using g.measure_gap
    simpa only [neg_neg] using measure_Ioo_eq_zero_iff_ae_le_or_ge.mp hg
  have hplus : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → |x| ∈ Icc (c.bl : ℝ) (c.R : ℝ) := by
    filter_upwards [hS, hgap_ae] with x hu hg hx
    rcases hg with hl | hr
    · exfalso; linarith only [hx, hgL, hl]
    · exact ⟨hBg.trans (hr.trans (le_abs_self x)), hu⟩
  have hminus : ∀ᵐ x ∂(P : Measure ℝ), x ≤ 0 → |x| ∈ Icc (c.al : ℝ) (c.R : ℝ) := by
    filter_upwards [hS, hgap_ae] with x hu hg hx
    rcases hg with hl | hr
    · rw [abs_of_nonpos hx]; exact ⟨by linarith only [hAg, hl], by linarith only [abs_of_nonpos hx, hu]⟩
    · exfalso; linarith only [hx, hgR, hr]
  let γV := ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)
  have hθ0_real := totalCondVariance_nonneg P
  have hθ13R : (c.theta : ℝ) ≤ 1 / 3 := by
    have h13 : ((1 / 3 : ℚ) : ℝ) = 1 / 3 := by norm_num
    rw [← h13]; exact Rat.cast_le.mpr hθ13
  have hθ1 : (c.theta : ℝ) ≤ 1 := hθ13R.trans (by norm_num)
  have hθ0' : 0 ≤ (c.theta : ℝ) := by exact_mod_cast hθ0
  have hbL0 : 0 ≤ (bL : ℝ) := by
    dsimp only [bL]; push_cast; exact mul_nonneg (by exact_mod_cast hgLo.1.le) (sub_nonneg.mpr hpu1R.le)
  have haL0 : 0 ≤ (aL : ℝ) := by
    dsimp only [aL]; push_cast; exact mul_nonneg (by exact_mod_cast hgLo.1.le) hplR.le
  have hbl_nn : 0 ≤ (c.bl : ℝ) := by exact_mod_cast hbl0
  have hal_nn : 0 ≤ (c.al : ℝ) := by exact_mod_cast hal0
  let m := momentCellAt c s
  have hm_rho : thirdAbsoluteMoment P ∈ Icc (m.rmin : ℝ) (m.Rho : ℝ) := hm.rho
  have hpl0_ne : c.pl ≠ 0 := hpl0.ne'
  have hpl1_ne : 1 - c.pl ≠ 0 := by linarith only [hplu, hpu1]
  have hpu0_ne : c.pu ≠ 0 := (hpl0.trans_le hplu).ne'
  have hpu1_ne : 1 - c.pu ≠ 0 := by linarith only [hpu1]
  have hv_mem : 1 - totalCondVariance P ∈ Icc (1 - (c.theta : ℝ)) 1 :=
    ⟨by linarith only [hth], by linarith only [hθ0_real]⟩
  have hsHi_pos : 0 < (s.sHi_hi : ℝ) := by exact_mod_cast hsHi0
  have hsHi_sq : (s.sHi : ℝ) ≤ (s.sHi_hi : ℝ) ^ 2 := by exact_mod_cast hsHi_sq_q
  have hsLo_sqR : (s.sLo_lo : ℝ) ^ 2 ≤ (s.sLo : ℝ) := by exact_mod_cast hsLo_sq
  have hsqrt_le_sHi : Real.sqrt (p * (1 - p)) ≤ (s.sHi_hi : ℝ) :=
    (Real.sqrt_le_sqrt hsHi_ge_ps).trans ((Real.sqrt_le_iff).2 ⟨hsHi_pos.le, hsHi_sq⟩)
  have hsLo_le_sqrt : (s.sLo_lo : ℝ) ≤ Real.sqrt (p * (1 - p)) :=
    Real.le_sqrt_of_sq_le (hsLo_sqR.trans hsLo_le_ps)
  have hpow1 : 1 - (3 / 2 : ℝ) * (c.theta : ℝ) ≤ (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) :=
    one_sub_three_halves_mul_le_rpow ⟨hθ0', hθ1⟩
  have hpow2 : (1 - (c.theta : ℝ)) ^ (3 / 2 : ℝ) ≤ (1 - totalCondVariance P) ^ (3 / 2 : ℝ) :=
    Real.rpow_le_rpow (sub_nonneg.mpr hθ1) (sub_le_sub_left hth 1) (by norm_num)
  have hpow_le1 : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) ≤ 1 := by
    calc (1 - totalCondVariance P) ^ (3 / 2 : ℝ) ≤ 1 ^ (3 / 2 : ℝ) :=
        Real.rpow_le_rpow (sub_nonneg.mpr hP.totalCondVariance_lt_one.le)
          (by linarith only [hθ0_real]) (by norm_num)
      _ = 1 := Real.one_rpow _
  let skewMaxQ : ℚ := if c.pu ≤ 1 / 2
    then (1 - 2 * c.pl) / s.sLo_lo
    else (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pl) / s.sHi_hi)
  let cgQ : ℚ := if c.pu ≤ 1 / 2
    then (1 - (3 / 2) * c.theta) * ((1 - 2 * c.pu) / s.sHi_hi)
    else (1 - 2 * c.pu) / s.sLo_lo
  have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
  have hγ_bounds : (cgQ : ℝ) ≤ γV ∧ γV ≤ (skewMaxQ : ℝ) := by
    have hγ_eq : γV = (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
        ((1 - 2 * p) / Real.sqrt (p * (1 - p))) := hP.integral_signMean_cube
    have hp_sqrt : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr hp_var_pos
    by_cases hpu_half : c.pu ≤ 1 / 2
    · have hpuR : (c.pu : ℝ) ≤ 1 / 2 := by rw [← h12]; exact Rat.cast_le.mpr hpu_half
      have h12u : 0 ≤ 1 - 2 * (c.pu : ℝ) := by linarith only [hpuR]
      have h12p : 0 ≤ 1 - 2 * p := by linarith only [hp.2, hpuR]
      rw [hγ_eq]; dsimp only [cgQ, skewMaxQ]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hpu_half), ite_eq_left_of_eq_true _ _ (eq_true hpu_half)]
      push_cast
      constructor
      · have h1 := div_le_div_of_nonneg_left h12u hp_sqrt hsqrt_le_sHi
        have h2 := div_le_div_of_nonneg_right (by linarith only [hp.2] : 1 - 2 * (c.pu : ℝ) ≤ 1 - 2 * p) hp_sqrt.le
        exact mul_le_mul (hpow1.trans hpow2) (h1.trans h2)
          (div_nonneg h12u hsHi_pos.le) (Real.rpow_nonneg (sub_nonneg.mpr (hth.trans hθ1)) _)
      · have h1 : (1 - 2 * p) / Real.sqrt (p * (1 - p)) ≤ (1 - 2 * (c.pl : ℝ)) / (s.sLo_lo : ℝ) :=
          (div_le_div_of_nonneg_right (by linarith only [hp.1]) hp_sqrt.le).trans
            (div_le_div_of_nonneg_left (by linarith only [hp.1, h12p]) hsLoR_pos hsLo_le_sqrt)
        exact (mul_le_of_le_one_left (div_nonneg h12p hp_sqrt.le) hpow_le1).trans h1
    · have hpl_half : 1 / 2 ≤ c.pl := Or.resolve_left hsplit hpu_half
      have hplR_half : 1 / 2 ≤ (c.pl : ℝ) := by rw [← h12]; exact Rat.cast_le.mpr hpl_half
      have h12l : 1 - 2 * (c.pl : ℝ) ≤ 0 := by linarith only [hplR_half]
      have h12p : 1 - 2 * p ≤ 0 := by linarith only [hp.1, hplR_half]
      have h12u : 1 - 2 * (c.pu : ℝ) ≤ 0 := by linarith only [hp.1, hp.2, hplR_half]
      rw [hγ_eq]; dsimp only [cgQ, skewMaxQ]
      rw [ite_eq_right_of_eq_false _ _ (eq_false hpu_half), ite_eq_right_of_eq_false _ _ (eq_false hpu_half)]
      push_cast
      constructor
      · have h1 : (1 - 2 * (c.pu : ℝ)) / (s.sLo_lo : ℝ) ≤ (1 - 2 * (c.pu : ℝ)) / Real.sqrt (p * (1 - p)) := by
          have h := div_le_div_of_nonneg_left (by linarith only [h12u] : 0 ≤ -(1 - 2 * (c.pu : ℝ)))
            hsLoR_pos hsLo_le_sqrt
          rw [neg_div, neg_div, neg_le_neg_iff] at h; exact h
        have h2 := div_le_div_of_nonneg_right (by linarith only [hp.2] : 1 - 2 * (c.pu : ℝ) ≤ 1 - 2 * p) hp_sqrt.le
        have hnp := div_nonpos_of_nonpos_of_nonneg h12p hp_sqrt.le
        exact (h1.trans h2).trans (by nlinarith only [hpow_le1, hnp])
      · have h1 := div_le_div_of_nonneg_right (by linarith only [hp.1] : 1 - 2 * p ≤ 1 - 2 * (c.pl : ℝ)) hp_sqrt.le
        have h2 : (1 - 2 * (c.pl : ℝ)) / Real.sqrt (p * (1 - p)) ≤ (1 - 2 * (c.pl : ℝ)) / (s.sHi_hi : ℝ) := by
          have h := div_le_div_of_nonneg_left (by linarith only [h12l] : 0 ≤ -(1 - 2 * (c.pl : ℝ)))
            hp_sqrt hsqrt_le_sHi
          rw [neg_div, neg_div, neg_le_neg_iff] at h; exact h
        have hnp := div_nonpos_of_nonpos_of_nonneg h12l hsHi_pos.le
        exact (mul_le_mul_of_nonneg_left (h1.trans h2)
          (Real.rpow_nonneg (sub_nonneg.mpr hP.totalCondVariance_lt_one.le) _)).trans
            (mul_le_mul_of_nonpos_right (hpow1.trans hpow2) hnp)
  have he := hP.k1Moment_add_conditionalMeanK_mem_Icc
    (Bl := (c.bl : ℝ)) (Bu := (c.R : ℝ)) (bl := (bL : ℝ)) (bu := (bU : ℝ))
    (Al := (c.al : ℝ)) (Au := (c.R : ℝ)) (al := (aL : ℝ)) (au := (aU : ℝ))
    (tPos_l := (m.rmin : ℝ) + (cgQ : ℝ)) (tPos_u := (m.Rho : ℝ) + (skewMaxQ : ℝ))
    (tNeg_l := (m.rmin : ℝ) - (skewMaxQ : ℝ)) (tNeg_u := (m.Rho : ℝ) - (cgQ : ℝ))
    (Theta := (c.theta : ℝ))
    (by linarith only [hbl_nn, hbL0]) (by linarith only [hal_nn, haL0])
    hplus hminus hmeanPos hmeanNeg
    ⟨by linarith only [hm_rho.1, hγ_bounds.1], by linarith only [hm_rho.2, hγ_bounds.2]⟩
    ⟨by linarith only [hm_rho.1, hγ_bounds.2], by linarith only [hm_rho.2, hγ_bounds.1]⟩
    hth
  have hkNeg_cast := (Rat.cast_le (K := ℝ)).2 hkCaps.1
  have hkPos_cast := (Rat.cast_le (K := ℝ)).2 hkCaps.2
  by_cases hpu_half : c.pu ≤ 1 / 2
  · have hpuR : (c.pu : ℝ) ≤ 1 / 2 := by rw [← h12]; exact Rat.cast_le.mpr hpu_half
    have hK := conditionalMeanK_mem_Icc_of_le_half hplR hpuR hp (by linarith only [hθ13R]) le_rfl hv_mem
    have hK_top := (conditionalMeanK_mem_Icc_of_le_half hplR hpuR hp (by linarith only [hθ13R]) le_rfl hv_mem).2
    have hk_neg_exact : (kNegExactAtQ c s gapLo m : ℝ) =
        conditionalMeanK (c.pl : ℝ) 1 - (c.theta : ℝ) * min 0
          (min (kExactRectMin (c.bl : ℝ) (c.R : ℝ) (bL : ℝ) (bU : ℝ) ((m.Rho : ℝ) + skewMaxQ))
               (-kExactRectMax (c.al : ℝ) (c.R : ℝ) (aL : ℝ) (aU : ℝ) ((m.rmin : ℝ) - skewMaxQ))) := by
      unfold kNegExactAtQ; simp only [hpu_half, ↓reduceIte]
      dsimp only [aL, aU, bL, bU, skewMaxQ]; simp only [hpu_half, ↓reduceIte]
      push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_min, Rat.cast_neg, Rat.cast_zero,
        Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        condMeanK_cast hpl0_ne hpl1_ne, kExactRectMinQ_cast, kExactRectMaxQ_cast]
    have hk_pos_exact : (kPosExactAtQ c s gapLo m : ℝ) =
        -conditionalMeanK (c.pu : ℝ) (1 - (c.theta : ℝ)) + (c.theta : ℝ) * max 0
          (max (kExactRectMax (c.bl : ℝ) (c.R : ℝ) (bL : ℝ) (bU : ℝ) ((m.rmin : ℝ) + cgQ))
               (-kExactRectMin (c.al : ℝ) (c.R : ℝ) (aL : ℝ) (aU : ℝ) ((m.Rho : ℝ) - cgQ))) := by
      unfold kPosExactAtQ; simp only [hpu_half, ↓reduceIte]
      dsimp only [aL, aU, bL, bU, cgQ]; simp only [hpu_half, ↓reduceIte]
      push_cast only [Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_max, Rat.cast_zero,
        Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        condMeanK_cast hpu0_ne hpu1_ne, kExactRectMaxQ_cast, kExactRectMinQ_cast]
    dsimp only [m] at hk_neg_exact hk_pos_exact he
    exact ⟨by linarith only [he.1, hK_top, hk_neg_exact, hkNeg_cast],
      by linarith only [he.2, hK.1, hk_pos_exact, hkPos_cast]⟩
  · have hpl_half : 1 / 2 ≤ c.pl := Or.resolve_left hsplit hpu_half
    have hplR_half : 1 / 2 ≤ (c.pl : ℝ) := by rw [← h12]; exact Rat.cast_le.mpr hpl_half
    have hK := conditionalMeanK_mem_Icc_of_ge_half hplR_half hpu1R hp (by linarith only [hθ13R]) le_rfl hv_mem
    have hk_neg_exact : (kNegExactAtQ c s gapLo m : ℝ) =
        conditionalMeanK (c.pl : ℝ) (1 - (c.theta : ℝ)) - (c.theta : ℝ) * min 0
          (min (kExactRectMin (c.bl : ℝ) (c.R : ℝ) (bL : ℝ) (bU : ℝ) ((m.Rho : ℝ) + skewMaxQ))
               (-kExactRectMax (c.al : ℝ) (c.R : ℝ) (aL : ℝ) (aU : ℝ) ((m.rmin : ℝ) - skewMaxQ))) := by
      unfold kNegExactAtQ; simp only [hpu_half, ↓reduceIte]
      dsimp only [aL, aU, bL, bU, skewMaxQ]; simp only [hpu_half, ↓reduceIte]
      push_cast only [Rat.cast_sub, Rat.cast_mul, Rat.cast_min, Rat.cast_neg, Rat.cast_zero,
        Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        condMeanK_cast hpl0_ne hpl1_ne, kExactRectMinQ_cast, kExactRectMaxQ_cast]
    have hk_pos_exact : (kPosExactAtQ c s gapLo m : ℝ) =
        -conditionalMeanK (c.pu : ℝ) 1 + (c.theta : ℝ) * max 0
          (max (kExactRectMax (c.bl : ℝ) (c.R : ℝ) (bL : ℝ) (bU : ℝ) ((m.rmin : ℝ) + cgQ))
               (-kExactRectMin (c.al : ℝ) (c.R : ℝ) (aL : ℝ) (aU : ℝ) ((m.Rho : ℝ) - cgQ))) := by
      unfold kPosExactAtQ; simp only [hpu_half, ↓reduceIte]
      dsimp only [aL, aU, bL, bU, cgQ]; simp only [hpu_half, ↓reduceIte]
      push_cast only [Rat.cast_add, Rat.cast_neg, Rat.cast_mul, Rat.cast_max, Rat.cast_zero,
        Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
        condMeanK_cast hpu0_ne hpu1_ne, kExactRectMaxQ_cast, kExactRectMinQ_cast]
    dsimp only [m] at hk_neg_exact hk_pos_exact he
    exact ⟨by linarith only [he.1, hK.2, hk_neg_exact, hkNeg_cast],
      by linarith only [he.2, hK.1, hk_pos_exact, hkPos_cast]⟩

/-- Density floor and `optimalConstant` upper bound for any sample-size floor `0 < N ≤ n`. -/
private theorem density_and_score_at {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n N : ℕ} (hN0 : 0 < N) (hn : N ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) {r rmin : ℝ}
    (hrN : r ≤ (2 / 5 : ℝ) * N) (hrmin_pos : 0 < rmin) (hrmin : rmin ≤ thirdAbsoluteMoment P)
    (hR : conservationRemainder P n H (optimalConstant n) ≤ r) :
    optimalConstant n ∈ Icc (4097 / 10000 : ℝ) ((40974 / 100000 : ℝ) + r / ((N : ℝ) * rmin)) ∧
    gaussianPDFReal 0 1 (H / Real.sqrt (n : ℝ)) ∈
      Icc ((39886 / 100000 : ℝ) * (1 - 5 * r / (2 * (N : ℝ)))) (2 / 5) := by
  have hn_pos : 0 < n := lt_of_lt_of_le hN0 hn
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN0
  have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
  have hcons := conservation_positive_identity_of_attains hP n hn_pos H hmax
  have hw_nn : 0 ≤ H ^ 2 / (2 * (n : ℝ)) := by positivity
  have h1m_exp : 0 ≤ 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw_nn))
  have hce_nn : 0 ≤ esseenConstant := by linarith only [certConstCE_lower]
  have hr3_nn : 0 ≤ thirdAbsoluteMoment P := hrmin_pos.le.trans hrmin
  have hd_nn : 0 ≤ supportGapDefect P := hP.supportGapDefect_nonneg
  have hl_nn : 0 ≤ contactGapL P n H := hP.contactGapL_nonneg n H
  have hphi_nn : 0 ≤ gaussianPDFReal 0 1 0 := gaussianPDFReal_nonneg 0 1 0
  have hexp_nn : 0 ≤ Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := (Real.exp_pos _).le
  have hsub_nn : 0 ≤ optimalConstant n - esseenConstant := sub_nonneg.mpr hC
  have ht1_nn : 0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P := by positivity
  have ht2_nn : 0 ≤ (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
      (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) := by positivity
  have ht3_nn : 0 ≤ (n : ℝ) * gaussianPDFReal 0 1 0 *
      Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) * supportGapDefect P / 6 := by positivity
  have ht4_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by positivity
  constructor
  · refine ⟨certConstCE_lower.le.trans hC, ?_⟩
    have hterm1 : (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ≤ r := by
      linarith only [hcons, hR, ht2_nn, ht3_nn, ht4_nn]
    have hNr : (N : ℝ) * rmin * (optimalConstant n - esseenConstant) ≤ r := by
      have h1 := mul_le_mul_of_nonneg_right hNn hsub_nn
      have h2 := mul_le_mul h1 hrmin hrmin_pos.le (by positivity)
      linarith only [h2, hterm1]
    have hdiv : optimalConstant n - esseenConstant ≤ r / ((N : ℝ) * rmin) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith only [hNr])
    linarith only [hdiv, certConstCE_upper]
  · refine ⟨?_, (gaussianPDFReal_bounds_of_abs_le (le_refl _)).2.trans certConstPhi0_upper.le⟩
    have hterm2 : (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
        (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ r := by
      linarith only [hcons, hR, ht1_nn, ht3_nn, ht4_nn]
    have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
      nlinarith only [certConstCE_lower, hP.thirdAbsoluteMoment_ge_one]
    have h25_le : (2 / 5 : ℝ) * (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ r := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hce_rho hnR.le) h1m_exp
      linarith only [hm, hterm2, show (n : ℝ) * (esseenConstant * thirdAbsoluteMoment P) *
        (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) =
        (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
        (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) by ring]
    have hr_nn : 0 ≤ r := (mul_nonneg (by positivity) h1m_exp).trans h25_le
    have h1m_le_n : 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) ≤ 5 * r / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h25_le]
    have h5r_mono : 5 * r / (2 * (n : ℝ)) ≤ 5 * r / (2 * (N : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hNn])
    have hexp_floor : 1 - 5 * r / (2 * (N : ℝ)) ≤ Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := by
      linarith only [h1m_le_n, h5r_mono]
    have h1m_nn : 0 ≤ 1 - 5 * r / (2 * (N : ℝ)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hrN]
    rw [gaussianPDFReal_normalized_threshold n hn_pos H]
    exact mul_le_mul certConstPhi0_lower.le hexp_floor h1m_nn hphi_nn

/-- Refined shared conservation budget requiring only `supportGapDefect P ≤ d` (instead of
`n * supportGapDefect P ≤ N * d`). -/
private theorem conservation_refined_budget_of_defect_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n)
    {r N d : ℝ}
    (hN : 0 < N) (hNn : N ≤ (n : ℝ))
    (hR_le : conservationRemainder P n H (optimalConstant n) ≤ r)
    (hrN : r ≤ (2 / 5 : ℝ) * N)
    (hD_le_d : supportGapDefect P ≤ d)
    (hq_pos : 0 < extraPhaseCurvature r N d (thirdAbsoluteMoment P)) :
    (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P +
        (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H ≤
      conservationRemainder P n H (optimalConstant n) -
        extraPhaseCurvature r N d (thirdAbsoluteMoment P) * H ^ 2 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcons := conservation_positive_identity_of_attains hP n hn H hmax
  have hD_nn : 0 ≤ supportGapDefect P := hP.supportGapDefect_nonneg
  have hL_nn : 0 ≤ contactGapL P n H := hP.contactGapL_nonneg n H
  have hρ_ge1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have hw_nn : 0 ≤ H ^ 2 / (2 * (n : ℝ)) := by positivity
  have h1m_exp : 0 ≤ 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw_nn))
  have hexp_floor : 1 - 5 * r / (2 * N) ≤ Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := by
    have he_term_nn : 0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P :=
      mul_nonneg (mul_nonneg hn_real.le (sub_nonneg.mpr hC)) (by linarith only [hρ_ge1])
    have hd_term_nn : 0 ≤ (n : ℝ) * gaussianPDFReal 0 1 0 *
        Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) * supportGapDefect P / 6 := by
      positivity [gaussianPDFReal_nonneg 0 1 0]
    have hl_term_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by positivity
    have hmid_le_r : (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
        (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ r := by
      linarith only [hcons, hR_le, he_term_nn, hd_term_nn, hl_term_nn]
    have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
      nlinarith only [certConstCE_lower, hρ_ge1]
    have h25_le : (2 / 5 : ℝ) * (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ r := by
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hce_rho hn_real.le) h1m_exp
      linarith only [hm, hmid_le_r, show (n : ℝ) * (esseenConstant * thirdAbsoluteMoment P) *
        (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) =
        (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
        (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) by ring]
    have hr_nn : 0 ≤ r := (mul_nonneg (by positivity) h1m_exp).trans h25_le
    have h1m_le_n : 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) ≤ 5 * r / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith only [h25_le]
    have h5r_mono : 5 * r / (2 * (n : ℝ)) ≤ 5 * r / (2 * N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hNn])
    linarith only [h1m_le_n, h5r_mono]
  have h1m5r_nn : 0 ≤ 1 - 5 * r / (2 * N) := by
    rw [sub_nonneg, div_le_one (by positivity)]; linarith only [hrN]
  have h1m5r_pos : 0 < 1 - 5 * r / (2 * N) := by
    rcases eq_or_lt_of_le h1m5r_nn with h0 | hgt
    · unfold extraPhaseCurvature at hq_pos; rw [← h0, mul_zero, zero_mul] at hq_pos
      exact False.elim ((lt_irrefl 0) hq_pos)
    · exact hgt
  have hbrace_pos : 0 < (4095 / 10000 : ℝ) * thirdAbsoluteMoment P - d / 15 := by
    unfold extraPhaseCurvature at hq_pos
    exact (mul_pos_iff_of_pos_left (by positivity : 0 < (1 / 2 : ℝ) * (1 - 5 * r / (2 * N)))).mp hq_pos
  have hCE_rho_ge : (4095 / 10000 : ℝ) * thirdAbsoluteMoment P - d / 15 ≤
      esseenConstant * thirdAbsoluteMoment P - gaussianPDFReal 0 1 0 * supportGapDefect P / 6 := by
    have h1 := mul_le_mul_of_nonneg_right (by linarith [certConstCE_lower] : (4095 / 10000 : ℝ) ≤ esseenConstant)
      (by linarith only [hρ_ge1])
    have hd1 := mul_le_mul_of_nonneg_right certConstKappa_upper.le hD_nn
    have hd2 := mul_le_mul_of_nonneg_left hD_le_d (by norm_num : (0 : ℝ) ≤ 1 / 15)
    linarith only [h1, hd1, hd2]
  have hcurv_lower : extraPhaseCurvature r N d (thirdAbsoluteMoment P) * H ^ 2 ≤
      (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) *
        (esseenConstant * thirdAbsoluteMoment P - gaussianPDFReal 0 1 0 * supportGapDefect P / 6) := by
    have hprod_exp := (mul_le_mul_of_nonneg_left hexp_floor hw_nn).trans
      (mul_exp_neg_le_one_sub_exp_neg (H ^ 2 / (2 * (n : ℝ))))
    have hn_prod : (1 / 2 : ℝ) * (1 - 5 * r / (2 * N)) * H ^ 2 ≤
        (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) := by
      have hid : (n : ℝ) * ((H ^ 2 / (2 * (n : ℝ))) * (1 - 5 * r / (2 * N))) =
          (1 / 2 : ℝ) * (1 - 5 * r / (2 * N)) * H ^ 2 := by field_simp [hn_real.ne']
      have hm := mul_le_mul_of_nonneg_left hprod_exp hn_real.le
      rwa [hid] at hm
    calc extraPhaseCurvature r N d (thirdAbsoluteMoment P) * H ^ 2
        = ((1 / 2 : ℝ) * (1 - 5 * r / (2 * N)) * H ^ 2) *
            ((4095 / 10000 : ℝ) * thirdAbsoluteMoment P - d / 15) := by
            unfold extraPhaseCurvature; ring
      _ ≤ _ := mul_le_mul hn_prod hCE_rho_ge hbrace_pos.le (mul_nonneg hn_real.le h1m_exp)
  have hkap_le : (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
      (n : ℝ) * gaussianPDFReal 0 1 0 * supportGapDefect P / 6 := by
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left certConstKappa_lower.le hn_real.le) hD_nn
    linarith only [hm]
  have hid_exp : (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
        (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) +
      (n : ℝ) * gaussianPDFReal 0 1 0 * Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) * supportGapDefect P / 6 =
      (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) *
        (esseenConstant * thirdAbsoluteMoment P - gaussianPDFReal 0 1 0 * supportGapDefect P / 6) +
      (n : ℝ) * gaussianPDFReal 0 1 0 * supportGapDefect P / 6 := by ring
  linarith only [hcons, hid_exp, hcurv_lower, hkap_le]

def extraPhaseCurvatureAtQ (r : ℚ) (N : ℕ) (d rho : ℚ) : ℚ :=
  (1 / 2 : ℚ) * (1 - 5 * r / (2 * (N : ℚ))) * ((4095 / 10000 : ℚ) * rho - d / 15)

end Floor47CellEngine
end BerryEsseen
