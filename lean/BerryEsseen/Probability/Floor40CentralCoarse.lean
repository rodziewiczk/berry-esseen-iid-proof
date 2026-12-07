module

public import BerryEsseen.Analysis.Floor40CentralTransfer
public import BerryEsseen.Certificates.Floor40LeftResourceCerts

/-! Geometry of a sign-probability interval. The rational bounds are cast to real inequalities below. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen.Floor40CentralCoarse

open BerryEsseen.Floor40LeftResources

/-! ## 1. General-interval coarse geometry (`[pl, pu] ⊆ (0, 1)`) -/

/-- Rational geometry environment for a central or right-exclusion interval `[pl, pu] ⊆ (0, 1)`. -/
structure CentralGeomEnv where
  pl : ℚ
  pu : ℚ
  D : ℚ
  vHi : ℚ
  rootHi : ℚ
  reserve : ℚ
  deriving DecidableEq, Repr

/-- Computable validity check for `CentralGeomEnv`. -/
def CentralGeomEnv.Valid (e : CentralGeomEnv) : Bool :=
  let dist := max 0 (max ((4 - (3162277661 / 1000000000 : ℚ)) / 2 - e.pu)
    (e.pl - (4 - (3162277660 / 1000000000 : ℚ)) / 2))
  decide (0 < e.pl ∧ e.pl ≤ e.pu ∧ e.pu < 1 ∧ 0 ≤ e.D ∧
    e.pl * (1 - e.pl) ≤ e.vHi ∧ e.pu * (1 - e.pu) ≤ e.vHi ∧
    (if e.pl ≤ 1 / 2 ∧ 1 / 2 ≤ e.pu then (1 / 4 : ℚ) ≤ e.vHi else True) ∧
    0 < e.rootHi ∧ e.vHi ≤ e.rootHi ^ 2 ∧ 0 ≤ e.reserve ∧
    e.reserve * e.rootHi ≤ (6 + 2 * (3162277660 / 1000000000 : ℚ)) * dist ^ 2)

private theorem central_geom_variance_le {e : CentralGeomEnv} (he : e.Valid = true) {p : ℝ}
    (hp : p ∈ Set.Icc (e.pl : ℝ) e.pu) : p * (1 - p) ≤ (e.vHi : ℝ) := by
  simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at he
  obtain ⟨hpl, hplu, _, _, hplv, hpuv, hmid, _, _, _, _⟩ := he
  have hb := (rightExclusion_mul_one_sub_bounds hp).2
  have h1 : (e.pl : ℝ) * (1 - (e.pl : ℝ)) ≤ (e.vHi : ℝ) := by exact_mod_cast hplv
  have h2 : (e.pu : ℝ) * (1 - (e.pu : ℝ)) ≤ (e.vHi : ℝ) := by exact_mod_cast hpuv
  have h3 : (if (e.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (e.pu : ℝ) then (1 / 4 : ℝ) else 0) ≤ (e.vHi : ℝ) := by
    by_cases hs : (e.pl : ℝ) ≤ 1 / 2 ∧ 1 / 2 ≤ (e.pu : ℝ)
    · have h12 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
      have hsQ : e.pl ≤ 1 / 2 ∧ 1 / 2 ≤ e.pu :=
        ⟨Rat.cast_le.mp (by rw [h12]; exact hs.1),
         Rat.cast_le.mp (by rw [h12]; exact hs.2)⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hsQ)] at hmid
      simpa using (Rat.cast_le (K := ℝ)).2 hmid
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      have h0 : 0 ≤ (e.pl : ℝ) * (1 - (e.pl : ℝ)) := by
        have hplR : (0 : ℝ) ≤ e.pl := by exact_mod_cast hpl.le
        have hpl1 : (e.pl : ℝ) ≤ 1 := by exact_mod_cast (hplu.trans ‹e.pu < 1›.le)
        nlinarith only [hplR, hpl1]
      exact h0.trans h1
  exact hb.trans (max_le h1 (max_le h2 h3))

private theorem central_geom_reserve_le {e : CentralGeomEnv} (he : e.Valid = true) {p : ℝ}
    (hp : p ∈ Set.Icc (e.pl : ℝ) e.pu) : (e.reserve : ℝ) ≤ bernoulliDefectProfile p := by
  have hv := central_geom_variance_le he hp
  simp only [CentralGeomEnv.Valid, decide_eq_true_eq] at he
  obtain ⟨hpl, hplu, hpu, _, _, _, _, hr0, hvr, hres0, hres⟩ := he
  have hplR : (0 : ℝ) < e.pl := by exact_mod_cast hpl
  have hpuR : (e.pu : ℝ) < 1 := by exact_mod_cast hpu
  have hvp : 0 < p * (1 - p) := mul_pos (hplR.trans_le hp.1) (by linarith only [hp.2, hpuR])
  have root : Real.sqrt (p * (1 - p)) ≤ (e.rootHi : ℝ) :=
    (Real.sqrt_le_left (by exact_mod_cast hr0.le)).2 (hv.trans (by exact_mod_cast hvr))
  have hstar : (4 - 3162277661 / 1000000000 : ℝ) / 2 ≤ pstar ∧
      pstar ≤ (4 - 3162277660 / 1000000000 : ℝ) / 2 := by
    unfold pstar
    constructor <;> linarith only [certConstSqrt10_lower, certConstSqrt10_upper]
  let dist : ℝ := max 0 (max ((4 - (3162277661 / 1000000000 : ℝ)) / 2 - (e.pu : ℝ))
    ((e.pl : ℝ) - (4 - (3162277660 / 1000000000 : ℝ)) / 2))
  have hdist : dist ≤ |p - pstar| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · linarith only [hstar.1, hp.2, neg_le_abs (p - pstar)]
    · linarith only [hstar.2, hp.1, le_abs_self (p - pstar)]
  have hs := pow_le_pow_left₀ (le_max_left _ _) hdist 2
  rw [sq_abs] at hs
  have hrR : (e.reserve : ℝ) * e.rootHi ≤ (6 + 2 * (3162277660 / 1000000000 : ℝ)) * dist ^ 2 := by
    have hcast := (Rat.cast_le (K := ℝ)).2 hres
    push_cast only [Rat.cast_mul, Rat.cast_add, Rat.cast_pow, Rat.cast_max, Rat.cast_zero,
      Rat.cast_sub, Rat.cast_div, Rat.cast_ofNat] at hcast
    exact hcast
  unfold bernoulliDefectProfile
  refine (le_div_iff₀ (Real.sqrt_pos.mpr hvp)).2 ?_
  exact (mul_le_mul_of_nonneg_left root (by exact_mod_cast hres0)).trans
    (hrR.trans (mul_le_mul (by linarith only [certConstSqrt10_lower]) hs (sq_nonneg _) (by positivity)))

/-! ## 2. General-interval moment cell and residual charge enclosure -/

/-- Certified rational square-root bounds for `CentralCell` (`pu ≤ 1/2 ∨ 1/2 ≤ pl`). -/
structure CentralSqrtCert where
  sLo : ℚ
  sHi : ℚ
  sLo_lo : ℚ
  sHi_hi : ℚ
  vPos : ℚ
  vNeg : ℚ
  mLo : ℚ
  thetaThreeHalves : ℚ
  deriving DecidableEq, Repr

/-- Moment, gap-charge, and signed envelope cell computed from `(c, s)`. -/
structure CentralMomentCell where
  Rho : ℚ
  betaLo : ℚ
  betaHi : ℚ
  M : ℚ
  g : ℚ
  eta : ℚ
  klo : ℚ
  khi : ℚ
  ulo : ℚ
  uhi : ℚ
  douter : ℚ
  rmin : ℚ
  gl : ℚ
  gu : ℚ
  ml : ℚ
  mu : ℚ
  vPos : ℚ
  vNeg : ℚ
  dout : ℚ
  deriving DecidableEq, Repr

private theorem split_gap_sum {ι : Type*} (f : ι → ℝ) (hf : Summable f) (i₀ : ι)
    (s : Set {i // i ≠ i₀}) :
    (∑' i, f i) = f i₀ + ((∑' i : s, f i.val.val) + (∑' i : ↥(sᶜ), f i.val.val)) := by
  classical
  have h := (hf.sum_add_tsum_subtype_compl ({i₀} : Finset ι)).symm
  rw [Finset.sum_singleton] at h
  refine h.trans (congrArg (f i₀ + ·) ?_)
  calc
    (∑' i : {i // i ∉ ({i₀} : Finset ι)}, f i.val) = ∑' i : {i // i ≠ i₀}, f i.val :=
      tsum_congr_subtype f (fun i => by simp only [Finset.mem_singleton])
    _ = _ := ((hf.subtype {i | i ≠ i₀}).tsum_subtype_add_tsum_subtype_compl s).symm

def centralCurvatureNoExtra (m : CentralMomentCell) (φ_lo c' ρ' : ℝ) : ℝ :=
  c' * ρ' + min ((1 / 2 : ℝ) * φ_lo * (m.gl : ℝ)) ((1 / 5 : ℝ) * (m.gl : ℝ))

def centralCurvatureNoExtraQ (m : CentralMomentCell) (phiLo c' rho : ℚ) : ℚ :=
  c' * rho + min ((1 / 2 : ℚ) * phiLo * m.gl) ((1 / 5 : ℚ) * m.gl)

def centralSignedLinear (m : CentralMomentCell) (kNegCap kPosCap φ_lo : ℝ)
    (pos : Bool) (c' : ℝ) : ℝ :=
  if pos
  then c' * kPosCap + max (φ_lo * (m.uhi : ℝ)) ((2 / 5 : ℝ) * (m.uhi : ℝ))
  else c' * kNegCap + max (-(φ_lo * (m.ulo : ℝ))) (-((2 / 5 : ℝ) * (m.ulo : ℝ)))

def centralLinearQ (m : CentralMomentCell) (kNegCap kPosCap phiLo sF : ℚ)
    (pos : Bool) (c' : ℚ) : ℚ :=
  (if pos
   then c' * kPosCap + max (phiLo * m.uhi) ((2 / 5 : ℚ) * m.uhi)
   else c' * kNegCap + max (-(phiLo * m.ulo)) (-((2 / 5 : ℚ) * m.ulo))) + sF

/-! ## 4. Cast helpers and soundness proofs -/

private theorem condMeanK_cast {p v : ℚ} (hp0 : p ≠ 0) (hp1 : 1 - p ≠ 0) :
    ((condMeanKQ p v : ℚ) : ℝ) = conditionalMeanK (p : ℝ) (v : ℝ) := by
  have hp0' : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  have hp1' : 1 - (p : ℝ) ≠ 0 := by intro h; apply hp1; exact_mod_cast h
  unfold condMeanKQ conditionalMeanK conditionalMeanKBrace
  push_cast
  field_simp [hp0', hp1']

private theorem kExactKernelPolyQ_cast (x a t : ℚ) :
    ((kExactKernelPolyQ x a t : ℚ) : ℝ) = kExactKernelPoly (x : ℝ) (a : ℝ) (t : ℝ) := by
  unfold kExactKernelPolyQ kExactKernelPoly; push_cast; ring

private theorem kExactRectMaxQ_cast (xl xu al au t : ℚ) :
    ((kExactRectMaxQ xl xu al au t : ℚ) : ℝ) =
      kExactRectMax (xl : ℝ) (xu : ℝ) (al : ℝ) (au : ℝ) (t : ℝ) := by
  unfold kExactRectMaxQ kExactRectMax
  push_cast only [Rat.cast_max, kExactKernelPolyQ_cast]

private theorem clipIccQ_cast (lo hi z : ℚ) :
    ((clipIccQ lo hi z : ℚ) : ℝ) = clipIcc (lo : ℝ) (hi : ℝ) (z : ℝ) := by
  unfold clipIccQ clipIcc
  push_cast only [Rat.cast_max, Rat.cast_min]

private theorem kExactRectMinQ_cast (xl xu al au t : ℚ) :
    ((kExactRectMinQ xl xu al au t : ℚ) : ℝ) =
      kExactRectMin (xl : ℝ) (xu : ℝ) (al : ℝ) (au : ℝ) (t : ℝ) := by
  unfold kExactRectMinQ kExactRectMin
  push_cast only [Rat.cast_min, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat,
    clipIccQ_cast, kExactKernelPolyQ_cast]

private theorem monomialBernstein4Q_cast (deg : ℕ) (L U : ℚ) (i : Fin 5) :
    ((monomialBernstein4Q deg L U i : ℚ) : ℝ) = monomialBernstein4 deg (L : ℝ) (U : ℝ) i := by
  fin_cases i <;> rcases deg with _ | _ | _ | _ | _ | _ <;>
    simp [monomialBernstein4Q, monomialBernstein4]

private theorem centralBernsteinCoeffQ_cast (Al Au Bl Bu rho : ℚ) (i j : Fin 5) :
    ((centralBernsteinCoeffQ Al Au Bl Bu rho i j : ℚ) : ℝ) =
      centralBernsteinCoeffs (Al : ℝ) (Au : ℝ) (Bl : ℝ) (Bu : ℝ) (rho : ℝ) i j := by
  unfold centralBernsteinCoeffQ centralBernsteinCoeffs p1BernsteinCoeffs p2BernsteinCoeffs
  push_cast [monomialBernstein4Q_cast]
  ring

private theorem maxOver5Q_ge {f : Fin 5 → ℚ} {g : Fin 5 → ℝ}
    (h : ∀ i : Fin 5, g i ≤ (f i : ℝ)) (i : Fin 5) :
    g i ≤ (maxOver5Q f : ℝ) := by
  unfold maxOver5Q
  push_cast only [Rat.cast_max]
  fin_cases i
  · exact (h 0).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact (h 1).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (h 2).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (h 3).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (h 4).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

private theorem centralEnvelopeG_le_cast (Al Au Bl Bu ml mu rho : ℚ) :
    centralEnvelopeG (Al : ℝ) (Au : ℝ) (Bl : ℝ) (Bu : ℝ) (ml : ℝ) (mu : ℝ) (rho : ℝ) ≤
      (centralEnvelopeGQ Al Au Bl Bu ml mu rho : ℝ) := by
  unfold centralEnvelopeG centralEnvelopeGQ
  refine Finset.sup'_le _ _ fun ij _ => ?_
  refine maxOver5Q_ge (g := fun i =>
      max ((ml : ℝ) * centralBernsteinCoeffs (Al : ℝ) (Au : ℝ) (Bl : ℝ) (Bu : ℝ) (rho : ℝ) i ij.2)
        ((mu : ℝ) * centralBernsteinCoeffs (Al : ℝ) (Au : ℝ) (Bl : ℝ) (Bu : ℝ) (rho : ℝ) i ij.2))
    (fun i => ?_) ij.1
  refine maxOver5Q_ge (g := fun j =>
      max ((ml : ℝ) * centralBernsteinCoeffs (Al : ℝ) (Au : ℝ) (Bl : ℝ) (Bu : ℝ) (rho : ℝ) i j)
        ((mu : ℝ) * centralBernsteinCoeffs (Al : ℝ) (Au : ℝ) (Bl : ℝ) (Bu : ℝ) (rho : ℝ) i j))
    (fun j => ?_) ij.2
  dsimp only
  push_cast only [Rat.cast_max, Rat.cast_mul, centralBernsteinCoeffQ_cast]
  exact le_rfl

private theorem jointProductUpperQ_cast (b0 b1 g0 g1 : ℚ) :
    ((jointProductUpperQ b0 b1 g0 g1 : ℚ) : ℝ) =
      jointProductUpper (b0 : ℝ) (b1 : ℝ) (g0 : ℝ) (g1 : ℝ) := by
  unfold jointProductUpperQ jointProductUpper
  push_cast only [Rat.cast_max, Rat.cast_mul]

private theorem signedCellDefectLowerQ_cast (r0 r1 b0 b1 g0 g1 : ℚ) :
    ((signedCellDefectLowerQ r0 r1 b0 b1 g0 g1 : ℚ) : ℝ) =
      signedCellDefectLower (r0 : ℝ) (r1 : ℝ) (b0 : ℝ) (b1 : ℝ) (g0 : ℝ) (g1 : ℝ) := by
  unfold signedCellDefectLowerQ signedCellDefectLower
    intervalAbsLowerQ intervalAbsLower
    signedRhoBetaLowerQ signedRhoBetaLower
    signedRhoBetaUpperQ signedRhoBetaUpper
  push_cast only [Rat.cast_max, Rat.cast_min, Rat.cast_sub, Rat.cast_neg, Rat.cast_mul, Rat.cast_zero]

end BerryEsseen.Floor40CentralCoarse
