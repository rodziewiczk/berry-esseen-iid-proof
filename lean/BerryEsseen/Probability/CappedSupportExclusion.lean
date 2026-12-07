module

public import BerryEsseen.Probability.SupportEnvelope
public import BerryEsseen.Analysis.CubicRayBound

/-!
# Explicit parameter caps in the predecessor support inequality

The moments and maximizing law are the actual ones throughout. A nonpositive
cubic `Q` permits replacing the optimal constant by a lower bound; reversing
that sign would reverse the needed inequality. The predecessor loss is bounded
by its positive part, never silently assumed nonpositive.

The general Gaussian input is an explicit pointwise inequality, to be supplied
by a proved analytic envelope. The coarse Gaussian bound is supplied here,
giving a cubic outer-ray test with closed endpoint coverage.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace BerryEsseen

/-- The capped moment expression, at absolute displacement `u`. -/
def supportCapQ (N r b u : ℝ) : ℝ :=
  -u^3 + 3/2*r*u^2 + 3*b*u + (384/1000)*r/N

/-- The coarse Gaussian bound plus the capped contact terms. -/
def cappedSupportPolynomial (N r b c S q u : ℝ) : ℝ :=
  u^3/15+u/5+1/4 + c*supportCapQ N r b u + r*S*q

/-- The positive-part loss bound supplies exactly the predecessor upper
bound used below. This does not assert monotonicity of optimal constants. -/
theorem predecessor_le_of_positivePart_gap {n : ℕ} (hn : 0 < n) (q : ℝ)
    (hgap : (n : ℝ) * max (optimalConstant (n-1)-optimalConstant n) 0 ≤ q) :
    optimalConstant (n-1) ≤ optimalConstant n + q/(n : ℝ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := (le_div_iff₀ hn0).mpr
    (show (optimalConstant (n-1)-optimalConstant n)*(n : ℝ) ≤ q by
      have hm := mul_le_mul_of_nonneg_left
        (le_max_left (optimalConstant (n-1)-optimalConstant n) 0) hn0.le
      nlinarith only [hm, hgap])
  linarith only [h]

/-- Whole-band moment domination; no attained law is needed for this
algebraic implication. The index denominator is positive. -/
theorem supportMomentExpression_le_cap {n N rho beta r b t : ℝ}
    (hN : 0 < N) (hNn : N ≤ n) (hrho : 0 ≤ rho) (hr : rho ≤ r)
    (hb : |beta| ≤ b) (he : supportScaleExcess n ≤ (384/1000)/n) :
    -|t|^3 + 3/2*rho*t^2 + 3*beta*t + rho*supportScaleExcess n ≤
      supportCapQ N r b |t| := by
  have hn0 : 0 < n := hN.trans_le hNn
  have hr0 : 0 ≤ r := hrho.trans hr
  have hquad : 3/2*rho*t^2 ≤ 3/2*r*|t|^2 := by
    rw [sq_abs]
    gcongr
  have hlin : 3*beta*t ≤ 3*b*|t| := by
    have hbt : beta*t ≤ b*|t| := calc
      beta*t ≤ |beta*t| := le_abs_self _
      _ = |beta| * |t| := abs_mul _ _
      _ ≤ b*|t| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    linarith only [hbt]
  have hexcess : rho*supportScaleExcess n ≤ (384/1000)*r/N := calc
    _ ≤ rho*((384/1000)/n) := mul_le_mul_of_nonneg_left he hrho
    _ ≤ r*((384/1000)/n) := by gcongr
    _ ≤ r*((384/1000)/N) := by gcongr
    _ = _ := by ring
  unfold supportCapQ
  linarith only [hquad, hlin, hexcess]

/-- Bounds on a same-law moment expression and predecessor loss give the
upper contact contribution `c Q + r S q`. The lower bound on `C` is usable
because `Q≤0`. -/
theorem cappedContactTerms_le {n N rho beta r b c C S q t : ℝ}
    (hN : 0 < N) (hNn : N ≤ n) (hrho : 0 ≤ rho) (hr : rho ≤ r)
    (hb : |beta| ≤ b) (hc : 0 ≤ c) (hC : c ≤ C) (hq : 0 ≤ q)
    (hs : supportScale n ≤ S)
    (he : supportScaleExcess n ≤ (384/1000)/n)
    (hQ : supportCapQ N r b |t| ≤ 0) :
    C*(-|t|^3 + 3/2*rho*t^2 + 3*beta*t + rho*supportScaleExcess n) +
      rho*supportScale n*n*(C+q/n-C) ≤
      c*supportCapQ N r b |t| + r*S*q := by
  have hn0 : 0 < n := hN.trans_le hNn
  have hr0 : 0 ≤ r := hrho.trans hr
  have hs0 : 0 ≤ supportScale n := Real.sqrt_nonneg _
  have hmoment := supportMomentExpression_le_cap (t := t) hN hNn hrho hr hb he
  have hfirst : C*(-|t|^3+3/2*rho*t^2+3*beta*t+rho*supportScaleExcess n) ≤
      c*supportCapQ N r b |t| := calc
    _ ≤ C*supportCapQ N r b |t| := mul_le_mul_of_nonneg_left hmoment (hc.trans hC)
    _ ≤ _ := mul_le_mul_of_nonpos_right hC hQ
  have hgap : rho*supportScale n*n*(C+q/n-C) = rho*supportScale n*q := by
    field_simp [hn0.ne']
    ring
  have hsecond : rho*supportScale n*q ≤ r*S*q := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul hr hs hs0 hr0) hq
  rw [hgap]
  exact add_le_add hfirst hsecond

/-- An explicit Gaussian upper bound and the numerical caps give a necessary
nonnegative expression at any support point of the same actual optimizer. -/
theorem cappedSupport_nonneg_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n N : ℕ) (hN : 36 ≤ N) (hNn : N ≤ n) (H r b c S q G t : ℝ)
    (hprev : optimalConstant (n-1) ≤ optimalConstant n + q/(n : ℝ))
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H-gaussianCDF (H/Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r) (hb : |signedSecondMoment P| ≤ b)
    (hc : 0 ≤ c) (hC : c ≤ optimalConstant n) (hq : 0 ≤ q)
    (hs : supportScale (n : ℝ) ≤ S)
    (hQ : supportCapQ (N : ℝ) r b |t| ≤ 0)
    (hG : predecessorGaussianTerm n H t ≤ G)
    (ht : t ∈ (P : Measure ℝ).support) :
    0 ≤ G+c*supportCapQ (N : ℝ) r b |t|+r*S*q := by
  have hn : 36 ≤ n := hN.trans hNn
  have hcontact := predecessor_contact_of_attains hP n (by omega) H
    (optimalConstant n+q/(n : ℝ)) hprev hmax t ht
  have hcap := cappedContactTerms_le
    (show (0 : ℝ) < N by exact_mod_cast (show 0 < N by omega))
    (show (N : ℝ) ≤ n by exact_mod_cast hNn)
    hP.thirdAbsoluteMoment_pos.le hr hb hc hC hq hs
    (supportScaleExcess_bounds_nat hn).2.le hQ
  linarith only [hcontact, hcap, hG]

/-- Strict negativity of the capped envelope excludes an actual closed-support
point. The Gaussian bound may be supplied by the frozen fifth-order envelope. -/
theorem not_mem_support_of_cappedSupport_neg
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n N : ℕ) (hN : 36 ≤ N) (hNn : N ≤ n) (H r b c S q G t : ℝ)
    (hprev : optimalConstant (n-1) ≤ optimalConstant n+q/(n : ℝ))
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H-gaussianCDF (H/Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r) (hb : |signedSecondMoment P| ≤ b)
    (hc : 0 ≤ c) (hC : c ≤ optimalConstant n) (hq : 0 ≤ q)
    (hs : supportScale (n : ℝ) ≤ S)
    (hQ : supportCapQ (N : ℝ) r b |t| ≤ 0)
    (hG : predecessorGaussianTerm n H t ≤ G)
    (henv : G+c*supportCapQ (N : ℝ) r b |t|+r*S*q < 0) :
    t ∉ (P : Measure ℝ).support := by
  intro ht
  exact (not_lt_of_ge (cappedSupport_nonneg_of_attains hP n N hN hNn H r b c S q
    G t hprev hmax hr hb hc hC hq hs hQ hG ht)) henv

/-- The coarse Gaussian inequality is strict, so its capped cubic is strictly
positive at support points. This permits exclusion even when the cubic is zero. -/
theorem cappedSupportPolynomial_pos_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n N : ℕ) (hN : 36 ≤ N) (hNn : N ≤ n) (H r b c S q t : ℝ)
    (hprev : optimalConstant (n-1) ≤ optimalConstant n+q/(n : ℝ))
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H-gaussianCDF (H/Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r) (hb : |signedSecondMoment P| ≤ b)
    (hc : 0 ≤ c) (hC : c ≤ optimalConstant n) (hq : 0 ≤ q)
    (hs : supportScale (n : ℝ) ≤ S)
    (hQ : supportCapQ (N : ℝ) r b |t| ≤ 0)
    (ht : t ∈ (P : Measure ℝ).support) :
    0 < cappedSupportPolynomial (N : ℝ) r b c S q |t| := by
  have hself := cappedSupport_nonneg_of_attains hP n N hN hNn H r b c S q
    (predecessorGaussianTerm n H t) t hprev hmax hr hb hc hC hq hs hQ le_rfl ht
  have hG := (le_abs_self (predecessorGaussianTerm n H t)).trans_lt
    (abs_predecessorGaussianTerm_lt n (by omega) H t)
  unfold cappedSupportPolynomial
  linarith only [hself, hG]

/-- Nonpositive coarse cubic values are excluded, including the equality
boundary, because the underlying Gaussian comparison is strict. -/
theorem not_mem_support_of_cappedSupportPolynomial_nonpos
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n N : ℕ) (hN : 36 ≤ N) (hNn : N ≤ n) (H r b c S q t : ℝ)
    (hprev : optimalConstant (n-1) ≤ optimalConstant n+q/(n : ℝ))
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H-gaussianCDF (H/Real.sqrt (n : ℝ))) = optimalConstant n)
    (hr : thirdAbsoluteMoment P ≤ r) (hb : |signedSecondMoment P| ≤ b)
    (hc : 0 ≤ c) (hC : c ≤ optimalConstant n) (hq : 0 ≤ q)
    (hs : supportScale (n : ℝ) ≤ S)
    (hQ : supportCapQ (N : ℝ) r b |t| ≤ 0)
    (henv : cappedSupportPolynomial (N : ℝ) r b c S q |t| ≤ 0) :
    t ∉ (P : Measure ℝ).support := by
  intro ht
  exact (not_le_of_gt (cappedSupportPolynomial_pos_of_attains hP n N hN hNn H r b c S q
    t hprev hmax hr hb hc hC hq hs hQ ht)) henv

end BerryEsseen
