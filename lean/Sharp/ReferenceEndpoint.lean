module

public import Sharp.ThirdMomentPrice
public import Sharp.GaussianChord
public import Sharp.BinomialEndpoints

/-! Endpoint comparison before adding conditional noise. The probability,
the Bernoulli third moment and the Gaussian are bounded on the same strip.
A negative normalized endpoint must use the lower mass, since multiplying
by the mass reverses the order in that case. -/

@[expose] public section
noncomputable section
open BerryEsseen Set
namespace Sharp

theorem bernoulli_allowance_lower {n v V : ℝ} (hn : 0 < n) (hv : 0 < v) (hV : v ≤ V)
    (hsmall : V ≤ 1/2) :
    (40972/100000)*(1-2*V)/Real.sqrt (n*V) ≤ esseenConstant*bernoulliMoment v/Real.sqrt n := by
  have hr := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hV hn.le)
  have hnum := mul_le_mul esseen_enclosure.1 (show 1-2*V ≤ 1-2*v by linarith)
    (show 0 ≤ 1-2*V by linarith) (show 0 ≤ esseenConstant by linarith [esseen_enclosure.1])
  have denom : 0 < Real.sqrt (n*v) := Real.sqrt_pos.mpr (mul_pos hn hv)
  have pos : (0:ℝ) ≤ 40972/100000*(1-2*V) := mul_nonneg (by norm_num) (by linarith)
  have h := div_le_div_of_nonneg_left pos denom hr
  apply h.trans
  have eq : esseenConstant*bernoulliMoment v/Real.sqrt n =
      esseenConstant*(1-2*v)/Real.sqrt (n*v) := by
    rw [bernoulliMoment,Real.sqrt_mul hn.le]; ring
  rw [eq]
  exact div_le_div_of_nonneg_right hnum denom.le

/-- x is a certified rational lower Gaussian argument. The only numerical
test outside the endpoint computations is the single budget inequality. -/
theorem reference_endpoint {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {l h p u V lower : ℝ} (hl : 0 < l) (hh : h < 1) (hp : p ∈ Icc l h)
    (hu : 0 ≤ (k:ℝ)+u) (hun : (k:ℝ)+u ≤ n)
    (hV : p*(1-p) ≤ V) (hsmall : V ≤ 1/2) (m : ℕ) (x : ℚ)
    (hx : (x:ℝ) ≤ (k+u-n*h)/Real.sqrt (n*(h*(1-h)))) :
    let mmin := min (binomialMass n k l) (binomialMass n k h)
    let mmax := binomialMass n k (min h (max l ((k:ℝ)/n)))
    lower*(if 0 ≤ lower then mmax else mmin) ≤ (40972/100000)*(1-2*V)/Real.sqrt (n*V) +
      (gaussianCDFRatLower m x:ℝ) - ∑ j ∈ Finset.range (k+1), binomialMass n j l →
    lower ≤ referenceGain ((k:ℝ)-n*p) (Real.sqrt (n*(p*(1-p)))) (binomialMass n k p)
      (esseenConstant*bernoulliMoment (p*(1-p))/Real.sqrt n -
        ∑ j ∈ Finset.range (k+1), binomialMass n j p) u := by
  intro mmin mmax budget
  have hn : (0:ℝ) < n := by exact_mod_cast hk.trans hkn
  have ppos := hl.trans_le hp.1
  have qpos := sub_pos.mpr (hp.2.trans_lt hh)
  have peak := binomialMass_le_clamped hk hkn hl.le hh.le hp
  have low := min_binomialMass_le hkn.le hl.le hh.le hp
  have scaled : lower*binomialMass n k p ≤ lower*(if 0 ≤ lower then mmax else mmin) := by
    split
    · exact mul_le_mul_of_nonneg_left peak ‹_›
    · exact mul_le_mul_of_nonpos_left low (le_of_not_ge ‹_›)
  have cdf := binomialCDF_antitoneOn n k (a := l) (b := p)
    ⟨hl.le,(hp.1.trans hp.2).trans hh.le⟩ ⟨ppos.le,hp.2.trans hh.le⟩ hp.1
  have z := binomial_coordinate_antitone hn hu hun (a := p) (b := h)
    ⟨ppos,hp.2.trans_lt hh⟩ ⟨ppos.trans_le hp.2,hh⟩ hp.2
  have gauss := (gaussianCDFRatLower_le m x).trans (gaussianCDF_mono (hx.trans z))
  have bernoulli := bernoulli_allowance_lower hn (mul_pos ppos qpos) hV hsmall
  have cn : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn.le
  have mass : 0 < binomialMass n k p := by unfold binomialMass; positivity
  unfold referenceGain
  apply (le_div_iff₀ mass).mpr
  rw [show (k:ℝ)-n*p+u = k+u-n*p by ring]
  linarith only [scaled,budget,bernoulli,gauss,cdf]

end Sharp
