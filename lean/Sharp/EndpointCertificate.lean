module

public import Sharp.ReferenceEndpoint
public import Sharp.BernoulliVariance

/-! Rational endpoint inputs for the chord. The square-root and Gaussian
bounds refer to the displayed probability strip and the actual rational
phase. All rounding is outside the trusted argument. -/

@[expose] public section
namespace Sharp

def ratBinomialMass (n k : ℕ) (p : ℚ) : ℚ := n.choose k * p^k*(1-p)^(n-k)

theorem ratBinomialMass_cast (n k : ℕ) (p : ℚ) : (ratBinomialMass n k p:ℝ) = binomialMass n k p := by
  simp [ratBinomialMass,binomialMass]

structure Endpoint where
  count : ℕ
  lo : ℚ
  hi : ℚ
  phase : ℚ
  lower : ℚ
  rootMax : ℚ
  argument : ℚ
  order : ℕ

namespace Endpoint

/-- x ≤ d/sqrt(s), checked by signs and squared rational comparisons.
For negative d, x must be negative and its absolute size sufficiently large. -/
def belowRootRatio (x d s : ℚ) : Bool :=
  decide ((0 ≤ d ∧ (x ≤ 0 ∨ x^2*s ≤ d^2)) ∨ (x ≤ 0 ∧ d^2 ≤ x^2*s))

theorem belowRootRatio_sound {x d s : ℚ} (hs : 0 < s) (h : belowRootRatio x d s = true) :
    (x:ℝ) ≤ d/Real.sqrt s := by
  have hr := Real.sqrt_pos.mpr (show 0 < (s:ℝ) by exact_mod_cast hs)
  have he : ((x:ℝ)*Real.sqrt s)^2 = (x:ℝ)^2*s := by
    rw [mul_pow,Real.sq_sqrt (show (0:ℝ) ≤ s by exact_mod_cast hs.le)]
  apply (le_div_iff₀ hr).2
  rcases of_decide_eq_true h with ⟨hd,hx|hq⟩|⟨hx,hq⟩
  · exact (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hx) hr.le).trans (by exact_mod_cast hd)
  · have D : (0:ℝ) ≤ d := by exact_mod_cast hd
    have Q : (x:ℝ)^2*s ≤ (d:ℝ)^2 := by exact_mod_cast hq
    nlinarith only [he,Q,D]
  · have X : (x:ℝ)*Real.sqrt s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hx) hr.le
    have Q : (d:ℝ)^2 ≤ (x:ℝ)^2*s := by exact_mod_cast hq
    nlinarith only [he,Q,X]

def weightedLower (r : Endpoint) (n : ℕ) : ℚ :=
  let prob := if 0 ≤ r.lower then min r.hi (max r.lo (r.count/n : ℚ)) else r.lo
  r.lower*(if 0 ≤ r.lower then ratBinomialMass n r.count prob
    else min (ratBinomialMass n r.count r.lo) (ratBinomialMass n r.count r.hi))

def check (r : Endpoint) (n : ℕ) : Bool :=
  let V := varianceMax r.lo r.hi
  let d := r.count+r.phase-n*r.hi
  let s := n*(r.hi*(1-r.hi))
  decide (0 < r.count ∧ r.count < n ∧ 0 < r.lo ∧ r.lo ≤ r.hi ∧ r.hi < 1 ∧
    0 ≤ r.count+r.phase ∧ r.count+r.phase ≤ n ∧ 0 < V ∧ V ≤ 1/2 ∧
    0 < r.rootMax ∧ n*V ≤ r.rootMax^2) &&
    belowRootRatio r.argument d s &&
    decide (r.weightedLower n ≤ (40972/100000)*(1-2*V)/r.rootMax +
      BerryEsseen.gaussianCDFRatLower r.order r.argument -
      ∑ j ∈ Finset.range (r.count+1), ratBinomialMass n j r.lo)

theorem sound {r : Endpoint} {n : ℕ} (h : r.check n = true) {p : ℝ}
    (hp : p ∈ Set.Icc (r.lo:ℝ) r.hi) :
    (r.lower:ℝ) ≤ referenceGain ((r.count:ℝ)-n*p) (Real.sqrt (n*(p*(1-p))))
      (binomialMass n r.count p) (BerryEsseen.esseenConstant*bernoulliMoment (p*(1-p))/Real.sqrt n -
        ∑ j ∈ Finset.range (r.count+1), binomialMass n j p) r.phase := by
  obtain ⟨⟨hb,hx⟩,hbnd⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
  obtain ⟨hk,hkn,hl,hlh,hh,ha,hb,hV,hhalf,hr,hr₂⟩ := of_decide_eq_true hb
  have hn : (0:ℚ) < n := by exact_mod_cast hk.trans hkn
  have hs : (0:ℚ) < n*(r.hi*(1-r.hi)) := mul_pos hn (mul_pos (hl.trans_le hlh) (sub_pos.mpr hh))
  have gx := belowRootRatio_sound hs hx
  push_cast at gx
  have half : (varianceMax r.lo r.hi:ℝ) ≤ 1/2 := by simpa using (Rat.cast_le (K := ℝ)).mpr hhalf
  apply reference_endpoint hk hkn (by exact_mod_cast hl) (by exact_mod_cast hh) hp
    (by exact_mod_cast ha) (by exact_mod_cast hb) (varianceMax_sound hp) half r.order r.argument gx
  have budget := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hbnd)
  unfold weightedLower at budget
  push_cast at budget
  simp only [ratBinomialMass_cast] at budget
  have hr' : 0 < (r.rootMax:ℝ) := by exact_mod_cast hr
  have hpos : (0:ℝ) < n*(varianceMax r.lo r.hi:ℝ) := mul_pos (by exact_mod_cast hn) (by exact_mod_cast hV)
  have sqrtBound : Real.sqrt (n*(varianceMax r.lo r.hi:ℝ)) ≤ r.rootMax := by
    have H : (n:ℝ)*(varianceMax r.lo r.hi:ℝ) ≤ (r.rootMax:ℝ)^2 := by exact_mod_cast hr₂
    nlinarith only [H,Real.sq_sqrt hpos.le,hr']
  have num : (0:ℝ) ≤ 40972/100000*(1-2*(varianceMax r.lo r.hi:ℝ)) := by
    linarith only [half]
  have changeDen := div_le_div_of_nonneg_left num (Real.sqrt_pos.mpr hpos) sqrtBound
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at changeDen
  by_cases sign : 0 ≤ r.lower
  · have sign' : 0 ≤ (r.lower:ℝ) := by exact_mod_cast sign
    simp [sign,sign',ratBinomialMass_cast] at budget ⊢
    linarith only [budget,changeDen]
  · have sign' : ¬ 0 ≤ (r.lower:ℝ) := by exact_mod_cast sign
    simp [sign,sign',ratBinomialMass_cast] at budget ⊢
    linarith only [budget,changeDen]

end Endpoint
end Sharp
