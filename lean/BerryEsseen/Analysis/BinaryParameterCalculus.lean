module

public import BerryEsseen.Analysis.ScalarNormalizations

/-! # Dependence of the two Bernoulli endpoint errors on the probability

The closed discrepancy at count `k` uses the prefix of length `k+1`.
The opposite, left-limit discrepancy uses the prefix of length `k` and the
opposite sign. The formulas below include the empty prefix at zero and
the complete prefix at the last atom. We differentiate the target term
as well, so endpoint comparisons can retain the same sharp constant over
a whole parameter interval. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

private theorem variance_deriv (p : ℝ) :
    HasDerivAt (fun x : ℝ => x*(1-x)) (1-2*p) p :=
  ((hasDerivAt_id p).mul ((hasDerivAt_id p).const_sub 1)).congr_deriv (by dsimp only [id_eq]; ring)

def binaryRhoSlope (p : ℝ) : ℝ :=
  let v := p*(1-p)
  (-(1+2*v)*(1-2*p)/(2*v*Real.sqrt v))

/-- Derivative of the third absolute moment of the standardized two-point law. -/
theorem hasDerivAt_rhoB {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt rhoB (binaryRhoSlope p) p := by
  let v := p*(1-p)
  have hv : 0 < v := mul_one_sub_pos_of_mem_Ioo hp
  have hroot := Real.sqrt_pos.mpr hv
  have hsq := Real.sq_sqrt hv.le
  have hr := (Real.hasDerivAt_sqrt hv.ne').comp p (variance_deriv p)
  have hnum := ((variance_deriv p).const_mul 2).const_sub 1
  change HasDerivAt (fun x : ℝ => (1 - 2*x*(1-x))/Real.sqrt (x*(1-x))) _ p
  simp_rw [mul_assoc (2:ℝ)]
  refine (hnum.div hr hroot.ne').congr_deriv ?_
  change (-(2*(1-2*p))*Real.sqrt v - (1-2*v)*((1/(2*Real.sqrt v))*(1-2*p))) /
    (Real.sqrt v)^2 = -(1+2*v)*(1-2*p)/(2*v*Real.sqrt v)
  field_simp [hroot.ne', hv.ne']
  rw [hsq]
  ring

/-- The curvature simplifies to `3ρ/(4v²)` with `v = p(1-p)`. -/
theorem hasDerivAt_binaryRhoSlope {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt binaryRhoSlope (3*rhoB p/(4*(p*(1-p))^2)) p := by
  let v := p*(1-p)
  have hv : 0 < v := mul_one_sub_pos_of_mem_Ioo hp
  have hroot := Real.sqrt_pos.mpr hv
  have hsq := Real.sq_sqrt hv.le
  have hr := (Real.hasDerivAt_sqrt hv.ne').comp p (variance_deriv p)
  have hdroot : HasDerivAt (fun x : ℝ => 2*(x*(1-x))*Real.sqrt (x*(1-x)))
      (3*(1-2*p)*Real.sqrt v) p := by
    refine (((variance_deriv p).const_mul 2).mul hr).congr_deriv ?_
    change 2*(1-2*p)*Real.sqrt v + (2*v)*((1/(2*Real.sqrt v))*(1-2*p)) = _
    field_simp [hroot.ne']
    nlinarith only [hsq,congrArg (fun t : ℝ => p*t) hsq]
  have hdnum := (((variance_deriv p).const_mul 2).const_add 1).neg.mul
    (((hasDerivAt_id p).const_mul 2).const_sub 1)
  unfold binaryRhoSlope
  refine (hdnum.div hdroot (show 2*v*Real.sqrt v ≠ 0 by positivity)).congr_deriv ?_
  unfold rhoB
  dsimp only [Function.comp_apply, id_eq, Pi.neg_apply, Pi.mul_apply]
  simp only [mul_assoc (2:ℝ) p, show p*(1-p)=v from rfl]
  field_simp [hroot.ne', hv.ne']
  dsimp only [v]
  ring

/-- First derivative of the binomial probability of counts strictly below `m`. -/
def binaryPrefixSlope (n m : ℕ) (p : ℝ) : ℝ :=
  if m = 0 then 0 else -(n:ℝ)*bernoulliSumMass p (n-1) (m-1)

/-- The derivative vanishes at both the empty and complete prefix. -/
theorem hasDerivAt_binaryPrefix {n m : ℕ} (hn : 0 < n) (hm : m ≤ n+1) (p : ℝ) :
    HasDerivAt (fun x => ∑ j ∈ Finset.range m, bernoulliSumMass x n j)
      (binaryPrefixSlope n m p) p := by
  cases m with
  | zero => simpa [binaryPrefixSlope] using (hasDerivAt_const p (0:ℝ))
  | succ k =>
    have hk : k ≤ n := by omega
    rcases lt_or_eq_of_le hk with hk | heq
    · simpa [binaryPrefixSlope,bernoulliSumMass,neg_mul,mul_assoc] using
        (hasDerivAt_sum_bernoulliSumMass hk p)
    · subst k
      have hz : (n-1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp_rw [sum_bernoulliSumMass]
      simpa [binaryPrefixSlope,bernoulliSumMass,hz] using
        (hasDerivAt_const p (1:ℝ))

theorem hasDerivAt_binaryPrefixSlope {n m : ℕ} (hn : 0 < n) (hm : m ≤ n+1)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (binaryPrefixSlope n m)
      (binaryPrefixSlope n m p * ((m-1:ℕ) - ((n-1:ℕ):ℝ)*p)/(p*(1-p))) p := by
  change HasDerivAt (fun x => binaryPrefixSlope n m x) _ p
  cases m with
  | zero => simpa [binaryPrefixSlope] using (hasDerivAt_const p (0:ℝ))
  | succ k =>
    have hk : k ≤ n := by omega
    rcases lt_or_eq_of_le hk with hk | heq
    · have h := ((hasDerivAt_bernoulliSumMass (n := n-1) (k := k) (by omega) hp).const_mul (-(n:ℝ)))
      simp only [binaryPrefixSlope,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one]
      exact h.congr_deriv (by ring)
    · subst k
      have hz : (n-1).choose n = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simpa [binaryPrefixSlope,bernoulliSumMass,hz] using (hasDerivAt_const p (0:ℝ))

def binaryAtomSlope (n k : ℕ) (p : ℝ) : ℝ :=
  let v := p*(1-p)
  (-((k:ℝ)+((n:ℝ)-2*(k:ℝ))*p)/(2*Real.sqrt n*(v*Real.sqrt v)))

def binaryAtomCurvature (n k : ℕ) (p : ℝ) : ℝ :=
  let v := p*(1-p)
  (-((n:ℝ)-2*(k:ℝ))/(2*Real.sqrt n*(v*Real.sqrt v)) +
    3*((k:ℝ)+((n:ℝ)-2*(k:ℝ))*p)*(1-2*p)/(4*Real.sqrt n*(v^2*Real.sqrt v)))

/-- Excess of the signed, unnormalized Bernoulli discrepancy over `T ρ`.
For the upper endpoint use `s=1,m=k+1`; for the left limit use `s=-1,m=k`. -/
def binaryParameterExcess (n k m : ℕ) (s T p : ℝ) : ℝ :=
  s*Real.sqrt n*((∑ j ∈ Finset.range m, bernoulliSumMass p n j) -
    gaussianCDF (bernoulliSumAtom p n k)) - T*rhoB p

def binaryParameterSlope (n k m : ℕ) (s T p : ℝ) : ℝ :=
  s*Real.sqrt n*(binaryPrefixSlope n m p -
    gaussianPDFReal 0 1 (bernoulliSumAtom p n k)*binaryAtomSlope n k p) - T*binaryRhoSlope p

def binaryParameterCurvature (n k m : ℕ) (s T p : ℝ) : ℝ :=
  let v := p*(1-p)
  let z := bernoulliSumAtom p n k
  s*Real.sqrt n*(binaryPrefixSlope n m p * ((m-1:ℕ)-((n-1:ℕ):ℝ)*p)/v -
    gaussianPDFReal 0 1 z * (binaryAtomCurvature n k p - z * (binaryAtomSlope n k p)^2)) -
    T*(3*rhoB p/(4*v^2))

theorem hasDerivAt_binaryParameterExcess {n m : ℕ} (hn : 0 < n) (hm : m ≤ n+1)
    (k : ℕ) (s T : ℝ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (binaryParameterExcess n k m s T) (binaryParameterSlope n k m s T p) p ∧
    HasDerivAt (binaryParameterSlope n k m s T) (binaryParameterCurvature n k m s T p) p := by
  obtain ⟨hΦ,hΦ',_⟩ := abs_secondDeriv_gaussianCDF_comp_bernoulliSumAtom_le hn k hp le_rfl
  exact ⟨(((hasDerivAt_binaryPrefix hn hm p).sub hΦ).const_mul (s*Real.sqrt n)).sub
    ((hasDerivAt_rhoB hp).const_mul T),
    (((hasDerivAt_binaryPrefixSlope hn hm hp).sub hΦ').const_mul (s*Real.sqrt n)).sub
    ((hasDerivAt_binaryRhoSlope hp).const_mul T)⟩

/-- On a closed probability cell a curvature enclosure gives a quadratic price.
The supremum on the cell is bounded by its two endpoint excesses plus this price. -/
theorem binaryParameterExcess_le_chord {n m : ℕ} (hn : 0 < n) (hm : m ≤ n+1)
    (k : ℕ) (s T : ℝ) {l h M p : ℝ} (hl : 0 < l) (hh : h < 1)
    (hM : 0 ≤ M) (hcurve : ∀ x ∈ Icc l h, |binaryParameterCurvature n k m s T x| ≤ M)
    (hp : p ∈ Icc l h) :
    binaryParameterExcess n k m s T p ≤
      max (binaryParameterExcess n k m s T l) (binaryParameterExcess n k m s T h) +
        M*(h-l)^2/8 := by
  have hd (x : ℝ) (hx : x ∈ Icc l h) :=
    hasDerivAt_binaryParameterExcess hn hm k s T (show x ∈ Ioo (0:ℝ) 1 from
      ⟨hl.trans_le hx.1,hx.2.trans_lt hh⟩)
  exact c2_le_max_endpoints_add (hp.1.trans hp.2) hM (fun x hx => (hd x hx).1)
    (fun x hx => (hd x hx).2) hcurve hp

end BerryEsseen
