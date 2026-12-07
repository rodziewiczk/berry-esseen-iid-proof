module

public import BerryEsseen.Analysis.BinaryCountLocation
public import BerryEsseen.Analysis.BinaryParameterCalculus

/-! # A stationary Esseen-row count lies below the mean

Differentiating at fixed count gives a cancellation between the binomial
prefix and the moving Gaussian endpoint. Write the binomial mass as its
Gaussian approximation times E. The terms of order n then combine to
n(1−E), which the local Stirling estimate controls even as n tends to
infinity. For a nonnegative count displacement the remaining terms force a
strictly positive derivative at any target at least 2/5. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

private theorem prefix_slope_of_mass {n k : ℕ} (hk : k < n) {p : ℝ} (hp : p < 1) :
    binaryPrefixSlope n (k+1) p = -((n:ℝ)-k)/(1-p)*bernoulliSumMass p n k := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hk' : k ≤ m := by omega
  have hc : (m.choose k:ℝ)*(m+1) = ((m+1).choose k:ℝ)*((m:ℝ)+1-k) := by
    have eq := congrArg (Nat.cast (R := ℝ)) (Nat.choose_mul_succ_eq m k)
    simpa only [Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_succ,Nat.cast_add,Nat.cast_one] using eq
  simp only [binaryPrefixSlope,Nat.succ_ne_zero,ite_false,Nat.add_one_sub_one,bernoulliSumMass]
  rw [show m+1-k = (m-k)+1 by omega,pow_succ]
  push_cast
  field_simp [(sub_pos.mpr hp).ne']
  linear_combination -p^k*hc

/-- Cancelling the leading terms before bounding each side keeps the
stationarity test uniform in n. -/
private theorem scaled_slope_identity {n k : ℕ} (hk : k < n) {p E T : ℝ} (hp : p ∈ Ioo 0 1)
    (hM : Real.sqrt (n:ℝ)*bernoulliSumMass p n k =
      gaussianPDFReal 0 1 (bernoulliSumAtom p n k) / Real.sqrt (p*(1-p)) * E) :
    let v := p*(1-p)
    let δ := (k:ℝ)-n*p
    let f := gaussianPDFReal 0 1 (bernoulliSumAtom p n k)
    binaryParameterSlope n k (k+1) 1 T p * Real.sqrt v =
      f*((n:ℝ)*(1-E) + δ/(1-p)*E + δ*(1-2*p)/(2*v)) +
      T*((1+2*v)*(1-2*p)/(2*v)) := by
  let v := p*(1-p)
  let δ := (k:ℝ)-n*p
  let f := gaussianPDFReal 0 1 (bernoulliSumAtom p n k)
  have hv : 0 < v := mul_pos hp.1 (sub_pos.mpr hp.2)
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hgap : (n:ℝ)-k = (n:ℝ)*(1-p)-δ := by dsimp [δ]; ring
  have hgeom : (k:ℝ)+(n-2*k)*p = (n:ℝ)*(2*v)+δ*(1-2*p) := by dsimp [δ,v]; ring
  change Real.sqrt n*bernoulliSumMass p n k = f/Real.sqrt v*E at hM
  change binaryParameterSlope n k (k+1) 1 T p * Real.sqrt v = _
  unfold binaryParameterSlope
  rw [prefix_slope_of_mass hk hp.2]
  rw [one_mul]
  change (Real.sqrt n*(-((n:ℝ)-k)/(1-p)*bernoulliSumMass p n k -
    f*(-((k:ℝ)+(n-2*k)*p)/(2*Real.sqrt n*(v*Real.sqrt v)))) -
    T*(-(1+2*v)*(1-2*p)/(2*v*Real.sqrt v))) * Real.sqrt v =
    f*((n:ℝ)*(1-E)+δ/(1-p)*E+δ*(1-2*p)/(2*v))+T*((1+2*v)*(1-2*p)/(2*v))
  rw [hgap,hgeom,mul_sub,show Real.sqrt n*(-((n:ℝ)*(1-p)-δ)/(1-p)*bernoulliSumMass p n k) =
      -((n:ℝ)*(1-p)-δ)/(1-p)*(Real.sqrt n*bernoulliSumMass p n k) by ring,hM]
  field_simp [(sub_pos.mpr hp.2).ne',hv.ne',(Real.sqrt_pos.mpr hv).ne',(Real.sqrt_pos.mpr hn).ne']
  ring

/-- At and to the right of the mean a localized count on the Esseen row
has a strictly positive parameter derivative at every target T ≥ 2/5. -/
theorem binaryCountLocation_slope_pos_of_nonneg {n k : ℕ} (hn : 6000000 ≤ n) (hk : k < n)
    {p T : ℝ} (hp : p ∈ Icc (418/1000) (420/1000)) (hT : 2/5 ≤ T)
    (hδ : (k:ℝ)-(n:ℝ)*p ∈ Icc 0 4) :
    0 < binaryParameterSlope n k (k+1) 1 T p := by
  let δ := (k:ℝ)-(n:ℝ)*p
  let v := p*(1-p)
  let f := gaussianPDFReal 0 1 (bernoulliSumAtom p n k)
  have hpI : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hp.1],by linarith [hp.2]⟩
  have hv : 0 < v := mul_pos hpI.1 (sub_pos.mpr hpI.2)
  have hv' : v ≤ 1/4 := by dsimp [v]; nlinarith only [sq_nonneg (p-1/2)]
  have hw : 4/25 ≤ 1-2*p := by linarith only [hp.2]
  have hn' : (6000000:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  change 0 ≤ δ ∧ δ ≤ 4 at hδ
  have habs : |δ| ≤ 4 := (abs_of_nonneg hδ.1).le.trans hδ.2
  obtain ⟨ζ,hm,hζ⟩ := binaryCountLocation_mass_tilt hn hk.le hp habs
  change |ζ| ≤ (7/20)*(|δ|+1)/n at hζ
  rw [abs_of_nonneg hδ.1] at hζ
  let E := Real.exp ζ
  have he := binaryCountLocation_tilt_factor (e := 1/100) (by linarith : 40 ≤ (n:ℝ))
    (by linarith) (by linarith only [hδ.2]) hζ
  have hnear : (n:ℝ)*(1-E) ≥ -((7/20)*(δ+1)+1/100) := by
    have hs : E-1 ≤ ((7/20)*(δ+1)+1/100)/(n:ℝ) := by linarith only [he.2]
    have hu := (le_div_iff₀ hn0).mp hs
    linarith only [hu]
  have hhalf : 1/2 ≤ E := by
    have hs : (7/20)*(δ+1)/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hn0).mpr (by linarith only [hδ.2,hn'])
    linarith only [he.1,hs]
  have hq : δ ≤ δ/(1-p) := (le_div_iff₀ (sub_pos.mpr hpI.2)).mpr
    (by linarith only [mul_nonneg hδ.1 hpI.1.le])
  have hz : 0 ≤ δ*(1-2*p)/(2*v) := by positivity [hδ.1,show 0 ≤ 1-2*p by linarith]
  have hY : -(9/25) ≤ (n:ℝ)*(1-E)+δ/(1-p)*E+δ*(1-2*p)/(2*v) := by
    have hmul := mul_le_mul hq hhalf (by norm_num) (hδ.1.trans hq)
    linarith only [hmul,hnear,hz,hδ.1]
  have hratio : 12/25 ≤ (1+2*v)*(1-2*p)/(2*v) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hm := mul_le_mul_of_nonneg_left hw (show 0 ≤ 1+2*v by positivity)
    linarith only [hm,hv']
  have htarget := mul_le_mul hT hratio (by norm_num) (by linarith : 0 ≤ T)
  have hf' : f ≤ 2/5 := ((gaussianPDFReal_bounds_of_abs_le (le_refl |bernoulliSumAtom p n k|)).2).trans
    gaussianPDFReal_zero_lt_two_fifths.le
  have hf0 : 0 ≤ f := gaussianPDFReal_nonneg _ _ _
  have hstat := scaled_slope_identity (T := T) hk hpI (binaryCountLocation_scaled_mass_of_tilt hv hm)
  change binaryParameterSlope n k (k+1) 1 T p * Real.sqrt v =
    f*((n:ℝ)*(1-E)+δ/(1-p)*E+δ*(1-2*p)/(2*v))+T*((1+2*v)*(1-2*p)/(2*v)) at hstat
  apply pos_of_mul_pos_left (b := Real.sqrt v) _ (Real.sqrt_nonneg _)
  linarith only [hstat,htarget,mul_le_mul_of_nonneg_left hY hf0,hf']

end BerryEsseen
