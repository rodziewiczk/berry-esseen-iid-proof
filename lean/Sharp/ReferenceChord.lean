module

public import Sharp.EndpointCertificate
public import Sharp.Phase

/-! Join the rational lower values at the two ends of a phase interval
with the curvature correction used by the fixed-jump checker. -/

@[expose] public section
open BerryEsseen ProbabilityTheory
namespace Sharp

/-- Convert enclosures for the scale, the binomial mass and the displacement
into an upper bound on the second derivative of the normalized Gaussian CDF. -/
theorem enclosed_gaussian_curvature {d x a δ scale mass r v m curvature : ℝ}
    (hx : a ≤ x) (hδ : δ ≤ d) (hr : 0 < r) (hs : r ≤ scale)
    (hv : 0 < v) (hv' : v ≤ scale^2) (hm : 0 < m) (hm' : m ≤ mass)
    (hc : 0 ≤ curvature)
    (hcap : min (243/1000) ((39895/100000)*(max 0 (-δ-a)/r)) ≤ curvature*(v*m)) :
    -((d+x)/scale)*gaussianPDFReal 0 1 ((d+x)/scale)/(scale^2*mass) ≤ curvature := by
  have hroot := hr.trans_le hs
  have hnon := le_max_left (0:ℝ) (-δ-a)
  have hrat := div_le_div_of_nonneg_left hnon hr hs
  have hz : -((d+x)/scale) ≤ max 0 (-δ-a)/r := by
    rw [← neg_div]
    exact (div_le_div_of_nonneg_right (by linarith only [hx,hδ,le_max_right 0 (-δ-a)]) hroot.le).trans hrat
  have cap := gaussian_curvature_cap _ hz (div_nonneg hnon hr.le)
  apply (div_le_iff₀ (mul_pos (hv.trans_le hv') (hm.trans_le hm'))).mpr
  exact (cap.trans hcap).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hv' hm' hm.le (hv.trans_le hv').le) hc)

def Phase.gainAt (s : Phase) (c u : ℚ) : ℚ :=
  s.gain₀+(-u/c)*(s.gain₁+(-u/c)*s.gain₂)

/-- Both endpoints carry kernel-checked lower bounds. Their stored values
must agree exactly with the gain polynomial from the phase certificate. -/
theorem Phase.reference_of_endpoints (s : Phase) {n : ℕ} (a b : Endpoint) {c : ℚ}
    (ha : a.check n = true) (hb : b.check n = true)
    (hk : b.count = a.count) (hl : b.lo = a.lo) (hh : b.hi = a.hi)
    (h₀ : a.lower = s.gainAt c a.phase) (h₁ : b.lower = s.gainAt c b.phase)
    (hc : 0 < c) (hab : a.phase < b.phase) {p u : ℝ}
    (hp : p ∈ Set.Icc (a.lo:ℝ) a.hi) (hu : u ∈ Set.Icc (a.phase:ℝ) b.phase)
    (hcurv : ∀ x ∈ Set.Icc (a.phase:ℝ) b.phase,
      let scale := Real.sqrt (n*(p*(1-p)))
      let z := ((a.count:ℝ)-n*p+x)/scale;
      -z*gaussianPDFReal 0 1 z/(scale^2*binomialMass n a.count p) ≤ 2*(s.gain₂:ℝ)/(c:ℝ)^2) :
    s.allowance (-u/c) - s.credit ≤ referenceGain ((a.count:ℝ)-n*p)
      (Real.sqrt (n*(p*(1-p)))) (binomialMass n a.count p)
      (esseenConstant*bernoulliMoment (p*(1-p))/Real.sqrt n -
        ∑ j ∈ Finset.range (a.count+1), binomialMass n j p) u := by
  have left := Endpoint.sound ha hp
  have right := Endpoint.sound hb (p := p) (by rwa [hl,hh])
  rw [hk] at right
  have h := gaussian_gain_chord (by exact_mod_cast hab) hu left right hcurv
  rw [h₀,h₁] at h
  simp only [Phase.gainAt, Rat.cast_add, Rat.cast_mul, Rat.cast_neg, Rat.cast_div] at h
  have ident := quadratic_gain_identity (s.gain₀:ℝ) s.gain₁ s.gain₂
    (a := (a.phase:ℝ)) (b := (b.phase:ℝ)) (c := (c:ℝ)) (u := u)
    (by exact_mod_cast hab) (by exact_mod_cast hc)
  unfold Phase.allowance
  dsimp only at ident
  rw [add_sub_cancel_right,ident]
  exact h

end Sharp
