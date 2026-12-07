module

public import BerryEsseen.Analysis.BinaryParameterCalculus
public import BerryEsseen.Probability.TwoThreeSupport

/-! # Endpoint-only curvature bounds for a Bernoulli probability cell

On `[l,h]`, the variance has lower bound `l*(1-h)`, and the mass of a
fixed binomial count takes its maximum at its mode clamped into the cell.
The price below can therefore be evaluated with rational arithmetic, using
rational lower bounds `t,r` for the two square roots. The uniform bound
`|z φ(z)| ≤ 1/4` keeps the Gaussian contribution controlled in the tails. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-- Upper bound on the absolute value of an affine function decreasing from
`b-c*l` to `b-c*h`. -/
def binaryCellAffineCap (b c l h : ℝ) : ℝ := max |b-c*l| |b-c*h|

private theorem abs_affine_le_cap {b c l h p : ℝ} (hc : 0 ≤ c) (hp : p ∈ Icc l h) :
    |b-c*p| ≤ binaryCellAffineCap b c l h := by
  apply abs_le.mpr
  constructor
  · have ha := (abs_le.mp (le_max_right |b-c*l| |b-c*h|)).1
    dsimp only [binaryCellAffineCap]
    linarith [mul_le_mul_of_nonneg_left hp.2 hc]
  · have ha := (le_abs_self (b-c*l)).trans (le_max_left |b-c*l| |b-c*h|)
    dsimp only [binaryCellAffineCap]
    linarith [mul_le_mul_of_nonneg_left hp.1 hc]

/-- `|F'_m|/n` peaks at the clamped mode of count `m-1` for `n-1` trials.
Empty or complete prefixes are constant. -/
def binaryCellMassCap (n m : ℕ) (l h : ℝ) : ℝ :=
  if m=0 ∨ n<m then 0 else
    let j := m-1
    let N := n-1
    bernoulliSumMass (min h (max l ((j:ℝ)/(N:ℝ)))) N j

theorem abs_binaryPrefixSlope_le_cell {n m : ℕ} (hn : 2 ≤ n) {l h p : ℝ}
    (hl : 0 ≤ l) (hh : h ≤ 1) (hp : p ∈ Icc l h) :
    |binaryPrefixSlope n m p| ≤ (n:ℝ)*binaryCellMassCap n m l h := by
  rcases eq_or_ne m 0 with hm | hm
  · simp [hm,binaryPrefixSlope,binaryCellMassCap]
  by_cases hout : n < m
  · have hz : (n-1).choose (m-1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [binaryPrefixSlope,binaryCellMassCap,bernoulliSumMass,hm,hout,hz]
  have hmass := (bernoulliSumMass_enclosure_on_Icc (n:=n-1) (k:=m-1)
    (by omega) (by omega) hl (hp.1.trans hp.2) hh hp).2
  have hnn := bernoulliSumMass_nonneg_of_mem_Icc ⟨hl.trans hp.1,hp.2.trans hh⟩ (n-1) (m-1)
  simp [binaryPrefixSlope,binaryCellMassCap,hm,hout,abs_mul,abs_of_nonneg hnn]
  exact mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)

/-- Explicit bounds for the two derivatives of the standardized count location.
The numerator `k(1-p)+(n-k)p` is nonnegative at every supported count. -/
def binaryCellAtomSlopeCap (n k : ℕ) (l h t r : ℝ) : ℝ :=
  let v := l*(1-h)
  let a := (k:ℝ)*(1-l)+((n:ℝ)-(k:ℝ))*h
  a/(2*t*(v*r))

def binaryCellAtomCurvatureCap (n k : ℕ) (l h t r : ℝ) : ℝ :=
  let v := l*(1-h)
  let a := (k:ℝ)*(1-l)+((n:ℝ)-(k:ℝ))*h
  |(n:ℝ)-2*(k:ℝ)|/(2*t*(v*r)) +
    3*a*binaryCellAffineCap 1 2 l h/(4*t*(v^2*r))

private theorem cell_variance {l h p : ℝ} (hl : 0 < l) (hh : h < 1) (hp : p ∈ Icc l h) :
    l*(1-h) ≤ p*(1-p) :=
  mul_le_mul hp.1 (sub_le_sub_left hp.2 1) (by linarith) (hl.trans_le hp.1).le

theorem binaryAtom_derivative_cell_bounds {n k : ℕ} (hk : k ≤ n) {l h t r p : ℝ}
    (hl : 0 < l) (hh : h < 1) (hp : p ∈ Icc l h)
    (ht : 0 < t) (htn : t^2 ≤ n) (hr : 0 < r) (hrv : r^2 ≤ l*(1-h)) :
    |binaryAtomSlope n k p| ≤ binaryCellAtomSlopeCap n k l h t r ∧
    |binaryAtomCurvature n k p| ≤ binaryCellAtomCurvatureCap n k l h t r := by
  let v := p*(1-p)
  let V := l*(1-h)
  let A := (k:ℝ)*(1-l)+((n:ℝ)-(k:ℝ))*h
  let a := (k:ℝ)+((n:ℝ)-2*(k:ℝ))*p
  have hpp : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hp.1,hp.2.trans_lt hh⟩
  have hv : 0 < v := mul_one_sub_pos_of_mem_Ioo hpp
  have hV : 0 < V := mul_pos hl (sub_pos.mpr hh)
  have hVv : V ≤ v := cell_variance hl hh hp
  have ht' : t ≤ Real.sqrt n := (Real.le_sqrt ht.le (Nat.cast_nonneg _)).mpr htn
  have hr' : r ≤ Real.sqrt v := (Real.le_sqrt hr.le hv.le).mpr (hrv.trans hVv)
  have hnk : 0 ≤ (n:ℝ)-(k:ℝ) := sub_nonneg.mpr (by exact_mod_cast hk)
  have ha : a = (k:ℝ)*(1-p)+((n:ℝ)-(k:ℝ))*p := by dsimp [a]; ring
  have hann : 0 ≤ a := by rw [ha]; positivity [hpp.1, sub_pos.mpr hpp.2]
  have haA : a ≤ A := by
    rw [ha]
    exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_left hp.1 1) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left hp.2 hnk)
  have hd1 : 2*t*(V*r) ≤ 2*Real.sqrt n*(v*Real.sqrt v) := by gcongr
  have hd2 : 4*t*(V^2*r) ≤ 4*Real.sqrt n*(v^2*Real.sqrt v) := by gcongr
  have hd1p : 0 < 2*t*(V*r) := by positivity
  have hd2p : 0 < 4*t*(V^2*r) := by positivity
  have hsqrt : 0 < Real.sqrt (n:ℝ) := ht.trans_le ht'
  have h1p := hd1p.trans_le hd1
  have h2p := hd2p.trans_le hd2
  constructor
  · change |-a/(2*Real.sqrt n*(v*Real.sqrt v))| ≤ A/(2*t*(V*r))
    rw [abs_div,abs_neg,abs_of_nonneg hann,abs_of_pos h1p]
    exact div_le_div₀ (hann.trans haA) haA hd1p hd1
  · change |-((n:ℝ)-2*(k:ℝ))/(2*Real.sqrt n*(v*Real.sqrt v)) +
        3*a*(1-2*p)/(4*Real.sqrt n*(v^2*Real.sqrt v))| ≤ _
    apply (abs_add_le ..).trans
    dsimp only [binaryCellAtomCurvatureCap]
    change _ ≤ |(n:ℝ)-2*(k:ℝ)|/(2*t*(V*r)) + 3*A*binaryCellAffineCap 1 2 l h/(4*t*(V^2*r))
    rw [abs_div,abs_neg,abs_of_pos h1p,abs_div,abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) hann),
      abs_of_pos h2p]
    apply add_le_add (div_le_div_of_nonneg_left (abs_nonneg _) hd1p hd1)
    have hW := abs_affine_le_cap (b:=1) (c:=2) (by norm_num) hp
    have hAnn := hann.trans haA
    have hnum : 3*a*|1-2*p| ≤ 3*A*binaryCellAffineCap 1 2 l h := by gcongr
    exact div_le_div₀ ((mul_nonneg (mul_nonneg (by norm_num) hann) (abs_nonneg _)).trans hnum)
      hnum hd2p hd2

/-- Curvature price for the signed excess. All operations at rational inputs are
rational. The only powers of variable degree occur in the binomial mass. -/
def binaryCellCurvatureCap (n k m : ℕ) (s T l h t r : ℝ) : ℝ :=
  let V := l*(1-h)
  let F := (n:ℝ)*binaryCellMassCap n m l h*
    binaryCellAffineCap (m-1:ℕ) (n-1:ℕ) l h/V
  let Z := (2/5:ℝ)*binaryCellAtomCurvatureCap n k l h t r +
    (1/4:ℝ)*(binaryCellAtomSlopeCap n k l h t r)^2
  |s| *((n:ℝ)/t)*(F+Z) + |T| *((3/r)/(4*V^2))

theorem abs_binaryParameterCurvature_le_cell {n k m : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (s T : ℝ) {l h t r p : ℝ} (hl : 0 < l) (hh : h < 1) (hp : p ∈ Icc l h)
    (ht : 0 < t) (htn : t^2 ≤ n) (hr : 0 < r) (hrv : r^2 ≤ l*(1-h)) :
    |binaryParameterCurvature n k m s T p| ≤ binaryCellCurvatureCap n k m s T l h t r := by
  let v := p*(1-p)
  let V := l*(1-h)
  let j := m-1
  let N := n-1
  let z := bernoulliSumAtom p n k
  let φ := gaussianPDFReal 0 1 z
  let f := binaryPrefixSlope n m p*((j:ℝ)-(N:ℝ)*p)/v
  let F := (n:ℝ)*binaryCellMassCap n m l h*binaryCellAffineCap j N l h/V
  let Z := (2/5:ℝ)*binaryCellAtomCurvatureCap n k l h t r +
    (1/4:ℝ)*(binaryCellAtomSlopeCap n k l h t r)^2
  have hpp : p ∈ Ioo (0:ℝ) 1 := ⟨hl.trans_le hp.1,hp.2.trans_lt hh⟩
  have hv : 0 < v := mul_one_sub_pos_of_mem_Ioo hpp
  have hV : 0 < V := mul_pos hl (sub_pos.mpr hh)
  have hVv : V ≤ v := cell_variance hl hh hp
  have hr' : r ≤ Real.sqrt v := (Real.le_sqrt hr.le hv.le).mpr (hrv.trans hVv)
  have ht' : t ≤ Real.sqrt n := (Real.le_sqrt ht.le (Nat.cast_nonneg _)).mpr htn
  have hu : Real.sqrt n ≤ (n:ℝ)/t := by
    apply (le_div_iff₀ ht).mpr
    calc Real.sqrt n * t ≤ Real.sqrt n * Real.sqrt n := by gcongr
         _ = n := Real.mul_self_sqrt (Nat.cast_nonneg _)
  obtain ⟨hs,hc⟩ := binaryAtom_derivative_cell_bounds hk hl hh hp ht htn hr hrv
  have hΦ : |φ| ≤ 2/5 := by
    rw [abs_of_nonneg (gaussianPDFReal_nonneg 0 1 z)]
    exact (gaussianPDFReal_bounds_of_abs_le (le_refl |z|)).2.trans certConstPhi0_upper.le
  have hΦz : |φ*z| ≤ 1/4 := by
    rw [mul_comm]
    exact (abs_mul_gaussianPDFReal_lt_one_quarter z).le
  have hF : |f| ≤ F := by
    have hmass := abs_binaryPrefixSlope_le_cell (m:=m) hn hl.le hh.le hp
    have hdiff := abs_affine_le_cap (b:=(j:ℝ)) (c:=(N:ℝ)) (Nat.cast_nonneg _) hp
    have hnum := mul_le_mul hmass hdiff (abs_nonneg _) ((abs_nonneg _).trans hmass)
    dsimp only [f,F]
    rw [abs_div,abs_mul,abs_of_pos hv]
    exact div_le_div₀ ((mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans hnum) hnum hV hVv
  have hZ : |φ*(binaryAtomCurvature n k p-z*(binaryAtomSlope n k p)^2)| ≤ Z := by
    rw [mul_sub,← mul_assoc]
    apply (abs_sub _ _).trans
    dsimp only [Z]
    simp only [abs_mul,abs_of_nonneg (sq_nonneg (binaryAtomSlope n k p))]
    apply add_le_add (mul_le_mul hΦ hc (abs_nonneg _) (by norm_num))
    rw [← abs_mul]
    apply mul_le_mul hΦz _ (sq_nonneg _) (by norm_num)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have hρ : rhoB p ≤ 1/r := by
    change (1-2*p*(1-p))/Real.sqrt v ≤ _
    apply div_le_div₀ (by norm_num) _ hr hr'
    nlinarith only [show 0 ≤ p*(1-p) from hv.le]
  have hρc : |3*rhoB p/(4*v^2)| ≤ (3/r)/(4*V^2) := by
    have hρpos := rhoB_pos_of_mem_Ioo hpp
    rw [abs_of_pos (by positivity : 0 < 3*rhoB p/(4*v^2))]
    have hnum : 3*rhoB p ≤ 3/r := by linarith only [hρ,show 3/r=3*(1/r) by ring]
    apply div_le_div₀ (by positivity) hnum (by positivity)
    gcongr
  have htotal := (abs_sub f (φ*(binaryAtomCurvature n k p-z*(binaryAtomSlope n k p)^2))).trans
    (add_le_add hF hZ)
  change |s*Real.sqrt n*(f-φ*(binaryAtomCurvature n k p-z*(binaryAtomSlope n k p)^2))-
    T*(3*rhoB p/(4*v^2))| ≤ |s| *((n:ℝ)/t)*(F+Z)+|T| *((3/r)/(4*V^2))
  apply (abs_sub _ _).trans
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg (n:ℝ))]
  exact add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) htotal (abs_nonneg _)
      (by positivity))
    (mul_le_mul_of_nonneg_left hρc (abs_nonneg _))

/-- An implementer supplies two endpoint evaluations and rational root bounds.
No hypothesis refers to an interior derivative or a continuum of probabilities. -/
theorem binaryParameterExcess_le_cell_chord {n k m : ℕ} (hn : 2 ≤ n) (hk : k ≤ n)
    (hm : m ≤ n+1) (s T : ℝ) {l h t r p : ℝ}
    (hl : 0 < l) (hh : h < 1) (hp : p ∈ Icc l h)
    (ht : 0 < t) (htn : t^2 ≤ n) (hr : 0 < r) (hrv : r^2 ≤ l*(1-h)) :
    binaryParameterExcess n k m s T p ≤
      max (binaryParameterExcess n k m s T l) (binaryParameterExcess n k m s T h) +
      binaryCellCurvatureCap n k m s T l h t r*(h-l)^2/8 := by
  have hc := fun (x : ℝ) (hx : x ∈ Icc l h) =>
    abs_binaryParameterCurvature_le_cell (m:=m) hn hk s T hl hh hx ht htn hr hrv
  exact binaryParameterExcess_le_chord (by omega) hm k s T hl hh
    ((abs_nonneg _).trans (hc p hp)) hc hp

end BerryEsseen
