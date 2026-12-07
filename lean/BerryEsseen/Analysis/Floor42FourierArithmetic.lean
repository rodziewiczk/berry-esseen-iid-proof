module

public import BerryEsseen.Analysis.AcquisitionFourierArithmetic

/-! # Rational Fourier prices at acquisition floor 42

The finite Taylor sum gives an upper bound for the decaying exponential.
The only radicals needed by the six frequency terms are enclosed by integer
square roots. Keeping the six summands separate makes their signs and the
direction of each rounding visible. -/

@[expose] public section
namespace BerryEsseen.Floor42Fourier

def rootLo (x : ℚ) : ℚ := (Nat.sqrt ⌊x*10^16⌋₊ : ℚ)/10^8
def rootHi (x : ℚ) : ℚ := rootLo x + 1/10^8

theorem root_bounds {x : ℚ} (hx : 0 ≤ x) :
    0 ≤ (rootLo x:ℝ) ∧ (rootLo x:ℝ) ≤ Real.sqrt (x:ℝ) ∧ Real.sqrt (x:ℝ) ≤ (rootHi x:ℝ) := by
  let N : ℕ := ⌊x*10^16⌋₊
  have hl : (N:ℚ) ≤ x*10^16 := Nat.floor_le (by positivity)
  have hh : x*10^16 < (N:ℚ)+1 := Nat.lt_floor_add_one _
  have hs : (N.sqrt:ℚ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
  have hss : (N:ℚ)+1 ≤ (N.sqrt+1:ℚ)^2 := by exact_mod_cast Nat.succ_le_succ_sqrt' N
  have hlq : (rootLo x)^2 ≤ x := by change ((N.sqrt:ℚ)/10^8)^2 ≤ x; nlinarith only [hl,hs]
  have hhq : x ≤ (rootHi x)^2 := by
    change x ≤ ((N.sqrt:ℚ)/10^8+1/10^8)^2
    nlinarith only [hh,hss]
  have h0 : 0 ≤ (rootLo x : ℝ) := by unfold rootLo; push_cast; positivity
  exact ⟨h0,Real.le_sqrt_of_sq_le (by exact_mod_cast hlq),
    Real.sqrt_le_iff.mpr ⟨by unfold rootHi; push_cast; positivity, by exact_mod_cast hhq⟩⟩

def expArg (x : ℚ) : ℚ := (⌊min x 64 * 10^6⌋ : ℚ) / 10^6

def expUpper (x : ℚ) : ℚ :=
  let y := expArg x
  let S := ∑ j ∈ Finset.range 65, y^j / (j.factorial:ℚ)
  (⌈(1/S)*10^14⌉ : ℚ)/10^14

theorem exp_bound {x : ℚ} (hx : 0 ≤ x) : Real.exp (-(x:ℝ)) ≤ (expUpper x:ℝ) := by
  let y := expArg x
  have hY : 0 ≤ expArg x := by unfold expArg; positivity
  have hYX : expArg x ≤ x := by
    unfold expArg
    have h := Int.floor_le (min x 64 * 10^6)
    exact ((div_le_iff₀ (by norm_num : (0:ℚ)<10^6)).2 h).trans (min_le_left _ _)
  have hy : (0:ℝ) ≤ y := by exact_mod_cast hY
  let S := ∑ j ∈ Finset.range 65, y^j / (j.factorial:ℚ)
  have hS : 0 < S := by
    apply Finset.sum_pos' (fun j _ => div_nonneg (pow_nonneg hY _) (Nat.cast_nonneg _))
    exact ⟨0,by decide,by norm_num⟩
  have hE := Real.sum_le_exp_of_nonneg hy 65
  have hSr : (S:ℝ) ≤ Real.exp (x:ℝ) := by
    unfold S
    push_cast
    apply le_trans hE
    exact Real.exp_le_exp.mpr (by exact_mod_cast hYX)
  have hr : 1/S ≤ expUpper x := by
    change _ ≤ (⌈(1/S)*10^14⌉:ℚ)/10^14
    apply (le_div_iff₀ (by norm_num)).2
    exact Int.le_ceil _
  rw [Real.exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le (by exact_mod_cast hS) hSr).trans
    (by exact_mod_cast hr)

def sineSlope (r : ℚ) : ℚ := 333/106-(22/7:ℚ)^3*r^2/6
def rationalTail (x : ℚ) : ℚ := (x+2)/(x^2+4*x+2)
def cStar (M : ℚ) : ℚ :=
  let c := fun t : ℚ => t/2-(M+3)*t^2/24
  min (c (1/4)) (c (81/100))
def chord (M : ℚ) : ℚ := 1/8-(M+3)/384
def rate (M : ℚ) : ℚ := (1-53*(M+3)/600)/2
def kappa (a d : ℚ) : ℚ := a*(23/48:ℚ)^2*d^2
def S3 : ℚ := (∑ j ∈ Finset.Icc (1:ℕ) 20, ((j:ℚ)^3)⁻¹) + 1/800
def S5 (r : ℚ) : ℚ := (∑ j ∈ Finset.Icc (1:ℕ) 20, (((j:ℚ)-r)^5)⁻¹) + ((20-r)^4)⁻¹/4

/-- Rational upper price of the six high-frequency terms at the chosen sample floor. -/
def highPriceAt (N M a d r m : ℚ) : ℚ :=
  let t := rootHi N
  let h := sineSlope r
  let b := (9/10:ℚ)
  let k := kappa a d
  let first := min (2*t*expUpper (N*cStar M))
    (2*t*expUpper (N*chord M)*rationalTail (N*rate M/4))
  let core := m/(4*(333/106)*(4431/2500)*h*rootLo a)*(S3+3*S5 r/(N*a*h^2))
  let wings := m*t/(2*(333/106:ℚ)^2)*expUpper (N*a*h^2*r^2)
  let half := min (expUpper (N*k*b^2)/(2*b^4*k*rootLo N))
    (t*expUpper (N*k*b^2)*rationalTail (N*k*b^2)/(2*b^2))
  first + core + wings + half + t/(2*b^2)*expUpper (N*a*(23/48:ℚ)^2)
    + t*expUpper (N/8)*(2*rationalTail (N/8)+rootHi (M-1)/3)

abbrev highPrice (M a d r m : ℚ) : ℚ := highPriceAt 42 M a d r m

def universalMass (M : ℚ) : ℚ := (2-(3/5:ℚ)^2)^2/(2*M+6)
def universalHigh (M w : ℚ) : ℚ := highPrice M (universalMass M) (3/5) w (2/universalMass M)

/-- The high-frequency floor monotonicity tests for this event and window. -/
def guards (M a d w : ℚ) : Prop :=
  1 ≤ M ∧ M ≤ 6 ∧ 0 < rootLo a ∧ 0 < a ∧ 0 < d ∧ 0 < w ∧ w ≤ 1/4 ∧
  1 ≤ 84*cStar M ∧ 1 ≤ 84*(a*sineSlope w^2*w^2) ∧
  1 ≤ 84*(a*(23/48:ℚ)^2) ∧ 1/4 ≤ 42*kappa a d*(9/10:ℚ)^2
instance (M a d w : ℚ) : Decidable (guards M a d w) := by unfold guards; infer_instance

end BerryEsseen.Floor42Fourier
