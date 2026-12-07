module

public import BerryEsseen.Analysis.CharacteristicTaylor

/-! The Gaussian modulus for the manuscript's low-frequency interval.
The quartic characteristic-function bound on an independent pair gives
a damping rate up to the full cutoff 4/5. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.LowFrequency

def dampingRate (M cutoff : ℝ) : ℝ :=
  let a := (M+3)/12
  let s := 1-a*cutoff^2
  1/2-cutoff^2*max 0 (a/2-s^2/4)

theorem one_sub_le_exp {y : ℝ} (hy : 0 ≤ y) :
    1-y ≤ Real.exp (-(y+y^2/2)) := by
  let f := fun t : ℝ => (1-t)*Real.exp (t+t^2/2)
  have d (t : ℝ) : HasDerivAt f (-t^2*Real.exp (t+t^2/2)) t := by
    convert ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul
      (((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div_const 2)).exp) using 1
    · funext x; rfl
    · dsimp; ring
  have mono : Antitone f := antitone_of_deriv_nonpos (fun t => (d t).differentiableAt)
    (fun t => (d t).deriv ▸ mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t)) (Real.exp_pos _).le)
  have bound : (1-y)*Real.exp (y+y^2/2) ≤ 1 := by simpa [f] using mono hy
  rw [Real.exp_neg, ←one_div]
  exact (le_div_iff₀ (Real.exp_pos _)).mpr bound

/-- Both factors in the second-order power expansion have this same
Gaussian majorant. The proof also covers a zero of the characteristic
function since it only compares squared moduli. -/
theorem gaussian_moduli {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M cutoff u : ℝ}
    (four : fourthMoment P ≤ M) (hu : u ∈ Set.Icc 0 cutoff)
    (positive : 0 ≤ 1-(M+3)/12*cutoff^2) :
    ‖marginalCharFun P u‖ ≤ Real.exp (-dampingRate M cutoff*u^2) ∧
      ‖cubicGaussianCharFun P u‖ ≤ Real.exp (-dampingRate M cutoff*u^2) := by
  let a := (M+3)/12
  let s := 1-a*cutoff^2
  let y := u^2*(1-a*u^2)
  let loss := max 0 (a/2-s^2/4)
  have a₀ : 0 ≤ a := by dsimp [a]; linarith only [law.one_le_fourthMoment h4,four]
  have uBound := pow_le_pow_left₀ hu.1 hu.2 2
  have order : s ≤ 1-a*u^2 := by dsimp [s]; linarith only [mul_le_mul_of_nonneg_left uBound a₀]
  have sy : s*u^2 ≤ y := by simpa [y,mul_comm] using mul_le_mul_of_nonneg_right order (sq_nonneg u)
  have nn : 0 ≤ s*u^2 := mul_nonneg positive (sq_nonneg u)
  have ys := pow_le_pow_left₀ nn sy 2
  have transfer := mul_le_mul_of_nonneg_right (le_max_right 0 (a/2-s^2/4)) (show 0 ≤ u^4 by positivity)
  have scale := mul_le_mul_of_nonneg_right uBound (mul_nonneg (le_max_left 0 (a/2-s^2/4)) (sq_nonneg u))
  have exponent : -(y+y^2/2) ≤ 2*(-dampingRate M cutoff*u^2) := by
    change _ ≤ 2*(-(1/2-cutoff^2*loss)*u^2)
    change (a/2-s^2/4)*u^4 ≤ loss*u^4 at transfer
    change u^2*(loss*u^2) ≤ cutoff^2*(loss*u^2) at scale
    nlinarith only [ys,transfer,scale,show y = u^2*(1-a*u^2) from rfl]
  have q : ‖marginalCharFun P u‖^2 ≤ 1-y := by
    have quartic := law.norm_marginalCharFun_sq_le_quartic h4 four u
    dsimp [y,a]
    linarith only [quartic]
  have square := (q.trans (one_sub_le_exp (nn.trans sy))).trans (Real.exp_le_exp.mpr exponent)
  rw [two_mul, Real.exp_add, ←sq] at square
  constructor
  · nlinarith only [square,norm_nonneg (marginalCharFun P u),Real.exp_pos (-dampingRate M cutoff*u^2)]
  · rw [norm_cubicGaussianCharFun,Real.exp_le_exp]
    have h := mul_nonneg (sq_nonneg cutoff) (le_max_left 0 (a/2-s^2/4))
    change _ ≤ -(1/2-cutoff^2*loss)*u^2
    change 0 ≤ cutoff^2*loss at h
    nlinarith only [mul_nonneg h (sq_nonneg u)]

end Sharp.LowFrequency
