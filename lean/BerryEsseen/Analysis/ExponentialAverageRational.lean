module

public import BerryEsseen.Analysis.GeometricExponentialBounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A rational envelope for the exponential average

The average `(1 - exp (-X))/X`, with its continuous value at zero, is at
most `(6+X)/(6+4X+X^2)` for every nonnegative X. The rational envelope is
nonnegative and decreasing. Thus interval certificates can evaluate it at
the lower argument endpoint using only rational arithmetic. No truncated
series, finite upper argument cutoff, or numerical assumption is needed.
-/

@[expose] public section
noncomputable section
namespace BerryEsseen

/-- A positive rational envelope, equal to one at zero. -/
def exponentialAverageRational (X : ℝ) : ℝ := (6+X)/(6+4*X+X^2)

private theorem nonneg_on_ray_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : 0 ≤ f 0) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      ((continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).continuousOn)
      (fun x _ => (hf x).hasDerivWithinAt)
      (fun x hx => hf' x (Set.mem_Ici.mp (interior_subset hx)))
  exact hf0.trans (hm (by simp) hx hx)

/-- The denominator-cleared estimate. Its exponential form follows from
three integrations of the nonnegative derivative `2 X exp X`. -/
theorem exponentialAverageRational_weighted_exp {X : ℝ} (hX : 0 ≤ X) :
    6-2*X ≤ (6+4*X+X^2)*Real.exp (-X) := by
  have h2 (x : ℝ) :
      HasDerivAt (fun x : ℝ => 2-(2-2*x)*Real.exp x) (2*x*Real.exp x) x := by
    convert (hasDerivAt_const x 2).sub
      (((hasDerivAt_const x 2).sub ((hasDerivAt_id x).const_mul 2)).mul
        (Real.hasDerivAt_exp x)) using 1
    all_goals
      try funext y
      dsimp
    all_goals ring
  have hn2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 2-(2-2*x)*Real.exp x :=
    nonneg_on_ray_of_hasDerivAt_nonneg (by norm_num) h2
      (fun y hy => by positivity) hx
  have h1 (x : ℝ) :
      HasDerivAt (fun x : ℝ => 4+2*x-(4-2*x)*Real.exp x)
        (2-(2-2*x)*Real.exp x) x := by
    convert ((hasDerivAt_const x 4).add ((hasDerivAt_id x).const_mul 2)).sub
      (((hasDerivAt_const x 4).sub ((hasDerivAt_id x).const_mul 2)).mul
        (Real.hasDerivAt_exp x)) using 1
    all_goals
      try funext y
      dsimp
    all_goals ring
  have hn1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ 4+2*x-(4-2*x)*Real.exp x :=
    nonneg_on_ray_of_hasDerivAt_nonneg (by norm_num) h1 hn2 hx
  have h0 (x : ℝ) :
      HasDerivAt (fun x : ℝ => 6+4*x+x^2-(6-2*x)*Real.exp x)
        (4+2*x-(4-2*x)*Real.exp x) x := by
    convert (((hasDerivAt_const x 6).add ((hasDerivAt_id x).const_mul 4)).add
      ((hasDerivAt_id x).pow 2)).sub
      (((hasDerivAt_const x 6).sub ((hasDerivAt_id x).const_mul 2)).mul
        (Real.hasDerivAt_exp x)) using 1
    all_goals
      try funext y
      dsimp
    all_goals ring
  have hn := nonneg_on_ray_of_hasDerivAt_nonneg (by norm_num) h0 hn1 hX
  have hm := mul_le_mul_of_nonneg_right
    (show (6-2*X)*Real.exp X ≤ 6+4*X+X^2 by linarith only [hn])
    (Real.exp_pos (-X)).le
  have he : Real.exp X * Real.exp (-X) = 1 := by
    rw [← Real.exp_add]
    simp
  simpa only [mul_assoc, he, mul_one] using hm

theorem exponentialAverageRational_den_pos {X : ℝ} (hX : 0 ≤ X) :
    0 < 6+4*X+X^2 := by positivity

/-- The rational majorant is valid on the entire nonnegative half-line,
including zero with the actual continuous-extension convention. -/
theorem exponentialAverageDecay_le_rational {X : ℝ} (hX : 0 ≤ X) :
    exponentialAverageDecay X ≤ exponentialAverageRational X := by
  by_cases hz : X = 0
  · subst X
    norm_num [exponentialAverageRational]
  have hp : 0 < X := lt_of_le_of_ne hX (Ne.symm hz)
  unfold exponentialAverageDecay exponentialAverageRational
  rw [ite_eq_right hz]
  apply (div_le_div_iff₀ hp (exponentialAverageRational_den_pos hX)).mpr
  nlinarith only [exponentialAverageRational_weighted_exp hX]

theorem exponentialAverageRational_nonneg {X : ℝ} (hX : 0 ≤ X) :
    0 ≤ exponentialAverageRational X := by
  unfold exponentialAverageRational
  exact div_nonneg (by linarith) (exponentialAverageRational_den_pos hX).le

theorem exponentialAverageRational_le_one {X : ℝ} (hX : 0 ≤ X) :
    exponentialAverageRational X ≤ 1 := by
  unfold exponentialAverageRational
  apply (div_le_one (exponentialAverageRational_den_pos hX)).mpr
  nlinarith only [hX, sq_nonneg X]

/-- Endpoint evaluation controls a whole argument interval. -/
theorem exponentialAverageRational_antitone {X Y : ℝ}
    (hX : 0 ≤ X) (hXY : X ≤ Y) :
    exponentialAverageRational Y ≤ exponentialAverageRational X := by
  have hY : 0 ≤ Y := hX.trans hXY
  unfold exponentialAverageRational
  apply (div_le_div_iff₀ (exponentialAverageRational_den_pos hY)
    (exponentialAverageRational_den_pos hX)).mpr
  have hprod : 0 ≤ (Y-X)*(18+6*(X+Y)+X*Y) :=
    mul_nonneg (sub_nonneg.mpr hXY) (by positivity)
  nlinarith only [hprod]

/-- Direct interval form used by the compact Prawitz certificate. -/
theorem exponentialAverageDecay_le_rational_of_le {lo X : ℝ}
    (hlo : 0 ≤ lo) (hloX : lo ≤ X) :
    exponentialAverageDecay X ≤ exponentialAverageRational lo :=
  (exponentialAverageDecay_le_rational (hlo.trans hloX)).trans
    (exponentialAverageRational_antitone hlo hloX)

end BerryEsseen
