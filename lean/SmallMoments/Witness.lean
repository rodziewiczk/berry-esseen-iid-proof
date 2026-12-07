module

public import SmallMoments.Row
public import SmallMoments.Subdivision

/-! Scale a proposed rational row to integral coefficients. Thresholds have
denominator d, moments have denominator 10,000 and CDF values have denominator
800,000. The units disappear from the statement of the analytical lemma. -/

@[expose] public section
namespace Sharp.SmallMoments

abbrev unit : ℤ := 800000
abbrev momentUnit : ℤ := 10000

noncomputable def cdfUnits (u : ℤ) : ℝ := (u : ℝ) / 800000
noncomputable def momentUnits (u : ℤ) : ℝ := (u : ℝ) / 10000

structure Box where
  gLo : ℤ
  gHi : ℤ
  rLo : ℤ
  rHi : ℤ
  deriving Repr

structure Witness where
  a : ℤ
  b : ℤ
  s : ℤ
  e : ℤ
  deriving Repr

namespace Witness

noncomputable def realCoeffs (w : Witness) : Coefficients :=
  ⟨cdfUnits w.a, cdfUnits w.b, cdfUnits w.s, cdfUnits w.e⟩

def payment (w : Witness) (box : Box) : ℤ :=
  w.b*momentUnit + max (w.s*box.gLo) (w.s*box.gHi) +
    max (w.e*box.rLo) (w.e*box.rHi)

private theorem endpoint_units (a l h : ℤ) :
    endpoint (cdfUnits a) (momentUnits l) (momentUnits h) =
      (max (a*l) (a*h) : ℤ) / (8000000000 : ℝ) := by
  unfold endpoint cdfUnits momentUnits
  rw [Int.cast_max,Int.cast_mul,Int.cast_mul, ← max_div_div_right (by norm_num : (0:ℝ) ≤ 8000000000)]
  congr 1 <;> ring

theorem cost_units (w : Witness) (box : Box) :
    w.realCoeffs.cost (momentUnits box.gLo) (momentUnits box.gHi)
      (momentUnits box.rLo) (momentUnits box.rHi) =
      (w.payment box : ℝ)/8000000000 := by
  change cdfUnits w.b + endpoint (cdfUnits w.s) _ _ + endpoint (cdfUnits w.e) _ _ = _
  rw [endpoint_units,endpoint_units]
  simp only [payment,cdfUnits,Int.cast_add,Int.cast_mul,Int.cast_ofNat]
  ring

/-- On each side of zero the signed and absolute cubic terms combine. -/
def side (w : Witness) (c d : ℤ) (positive : Bool) : IntCubic :=
  ⟨w.a*d^2, w.b*d, if positive then w.s+w.e+c else w.s-w.e-c⟩

theorem side_pos (w : Witness) (c d : ℤ) {x : ℝ} (hx : 0 ≤ x) :
    (w.side c d true).eval (d*x) =
      800000*(d:ℝ)^3*(w.realCoeffs.value x + cdfUnits c*|x|^3) := by
  simp [side,IntCubic.eval,poly,realCoeffs,Coefficients.value,cdfUnits,
    abs_of_nonneg hx]
  ring

theorem side_neg (w : Witness) (c d : ℤ) {x : ℝ} (hx : x ≤ 0) :
    (w.side c d false).eval (d*x) =
      800000*(d:ℝ)^3*(w.realCoeffs.value x + cdfUnits c*|x|^3) := by
  simp [side,IntCubic.eval,poly,realCoeffs,Coefficients.value,cdfUnits,
    abs_of_nonpos hx]
  ring

end Witness
end Sharp.SmallMoments
