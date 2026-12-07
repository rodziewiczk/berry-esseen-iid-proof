module

public import SmallMoments.Witness

@[expose] public section
namespace Sharp.SmallMoments.Witness

/-- On either outside ray we work in the coordinate y=|x|. -/
def outward (w : Witness) (charge : ℤ) (right : Bool) : IntCubic :=
  if right then ⟨w.a,w.b,w.s+w.e+charge⟩
  else ⟨-w.a,w.b,-w.s+w.e+charge⟩

def rayPass (w : Witness) (charge : ℤ) (right : Bool) (price : ℤ) : Bool :=
  let p := w.outward charge right
  decide (0 ≤ p.derivative 4 ∧ 0 ≤ p.b+12*p.k ∧ 0 ≤ p.k ∧
    price ≤ momentUnit * p.value 4)

theorem ray_sound (w : Witness) (charge : ℤ) (right : Bool) {price : ℤ} {x : ℝ}
    (ray : if right then 4 ≤ x else x ≤ -4)
    (checked : w.rayPass charge right price = true) :
    (price:ℝ) ≤ 8000000000*(w.realCoeffs.value x + cdfUnits charge * |x|^3) := by
  let p := w.outward charge right
  let y := |x|
  obtain ⟨h₁,h₂,h₃,h₄⟩ := of_decide_eq_true checked
  change 0 ≤ p.derivative 4 at h₁
  change 0 ≤ p.b+12*p.k at h₂
  change 0 ≤ p.k at h₃
  change price ≤ momentUnit*p.value 4 at h₄
  have h₁' : (0:ℝ) ≤ p.derivative (4:ℤ) := by exact_mod_cast h₁
  rw [IntCubic.derivative_cast] at h₁'
  have h₂' : (0:ℝ) ≤ p.b+12*(p.k:ℝ) := by exact_mod_cast h₂
  have h₃' : (0:ℝ) ≤ p.k := by exact_mod_cast h₃
  have h₄' : (price:ℝ) ≤ 10000*(p.value 4:ℝ) := by exact_mod_cast h₄
  have hy : 4 ≤ y := by
    change 4 ≤ |x|
    cases right <;> simp_all <;> grind
  have hpol : p.eval 4 ≤ p.eval y :=
    on_ray hy (by simpa using h₁') (by linarith) h₃'
  rw [IntCubic.value_cast] at h₄'
  norm_num at h₄'
  have he : p.eval y = 800000*(w.realCoeffs.value x + cdfUnits charge*|x|^3) := by
    cases right
    · have hx : x ≤ 0 := by simp at ray; linarith
      simp [p,y,outward,IntCubic.eval,poly,realCoeffs,Coefficients.value,cdfUnits,
        abs_of_nonpos hx]
      ring
    · have hx : 0 ≤ x := by simp at ray; linarith
      simp [p,y,outward,IntCubic.eval,poly,realCoeffs,Coefficients.value,cdfUnits,
        abs_of_nonneg hx]
      ring
  linarith

end Sharp.SmallMoments.Witness
