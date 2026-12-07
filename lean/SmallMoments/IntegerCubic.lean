module

public import SmallMoments.Cubic
public import Mathlib.Tactic.NormNum

/-! Integer Bernstein ordinates used by the small-index certificate. -/

@[expose] public section
namespace Sharp.SmallMoments

/-- After multiplying by the mesh denominator cubed, the polynomial in
the mesh coordinate has these integer coefficients. -/
structure IntCubic where
  a : ℤ
  b : ℤ
  k : ℤ
  deriving Repr

namespace IntCubic

def value (p : IntCubic) (i : ℤ) := i * (p.a + i * (p.b + p.k*i))
def derivative (p : IntCubic) (i : ℤ) := p.a + 2*p.b*i + 3*p.k*i*i
def eval (p : IntCubic) (x : ℝ) := poly p.a p.b p.k x

/-- Three times a lower bound. Keeping the factor three avoids division. -/
def floor3 (p : IntCubic) (i j : ℤ) : ℤ :=
  let L := 3*p.value i
  let R := 3*p.value j
  min (min L (L+(j-i)*p.derivative i)) (min (R-(j-i)*p.derivative j) R)

theorem value_cast (p : IntCubic) (i : ℤ) :
    (p.value i : ℝ) = p.eval i := by
  simp only [value,eval,poly,Int.cast_mul,Int.cast_add]
  ring

theorem derivative_cast (p : IntCubic) (i : ℤ) :
    (p.derivative i : ℝ) = slope p.a p.b p.k i := by
  simp only [derivative,slope,Int.cast_mul,Int.cast_add,Int.cast_ofNat]
  ring

theorem floor3_le (p : IntCubic) (i j : ℤ) {x : ℝ}
    (hx : x ∈ Set.Icc (i:ℝ) j) : (p.floor3 i j : ℝ) ≤ 3*p.eval x := by
  let L := 3*p.value i
  let R := 3*p.value j
  let v := p.floor3 i j
  have left : v ≤ min L (L+(j-i)*p.derivative i) := min_le_left _ _
  have right : v ≤ min (R-(j-i)*p.derivative j) R := min_le_right _ _
  have h₀ := left.trans (min_le_left _ _)
  have h₁ := left.trans (min_le_right _ _)
  have h₂ := right.trans (min_le_left _ _)
  have h₃ := right.trans (min_le_right _ _)
  dsimp [L,R] at h₀ h₁ h₂ h₃
  have w₀ : (v:ℝ) ≤ 3*(p.value i:ℝ) := by exact_mod_cast h₀
  have w₁ : (v:ℝ) ≤ 3*(p.value i:ℝ)+((j:ℝ)-i)*(p.derivative i:ℝ) := by exact_mod_cast h₁
  have w₂ : (v:ℝ) ≤ 3*(p.value j:ℝ)-((j:ℝ)-i)*(p.derivative j:ℝ) := by exact_mod_cast h₂
  have w₃ : (v:ℝ) ≤ 3*(p.value j:ℝ) := by exact_mod_cast h₃
  simp only [value_cast,derivative_cast,eval] at w₀ w₁ w₂ w₃
  have h := on_segment (a:=(p.a:ℝ)) (b:=p.b) (k:=p.k) (v:=(v:ℝ)/3) hx
    (by linarith) (by linarith) (by linarith) (by linarith)
  change (v:ℝ) ≤ 3*poly p.a p.b p.k x
  linarith

end IntCubic
end Sharp.SmallMoments
