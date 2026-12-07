module

public import SmallMoments.PackedSlice
public import SmallMoments.Subdivision

/-! The four Bernstein ordinates on [i,i+1] are cubics in i. Four
digit comparisons therefore suffice for all unit intervals on one side.
This implies the original dyadic check, with its original precision. -/

@[expose] public section
namespace Sharp.SmallMoments.IntCubic
open Digits

theorem covers_of_units (p : IntCubic) (scale : ℤ) (required : ℤ → ℤ) (fuel : ℕ)
    {l r : ℤ} (ordered : l < r) (length : r-l ≤ (2:ℤ)^fuel)
    (units : ∀ i : ℤ, l ≤ i → i < r → required i ≤ scale*p.floor3 i (i+1)) :
    p.covers scale required fuel l r = true := by
  induction fuel generalizing l r with
  | zero =>
    rw [pow_zero] at length
    have eq : r = l+1 := by omega
    rw [covers, eq]
    exact decide_eq_true (units l le_rfl ordered)
  | succ k ih =>
    by_cases whole : required l ≤ scale*p.floor3 l r
    · simp only [covers, ite_eq_left whole]
    have gap : l+1 < r := by
      by_contra! short
      have eq : r = l+1 := by omega
      exact whole (eq ▸ units l le_rfl ordered)
    let m := (l+r)/2
    have left : l < m := by omega
    have right : m < r := by omega
    rw [pow_succ] at length
    have a := ih left (by omega) (fun i lo hi => units i lo (hi.trans right))
    have b := ih right (by omega) (fun i lo hi => units i (left.le.trans lo) hi)
    simp only [covers, ite_eq_right whole, Bool.and_eq_true_iff]
    exact ⟨⟨decide_eq_true ⟨left,right⟩,a⟩,b⟩

/-- Polynomial in j for offset + scale * (3 p(x+j) + t p'(x+j)). -/
def ordinate (p : IntCubic) (x t scale offset : ℤ) : Digits.Cubic :=
  let q := p.b+3*p.k*x
  ⟨offset+scale*(3*p.value x+t*p.derivative x),
   scale*(3*p.derivative x+2*t*q), scale*(3*q+3*t*p.k), scale*3*p.k⟩

theorem ordinate_eq (p : IntCubic) (x t scale offset j : ℤ) :
    (p.ordinate x t scale offset).eval j =
      offset+scale*(3*p.value (x+j)+t*p.derivative (x+j)) := by
  dsimp only [ordinate, Digits.Cubic.eval, value, derivative]
  ring

def checkUnits (p : IntCubic) (l : ℤ) (n : ℕ) (scale offset mult limit packed : ℤ) : Bool :=
  let test (x t : ℤ) := (p.ordinate x t scale offset).above n mult limit packed
  test l 0 && test l 1 && test (l+1) (-1) && test (l+1) 0

theorem checkUnits_sound {p : IntCubic} {l scale offset mult limit : ℤ} {n : ℕ}
    {v : ℕ → ℤ} (size : ∀ j < n, |v j| ≤ limit)
    (ok : p.checkUnits l n scale offset mult limit (pack n v)) (j : ℕ) (hj : j < n) :
    mult*v j ≤ offset + scale*p.floor3 (l+j) (l+j+1) := by
  simp only [checkUnits, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := ok
  have h₀ := Cubic.above_sound size a j hj
  have h₁ := Cubic.above_sound size b j hj
  have h₂ := Cubic.above_sound size c j hj
  have h₃ := Cubic.above_sound size d j hj
  simp only [ordinate_eq, zero_mul, one_mul, neg_one_mul, add_zero,
    show l+1+(j:ℤ) = l+j+1 by ring] at h₀ h₁ h₂ h₃
  unfold floor3
  rw [show l+(j:ℤ)+1-(l+j) = 1 by omega]
  simp only [one_mul, sub_eq_add_neg]
  repeat' first | assumption | rw [min_def]; split

end Sharp.SmallMoments.IntCubic
