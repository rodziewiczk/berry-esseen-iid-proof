module

public import Sharp.RationalRange
public import Mathlib.Tactic.Ring

/-! Upper bound for a quintic on a closed interval. Translate the left
endpoint to zero, then bound Horner's formula from the leading term down.
Multiplication by the translated variable preserves an upper bound because
the variable is nonnegative. -/

@[expose] public section
namespace Sharp

structure Quintic where
  c₀ : ℚ
  c₁ : ℚ
  c₂ : ℚ
  c₃ : ℚ
  c₄ : ℚ
  c₅ : ℚ

noncomputable def Quintic.eval (p : Quintic) (x : ℝ) : ℝ :=
  p.c₀ + x*(p.c₁ + x*(p.c₂ + x*(p.c₃ + x*(p.c₄ + x*p.c₅))))

def Quintic.translate (p : Quintic) (s : ℚ) : Quintic :=
  ⟨p.c₀+s*(p.c₁+s*(p.c₂+s*(p.c₃+s*(p.c₄+s*p.c₅)))),
   p.c₁+s*(2*p.c₂+s*(3*p.c₃+s*(4*p.c₄+s*(5*p.c₅)))),
   p.c₂+s*(3*p.c₃+s*(6*p.c₄+s*(10*p.c₅))),
   p.c₃+s*(4*p.c₄+s*(10*p.c₅)), p.c₄+5*s*p.c₅, p.c₅⟩

private theorem Quintic.eval_translate (p : Quintic) (s : ℚ) (x : ℝ) :
    (p.translate s).eval x = p.eval (s+x) := by
  unfold translate eval
  push_cast
  ring

def Quintic.hornerStep (w a v : ℚ) : ℚ := a + w*max 0 v

def Quintic.upper (p : Quintic) (l h : ℚ) : ℚ :=
  let q := p.translate l
  let inc := hornerStep (h-l)
  inc q.c₀ (inc q.c₁ (inc q.c₂ (inc q.c₃ (inc q.c₄ q.c₅))))

private theorem step_sound {x y : ℝ} {w v : ℚ} (a : ℚ)
    (hx : 0 ≤ x) (hw : x ≤ w) (hy : y ≤ v) :
    (a:ℝ)+x*y ≤ Quintic.hornerStep w a v := by
  unfold Quintic.hornerStep
  push_cast
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (hy.trans (le_max_right _ _)) hx).trans
    (mul_le_mul_of_nonneg_right hw (le_max_left _ _)))

theorem Quintic.eval_le_upper (p : Quintic) {l h : ℚ} {x : ℝ}
    (hl : (l:ℝ) ≤ x) (hh : x ≤ (h:ℝ)) : p.eval x ≤ p.upper l h := by
  let y := x-(l:ℝ)
  have hy : 0 ≤ y := sub_nonneg.mpr hl
  have hw : y ≤ ((h-l:ℚ):ℝ) := by simpa [y] using sub_le_sub_right hh (l:ℝ)
  rw [show x = (l:ℝ)+y by dsimp [y]; ring, ← p.eval_translate]
  unfold eval upper
  exact step_sound _ hy hw (step_sound _ hy hw (step_sound _ hy hw
    (step_sound _ hy hw (step_sound _ hy hw le_rfl))))

end Sharp
