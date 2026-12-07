module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A single rational test bounds a polynomial on the entire closed phase interval. -/

@[expose] public section
namespace Sharp

structure Quartic (K : Type) where
  c₀ : K
  c₁ : K
  c₂ : K
  c₃ : K
  c₄ : K

namespace Quartic

def eval [Semiring K] (p : Quartic K) (x : K) : K :=
  p.c₀ + x * (p.c₁ + x * (p.c₂ + x * (p.c₃ + x * p.c₄)))

/-- Power coefficients after the substitution x = a + w t. -/
def affine [CommRing K] (p : Quartic K) (a w : K) : Quartic K :=
  ⟨p.eval a, w * (p.c₁ + a * (2*p.c₂ + a * (3*p.c₃ + 4*a*p.c₄))),
    w^2 * (p.c₂ + a * (3*p.c₃ + 6*a*p.c₄)), w^3 * (p.c₃ + 4*a*p.c₄), w^4*p.c₄⟩

/-- Coefficients in the homogeneous basis (1-t)^4, t(1-t)^3, ..., t^4.
They include the positive binomial factors, so no divisions are required. -/
def controls [CommRing K] (p : Quartic K) : Quartic K :=
  ⟨p.c₀, 4*p.c₀ + p.c₁, 6*p.c₀ + 3*p.c₁ + p.c₂,
   4*p.c₀ + 3*p.c₁ + 2*p.c₂ + p.c₃, p.c₀ + p.c₁ + p.c₂ + p.c₃ + p.c₄⟩

def nonnegativeOn (p : Quartic ℚ) (a b : ℚ) : Bool :=
  let c := (p.affine a (b-a)).controls
  decide (a ≤ b ∧ 0 ≤ c.c₀ ∧ 0 ≤ c.c₁ ∧ 0 ≤ c.c₂ ∧ 0 ≤ c.c₃ ∧ 0 ≤ c.c₄)

def real (p : Quartic ℚ) : Quartic ℝ := ⟨p.c₀, p.c₁, p.c₂, p.c₃, p.c₄⟩

theorem nonnegativeOn_sound {p : Quartic ℚ} {a b : ℚ}
    (h : p.nonnegativeOn a b = true) {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) b) :
    0 ≤ p.real.eval x := by
  let c := (p.affine a (b-a)).controls
  obtain ⟨hab,h₀,h₁,h₂,h₃,h₄⟩ :
      a ≤ b ∧ 0 ≤ c.c₀ ∧ 0 ≤ c.c₁ ∧ 0 ≤ c.c₂ ∧ 0 ≤ c.c₃ ∧ 0 ≤ c.c₄ := of_decide_eq_true h
  have identity (t : ℝ) :
      p.real.eval (a + ((b : ℝ)-a)*t) =
        (c.c₀ : ℝ)*(1-t)^4 + (c.c₁ : ℝ)*t*(1-t)^3 + (c.c₂ : ℝ)*t^2*(1-t)^2 +
        (c.c₃ : ℝ)*t^3*(1-t) + (c.c₄ : ℝ)*t^4 := by
    simp only [c, controls, affine, real, eval]
    push_cast
    ring
  obtain ⟨t, ht, h₁t, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = a + ((b : ℝ)-a)*t := by
    obtain hlt | rfl := lt_or_eq_of_le hab
    · have hpos : 0 < (b : ℝ) - a := sub_pos.mpr (by exact_mod_cast hlt)
      refine ⟨(x-a)/(b-a), div_nonneg (sub_nonneg.mpr hx.1) hpos.le,
        (div_le_one hpos).2 (sub_le_sub_right hx.2 _), ?_⟩
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpos.ne']
      ring
    · exact ⟨0, le_rfl, zero_le_one, by simpa using le_antisymm hx.2 hx.1⟩
  rw [identity]
  have : 0 ≤ 1-t := sub_nonneg.mpr h₁t
  have : 0 ≤ (c.c₀ : ℝ) := by exact_mod_cast h₀
  have : 0 ≤ (c.c₁ : ℝ) := by exact_mod_cast h₁
  have : 0 ≤ (c.c₂ : ℝ) := by exact_mod_cast h₂
  have : 0 ≤ (c.c₃ : ℝ) := by exact_mod_cast h₃
  have : 0 ≤ (c.c₄ : ℝ) := by exact_mod_cast h₄
  positivity

end Quartic
end Sharp
