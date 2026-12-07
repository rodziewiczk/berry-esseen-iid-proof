module

public import BerryEsseen.Probability.BinaryEndpointScore
public import Mathlib.Data.Nat.Sqrt

/-! # Exact arithmetic for the Bernoulli variance and moment on a probability cell

When `a ≤ d p ≤ b`, both `d p` and `d (1-p)` have integer enclosures.
Multiply their lower or upper endpoints and take integer square roots to
enclose the scaled binomial standard deviation. For the denominator
`p²+(1-p)²`, the global lower bound `1/2` improves wide cells. -/

@[expose] public section
open Set
namespace BerryEsseen.BinaryGrid

def sqrtLo (n a b d : ℕ) : ℕ := Nat.sqrt (n*a*(d-b)*1048576^2)

def sqrtHi (n a b d : ℕ) : ℕ := Nat.sqrt (n*b*(d-a)*1048576^2)+1

def denomLo (a b d : ℕ) : ℕ := max (d*d) (2*(a^2+(d-b)^2))

theorem sqrtGrid_sound {n a b d : ℕ} (hab : a ≤ b) (hbd : b ≤ d)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (ha : (a:ℝ) ≤ d*p) (hb : (d:ℝ)*p ≤ b) :
    (sqrtLo n a b d:ℝ) ≤ (d:ℝ)*1048576*Real.sqrt ((n:ℝ)*(p*(1-p))) ∧
    (d:ℝ)*1048576*Real.sqrt ((n:ℝ)*(p*(1-p))) ≤ (sqrtHi n a b d:ℝ) := by
  let u : ℕ := 1048576
  let L := n*a*(d-b)*u^2
  let H := n*b*(d-a)*u^2
  let x := (d:ℝ)*(u:ℝ)*Real.sqrt ((n:ℝ)*(p*(1-p)))
  have hsubL : ((d-b:ℕ):ℝ) ≤ (d:ℝ)*(1-p) := by rw [Nat.cast_sub hbd]; linarith
  have hsubH : (d:ℝ)*(1-p) ≤ ((d-a:ℕ):ℝ) := by rw [Nat.cast_sub (hab.trans hbd)]; linarith
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hsv : 0 ≤ (n:ℝ)*(p*(1-p)) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  have hx2 : x^2 = (n:ℝ)*((d:ℝ)*p)*((d:ℝ)*(1-p))*(u:ℝ)^2 := by
    dsimp only [x]
    rw [mul_pow,Real.sq_sqrt hsv]
    ring
  have hprodL := mul_le_mul ha hsubL (Nat.cast_nonneg _) (by positivity [hp.1])
  have hprodH := mul_le_mul hb hsubH (by positivity [sub_pos.mpr hp.2]) (Nat.cast_nonneg _)
  have hlo : (L:ℝ) ≤ x^2 := by
    rw [hx2]
    dsimp only [L]
    push_cast
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodL (Nat.cast_nonneg n))
        (sq_nonneg (u:ℝ))
  have hhi : x^2 ≤ (H:ℝ) := by
    rw [hx2]
    dsimp only [H]
    push_cast
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprodH (Nat.cast_nonneg n))
        (sq_nonneg (u:ℝ))
  have hlroot : (L.sqrt:ℝ)^2 ≤ (L:ℝ) := by exact_mod_cast Nat.sqrt_le' L
  have hhroot : (H:ℝ) < ((H.sqrt+1:ℕ):ℝ)^2 := by exact_mod_cast Nat.lt_succ_sqrt' H
  change (L.sqrt:ℝ) ≤ x ∧ x ≤ ((H.sqrt+1:ℕ):ℝ)
  exact ⟨(sq_le_sq₀ (Nat.cast_nonneg _) hx).mp (hlroot.trans hlo),
    (sq_le_sq₀ hx (Nat.cast_nonneg _)).mp (hhi.trans hhroot.le)⟩

theorem denomLo_sound {a b d : ℕ} (hbd : b ≤ d)
    {p : ℝ} (ha : (a:ℝ) ≤ d*p) (hb : (d:ℝ)*p ≤ b) :
    (denomLo a b d:ℝ) ≤ 2*(d:ℝ)^2*(p^2+(1-p)^2) := by
  have hsub : ((d-b:ℕ):ℝ) ≤ (d:ℝ)*(1-p) := by rw [Nat.cast_sub hbd]; linarith
  have h1 := pow_le_pow_left₀ (Nat.cast_nonneg a) ha 2
  have h2 := pow_le_pow_left₀ (Nat.cast_nonneg (d-b)) hsub 2
  unfold denomLo
  push_cast
  apply max_le
  · nlinarith only [sq_nonneg ((d:ℝ)*(2*p-1))]
  · linarith only [h1,h2]

end BerryEsseen.BinaryGrid
