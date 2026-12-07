module

public import BerryEsseen.Certificates.Bernstein
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Bivariate tensor Bernstein soundness and uniform grid subdivision

This file extends `BerryEsseen/Certificates/Bernstein.lean` in two directions
matching manuscript Lemma `j:cert:bernstein`(i):

1. **Closed-interval uniform grid subdivision:** for `a < b` and `0 < n`, the
   `n` closed subintervals `[x_j, x_{j+1}]` with `x_j = a + j * (b - a) / n`
   have strictly positive width, lie inside `[a, b]`, and cover `[a, b]`
   completely (including both endpoints and all internal grid knots).
2. **Bivariate tensor Bernstein expansions:** for degrees `(d₁, d₂)`,
   `bernsteinBasis2D d₁ d₂ i₁ i₂ t₁ t₂ = B(d₁, i₁, t₁) * B(d₂, i₂, t₂)` is
   nonnegative on `[0, 1] × [0, 1]` and sums to `1` everywhere. Identifying the
   tensor sum with an iterated univariate `bernsteinExpansion` yields lower-bound
   and strict-positivity soundness on `[0, 1]²`, on single closed rectangles
   `[a₁, b₁] × [a₂, b₂]`, and on uniformly subdivided `(n₁ × n₂)` grids of
   closed subrectangles.

External certificate generators remain untrusted: every application supplies a
kernel-checked polynomial identity on each subcell together with exact rational
coefficient comparisons across all `n₁ * n₂` subcells.
-/

@[expose] public section

noncomputable section

namespace BerryEsseen

/-! ## Uniform closed-interval grid subdivision -/

/-- The `j`-th knot `a + j * ((b - a) / n)` of the `n`-part uniform partition
of `[a, b]`. -/
def uniformGridPoint (a b : ℝ) (n j : ℕ) : ℝ :=
  a + (j : ℝ) * ((b - a) / (n : ℝ))

/-- Left endpoint identity `x_0 = a`. -/
theorem uniformGridPoint_zero (a b : ℝ) (n : ℕ) :
    uniformGridPoint a b n 0 = a := by
  simp [uniformGridPoint]

/-- Right endpoint identity `x_n = b` when `0 < n`. -/
theorem uniformGridPoint_self {a b : ℝ} {n : ℕ} (hn : 0 < n) :
    uniformGridPoint a b n n = b := by
  unfold uniformGridPoint
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [mul_div_cancel₀ _ hn']
  ring

/-- Consecutive knots satisfy `x_{j+1} - x_j = (b - a) / n`. -/
theorem uniformGridPoint_succ_sub (a b : ℝ) (n j : ℕ) :
    uniformGridPoint a b n (j + 1) - uniformGridPoint a b n j = (b - a) / (n : ℝ) := by
  unfold uniformGridPoint
  push_cast
  ring

/-- Every subinterval `[x_j, x_{j+1}]` has strictly positive width when `a < b`
and `0 < n`. -/
theorem uniformGridPoint_lt_succ {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) (j : ℕ) :
    uniformGridPoint a b n j < uniformGridPoint a b n (j + 1) := by
  have hstep : 0 < (b - a) / (n : ℝ) :=
    div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
  linarith [uniformGridPoint_succ_sub a b n j]

/-- Each closed subinterval `[x_j, x_{j+1}]` (`j < n`) is contained in `[a, b]`
whenever `a ≤ b` and `0 < n`. -/
theorem uniformSubinterval_subset_Icc {a b : ℝ} {n : ℕ}
    (hab : a ≤ b) (hn : 0 < n) (j : Fin n) :
    Set.Icc (uniformGridPoint a b n j) (uniformGridPoint a b n ((j : ℕ) + 1)) ⊆
      Set.Icc a b := by
  intro x hx
  have hstep : 0 ≤ (b - a) / (n : ℝ) :=
    div_nonneg (sub_nonneg.mpr hab) (Nat.cast_nonneg n)
  have hlow : a ≤ uniformGridPoint a b n j := by
    unfold uniformGridPoint
    exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hstep)
  have hj1 : ((j : ℕ) + 1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hhigh : uniformGridPoint a b n ((j : ℕ) + 1) ≤ b := by
    calc
      uniformGridPoint a b n ((j : ℕ) + 1) ≤ uniformGridPoint a b n n := by
        unfold uniformGridPoint
        push_cast
        linarith [mul_le_mul_of_nonneg_right hj1 hstep]
      _ = b := uniformGridPoint_self hn
  exact ⟨hlow.trans hx.1, hx.2.trans hhigh⟩

/-- Complete closed-interval coverage: for `a < b` and `0 < n`, every point
`x ∈ [a, b]` (including `a`, `b`, and all interior knots) belongs to at least
one closed subinterval `[x_j, x_{j+1}]` with `j : Fin n`. -/
theorem exists_mem_uniformSubinterval {a b : ℝ} {n : ℕ}
    (hab : a < b) (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    ∃ j : Fin n,
      x ∈ Set.Icc (uniformGridPoint a b n j) (uniformGridPoint a b n ((j : ℕ) + 1)) := by
  set h : ℝ := (b - a) / (n : ℝ)
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh : 0 < h := div_pos (sub_pos.mpr hab) hn_real
  set q : ℝ := (x - a) / h
  have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr hx.1) hh.le
  have hxh : q * h = x - a := div_mul_cancel₀ (x - a) hh.ne'
  by_cases hlast : ((n - 1 : ℕ) : ℝ) ≤ q
  · refine ⟨⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ?_, ?_⟩
    · simp only [uniformGridPoint]
      have hmul : ((n - 1 : ℕ) : ℝ) * h ≤ x - a := by
        linarith [mul_le_mul_of_nonneg_right hlast hh.le]
      linarith
    · have hsucc : (n - 1) + 1 = n := Nat.sub_add_cancel (Nat.succ_le_of_lt hn)
      simp only [hsucc, uniformGridPoint_self hn]
      exact hx.2
  · have hlt_pred : q < ((n - 1 : ℕ) : ℝ) := lt_of_not_ge hlast
    set k : ℕ := Nat.floor q
    have hk_lt_pred : k < n - 1 := (Nat.floor_lt hq0).mpr hlt_pred
    have hk_lt : k < n := lt_of_lt_of_le hk_lt_pred (Nat.sub_le n 1)
    refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
    · simp only [uniformGridPoint]
      have hfl : (k : ℝ) ≤ q := Nat.floor_le hq0
      have hmul : (k : ℝ) * h ≤ x - a := by
        linarith [mul_le_mul_of_nonneg_right hfl hh.le]
      linarith
    · simp only [uniformGridPoint]
      have hlt : q < (k : ℝ) + 1 := Nat.lt_floor_add_one q
      have hmul : x - a ≤ ((k + 1 : ℕ) : ℝ) * h := by
        push_cast
        linarith [mul_le_mul_of_nonneg_right hlt.le hh.le]
      linarith

/-- Univariate Bernstein lower-bound soundness on a uniformly `n`-subdivided
closed rational interval `[a, b]`. -/
theorem bernstein_subdiv_ge_on_Icc_rat {d n : ℕ} {f : ℝ → ℝ} {a b m : ℚ}
    {c : Fin n → Fin (d + 1) → ℚ}
    (hab : a < b) (hn : 0 < n)
    (hf : ∀ (j : Fin n) (t : ℝ),
      f (uniformGridPoint (a : ℝ) (b : ℝ) n j +
          (((b : ℝ) - (a : ℝ)) / (n : ℝ)) * t) =
        bernsteinExpansion d (fun i => (c j i : ℝ)) t)
    (hc : ∀ (j : Fin n) (i : Fin (d + 1)), m ≤ c j i)
    {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) (b : ℝ)) :
    (m : ℝ) ≤ f x := by
  have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  obtain ⟨j, hj⟩ := exists_mem_uniformSubinterval hab' hn hx
  have hsub_lt : uniformGridPoint (a : ℝ) (b : ℝ) n j <
      uniformGridPoint (a : ℝ) (b : ℝ) n ((j : ℕ) + 1) :=
    uniformGridPoint_lt_succ hab' hn j
  have hwidth : uniformGridPoint (a : ℝ) (b : ℝ) n ((j : ℕ) + 1) -
      uniformGridPoint (a : ℝ) (b : ℝ) n j = ((b : ℝ) - (a : ℝ)) / (n : ℝ) :=
    uniformGridPoint_succ_sub (a : ℝ) (b : ℝ) n j
  have hf_j : ∀ t : ℝ,
      f (uniformGridPoint (a : ℝ) (b : ℝ) n j +
          (uniformGridPoint (a : ℝ) (b : ℝ) n ((j : ℕ) + 1) -
            uniformGridPoint (a : ℝ) (b : ℝ) n j) * t) =
        bernsteinExpansion d (fun i => (c j i : ℝ)) t := by
    intro t
    rw [hwidth]
    exact hf j t
  have hc_j : ∀ i : Fin (d + 1), (m : ℝ) ≤ (c j i : ℝ) :=
    fun i => by exact_mod_cast hc j i
  exact bernstein_ge_on_Icc hsub_lt hf_j hc_j hj

/-! ## Bivariate tensor Bernstein basis and expansions -/

/-- The degree-`(d₁, d₂)` tensor Bernstein basis polynomial evaluated at `(t₁, t₂)`:
`B(d₁, i₁, t₁) * B(d₂, i₂, t₂)`. -/
def bernsteinBasis2D (d₁ d₂ i₁ i₂ : ℕ) (t₁ t₂ : ℝ) : ℝ :=
  bernsteinBasis d₁ i₁ t₁ * bernsteinBasis d₂ i₂ t₂

/-- Nonnegativity of every bivariate tensor Bernstein basis polynomial on the
closed unit square `[0, 1] × [0, 1]`. -/
theorem bernsteinBasis2D_nonneg (d₁ d₂ i₁ i₂ : ℕ) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ bernsteinBasis2D d₁ d₂ i₁ i₂ t₁ t₂ :=
  mul_nonneg (bernsteinBasis_nonneg d₁ i₁ ht₁) (bernsteinBasis_nonneg d₂ i₂ ht₂)

/-- Partition of unity for the bivariate tensor Bernstein basis at every `(t₁, t₂) ∈ ℝ²`. -/
theorem sum_bernsteinBasis2D (d₁ d₂ : ℕ) (t₁ t₂ : ℝ) :
    (∑ i₁ : Fin (d₁ + 1), ∑ i₂ : Fin (d₂ + 1), bernsteinBasis2D d₁ d₂ i₁ i₂ t₁ t₂) = 1 := by
  unfold bernsteinBasis2D
  simp_rw [← Finset.mul_sum, sum_bernsteinBasis, mul_one, sum_bernsteinBasis]

/-- Bivariate tensor Bernstein expansion
`∑_{i₁=0}^{d₁} ∑_{i₂=0}^{d₂} b_{i₁, i₂} * B(d₁, i₁, t₁) * B(d₂, i₂, t₂)`. -/
def bernsteinExpansion2D (d₁ d₂ : ℕ)
    (b : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ∑ i₁ : Fin (d₁ + 1), ∑ i₂ : Fin (d₂ + 1), b i₁ i₂ * bernsteinBasis2D d₁ d₂ i₁ i₂ t₁ t₂

/-- Exact identification of a bivariate tensor Bernstein expansion with an
iterated univariate `bernsteinExpansion`. -/
theorem bernsteinExpansion2D_eq_iterated (d₁ d₂ : ℕ)
    (b : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ) (t₁ t₂ : ℝ) :
    bernsteinExpansion2D d₁ d₂ b t₁ t₂ =
      bernsteinExpansion d₁ (fun i₁ => bernsteinExpansion d₂ (b i₁) t₂) t₁ := by
  unfold bernsteinExpansion2D bernsteinExpansion bernsteinBasis2D
  apply Finset.sum_congr rfl
  intro i₁ _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i₂ _
  ring

/-- Corner evaluation at `(0, 0)`. -/
theorem bernsteinExpansion2D_zero_zero (d₁ d₂ : ℕ)
    (b : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ) :
    bernsteinExpansion2D d₁ d₂ b 0 0 = b 0 0 := by
  rw [bernsteinExpansion2D_eq_iterated, bernsteinExpansion_zero, bernsteinExpansion_zero]

/-- Corner evaluation at `(0, 1)`. -/
theorem bernsteinExpansion2D_zero_one (d₁ d₂ : ℕ)
    (b : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ) :
    bernsteinExpansion2D d₁ d₂ b 0 1 = b 0 (Fin.last d₂) := by
  rw [bernsteinExpansion2D_eq_iterated, bernsteinExpansion_zero, bernsteinExpansion_one]

/-- Corner evaluation at `(1, 0)`. -/
theorem bernsteinExpansion2D_one_zero (d₁ d₂ : ℕ)
    (b : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ) :
    bernsteinExpansion2D d₁ d₂ b 1 0 = b (Fin.last d₁) 0 := by
  rw [bernsteinExpansion2D_eq_iterated, bernsteinExpansion_one, bernsteinExpansion_zero]

/-- Corner evaluation at `(1, 1)`. -/
theorem bernsteinExpansion2D_one_one (d₁ d₂ : ℕ)
    (b : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ) :
    bernsteinExpansion2D d₁ d₂ b 1 1 = b (Fin.last d₁) (Fin.last d₂) := by
  rw [bernsteinExpansion2D_eq_iterated, bernsteinExpansion_one, bernsteinExpansion_one]

/-- Core bivariate Bernstein lower-bound soundness on the closed unit square
`[0, 1] × [0, 1]` (including all edges and corners). -/
theorem bernsteinExpansion2D_ge_of_forall_ge {d₁ d₂ : ℕ}
    {b : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ} {m : ℝ}
    (hb : ∀ (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)), m ≤ b i₁ i₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    m ≤ bernsteinExpansion2D d₁ d₂ b t₁ t₂ := by
  rw [bernsteinExpansion2D_eq_iterated]
  apply bernsteinExpansion_ge_of_forall_ge _ ht₁
  intro i₁
  exact bernsteinExpansion_ge_of_forall_ge (hb i₁) ht₂

/-- Strict positivity on `[0, 1] × [0, 1]` when all coefficients are bounded
below by `m > 0`. -/
theorem bernsteinExpansion2D_pos_of_forall_ge {d₁ d₂ : ℕ}
    {b : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ} {m : ℝ}
    (hm : 0 < m)
    (hb : ∀ (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)), m ≤ b i₁ i₂)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 < bernsteinExpansion2D d₁ d₂ b t₁ t₂ :=
  lt_of_lt_of_le hm (bernsteinExpansion2D_ge_of_forall_ge hb ht₁ ht₂)

/-- Single-box bivariate Bernstein lower-bound soundness on a closed rectangle
`[a₁, b₁] × [a₂, b₂]` (`a₁ < b₁`, `a₂ < b₂`). -/
theorem bernstein2D_ge_on_box {d₁ d₂ : ℕ} {f : ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ m : ℝ} {c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℝ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hf : ∀ t₁ t₂ : ℝ,
      f (a₁ + (b₁ - a₁) * t₁) (a₂ + (b₂ - a₂) * t₂) =
        bernsteinExpansion2D d₁ d₂ c t₁ t₂)
    (hc : ∀ (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)), m ≤ c i₁ i₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc a₁ b₁) (hx₂ : x₂ ∈ Set.Icc a₂ b₂) :
    m ≤ f x₁ x₂ := by
  have ht₁ : (x₁ - a₁) / (b₁ - a₁) ∈ Set.Icc (0 : ℝ) 1 := affineUnitCoord_mem_Icc hab₁ hx₁
  have ht₂ : (x₂ - a₂) / (b₂ - a₂) ∈ Set.Icc (0 : ℝ) 1 := affineUnitCoord_mem_Icc hab₂ hx₂
  rw [← affineFromUnit_coord hab₁ (x := x₁), ← affineFromUnit_coord hab₂ (x := x₂), hf]
  exact bernsteinExpansion2D_ge_of_forall_ge hc ht₁ ht₂

/-- Single-box exact rational bivariate Bernstein lower-bound soundness on
`[a₁, b₁] × [a₂, b₂]`. -/
theorem bernstein2D_ge_on_box_rat {d₁ d₂ : ℕ} {f : ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ m : ℚ} {c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hf : ∀ t₁ t₂ : ℝ,
      f ((a₁ : ℝ) + ((b₁ : ℝ) - (a₁ : ℝ)) * t₁) ((a₂ : ℝ) + ((b₂ : ℝ) - (a₂ : ℝ)) * t₂) =
        bernsteinExpansion2D d₁ d₂ (fun i₁ i₂ => (c i₁ i₂ : ℝ)) t₁ t₂)
    (hc : ∀ (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)), m ≤ c i₁ i₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (a₁ : ℝ) (b₁ : ℝ))
    (hx₂ : x₂ ∈ Set.Icc (a₂ : ℝ) (b₂ : ℝ)) :
    (m : ℝ) ≤ f x₁ x₂ := by
  have hab₁' : (a₁ : ℝ) < (b₁ : ℝ) := by exact_mod_cast hab₁
  have hab₂' : (a₂ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hab₂
  have hc' : ∀ i₁ i₂, (m : ℝ) ≤ (c i₁ i₂ : ℝ) := fun i₁ i₂ => by exact_mod_cast hc i₁ i₂
  exact bernstein2D_ge_on_box hab₁' hab₂' hf hc' hx₁ hx₂

/-- Single-box exact rational bivariate strict-positivity soundness when `0 < m`. -/
theorem bernstein2D_pos_on_box_rat {d₁ d₂ : ℕ} {f : ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ m : ℚ} {c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hf : ∀ t₁ t₂ : ℝ,
      f ((a₁ : ℝ) + ((b₁ : ℝ) - (a₁ : ℝ)) * t₁) ((a₂ : ℝ) + ((b₂ : ℝ) - (a₂ : ℝ)) * t₂) =
        bernsteinExpansion2D d₁ d₂ (fun i₁ i₂ => (c i₁ i₂ : ℝ)) t₁ t₂)
    (hm : 0 < m)
    (hc : ∀ (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)), m ≤ c i₁ i₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (a₁ : ℝ) (b₁ : ℝ))
    (hx₂ : x₂ ∈ Set.Icc (a₂ : ℝ) (b₂ : ℝ)) :
    0 < f x₁ x₂ := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact lt_of_lt_of_le hm' (bernstein2D_ge_on_box_rat hab₁ hab₂ hf hc hx₁ hx₂)

/-- Single-box exact rational bivariate nonnegativity soundness. -/
theorem bernstein2D_nonneg_on_box_rat {d₁ d₂ : ℕ} {f : ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ : ℚ} {c : Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hf : ∀ t₁ t₂ : ℝ,
      f ((a₁ : ℝ) + ((b₁ : ℝ) - (a₁ : ℝ)) * t₁) ((a₂ : ℝ) + ((b₂ : ℝ) - (a₂ : ℝ)) * t₂) =
        bernsteinExpansion2D d₁ d₂ (fun i₁ i₂ => (c i₁ i₂ : ℝ)) t₁ t₂)
    (hc : ∀ (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)), 0 ≤ c i₁ i₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (a₁ : ℝ) (b₁ : ℝ))
    (hx₂ : x₂ ∈ Set.Icc (a₂ : ℝ) (b₂ : ℝ)) :
    0 ≤ f x₁ x₂ := by
  simpa only [Rat.cast_zero] using
    bernstein2D_ge_on_box_rat (m := 0) hab₁ hab₂ hf hc hx₁ hx₂

/-! ## Uniformly subdivided `(n₁ × n₂)` bivariate certificate soundness -/

/-- Exact rational bivariate Bernstein lower-bound soundness across an `(n₁ × n₂)`
uniform closed grid subdivision of `[a₁, b₁] × [a₂, b₂]`. -/
theorem bernstein2D_subdiv_ge_on_box_rat {d₁ d₂ n₁ n₂ : ℕ} {f : ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ m : ℚ}
    {c : Fin n₁ → Fin n₂ → Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hf : ∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (t₁ t₂ : ℝ),
      f (uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ j₁ +
          (((b₁ : ℝ) - (a₁ : ℝ)) / (n₁ : ℝ)) * t₁)
        (uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ j₂ +
          (((b₂ : ℝ) - (a₂ : ℝ)) / (n₂ : ℝ)) * t₂) =
        bernsteinExpansion2D d₁ d₂ (fun i₁ i₂ => (c j₁ j₂ i₁ i₂ : ℝ)) t₁ t₂)
    (hc : ∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)),
      m ≤ c j₁ j₂ i₁ i₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (a₁ : ℝ) (b₁ : ℝ))
    (hx₂ : x₂ ∈ Set.Icc (a₂ : ℝ) (b₂ : ℝ)) :
    (m : ℝ) ≤ f x₁ x₂ := by
  have hab₁' : (a₁ : ℝ) < (b₁ : ℝ) := by exact_mod_cast hab₁
  have hab₂' : (a₂ : ℝ) < (b₂ : ℝ) := by exact_mod_cast hab₂
  obtain ⟨j₁, hj₁⟩ := exists_mem_uniformSubinterval hab₁' hn₁ hx₁
  obtain ⟨j₂, hj₂⟩ := exists_mem_uniformSubinterval hab₂' hn₂ hx₂
  have hlt₁ : uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ j₁ <
      uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ ((j₁ : ℕ) + 1) :=
    uniformGridPoint_lt_succ hab₁' hn₁ j₁
  have hlt₂ : uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ j₂ <
      uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ ((j₂ : ℕ) + 1) :=
    uniformGridPoint_lt_succ hab₂' hn₂ j₂
  have hw₁ : uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ ((j₁ : ℕ) + 1) -
      uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ j₁ = ((b₁ : ℝ) - (a₁ : ℝ)) / (n₁ : ℝ) :=
    uniformGridPoint_succ_sub (a₁ : ℝ) (b₁ : ℝ) n₁ j₁
  have hw₂ : uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ ((j₂ : ℕ) + 1) -
      uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ j₂ = ((b₂ : ℝ) - (a₂ : ℝ)) / (n₂ : ℝ) :=
    uniformGridPoint_succ_sub (a₂ : ℝ) (b₂ : ℝ) n₂ j₂
  have hf_sub : ∀ t₁ t₂ : ℝ,
      f (uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ j₁ +
          (uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ ((j₁ : ℕ) + 1) -
            uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ j₁) * t₁)
        (uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ j₂ +
          (uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ ((j₂ : ℕ) + 1) -
            uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ j₂) * t₂) =
        bernsteinExpansion2D d₁ d₂ (fun i₁ i₂ => (c j₁ j₂ i₁ i₂ : ℝ)) t₁ t₂ := by
    intro t₁ t₂
    rw [hw₁, hw₂]
    exact hf j₁ j₂ t₁ t₂
  have hc_sub : ∀ i₁ i₂, (m : ℝ) ≤ (c j₁ j₂ i₁ i₂ : ℝ) :=
    fun i₁ i₂ => by exact_mod_cast hc j₁ j₂ i₁ i₂
  exact bernstein2D_ge_on_box hlt₁ hlt₂ hf_sub hc_sub hj₁ hj₂

/-- Exact rational bivariate strict-positivity soundness across an `(n₁ × n₂)`
uniform grid subdivision when `0 < m`. -/
theorem bernstein2D_subdiv_pos_on_box_rat {d₁ d₂ n₁ n₂ : ℕ} {f : ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ m : ℚ}
    {c : Fin n₁ → Fin n₂ → Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hf : ∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (t₁ t₂ : ℝ),
      f (uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ j₁ +
          (((b₁ : ℝ) - (a₁ : ℝ)) / (n₁ : ℝ)) * t₁)
        (uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ j₂ +
          (((b₂ : ℝ) - (a₂ : ℝ)) / (n₂ : ℝ)) * t₂) =
        bernsteinExpansion2D d₁ d₂ (fun i₁ i₂ => (c j₁ j₂ i₁ i₂ : ℝ)) t₁ t₂)
    (hm : 0 < m)
    (hc : ∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)),
      m ≤ c j₁ j₂ i₁ i₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (a₁ : ℝ) (b₁ : ℝ))
    (hx₂ : x₂ ∈ Set.Icc (a₂ : ℝ) (b₂ : ℝ)) :
    0 < f x₁ x₂ := by
  have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  exact lt_of_lt_of_le hm'
    (bernstein2D_subdiv_ge_on_box_rat hab₁ hab₂ hn₁ hn₂ hf hc hx₁ hx₂)

/-- Exact rational bivariate nonnegativity soundness across an `(n₁ × n₂)`
uniform grid subdivision. -/
theorem bernstein2D_subdiv_nonneg_on_box_rat {d₁ d₂ n₁ n₂ : ℕ} {f : ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ : ℚ}
    {c : Fin n₁ → Fin n₂ → Fin (d₁ + 1) → Fin (d₂ + 1) → ℚ}
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hf : ∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (t₁ t₂ : ℝ),
      f (uniformGridPoint (a₁ : ℝ) (b₁ : ℝ) n₁ j₁ +
          (((b₁ : ℝ) - (a₁ : ℝ)) / (n₁ : ℝ)) * t₁)
        (uniformGridPoint (a₂ : ℝ) (b₂ : ℝ) n₂ j₂ +
          (((b₂ : ℝ) - (a₂ : ℝ)) / (n₂ : ℝ)) * t₂) =
        bernsteinExpansion2D d₁ d₂ (fun i₁ i₂ => (c j₁ j₂ i₁ i₂ : ℝ)) t₁ t₂)
    (hc : ∀ (j₁ : Fin n₁) (j₂ : Fin n₂) (i₁ : Fin (d₁ + 1)) (i₂ : Fin (d₂ + 1)),
      0 ≤ c j₁ j₂ i₁ i₂)
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (a₁ : ℝ) (b₁ : ℝ))
    (hx₂ : x₂ ∈ Set.Icc (a₂ : ℝ) (b₂ : ℝ)) :
    0 ≤ f x₁ x₂ := by
  simpa only [Rat.cast_zero] using
    bernstein2D_subdiv_ge_on_box_rat (m := 0) hab₁ hab₂ hn₁ hn₂ hf hc hx₁ hx₂

end BerryEsseen
