module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Retaining the geometric sum in exponential power comparisons

Replacing a mixed power sum by `n` times its largest summand loses substantial
Gaussian decay. Here the finite sum is evaluated exactly, including zero
frequency, and its normalized geometric correction is compared across index
floors. A simpler upper bound uses `(1 - exp (-X)) / X + d` and needs no
transcendental division by `1 - exp (-d * X)` in its numerical implementation.

The values at `X = 0` are explicitly set to their continuous extensions. No
strictly positive frequency hypothesis is hidden in the final power bounds.
-/

@[expose] public section
noncomputable section

open Finset

namespace BerryEsseen

/-- The integral average of `exp (-X * s)` on `0 ≤ s ≤ 1`, with its
continuous value at zero. -/
def exponentialAverageDecay (X : ℝ) : ℝ :=
  if X = 0 then 1 else (1 - Real.exp (-X)) / X

/-- The exact normalized finite geometric correction when `d = 1 / n`.
Only positive `d` is used; its value at zero frequency is exactly one. -/
def geometricExponentialCorrection (d X : ℝ) : ℝ :=
  if X = 0 then 1 else d * (1 - Real.exp (-X)) / (1 - Real.exp (-d * X))

@[simp] theorem exponentialAverageDecay_zero : exponentialAverageDecay 0 = 1 := by
  simp [exponentialAverageDecay]

@[simp] theorem geometricExponentialCorrection_zero (d : ℝ) :
    geometricExponentialCorrection d 0 = 1 := by
  simp [geometricExponentialCorrection]

theorem exponentialAverageDecay_nonneg {X : ℝ} (hX : 0 ≤ X) :
    0 ≤ exponentialAverageDecay X := by
  by_cases h : X = 0
  · simp [h]
  · simp only [exponentialAverageDecay, ite_eq_right h]
    exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hX

theorem exponentialAverageDecay_le_one {X : ℝ} (hX : 0 ≤ X) :
    exponentialAverageDecay X ≤ 1 := by
  by_cases h : X = 0
  · simp [h]
  · have hpos : 0 < X := lt_of_le_of_ne hX (Ne.symm h)
    simp only [exponentialAverageDecay, ite_eq_right h]
    apply (div_le_iff₀ hpos).mpr
    linarith [Real.add_one_le_exp (-X)]

private theorem one_sub_exp_neg_pos {x : ℝ} (hx : 0 < x) :
    0 < 1 - Real.exp (-x) := by
  have := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx)
  linarith

theorem geometricExponentialCorrection_nonneg {d X : ℝ} (hd : 0 < d)
    (hX : 0 ≤ X) : 0 ≤ geometricExponentialCorrection d X := by
  by_cases h : X = 0
  · simp [h]
  · have hpos : 0 < X := lt_of_le_of_ne hX (Ne.symm h)
    simp only [geometricExponentialCorrection, ite_eq_right h]
    exact div_nonneg (mul_nonneg hd.le (one_sub_exp_neg_pos hpos).le)
      (by simpa only [neg_mul] using (one_sub_exp_neg_pos (mul_pos hd hpos)).le)

/-- Concavity of `1 - exp (-x)` in a division-free form. This is the
comparison needed when replacing `1 / n` by a larger floor parameter. -/
theorem scaled_one_sub_exp_neg_le {e d : ℝ} (he : 0 ≤ e) (hd : 0 < d)
    (hed : e ≤ d) (X : ℝ) :
    e * (1 - Real.exp (-d * X)) ≤ d * (1 - Real.exp (-e * X)) := by
  have hweight : e / d ≤ 1 := (div_le_one hd).mpr hed
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-d * X))
    (show 0 ≤ 1 - e / d by linarith) (div_nonneg he hd.le)
    (show (1 - e / d) + e / d = 1 by ring)
  have harg : (1 - e / d) • (0 : ℝ) + (e / d) • (-d * X) = -e * X := by
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [harg] at hconv
  simp only [Real.exp_zero, smul_eq_mul, mul_one] at hconv
  have hmul := mul_le_mul_of_nonneg_left hconv hd.le
  field_simp at hmul
  simp only [neg_mul] at *
  nlinarith

/-- The continuum average decreases with its nonnegative argument; thus an
interval certificate can bound it by evaluation at the left endpoint. -/
theorem exponentialAverageDecay_antitone {X Y : ℝ} (hX : 0 ≤ X) (hXY : X ≤ Y) :
    exponentialAverageDecay Y ≤ exponentialAverageDecay X := by
  by_cases h : X = 0
  · simpa [h] using exponentialAverageDecay_le_one (hX.trans hXY)
  have hpos : 0 < X := lt_of_le_of_ne hX (Ne.symm h)
  have hYpos : 0 < Y := hpos.trans_le hXY
  simp only [exponentialAverageDecay, ite_eq_right h, ite_eq_right (ne_of_gt hYpos)]
  apply (div_le_div_iff₀ hYpos hpos).mpr
  simpa only [mul_one, mul_comm] using scaled_one_sub_exp_neg_le hX hYpos hXY 1

/-- The exact correction increases with the reciprocal-index parameter.
This holds for every nonnegative frequency, including zero. -/
theorem geometricExponentialCorrection_mono {e d X : ℝ}
    (he : 0 < e) (hed : e ≤ d) (hX : 0 ≤ X) :
    geometricExponentialCorrection e X ≤ geometricExponentialCorrection d X := by
  by_cases h : X = 0
  · simp [h]
  have hd : 0 < d := he.trans_le hed
  have hpos : 0 < X := lt_of_le_of_ne hX (Ne.symm h)
  have hde : 0 < 1 - Real.exp (-e * X) := by
    simpa only [neg_mul] using one_sub_exp_neg_pos (mul_pos he hpos)
  have hdd : 0 < 1 - Real.exp (-d * X) := by
    simpa only [neg_mul] using one_sub_exp_neg_pos (mul_pos hd hpos)
  simp only [geometricExponentialCorrection, ite_eq_right h]
  apply (div_le_div_iff₀ hde hdd).mpr
  have hscaled := mul_le_mul_of_nonneg_right
    (scaled_one_sub_exp_neg_le he.le hd hed X) (one_sub_exp_neg_pos hpos).le
  nlinarith

@[simp] theorem geometricExponentialCorrection_one (X : ℝ) :
    geometricExponentialCorrection 1 X = 1 := by
  by_cases h : X = 0
  · simp [h]
  have hden : 1 - Real.exp (-X) ≠ 0 := by
    intro he
    have hexp : Real.exp (-X) = Real.exp 0 := by simp only [Real.exp_zero]; linarith
    have := Real.exp_injective hexp
    exact h (by linarith)
  simp [geometricExponentialCorrection, h, hden]

theorem geometricExponentialCorrection_le_one {d X : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hX : 0 ≤ X) :
    geometricExponentialCorrection d X ≤ 1 := by
  simpa using geometricExponentialCorrection_mono hd hd1 hX

/-- An elementary denominator bound, equivalent to `1 + x ≤ exp x`.
It gives a convenient rational-plus-exponential estimate for the correction. -/
theorem mul_one_sub_exp_neg_ge (x : ℝ) :
    x ≤ (1 + x) * (1 - Real.exp (-x)) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp x) (Real.exp_pos (-x)).le
  have he : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add]
    simp
  rw [he] at h
  nlinarith [Real.add_one_le_exp (-x)]

/-- A sharper version of the elementary correction bound. Its added term
vanishes at zero frequency. -/
theorem geometricExponentialCorrection_le_average_add_decay {d X : ℝ}
    (hd : 0 < d) (hX : 0 ≤ X) :
    geometricExponentialCorrection d X ≤
      exponentialAverageDecay X + d * (1 - Real.exp (-X)) := by
  by_cases h : X = 0
  · simp [h]
  have hpos : 0 < X := lt_of_le_of_ne hX (Ne.symm h)
  have hden : 0 < 1 - Real.exp (-d * X) := by
    simpa only [neg_mul] using one_sub_exp_neg_pos (mul_pos hd hpos)
  have hbase := mul_one_sub_exp_neg_ge (d * X)
  have hscaled := mul_le_mul_of_nonneg_right hbase (one_sub_exp_neg_pos hpos).le
  simp only [geometricExponentialCorrection, exponentialAverageDecay, ite_eq_right h]
  apply (div_le_iff₀ hden).mpr
  apply (mul_le_mul_iff_left₀ hpos).mp
  field_simp
  nlinarith

theorem geometricExponentialCorrection_le_average_add {d X : ℝ}
    (hd : 0 < d) (hX : 0 ≤ X) :
    geometricExponentialCorrection d X ≤ exponentialAverageDecay X + d := by
  apply (geometricExponentialCorrection_le_average_add_decay hd hX).trans
  have h := mul_nonneg hd.le (Real.exp_pos (-X)).le
  linarith

/-- A simple bounded expression for certificates: the exact geometric
correction never exceeds either one or the continuum average plus `d`. -/
theorem geometricExponentialCorrection_le_min {d X : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hX : 0 ≤ X) :
    geometricExponentialCorrection d X ≤ min 1 (exponentialAverageDecay X + d) :=
  le_min (geometricExponentialCorrection_le_one hd hd1 hX)
    (geometricExponentialCorrection_le_average_add hd hX)

/-- Exact evaluation of a finite exponential sum. The formula also holds at
`x = 0`, where it is simply the number of summands. -/
theorem sum_exp_geometric_eq {n : ℕ} (hn : 0 < n) (x : ℝ) :
    (∑ j ∈ range n, Real.exp (-x) ^ j) =
      (n : ℝ) * geometricExponentialCorrection (1 / (n : ℝ)) ((n : ℝ) * x) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  by_cases hx : x = 0
  · simp [hx]
  have hnx : (n : ℝ) * x ≠ 0 := mul_ne_zero hn0 hx
  have he : Real.exp (-x) ≠ 1 := by
    intro h
    have : Real.exp (-x) = Real.exp 0 := by simpa using h
    exact hx (by have := Real.exp_injective this; linarith)
  have harg : -(1 / (n : ℝ)) * ((n : ℝ) * x) = -x := by
    field_simp
  have hargn : (n : ℝ) * -x = -((n : ℝ) * x) := by ring
  rw [geometricExponentialCorrection, ite_eq_right hnx, harg, geom_sum_eq he,
    ← Real.exp_nat_mul, hargn]
  field_simp
  ring

/-- Factoring out the slower exponential preserves the entire finite
geometric sum. No ordering or sign assumption on `a,b` is needed for this
identity. -/
theorem sum_mixed_exp_powers_eq {n : ℕ} (hn : 0 < n) (a b : ℝ) :
    (∑ j ∈ range n, Real.exp (-a) ^ j * Real.exp (-b) ^ (n - 1 - j)) =
      (n : ℝ) * Real.exp (-((n : ℝ) - 1) * a) *
        geometricExponentialCorrection (1 / (n : ℝ)) ((n : ℝ) * (b - a)) := by
  rw [geom_sum₂_comm (Real.exp (-a)) (Real.exp (-b)) n]
  have hterm : ∀ j ∈ range n,
      Real.exp (-b) ^ j * Real.exp (-a) ^ (n - 1 - j) =
        Real.exp (-((n : ℝ) - 1) * a) * Real.exp (-(b - a)) ^ j := by
    intro j hj
    have hjn : j ≤ n - 1 := by have := mem_range.mp hj; omega
    have hsub : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
      rw [Nat.cast_sub hjn, Nat.cast_sub (by omega), Nat.cast_one]
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_add, ← Real.exp_add, hsub]
    congr 1
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_exp_geometric_eq hn]
  ring

/-- Freeze both the exponential decay and geometric correction at an upper
bound for `1/n`. This is an all-index estimate, not a finite sweep. -/
theorem sum_mixed_exp_powers_le_floor {n : ℕ} (hn : 0 < n)
    {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hnd : 1 / (n : ℝ) ≤ d) :
    (∑ j ∈ range n, Real.exp (-a) ^ j * Real.exp (-b) ^ (n - 1 - j)) ≤
      (n : ℝ) * Real.exp (-(1 - d) * (n : ℝ) * a) *
        geometricExponentialCorrection d ((n : ℝ) * (b - a)) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have he : 0 < 1 / (n : ℝ) := by positivity
  have hd : 0 < d := he.trans_le hnd
  have hX : 0 ≤ (n : ℝ) * (b - a) := mul_nonneg hnpos.le (sub_nonneg.mpr hab)
  have hdn : 1 ≤ d * (n : ℝ) := (div_le_iff₀ hnpos).mp hnd
  have hdecay : Real.exp (-((n : ℝ) - 1) * a) ≤
      Real.exp (-(1 - d) * (n : ℝ) * a) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hdn)]
  rw [sum_mixed_exp_powers_eq hn]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hdecay hnpos.le)
    (geometricExponentialCorrection_mono he hnd hX)
    (geometricExponentialCorrection_nonneg he hX) (by positivity)

/-- Division-light version of the floor bound, suitable for interval
certificates. At zero frequency the upper bound is exactly `n`. -/
theorem sum_mixed_exp_powers_le_floor_min {n : ℕ} (hn : 0 < n)
    {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hnd : 1 / (n : ℝ) ≤ d)
    (hd1 : d ≤ 1) :
    (∑ j ∈ range n, Real.exp (-a) ^ j * Real.exp (-b) ^ (n - 1 - j)) ≤
      (n : ℝ) * Real.exp (-(1 - d) * (n : ℝ) * a) *
        min 1 (exponentialAverageDecay ((n : ℝ) * (b - a)) + d) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := (by positivity : 0 < 1 / (n : ℝ)).trans_le hnd
  apply (sum_mixed_exp_powers_le_floor hn ha hab hnd).trans
  apply mul_le_mul_of_nonneg_left (geometricExponentialCorrection_le_min hd hd1
    (mul_nonneg hnpos.le (sub_nonneg.mpr hab)))
  positivity

/-- The normalization used for characteristic-function powers: `Y = n u²`
and `0 ≤ q ≤ 1/2`. Both `Y = 0` and `q = 1/2` are included. -/
theorem sum_gaussian_mixed_powers_le_floor {n : ℕ} (hn : 0 < n)
    {Y q d : ℝ} (hY : 0 ≤ Y) (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hnd : 1 / (n : ℝ) ≤ d) :
    (∑ j ∈ range n, Real.exp (-Y * q / (n : ℝ)) ^ j *
      Real.exp (-Y / (2 * (n : ℝ))) ^ (n - 1 - j)) ≤
      (n : ℝ) * Real.exp (-(1 - d) * Y * q) *
        geometricExponentialCorrection d (Y * (1 / 2 - q)) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ Y * q / (n : ℝ) := div_nonneg (mul_nonneg hY hq.1) hnpos.le
  have hab : Y * q / (n : ℝ) ≤ Y / (2 * (n : ℝ)) := by
    apply (div_le_div_iff₀ hnpos (by positivity)).mpr
    nlinarith [mul_nonneg hY (sub_nonneg.mpr hq.2)]
  have h := sum_mixed_exp_powers_le_floor hn ha hab hnd
  have h1 : -(Y * q / (n : ℝ)) = -Y * q / (n : ℝ) := by ring
  have h2 : -(Y / (2 * (n : ℝ))) = -Y / (2 * (n : ℝ)) := by ring
  have h3 : -(1 - d) * (n : ℝ) * (Y * q / (n : ℝ)) = -(1 - d) * Y * q := by
    field_simp
  have h4 : (n : ℝ) * (Y / (2 * (n : ℝ)) - Y * q / (n : ℝ)) = Y * (1 / 2 - q) := by
    field_simp
  simpa only [h1, h2, h3, h4] using h

/-- The coarse normalized floor estimate used by the numerical high-moment
localization calculation. -/
theorem sum_gaussian_mixed_powers_le_floor_min {n : ℕ} (hn : 0 < n)
    {Y q d : ℝ} (hY : 0 ≤ Y) (hq : q ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hnd : 1 / (n : ℝ) ≤ d) (hd1 : d ≤ 1) :
    (∑ j ∈ range n, Real.exp (-Y * q / (n : ℝ)) ^ j *
      Real.exp (-Y / (2 * (n : ℝ))) ^ (n - 1 - j)) ≤
      (n : ℝ) * Real.exp (-(1 - d) * Y * q) *
        min 1 (exponentialAverageDecay (Y * (1 / 2 - q)) + d) := by
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast hn
  have hd : 0 < d := (by positivity : 0 < 1 / (n : ℝ)).trans_le hnd
  apply (sum_gaussian_mixed_powers_le_floor hn hY hq hnd).trans
  apply mul_le_mul_of_nonneg_left (geometricExponentialCorrection_le_min hd hd1
    (mul_nonneg hY (sub_nonneg.mpr hq.2)))
  positivity

end BerryEsseen
