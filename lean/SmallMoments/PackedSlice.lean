module

public import SmallMoments.PackedCubic
public import Mathlib.Algebra.Order.Ring.Abs

/-! Extract an interval of digits from one height table. The polynomial
check compares all of them at once, after ruling out overflow. -/

@[expose] public section
namespace Sharp.SmallMoments.Digits

def drop (code pos : ℕ) : ℕ := code >>> (128*pos)
def digit (code pos : ℕ) : ℤ := (drop code pos : ℤ) % base

def slice (code pos n : ℕ) : ℤ :=
  (drop code pos : ℤ) - power n * drop code (pos+n)

private theorem drop_next (code pos : ℕ) :
    (drop code (pos+1):ℤ) = (drop code pos:ℤ) / base := by
  unfold drop base
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mul_add, mul_one, pow_add,
    ← Nat.div_div_eq_div_mul, Int.natCast_ediv]
  rfl

theorem slice_eq (code pos n : ℕ) :
    slice code pos n = pack n (fun j => digit code (pos+j)) := by
  induction n generalizing pos with
  | zero => simp [slice, power_eq, pack]
  | succ n ih =>
    rw [pack, show (fun j => digit code (pos+(j+1))) = (fun j => digit code (pos+1+j))
      by funext j; congr 1; omega, ← ih]
    simp only [slice, digit, add_zero, power_eq, pow_succ]
    rw [show pos + (n+1) = pos+1+n by omega, drop_next]
    have eq := Int.emod_add_mul_ediv (drop code pos:ℤ) base
    linarith only [eq]

def Cubic.absBound (p : Cubic) (n : ℕ) : ℤ :=
  |p.a| + |p.b| * n + |p.c| * (n:ℤ)^2 + |p.d| * (n:ℤ)^3

private theorem Cubic.abs_eval (p : Cubic) {j n : ℕ} (hj : j < n) :
    |p.eval j| ≤ p.absBound n := by
  have le : (j:ℤ) ≤ (n:ℤ) := by omega
  have lo : (0:ℤ) ≤ j := by omega
  have one := mul_le_mul_of_nonneg_left le (abs_nonneg p.b)
  have two := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo le 2) (abs_nonneg p.c)
  have three := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lo le 3) (abs_nonneg p.d)
  unfold eval absBound
  calc
    _ ≤ |p.a| + |p.b*(j:ℤ)| + |p.c*(j:ℤ)^2| + |p.d*(j:ℤ)^3| :=
      (abs_add_le _ _).trans (add_le_add_left
        ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _)
    _ ≤ _ := by
      simp only [abs_mul, abs_pow, abs_of_nonneg lo]
      linarith only [one,two,three]

/-- Check p(j) ≥ scale * height(j) for every j in a window of length n. -/
def Cubic.above (p : Cubic) (n : ℕ) (scale limit code : ℤ) : Bool :=
  let mask := bias * ones n
  decide (p.absBound n + |scale| * limit < bias) &&
    allHigh mask (mask + p.packed n - scale*code)

theorem Cubic.above_sound {p : Cubic} {n : ℕ} {scale limit : ℤ} {v : ℕ → ℤ}
    (size : ∀ j < n, |v j| ≤ limit)
    (ok : p.above n scale limit (pack n v)) : ∀ j < n, scale*v j ≤ p.eval j := by
  obtain ⟨bound,bits⟩ := Bool.and_eq_true_iff.mp ok
  have small := of_decide_eq_true bound
  let f := fun j : ℕ => p.eval j - scale*v j
  have limits : ∀ j < n, -bias ≤ f j ∧ f j < bias := by
    intro j hj
    have term := mul_le_mul_of_nonneg_left (size j hj) (abs_nonneg scale)
    rw [← abs_mul] at term
    have estimate := (abs_sub _ _).trans (add_le_add (p.abs_eval hj) term)
    have tight := abs_lt.mp (estimate.trans_lt small)
    exact ⟨tight.1.le,tight.2⟩
  have mask : pack n (fun _ => bias) = bias*ones n := by rw [pack_const, ← ones_eq]
  have total : pack n (fun j => bias+f j) = bias*ones n+p.packed n-scale*pack n v := by
    simp only [f, sub_eq_add_neg, ← neg_mul, pack_add, pack_mul, mask, ← p.packed_eq]
    ring
  have all := allHigh_sound limits (by rwa [mask, total])
  exact fun j hj => sub_nonneg.mp (all j hj)

end Sharp.SmallMoments.Digits
