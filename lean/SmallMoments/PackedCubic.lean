module

public import SmallMoments.DigitBounds

/-! Evaluate a cubic on consecutive integers. The four geometric sums
are common to every polynomial of the same interval length. -/

@[expose] public section
namespace Sharp.SmallMoments.Digits

def power (n : ℕ) : ℤ := ((1:ℕ) <<< (128*n) : ℕ)

theorem power_eq (n : ℕ) : power n = base^n := by
  simp only [power, Nat.shiftLeft_eq, one_mul, pow_mul, Nat.cast_pow, base]

private theorem pack_last (n : ℕ) (f : ℕ → ℤ) :
    pack (n+1) f = pack n f + base^n * f n := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih, pack, pow_succ]
    ring

/-- Index shifting gives the sum for a polynomial from the sum for its
forward difference, which has one less degree. -/
private theorem pack_difference (n : ℕ) (f g : ℕ → ℤ) (eq : ∀ i, f (i+1) = f i + g i) :
    (power n*f n - f 0 - base*pack n g)/(base-1) = pack n f := by
  apply Int.ediv_eq_of_eq_mul_left (by decide : base-1 ≠ 0)
  have h := pack_last n f
  change base*pack n (fun i => f (i+1)) + f 0 = _ at h
  rw [show (fun i => f (i+1)) = (fun i => f i+g i) from funext eq, pack_add] at h
  rw [power_eq]
  linarith only [h]

def ones (n : ℕ) : ℤ := (power n-1)/(base-1)
def first (n : ℕ) : ℤ := (power n*n-base*ones n)/(base-1)
def second (n : ℕ) : ℤ := (power n*(n:ℤ)^2-base*(2*first n+ones n))/(base-1)
def third (n : ℕ) : ℤ := (power n*(n:ℤ)^3-base*(3*second n+3*first n+ones n))/(base-1)

theorem ones_eq (n : ℕ) : ones n = pack n (fun _ => 1) := by
  have h := pack_difference n (fun _ => 1) (fun _ => 0) (by simp)
  rw [pack_const n 0] at h
  simpa only [ones, zero_mul, mul_zero, sub_zero, mul_one] using h

private theorem first_eq (n : ℕ) : first n = pack n (fun j => (j:ℤ)) := by
  have h := pack_difference n (fun j => (j:ℤ)) (fun _ => 1) (by simp)
  simpa only [first, ones_eq, Nat.cast_zero, sub_zero] using h

private theorem second_eq (n : ℕ) : second n = pack n (fun j => (j:ℤ)^2) := by
  have h := pack_difference n (fun j => (j:ℤ)^2) (fun j => 2*(j:ℤ)+1)
    (by intro i; push_cast; ring)
  simpa only [second, first_eq, ones_eq, pack_add, pack_mul, Nat.cast_zero,
    zero_pow (by decide : 2 ≠ 0), sub_zero] using h

private theorem third_eq (n : ℕ) : third n = pack n (fun j => (j:ℤ)^3) := by
  have h := pack_difference n (fun j => (j:ℤ)^3) (fun j => 3*(j:ℤ)^2+3*(j:ℤ)+1)
    (by intro i; push_cast; ring)
  simpa only [third, second_eq, first_eq, ones_eq, pack_add, pack_mul, Nat.cast_zero,
    zero_pow (by decide : 3 ≠ 0), sub_zero] using h

structure Cubic where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Cubic.eval (p : Cubic) (x : ℤ) := p.a + p.b*x + p.c*x^2 + p.d*x^3

def Cubic.packed (p : Cubic) (n : ℕ) := p.a*ones n+p.b*first n+p.c*second n+p.d*third n

theorem Cubic.packed_eq (p : Cubic) (n : ℕ) :
    p.packed n = pack n (fun j => p.eval j) := by
  simp only [packed, eval, pack_add, pack_mul, pack_const n p.a, ones_eq, first_eq,
    second_eq, third_eq]

end Sharp.SmallMoments.Digits
