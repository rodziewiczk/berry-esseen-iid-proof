module

public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Check a family of integer inequalities by placing each slack in its own
base-2^128 digit. Adding 2^127 to each slack makes the top bit its sign test.
The caller must first prove that every shifted slack fits in one digit. -/

@[expose] public section
namespace Sharp.SmallMoments.Digits

def base : ℤ := (2:ℕ)^128
def bias : ℤ := (2:ℕ)^127

def pack : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => base * pack n (fun i => f (i+1)) + f 0

theorem pack_congr {n : ℕ} {f g : ℕ → ℤ} (eq : ∀ i < n, f i = g i) :
    pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [pack, eq 0 (by omega)]
    rw [ih (fun i hi => eq (i+1) (by omega))]

theorem pack_add (n : ℕ) (f g : ℕ → ℤ) :
    pack n (fun i => f i + g i) = pack n f + pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack, ih]; ring

theorem pack_mul (n : ℕ) (a : ℤ) (f : ℕ → ℤ) :
    pack n (fun i => a * f i) = a * pack n f := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack, ih]; ring

theorem pack_const (n : ℕ) (a : ℤ) :
    pack n (fun _ => a) = a * pack n (fun _ => 1) := by
  simpa only [mul_one] using pack_mul n a (fun _ => 1)

private theorem pack_nonneg {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i) :
    0 ≤ pack n f := by
  induction n generalizing f with
  | zero => exact le_rfl
  | succ n ih =>
    exact add_nonneg (mul_nonneg (by decide : 0 ≤ base)
      (ih (fun i hi => h (i+1) (by omega)))) (h 0 (by omega))

/-- Bounds on every digit exclude carries and borrows between positions. -/
private theorem high_bit {n : ℕ} {f : ℕ → ℤ} (h : ∀ i < n, 0 ≤ f i ∧ f i < base)
    (i : ℕ) (hi : i < n) :
    (pack n f).toNat.testBit (128*i+127) = (f i).toNat.testBit 127 := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    let g := fun j => f (j+1)
    have rest : ∀ j < n, 0 ≤ g j ∧ g j < base := fun j hj => h (j+1) (by omega)
    have tail := pack_nonneg (fun j hj => (rest j hj).1)
    obtain ⟨low,top⟩ := h 0 (by omega)
    have pos : 0 ≤ base := by decide
    have fits : (f 0).toNat < 2^128 := by
      have := Int.toNat_of_nonneg low
      unfold base at top
      omega
    change (base * pack n g + f 0).toNat.testBit _ = _
    rw [Int.toNat_add (mul_nonneg pos tail) low, Int.toNat_mul pos tail,
      show base.toNat = 2^128 from rfl, Nat.testBit_two_pow_mul_add _ fits]
    cases i with
    | zero => rfl
    | succ j =>
      rw [ite_eq_right (by omega), show 128*(j+1)+127-128 = 128*j+127 by omega]
      exact ih rest j (by omega)

def allHigh (mask value : ℤ) : Bool :=
  (mask.toNat &&& value.toNat) == mask.toNat

theorem allHigh_sound {n : ℕ} {f : ℕ → ℤ} (bound : ∀ i < n, -bias ≤ f i ∧ f i < bias)
    (ok : allHigh (pack n (fun _ => bias)) (pack n (fun i => bias + f i))) :
    ∀ i < n, 0 ≤ f i := by
  have span : bias + bias = base := by decide
  have shifted : ∀ i < n, 0 ≤ bias + f i ∧ bias + f i < base := by
    intro i hi
    obtain ⟨l,h⟩ := bound i hi
    omega
  intro i hi
  have fits : ∀ _j < n, 0 ≤ bias ∧ bias < base := fun _ _ => by decide
  have mask := high_bit (f:=fun _ => bias) fits i hi
  have bit := high_bit (f:=fun j => bias+f j) shifted i hi
  have eq := congrArg (fun x : ℕ => x.testBit (128*i+127)) (eq_of_beq ok)
  rw [Nat.testBit_and, mask, bit, show bias.toNat.testBit 127 = true from Nat.testBit_two_pow_self,
    Bool.true_and] at eq
  have pos := Nat.ge_two_pow_of_testBit eq
  have restored := Int.toNat_of_nonneg (shifted i hi).1
  change (bias + f i).toNat ≥ bias.toNat at pos
  omega

end Sharp.SmallMoments.Digits
