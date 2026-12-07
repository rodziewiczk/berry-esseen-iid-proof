module

public import UniformTail.Stirling

/-! Exact normalization of an interior binomial mass. The relative entropy
accounts for the change in probability from k/n to p. -/

@[expose] public section
noncomputable section
open BerryEsseen
namespace Sharp.UniformTail

def entropy (r p : ℝ) : ℝ :=
  r*Real.log (r/p) + (1-r)*Real.log ((1-r)/(1-p))

/-- Stirling's formula with its exact correction. Keeping the same
correction here and in the Gaussian comparison avoids losing a power of n. -/
theorem normalized_mass {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    let r := (k:ℝ)/n
    Real.sqrt n * binomialMass n k p =
      (1/Real.sqrt (2*Real.pi))/Real.sqrt (r*(1-r)) *
        Real.exp (-(n:ℝ)*entropy r p + logCorrection n k) := by
  let r := (k:ℝ)/n
  have N : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have K : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have M : (0:ℝ) < (n-k:ℕ) := Nat.cast_pos.mpr (by omega)
  have q := sub_pos.mpr hp1
  have comp : 1-r = ((n-k:ℕ):ℝ)/n := by dsimp [r]; rw [Nat.cast_sub hkn.le]; field_simp
  have rpos : 0 < r := div_pos K N
  have rc : 0 < 1-r := comp ▸ div_pos M N
  have v := mul_pos rpos rc
  have pi2 : 0 < 2*Real.pi := by positivity
  have nCr := Nat.cast_pos (α:=ℝ).mpr (Nat.choose_pos hkn.le)
  have mass : 0 < binomialMass n k p := by unfold binomialMass; positivity
  have hf (m : ℕ) : (0:ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have choose : (n.choose k:ℝ) = (n.factorial:ℝ)/((k.factorial:ℝ)*((n-k).factorial:ℝ)) := by
    rw [eq_div_iff (mul_pos (hf _) (hf _)).ne', ← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
  have price : (n:ℝ)*entropy r p =
      k*(Real.log r-Real.log p)+((n-k:ℕ):ℝ)*(Real.log (1-r)-Real.log (1-p)) := by
    unfold entropy
    rw [mul_add, ← mul_assoc, ← mul_assoc, Real.log_div rpos.ne' hp.ne', Real.log_div rc.ne' q.ne',
      show (n:ℝ)*r = k by dsimp [r]; field_simp,
      show (n:ℝ)*(1-r) = ((n-k:ℕ):ℝ) by rw [comp]; field_simp]
  change Real.sqrt n * binomialMass n k p =
    (1/Real.sqrt (2*Real.pi))/Real.sqrt (r*(1-r))*Real.exp (_+_)
  apply Real.log_injOn_pos (mul_pos (Real.sqrt_pos.mpr N) mass)
    (mul_pos (div_pos (one_div_pos.mpr (Real.sqrt_pos.mpr pi2)) (Real.sqrt_pos.mpr v)) (Real.exp_pos _))
  rw [Real.log_mul (Real.sqrt_pos.mpr N).ne' mass.ne', Real.log_sqrt N.le,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp, neg_mul, price,
    Real.log_div (by positivity) (Real.sqrt_pos.mpr v).ne', Real.log_sqrt v.le,
    Real.log_div one_ne_zero (Real.sqrt_pos.mpr pi2).ne', Real.log_one, Real.log_sqrt pi2.le,
    Real.log_mul rpos.ne' rc.ne', comp]
  unfold binomialMass logCorrection stirlingLogRemainder
  rw [Real.log_mul (mul_pos nCr (pow_pos hp _)).ne' (pow_pos q _).ne',
    Real.log_mul nCr.ne' (pow_pos hp _).ne', Real.log_pow, Real.log_pow, choose,
    Real.log_div (hf _).ne' (mul_pos (hf _) (hf _)).ne', Real.log_mul (hf _).ne' (hf _).ne',
    Real.log_mul pi2.ne' N.ne',Real.log_mul pi2.ne' K.ne',Real.log_mul pi2.ne' M.ne',
    Real.log_div M.ne' N.ne', show Real.log r = Real.log (k:ℝ) - Real.log (n:ℝ) from Real.log_div K.ne' N.ne',
    Nat.cast_sub hkn.le]
  ring

end Sharp.UniformTail
#print axioms Sharp.UniformTail.normalized_mass
