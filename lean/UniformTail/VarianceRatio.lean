module

public import UniformTail.IntervalBounds
public import UniformTail.FrequencySegment

/-! The density prefactor is the square root of the empirical
Bernoulli variance divided by the physical variance. The correction
from one is of order 1/n and keeps the sign of the displacement. -/

@[expose] public section
open Set
namespace Sharp.UniformTail

def drift (prob delta : RationalRange) : RationalRange :=
  intervalProduct delta ⟨1-2*prob.hi,1-2*prob.lo⟩

theorem variance_ratio {N n k : ℕ} (hN : 0 < N) (hn : N ≤ n)
    {p w D U w₀ : ℝ} {prob delta : RationalRange} (hp : prob.Contains p)
    (hd : delta.Contains ((k:ℝ)-(n:ℝ)*p)) (rad : |(k:ℝ)-(n:ℝ)*p| ≤ D)
    (vpos : 0 < w₀) (lowW : w₀ ≤ w) (extra : 0 ≤ w-p*(1-p))
    (noise : (n:ℝ)*(w-p*(1-p)) ≤ U) :
    let r := (k:ℝ)/n
    let B := drift prob delta
    r*(1-r)/w ∈ Icc
      (1+min 0 ((B.lo:ℝ)-D^2/N-U)/(N*w₀))
      (1+max 0 (B.hi:ℝ)/(N*w₀)) := by
  intro r B
  let d := (k:ℝ)-(n:ℝ)*p
  let excess := (n:ℝ)*(w-p*(1-p))
  have Npos : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have npos : (0:ℝ) < n := Nat.cast_pos.mpr (hN.trans_le hn)
  have order : (N:ℝ) ≤ n := by exact_mod_cast hn
  have deriv : (RationalRange.mk (1-2*prob.hi) (1-2*prob.lo)).Contains (1-2*p) := by
    change ((_ : ℚ):ℝ) ≤ _ ∧ _ ≤ ((_ : ℚ):ℝ)
    push_cast
    constructor <;> linarith only [hp.1,hp.2]
  have term : B.Contains (d*(1-2*p)) := intervalProduct_mem hd deriv
  have ds : d^2 ≤ D^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) rad 2
  have correction : d^2/n ≤ D^2/N :=
    (div_le_div_of_nonneg_right ds npos.le).trans (div_le_div_of_nonneg_left (sq_nonneg _) Npos order)
  have lo : (B.lo:ℝ)-D^2/N-U ≤ d*(1-2*p)-d^2/n-excess := by
    linarith only [term.1,correction,noise]
  have hi : d*(1-2*p)-d^2/n-excess ≤ (B.hi:ℝ) := by
    linarith only [term.2,div_nonneg (sq_nonneg d) npos.le,mul_nonneg npos.le extra]
  have q := variable_denominator (mul_pos Npos vpos)
    (mul_le_mul order lowW vpos.le npos.le) lo hi
  have identity : r*(1-r)/w = 1+(d*(1-2*p)-d^2/n-excess)/(n*w) := by
    dsimp [r,d,excess]
    have wpos := vpos.trans_le lowW
    field_simp
    ring
  rw [identity]
  exact ⟨add_le_add le_rfl q.1,add_le_add le_rfl q.2⟩

end Sharp.UniformTail
#print axioms Sharp.UniformTail.variance_ratio
