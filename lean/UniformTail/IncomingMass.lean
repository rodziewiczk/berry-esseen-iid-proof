module

public import Sharp.BinomialMass

/-! The incoming binomial masses in Section 5 of the manuscript.
The count `k` is the reference jump. Its displacement `k - n*p` is enclosed
from below by `d`. Only the first jump to its right can increase the mass. -/

@[expose] public section
namespace Sharp.UniformTail

/-- Uniform envelope for incoming masses when `n ≥ N` and `l ≤ p ≤ h`. -/
noncomputable def incomingFactor (N : ℕ) (l h d : ℝ) : ℝ :=
  1 + max 0 (h - d - 1) / (((N : ℝ) * l + d + 1) * (1 - h))

/-- The adjacent-mass identity, written without division so zero masses are allowed. -/
private theorem adjacent_identity {n k : ℕ} (hk : k < n) (p : ℝ) :
    binomialMass n (k+1) p * (((k : ℝ)+1)*(1-p)) =
      binomialMass n k p * (((n : ℝ)-k)*p) := by
  have hc : (n.choose (k+1) : ℝ) * ((k:ℝ)+1) = n.choose k * ((n:ℝ)-k) := by
    have eq := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n k)
    simpa [Nat.cast_sub hk.le] using eq
  have exp : n-k = n-(k+1)+1 := by omega
  simp only [binomialMass, exp, pow_succ]
  linear_combination (p^k * p * (1-p)^(n-(k+1)) * (1-p)) * hc

/-- One bound for every mass from count `k` through `n`. The hypotheses
on the probability and displacement are exactly the cell checks for this
part of the argument. In the uniform tail the caller takes `N = 19`. -/
theorem incoming_mass_le {N n k j : ℕ} {l h d p : ℝ}
    (hn : N ≤ n) (hl : 0 ≤ l) (pl : l ≤ p) (ph : p ≤ h) (hh : h < 1)
    (offset : d ≤ (k:ℝ) - (n:ℝ)*p) (spread : h - d ≤ 2)
    (positive : 0 < (N:ℝ)*l + d + 1) (kj : k ≤ j) (jn : j ≤ n) :
    binomialMass n j p ≤ incomingFactor N l h d * binomialMass n k p := by
  let A := ((N:ℝ)*l + d + 1) * (1-h)
  let D := ((k:ℝ)+1) * (1-p)
  let e := max 0 (h-d-1)
  have aPos : 0 < A := mul_pos positive (sub_pos.mpr hh)
  have base : (N:ℝ)*l ≤ (n:ℝ)*p :=
    mul_le_mul (by exact_mod_cast hn) pl hl (Nat.cast_nonneg n)
  have lower : (N:ℝ)*l + d + 1 ≤ (k:ℝ)+1 := by linarith only [base, offset]
  have bounds : A ≤ D :=
    mul_le_mul lower (by linarith only [ph]) (sub_pos.mpr hh).le (by positivity)
  have eNonneg : 0 ≤ e := le_max_left _ _
  have extra : e ≤ e/A*D := calc
    e = e/A*A := (div_mul_cancel₀ _ aPos.ne').symm
    _ ≤ e/A*D := mul_le_mul_of_nonneg_left bounds (div_nonneg eNonneg aPos.le)
  have factor : 1 ≤ incomingFactor N l h d := by
    change 1 ≤ 1 + e/A
    linarith only [div_nonneg eNonneg aPos.le]
  have hp := hl.trans pl
  have qpos := sub_pos.mpr (ph.trans_lt hh)
  have mass : 0 ≤ binomialMass n k p := by unfold binomialMass; positivity
  rcases Nat.eq_or_lt_of_le kj with rfl | strict
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right factor mass
  have first : binomialMass n (k+1) p ≤ incomingFactor N l h d * binomialMass n k p := by
    have price : ((n:ℝ)-k)*p ≤ incomingFactor N l h d * D := calc
      ((n:ℝ)-k)*p = D + (p-((k:ℝ)-(n:ℝ)*p)-1) := by dsimp [D]; ring
      _ ≤ D + e := add_le_add le_rfl ((by linarith only [ph,offset] : p-((k:ℝ)-(n:ℝ)*p)-1 ≤ h-d-1).trans (le_max_right _ _))
      _ ≤ D + e/A*D := add_le_add le_rfl extra
      _ = incomingFactor N l h d * D := by change _ = (1+e/A)*D; ring
    apply le_of_mul_le_mul_right _ (aPos.trans_le bounds)
    calc
      binomialMass n (k+1) p * D = _ := adjacent_identity (strict.trans_le jn) p
      _ ≤ binomialMass n k p * (incomingFactor N l h d * D) := mul_le_mul_of_nonneg_left price mass
      _ = _ := by ring
  have mode : ((n:ℝ)+1)*p ≤ ((k+1:ℕ):ℝ)+1 := by
    push_cast
    linarith only [offset, spread, ph]
  exact (binomialMass_right_of_mode hp (ph.trans_lt hh) mode strict jn).trans first

end Sharp.UniformTail
#print axioms Sharp.UniformTail.incoming_mass_le
