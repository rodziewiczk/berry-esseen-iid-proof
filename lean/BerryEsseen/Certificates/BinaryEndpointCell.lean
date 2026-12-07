module

public import BerryEsseen.Certificates.BinaryGaussianGrid
public import BerryEsseen.Probability.BinaryEndpointScore
public import BerryEsseen.Probability.BernoulliSharpness

/-! # Integer enclosures for a binomial endpoint

The cell uses an upper bound for the binomial CDF and a lower bound for
the normal CDF. The sign of the Gaussian argument determines which
square-root endpoint is safe when multiplying the proposed lower bound. -/

@[expose] public section
open Set
namespace BerryEsseen.BinaryGrid

def gaussianTicks (delta : ℤ) (lo hi : ℕ) : ℕ :=
  let z := delta * (unit:ℤ)^2 / (if delta < 0 then (lo:ℤ) else hi)
  if z * (if z < 0 then (lo:ℤ) else hi) ≤ delta*(unit:ℤ)^2 then phiLower z else 0

private theorem unit_pos : (0:ℝ) < unit := by norm_num [unit]

theorem gaussianTicks_sound {n k b d lo hi : ℕ} {p : ℝ} (hd : 0 < d) (hn : 0 < n)
    (hp : p ∈ Ioo (0:ℝ) 1) (hb : (d:ℝ)*p ≤ b)
    (hs : (lo:ℝ) ≤ d*(unit:ℝ)*Real.sqrt ((n:ℝ)*(p*(1-p))) ∧
      (d:ℝ)*(unit:ℝ)*Real.sqrt ((n:ℝ)*(p*(1-p))) ≤ hi) :
    (gaussianTicks ((k:ℤ)*d-(n:ℤ)*b) lo hi : ℝ) / unit ≤ gaussianCDF (bernoulliSumAtom p n k) := by
  let δ : ℤ := (k:ℤ)*d-(n:ℤ)*b
  let z := δ * (unit:ℤ)^2 / (if δ < 0 then (lo:ℤ) else hi)
  change ((if z*(if z<0 then (lo:ℤ) else hi) ≤ δ*(unit:ℤ)^2 then phiLower z else 0 : ℕ):ℝ)/unit ≤ _
  by_cases h : z*(if z<0 then (lo:ℤ) else hi) ≤ δ*(unit:ℤ)^2
  · simp only [h,ite_true]
    have hdR : (0:ℝ) < d := by exact_mod_cast hd
    have hnR : (0:ℝ) < n := by exact_mod_cast hn
    have hq : 0 < 1-p := sub_pos.mpr hp.2
    let S := Real.sqrt ((n:ℝ)*(p*(1-p)))
    have hS : 0 < S := Real.sqrt_pos.mpr (mul_pos hnR (mul_pos hp.1 hq))
    have hz : (z:ℝ)*((d:ℝ)*(unit:ℝ)*S) ≤ (δ:ℝ)*(unit:ℝ)^2 := by
      by_cases hnz : z < 0
      · simp only [hnz, ite_true] at h
        have hr : (z:ℝ)*(lo:ℝ) ≤ (δ:ℝ)*(unit:ℝ)^2 := by exact_mod_cast h
        exact (mul_le_mul_of_nonpos_left hs.1 (by exact_mod_cast hnz.le : (z:ℝ) ≤ 0)).trans hr
      · simp only [hnz, ite_false] at h
        have hr : (z:ℝ)*(hi:ℝ) ≤ (δ:ℝ)*(unit:ℝ)^2 := by exact_mod_cast h
        exact (mul_le_mul_of_nonneg_left hs.2 (by exact_mod_cast (le_of_not_gt hnz) : (0:ℝ) ≤ z)).trans hr
    have hδ : (δ:ℝ) ≤ (d:ℝ)*((k:ℝ)-(n:ℝ)*p) := by
      dsimp [δ]; push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hb hnR.le]
    have hz' := hz.trans (mul_le_mul_of_nonneg_right hδ (sq_nonneg (unit:ℝ)))
    apply phiLower_sound
    change (z:ℝ)/unit ≤ ((k:ℝ)-(n:ℝ)*p)/S
    rw [div_le_div_iff₀ unit_pos hS]
    apply le_of_mul_le_mul_left _ (mul_pos hdR unit_pos)
    nlinarith only [hz']
  · simpa only [h,ite_false,Nat.cast_zero,zero_div] using gaussianCDF_nonneg (bernoulliSumAtom p n k)

def withinBudgetAt (target d hi f g den : ℕ) : Bool :=
  decide (20000*d*hi*(f-g) ≤ target*unit^2*den)

/-- Integer acceptance implies the bound on the actual normalized score. -/
theorem withinBudgetAt_sound {target n k d hi f g den : ℕ} {p : ℝ} (hd : 0 < d)
    (hp : p ∈ Ioo (0:ℝ) 1)
    (hs : (d:ℝ)*(unit:ℝ)*Real.sqrt ((n:ℝ)*(p*(1-p))) ≤ hi)
    (hf : (unit:ℝ)*(∑ j ∈ Finset.range (k+1), bernoulliSumMass p n j) ≤ f)
    (hg : (g:ℝ)/unit ≤ gaussianCDF (bernoulliSumAtom p n k))
    (hw : (den:ℝ) ≤ 2*(d:ℝ)^2*(p^2+(1-p)^2))
    (h : withinBudgetAt target d hi f g den = true) : binaryRightScore p n k ≤ (target:ℝ)/10000 := by
  have he : (unit:ℝ)*binaryRightError p n k ≤ ((f-g:ℕ):ℝ) := by
    have hg' := (div_le_iff₀ unit_pos).mp hg
    have hsub : (f:ℝ)-g ≤ ((f-g:ℕ):ℝ) := by
      by_cases hgf : g ≤ f
      · rw [Nat.cast_sub hgf]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast le_of_not_ge hgf)
    unfold binaryRightError
    linarith only [hf,hg',hsub]
  let S := Real.sqrt ((n:ℝ)*(p*(1-p)))
  let W := p^2+(1-p)^2
  have hW : 0 < W := by dsimp [W]; positivity [hp.1]
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  have hpre := (mul_le_mul_of_nonneg_left he (mul_nonneg (mul_nonneg hdR.le unit_pos.le)
    (Real.sqrt_nonneg ((n:ℝ)*(p*(1-p)))))).trans
      (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (f-g)))
  have hb := of_decide_eq_true h
  have hbr : (20000:ℝ)*d*hi*((f-g:ℕ):ℝ) ≤ (target:ℝ)*(unit:ℝ)^2*den := by exact_mod_cast hb
  have hbudget : 20000*(d:ℝ)^2*(unit:ℝ)^2*(S*binaryRightError p n k) ≤
      (target:ℝ)*(unit:ℝ)^2*(2*(d:ℝ)^2*W) := calc
    _ ≤ (20000*(d:ℝ))*((hi:ℝ)*((f-g:ℕ):ℝ)) := by
      dsimp [S]; nlinarith only [mul_le_mul_of_nonneg_left hpre (by positivity : (0:ℝ) ≤ 20000*d)]
    _ ≤ (target:ℝ)*(unit:ℝ)^2*den := by linarith only [hbr]
    _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  have hfinal : S*binaryRightError p n k ≤ ((target:ℝ)/10000)*W := by
    apply le_of_mul_le_mul_left _ (by positivity [unit_pos] : (0:ℝ) < 20000*(d:ℝ)^2*(unit:ℝ)^2)
    linarith only [hbudget]
  rw [binaryRightScore,rhoB_eq_sq_add_sq_div_sqrt,div_div_eq_mul_div,← Real.sqrt_mul (Nat.cast_nonneg n)]
  change S / W * binaryRightError p n k ≤ _
  rw [div_mul_eq_mul_div,div_le_iff₀ hW]
  exact hfinal

/-- The original finite-row target. -/
abbrev withinBudget (d hi f g den : ℕ) : Bool := withinBudgetAt 4097 d hi f g den

theorem withinBudget_sound {n k d hi f g den : ℕ} {p : ℝ} (hd : 0 < d)
    (hp : p ∈ Ioo (0:ℝ) 1)
    (hs : (d:ℝ)*(unit:ℝ)*Real.sqrt ((n:ℝ)*(p*(1-p))) ≤ hi)
    (hf : (unit:ℝ)*(∑ j ∈ Finset.range (k+1), bernoulliSumMass p n j) ≤ f)
    (hg : (g:ℝ)/unit ≤ gaussianCDF (bernoulliSumAtom p n k))
    (hw : (den:ℝ) ≤ 2*(d:ℝ)^2*(p^2+(1-p)^2))
    (h : withinBudget d hi f g den = true) : binaryRightScore p n k ≤ 4097/10000 :=
  withinBudgetAt_sound hd hp hs hf hg hw h

end BerryEsseen.BinaryGrid
