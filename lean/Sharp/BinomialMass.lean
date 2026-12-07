module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Tactic.FieldSimp

/-! At fixed count k the mass is largest at p=k/n. Apply weighted AM–GM to
p/(k/n) and (1-p)/(1-k/n): their weighted arithmetic mean is exactly one. -/

@[expose] public section
namespace Sharp

noncomputable def binomialMass (n k : ℕ) (p : ℝ) : ℝ :=
  n.choose k * p^k * (1-p)^(n-k)

/-- Every incoming mass ratio increases with p, so all ratios on a strip can
be checked at its right endpoint by exact rational arithmetic. -/
theorem binomial_incoming_from_endpoint {n k j : ℕ} (hkj : k ≤ j) (hjn : j ≤ n)
    {p h R : ℝ} (hp : 0 ≤ p) (hph : p ≤ h) (hh : h < 1) (hh₀ : 0 < h)
    (hr : binomialMass n j h ≤ R*binomialMass n k h) :
    binomialMass n j p ≤ R*binomialMass n k p := by
  have hq : 0 ≤ 1-p := by linarith
  have hs : 0 < 1-h := sub_pos.mpr hh
  have hcross : (p*(1-h))^(j-k) ≤ (h*(1-p))^(j-k) :=
    pow_le_pow_left₀ (mul_nonneg hp hs.le) (by linarith only [hph]) _
  let base : ℝ := n.choose j * (n.choose k : ℝ) * p^k * h^k * (1-p)^(n-j) * (1-h)^(n-j)
  have cross := mul_le_mul_of_nonneg_left hcross (show 0 ≤ base by dsimp [base]; positivity)
  have factor (a b : ℝ) : binomialMass n j a * binomialMass n k b =
      n.choose j * (n.choose k : ℝ) * a^k * b^k * (1-a)^(n-j) * (1-b)^(n-j) * (a*(1-b))^(j-k) := by
    unfold binomialMass
    rw [show a^j = a^k*a^(j-k) by rw [← pow_add]; congr 1; omega,
        show (1-b)^(n-k) = (1-b)^(n-j)*(1-b)^(j-k) by rw [← pow_add]; congr 1; omega,
        mul_pow]
    ring
  have bound : binomialMass n j p * binomialMass n k h ≤ binomialMass n j h * binomialMass n k p := by
    rw [factor p h,factor h p]; dsimp [base] at cross; linarith only [cross]
  have hk : (0:ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos (hkj.trans hjn)
  have mh : 0 < binomialMass n k h := by unfold binomialMass; positivity
  have mp : 0 ≤ binomialMass n k p := by unfold binomialMass; positivity
  apply (mul_le_mul_iff_left₀ mh).mp
  linarith only [bound,mul_le_mul_of_nonneg_right hr mp]

/-- Every incoming binomial mass is bounded by the reference mass when the
reference count is at or to the right of a mode. Ties are allowed. -/
theorem binomialMass_right_of_mode {n k j : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hq : p < 1) (hmode : ((n : ℝ)+1)*p ≤ k+1)
    (hkj : k ≤ j) (hjn : j ≤ n) : binomialMass n j p ≤ binomialMass n k p := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hkj ih =>
    have hj : j < n := by omega
    have step : binomialMass n (j+1) p * (((j : ℝ)+1)*(1-p)) =
        binomialMass n j p * (((n : ℝ)-j)*p) := by
      have hchoose : (n.choose (j+1) : ℝ) * ((j : ℝ)+1) =
          n.choose j * ((n : ℝ)-j) := by
        have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.choose_succ_right_eq n j)
        simpa [Nat.cast_sub hj.le] using h
      have hexp : n-j = n-(j+1)+1 := by omega
      simp only [binomialMass, hexp, pow_succ]
      linear_combination (p^j * p * (1-p)^(n-(j+1)) * (1-p)) * hchoose
    have hb : 0 ≤ binomialMass n j p := by unfold binomialMass; positivity
    have hkj' : (k : ℝ) ≤ j := by exact_mod_cast hkj
    have hratio : ((n : ℝ)-j)*p ≤ ((j : ℝ)+1)*(1-p) := by linarith
    have den : 0 < ((j : ℝ)+1)*(1-p) := mul_pos (by positivity) (sub_pos.mpr hq)
    exact ((le_of_mul_le_mul_right (step.le.trans (mul_le_mul_of_nonneg_left hratio hb)) den)).trans
      (ih hj.le)

/-- The binomial weight at fixed count k takes its maximum at p=k/n. -/
theorem binomialMass_le_at_peak {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    binomialMass n k p ≤ binomialMass n k ((k : ℝ)/n) := by
  let a := (k : ℝ)/n
  let b := ((n-k : ℕ) : ℝ)/n
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn
  have ha : 0 < a := div_pos (by exact_mod_cast hk) hn
  have hb : 0 < b := div_pos (by exact_mod_cast Nat.sub_pos_of_lt hkn) hn
  have hab : a+b=1 := by dsimp [a,b]; rw [Nat.cast_sub hkn.le]; field_simp; ring
  have hx := div_nonneg hp.1 ha.le
  have hy := div_nonneg (sub_nonneg.mpr hp.2) hb.le
  have hm := Real.geom_mean_le_arith_mean2_weighted ha.le hb.le hx hy hab
  have havg : a*(p/a) + b*((1-p)/b) = 1 := by field_simp; ring
  rw [havg] at hm
  have h := pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)) hm n
  have hexp (z t : ℝ) (hz : 0 ≤ z) (m : ℕ) (ht : t * n = m) : (z^t)^n = z^m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hz, ht, Real.rpow_natCast]
  have h₁ : a*n=k := by exact div_mul_cancel₀ _ hn.ne'
  have h₂ : b*n=((n-k : ℕ) : ℝ) := by exact div_mul_cancel₀ _ hn.ne'
  rw [one_pow, mul_pow, hexp _ _ hx _ h₁, hexp _ _ hy _ h₂, div_pow p a, div_pow (1-p) b,
    div_mul_div_comm, div_le_one (mul_pos (pow_pos ha _) (pow_pos hb _))] at h
  unfold binomialMass
  rw [show 1-(k:ℝ)/n=b by change 1-a=b; linarith]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (n.choose k))

end Sharp
