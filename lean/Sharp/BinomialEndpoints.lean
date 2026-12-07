module

public import Sharp.BinomialMass
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Endpoint bounds for the binomial mass and CDF, from CountCellCertificate
and FiveToNineCountBounds in Berry-Esseen_Lean at 7be87bb. -/

public section
noncomputable section
namespace Sharp
open Set

theorem min_binomialMass_le {n k : ℕ} (hk : k ≤ n)
    {p_l p_u p : ℝ} (hpl : 0 ≤ p_l) (hpu : p_u ≤ 1) (hp : p ∈ Icc p_l p_u) :
    min (binomialMass n k p_l) (binomialMass n k p_u) ≤ binomialMass n k p := by
  let g : ℝ → ℝ := fun x => x ^ k * (1 - x) ^ (n - k)
  suffices hg : min (g p_l) (g p_u) ≤ g p by
    unfold binomialMass
    have hc : (0 : ℝ) ≤ Nat.choose n k := Nat.cast_nonneg _
    have hmul : (Nat.choose n k : ℝ) * min (g p_l) (g p_u) ≤ (Nat.choose n k : ℝ) * g p :=
      mul_le_mul_of_nonneg_left hg hc
    rw [mul_min_of_nonneg _ _ hc] at hmul
    simpa only [g, mul_assoc] using hmul
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · -- `k = 0`: `g(x) = (1 - x)^n` is antitone on `[0, 1]`.
    refine (min_le_right _ _).trans ?_
    dsimp [g]; simp only [pow_zero, one_mul]
    exact pow_le_pow_left₀ (by linarith [hpu]) (by linarith [hp.2]) n
  rcases eq_or_lt_of_le hk with rfl | hkn_lt
  · -- `k = n`: `g(x) = x^n` is monotone on `[0, 1]`.
    refine (min_le_left _ _).trans ?_
    dsimp [g]; simp only [Nat.sub_self, pow_zero, mul_one]
    exact pow_le_pow_left₀ hpl hp.1 k
  -- `0 < k < n`: `g'(x) = x^{k-1} (1 - x)^{n-k-1} (k - n x)`.
  have hd_g : ∀ x : ℝ,
      HasDerivAt g (x ^ (k - 1) * (1 - x) ^ (n - k - 1) * ((k : ℝ) - (n : ℝ) * x)) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => y ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
      simpa using (hasDerivAt_pow k x)
    have h2 : HasDerivAt (fun y : ℝ => (1 - y) ^ (n - k))
        (-((n - k : ℕ) : ℝ) * (1 - x) ^ (n - k - 1)) x := by
      have hsub : HasDerivAt (fun y : ℝ => 1 - y) (-1) x :=
        (hasDerivAt_id x).const_sub 1
      exact (hsub.pow (n - k)).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    have hk1 : k = (k - 1) + 1 := by omega
    have hnk1 : n - k = (n - k - 1) + 1 := by omega
    have hpow_k : x ^ k = x ^ (k - 1) * x := by conv_lhs => rw [hk1, pow_succ]
    have hpow_nk : (1 - x) ^ (n - k) = (1 - x) ^ (n - k - 1) * (1 - x) := by
      conv_lhs => rw [hnk1, pow_succ]
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) := Nat.cast_sub hk
    rw [hpow_k, hpow_nk, hcast]
    ring
  by_cases hkp : (n : ℝ) * p ≤ (k : ℝ)
  · -- On `[p_l, p]`, `k - n x ≥ 0`, so `g(p_l) ≤ g(p)`.
    refine (min_le_left _ _).trans ?_
    have hm : MonotoneOn g (Icc p_l p) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc p_l p)
        (fun x _ => (hd_g x).continuousAt.continuousWithinAt)
        (fun x _ => (hd_g x).hasDerivWithinAt) fun x hx => ?_
      have hxi : x ∈ Icc p_l p := interior_subset hx
      have hx0 : 0 ≤ x := hpl.trans hxi.1
      have hx1 : 0 ≤ 1 - x := by linarith [hxi.2, hp.2, hpu]
      have hlin : 0 ≤ (k : ℝ) - (n : ℝ) * x := by
        have : (n : ℝ) * x ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left hxi.2 (Nat.cast_nonneg n)
        linarith
      positivity
    exact hm ⟨le_rfl, hp.1⟩ ⟨hp.1, le_rfl⟩ hp.1
  · -- On `[p, p_u]`, `k - n x ≤ 0`, so `g(p_u) ≤ g(p)`.
    refine (min_le_right _ _).trans ?_
    have ha : AntitoneOn g (Icc p p_u) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc p p_u)
        (fun x _ => (hd_g x).continuousAt.continuousWithinAt)
        (fun x _ => (hd_g x).hasDerivWithinAt) fun x hx => ?_
      have hxi : x ∈ Icc p p_u := interior_subset hx
      have hx0 : 0 ≤ x := (hpl.trans hp.1).trans hxi.1
      have hx1 : 0 ≤ 1 - x := by linarith [hxi.2, hpu]
      have hlin : (k : ℝ) - (n : ℝ) * x ≤ 0 := by
        have : (n : ℝ) * p ≤ (n : ℝ) * x := mul_le_mul_of_nonneg_left hxi.1 (Nat.cast_nonneg n)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hlin
    exact ha ⟨le_rfl, hp.2⟩ ⟨hp.2, le_rfl⟩ hp.2

/-- The point of maximum mass is k/n clamped to the strip. If the peak lies
outside, the endpoint-minimum lemma on the longer interval proves the claim. -/
theorem binomialMass_le_clamped {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    {l h p : ℝ} (hl : 0 ≤ l) (hh : h ≤ 1) (hp : p ∈ Icc l h) :
    binomialMass n k p ≤ binomialMass n k (min h (max l ((k:ℝ)/n))) := by
  let m := (k:ℝ)/n
  have hn : (0:ℝ) < n := by exact_mod_cast (hk.trans hkn)
  have ml : 0 ≤ m := div_nonneg (Nat.cast_nonneg _) hn.le
  have mh : m ≤ 1 := (div_le_one hn).2 (by exact_mod_cast hkn.le)
  have peak := binomialMass_le_at_peak hk hkn (p := p) ⟨hl.trans hp.1,hp.2.trans hh⟩
  change binomialMass n k p ≤ binomialMass n k m at peak
  change _ ≤ binomialMass n k (min h (max l m))
  by_cases left : m ≤ l
  · rw [max_eq_left left,min_eq_right (hp.1.trans hp.2)]
    have v := min_binomialMass_le hkn.le ml (hp.2.trans hh) (p := l) ⟨left,hp.1⟩
    rwa [min_eq_right peak] at v
  rw [max_eq_right (le_of_not_ge left)]
  by_cases right : h ≤ m
  · rw [min_eq_left right]
    have v := min_binomialMass_le hkn.le (hl.trans hp.1) mh (p := h) ⟨hp.2,right⟩
    rwa [min_eq_left peak] at v
  simpa only [min_eq_right (le_of_not_ge right)] using peak

private theorem choose_Absorption_left {n k : ℕ} (hk : k < n) :
    ((k + 1 : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
  have hn1 : 1 ≤ n := by omega
  have h1 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_of_lt hk)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n - 1 by omega)
  have hsub : n - (k + 1) = n - 1 - k := by omega
  have hn_succ : n = (n - 1) + 1 := by omega
  have hf1 : (n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((n - (k + 1)).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast h1
  have hf2 : ((n - 1).choose k : ℝ) * (k.factorial : ℝ) * (((n - 1 - k).factorial : ℝ)) =
      ((n - 1).factorial : ℝ) := by exact_mod_cast h2
  rw [hsub, Nat.factorial_succ k, Nat.cast_mul] at hf1
  conv_rhs at hf1 => rw [hn_succ, Nat.factorial_succ (n - 1), Nat.cast_mul, ← hf2]
  have hfac_ne : (k.factorial : ℝ) * ((n - 1 - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply mul_right_cancel₀ hfac_ne
  have hn_cast : (((n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_succ.symm
  rw [hn_cast] at hf1
  linarith

private theorem choose_Absorption_right {n k : ℕ} (hk : k + 1 < n) :
    ((n - (k + 1) : ℕ) : ℝ) * (n.choose (k + 1) : ℝ) =
      (n : ℝ) * ((n - 1).choose (k + 1) : ℝ) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ n - 1 by omega)
  have hsub : n - (k + 1) = (n - 1 - (k + 1)) + 1 := by omega
  have hn_succ : n = (n - 1) + 1 := by omega
  have hf1 : (n.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) * ((n - (k + 1)).factorial : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast h1
  have hf2 : ((n - 1).choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) *
      (((n - 1 - (k + 1)).factorial : ℝ)) = ((n - 1).factorial : ℝ) := by exact_mod_cast h2
  rw [hsub, Nat.factorial_succ (n - 1 - (k + 1)), Nat.cast_mul] at hf1
  conv_rhs at hf1 => rw [hn_succ, Nat.factorial_succ (n - 1), Nat.cast_mul, ← hf2]
  have hfac_ne : ((k + 1).factorial : ℝ) * ((n - 1 - (k + 1)).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply mul_right_cancel₀ hfac_ne
  have hn_cast : (((n - 1) + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_succ.symm
  have hsub_cast : (((n - 1 - (k + 1)) + 1 : ℕ) : ℝ) = ((n - (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast hsub.symm
  rw [hn_cast, hsub_cast] at hf1
  linarith

/-- Exact binomial sum identity: for `n ≤ k` and every `p : ℝ`,
`∑ j ∈ Finset.range (k + 1), binomialMass n j p = 1`. -/
theorem binomialCDF_eq_one_of_le {n k : ℕ} (hnk : n ≤ k) (p : ℝ) :
    (∑ j ∈ Finset.range (k + 1), binomialMass n j p) = 1 := by
  have htrunc :
      (∑ j ∈ Finset.range (k + 1), binomialMass n j p) =
        ∑ j ∈ Finset.range (n + 1), binomialMass n j p := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnk)) fun j _ hj_not => ?_
    have hgt : n < j := by simp at hj_not; omega
    unfold binomialMass
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [htrunc]
  have hpow := add_pow p (1 - p) n
  rw [add_sub_cancel, one_pow] at hpow
  rw [hpow]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binomialMass
  ring

/-- Exact telescoping derivative of the binomial CDF for `k < n`:
`d/dp [∑_{j=0}^k b_{n, j}(p)] = -n * b_{n - 1, k}(p)`. -/
theorem hasDerivAt_binomialCDF {n k : ℕ} (hk : k < n) (p : ℝ) :
    HasDerivAt (fun x : ℝ => ∑ j ∈ Finset.range (k + 1), binomialMass n j x)
      (-(n : ℝ) * binomialMass (n - 1) k p) p := by
  induction k with
  | zero =>
    have hfn :
        (fun x : ℝ => ∑ j ∈ Finset.range (0 + 1), binomialMass n j x) =
          fun x : ℝ => (1 - x) ^ n := by
      funext x
      simp [Finset.range_one, binomialMass]
    rw [hfn]
    have hd := (((hasDerivAt_id p).const_sub 1).pow n)
    refine hd.congr_deriv ?_
    unfold binomialMass
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero, id_eq]
    ring
  | succ k ih =>
    have hk_lt : k < n := by omega
    have hfn :
        (fun x : ℝ => ∑ j ∈ Finset.range (k + 1 + 1), binomialMass n j x) =
          fun x : ℝ => (∑ j ∈ Finset.range (k + 1), binomialMass n j x) +
            binomialMass n (k + 1) x := by
      funext x; exact Finset.sum_range_succ _ (k + 1)
    rw [hfn]
    have hd_term :
        HasDerivAt (fun x : ℝ => binomialMass n (k + 1) x)
          ((n : ℝ) * binomialMass (n - 1) k p -
            (n : ℝ) * binomialMass (n - 1) (k + 1) p) p := by
      unfold binomialMass
      have h1 : HasDerivAt (fun x : ℝ => (n.choose (k + 1) : ℝ) * x ^ (k + 1))
          ((n.choose (k + 1) : ℝ) * (((k + 1 : ℕ) : ℝ) * p ^ k)) p :=
        ((hasDerivAt_pow (k + 1) p).const_mul _).congr_deriv (by simp)
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (n - (k + 1)))
          (-((n - (k + 1) : ℕ) : ℝ) * (1 - p) ^ (n - (k + 1) - 1)) p :=
        (((hasDerivAt_id p).const_sub 1).pow (n - (k + 1))).congr_deriv
          (by simp only [id_eq]; ring)
      refine (h1.mul h2).congr_deriv ?_
      have habs1 := choose_Absorption_left hk_lt
      have habs2 := choose_Absorption_right hk
      have hsub1 : n - (k + 1) = n - 1 - k := by omega
      have hsub2 : n - 1 - k - 1 = n - 1 - (k + 1) := by omega
      rw [hsub1] at habs2 ⊢
      rw [hsub2]
      linear_combination
        (p ^ k * (1 - p) ^ (n - 1 - k)) * habs1 -
          (p ^ (k + 1) * (1 - p) ^ (n - 1 - (k + 1))) * habs2
    exact ((ih hk_lt).add hd_term).congr_deriv (by ring)

/-- Antitonicity of `p ↦ ∑_{j=0}^k binomialMass n j p` on `[0, 1]`. -/
theorem binomialCDF_antitoneOn (n k : ℕ) :
    AntitoneOn (fun p : ℝ => ∑ j ∈ Finset.range (k + 1), binomialMass n j p) (Icc 0 1) := by
  rcases le_or_gt n k with hnk | hkn
  · intro a _ b _ _
    simp [binomialCDF_eq_one_of_le hnk]
  · refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun x _ => (hasDerivAt_binomialCDF hkn x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_binomialCDF hkn x).hasDerivWithinAt) fun x hx => ?_
    have hxi : x ∈ Icc 0 1 := interior_subset hx
    have hbw := show 0 ≤ binomialMass (n-1) k x by have := hxi.1; have := sub_nonneg.mpr hxi.2; unfold binomialMass; positivity
    nlinarith

end Sharp
