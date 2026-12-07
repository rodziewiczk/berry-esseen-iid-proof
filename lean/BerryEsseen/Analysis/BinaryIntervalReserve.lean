module

public import BerryEsseen.Analysis.FourSummandQuadrature
public import BerryEsseen.Analysis.ScalarNormalizations

/-!
# Quantitative Binary Reserve on Whole Probability Intervals (`Subsubsection dc:binary`)

This module completes the formalization of **Appendix D, Subsubsection `dc:binary`**
(`A quantitative binary gap on the whole probability interval`, `main.tex` lines 4200–4260)
together with the lower-bound companion of **Lemma `j:cert:bernstein`(iii)**:

1. **Two-sided `$C^2$` chord bound (`Lemma j:cert:bernstein`(iii), `eq. dc:chord`):**
   `c2_ge_min_endpoints_sub` complements `c2_le_max_endpoints_add` (`FourSummandQuadrature`).
2. **Strict monotonicity of `1 / rhoB` on `(0, 1 / 2]` (`main.tex`, lines 4231–4232):**
   `rhoB_strictAntiOn_Ioc_half`, `inv_rhoB_strictMonoOn_Ioc_half`, and
   `rhoB_mem_Icc_of_mem_Icc` prove that `rhoB p` strictly decreases on `(0, 1 / 2]`, so
   `√n / rhoB p = √(n p (1 - p)) / (1 - 2 p (1 - p))` attains its maximum over `[l, h] ⊆ (0, 1 / 2]`
   at the right endpoint `h`.
3. **Exact finite-atom representation of `kolmogorovDistance (standardizedBernoulli p hp) n`:**
   `cdfError_standardizedBernoulli_le_of_atoms` and `kolmogorovDistance_standardizedBernoulli_le_of_atoms`
   prove across **all** real thresholds `x : ℝ` (retaining both closed-atom values and left-limit
   atom jumps, including `k = 0` and `k = n`) that the Kolmogorov distance is bounded by the
   finite maximum over `0 ≤ k ≤ n` of `F_B(k; p) - Φ(z_k(p))` and `Φ(z_k(p)) - F_B(k - 1; p)`.
4. **Clipped-mode binomial second-derivative ceiling and `$C^2$` chord discrepancy bounds
   (`main.tex`, eq. 4237–4253):**
   `abs_secondDeriv_sum_bernoulliSumMass_le_clipped`, `binary_closed_discrepancy_chord_le`, and
   `binary_strict_discrepancy_chord_le`.
5. **Whole-interval binary score caps and signed `g`-reserve rule (`main.tex`, lines 4227–4260):**
   `normalizedScore_standardizedBernoulli_le_on_Icc`, `normalizedScore_standardizedBernoulli_le_of_monotone_endpoints`,
   and `binary_reserve_g_le_rhoB_mul` (handling both nonnegative and negative conservative reserves).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. Lower-bound companion of Lemma `j:cert:bernstein`(iii) -/

/-- **Lemma `j:cert:bernstein`(iii), min-endpoint lower form (`main.tex`, line 911):**
if `a ≤ b` and `|f''| ≤ M` (`0 ≤ M`) on `[a, b]`, then for all `x ∈ [a, b]`,
`min (f a) (f b) - M * (b - a) ^ 2 / 8 ≤ f x`. -/
theorem c2_ge_min_endpoints_sub {f f₁ f₂ : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM0 : 0 ≤ M)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Icc a b, HasDerivAt f₁ (f₂ t) t)
    (hM : ∀ t ∈ Icc a b, |f₂ t| ≤ M)
    {x : ℝ} (hx : x ∈ Icc a b) :
    min (f a) (f b) - M * (b - a) ^ 2 / 8 ≤ f x := by
  have hneg := c2_le_max_endpoints_add (f := fun t => -f t) (f₁ := fun t => -f₁ t)
    (f₂ := fun t => -f₂ t) hab hM0
    (fun t ht => (hf t ht).neg) (fun t ht => (hf₁ t ht).neg)
    (fun t ht => by rw [abs_neg]; exact hM t ht) hx
  have hmax : max (-f a) (-f b) = -min (f a) (f b) := max_neg_neg (f a) (f b)
  linarith

/-! ## 2. Strict monotonicity of `rhoB` and `1 / rhoB` on `(0, 1 / 2]` -/

/-- `rhoB p = (1 - 2 p (1 - p)) / √(p (1 - p))` is strictly decreasing on `(0, 1 / 2]`
(`main.tex`, lines 4231–4232). -/
theorem rhoB_strictAntiOn_Ioc_half :
    StrictAntiOn rhoB (Ioc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
  have hy_ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_lt (by norm_num)⟩
  set vx : ℝ := x * (1 - x)
  set vy : ℝ := y * (1 - y)
  have hvx_pos : 0 < vx := mul_one_sub_pos_of_mem_Ioo hx_ioo
  have hvy_pos : 0 < vy := mul_one_sub_pos_of_mem_Ioo hy_ioo
  have hv_lt : vx < vy := by
    have hdiff : vy - vx = (y - x) * (1 - x - y) := by dsimp [vx, vy]; ring
    have h1xy : 0 < 1 - x - y := by linarith [hx.2, hy.2, hxy]
    have hyx : 0 < y - x := sub_pos.mpr hxy
    nlinarith
  have hvy_le : vy ≤ 1 / 4 := by dsimp [vy]; nlinarith [sq_nonneg (y - 1 / 2)]
  have hrx_pos : 0 < rhoB x := rhoB_pos_of_mem_Ioo hx_ioo
  have hry_pos : 0 < rhoB y := rhoB_pos_of_mem_Ioo hy_ioo
  have hsq_x : rhoB x ^ 2 = (1 - 2 * vx) ^ 2 / vx := by
    unfold rhoB
    rw [div_pow, Real.sq_sqrt hvx_pos.le]
    dsimp [vx]; ring
  have hsq_y : rhoB y ^ 2 = (1 - 2 * vy) ^ 2 / vy := by
    unfold rhoB
    rw [div_pow, Real.sq_sqrt hvy_pos.le]
    dsimp [vy]; ring
  have hsq_lt : rhoB y ^ 2 < rhoB x ^ 2 := by
    rw [hsq_y, hsq_x, div_lt_div_iff₀ hvy_pos hvx_pos]
    have hident :
        (1 - 2 * vx) ^ 2 * vy - (1 - 2 * vy) ^ 2 * vx =
          (vy - vx) * (1 - 4 * vx * vy) := by ring
    have hprod_lt : 4 * vx * vy < 1 := by
      have hvx_lt : vx < 1 / 4 := hv_lt.trans_le hvy_le
      nlinarith
    nlinarith
  nlinarith

/-- `1 / rhoB p = √(p (1 - p)) / (1 - 2 p (1 - p))` is strictly increasing on `(0, 1 / 2]`
(`main.tex`, lines 4231–4232). -/
theorem inv_rhoB_strictMonoOn_Ioc_half :
    StrictMonoOn (fun p : ℝ => 1 / rhoB p) (Ioc (0 : ℝ) (1 / 2)) := by
  intro x hx y hy hxy
  have hx_ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans_lt (by norm_num)⟩
  have hy_ioo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy.1, hy.2.trans_lt (by norm_num)⟩
  exact one_div_lt_one_div_of_lt (rhoB_pos_of_mem_Ioo hy_ioo)
    (rhoB_strictAntiOn_Ioc_half hx hy hxy)

/-- Endpoint enclosure `rhoB h ≤ rhoB p ≤ rhoB l` and `1 / rhoB p ≤ 1 / rhoB h` on
`[l, h] ⊆ (0, 1 / 2]`. -/
theorem rhoB_mem_Icc_of_mem_Icc {l h p : ℝ}
    (hl : 0 < l) (hh : h ≤ 1 / 2) (hp : p ∈ Icc l h) :
    rhoB h ≤ rhoB p ∧ rhoB p ≤ rhoB l ∧ 1 / rhoB p ≤ 1 / rhoB h := by
  have hl_ioc : l ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hl, (hp.1.trans hp.2).trans hh⟩
  have hp_ioc : p ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hl.trans_le hp.1, hp.2.trans hh⟩
  have hh_ioc : h ∈ Ioc (0 : ℝ) (1 / 2) := ⟨(hl.trans_le hp.1).trans_le hp.2, hh⟩
  exact ⟨rhoB_strictAntiOn_Ioc_half.antitoneOn hp_ioc hh_ioc hp.2,
    rhoB_strictAntiOn_Ioc_half.antitoneOn hl_ioc hp_ioc hp.1,
    inv_rhoB_strictMonoOn_Ioc_half.monotoneOn hp_ioc hh_ioc hp.2⟩

/-! ## 3. Exact finite-atom control of `kolmogorovDistance (standardizedBernoulli p hp) n` -/

/-- Closed-CDF constancy between consecutive standardized Bernoulli sum atoms:
for `bernoulliSumAtom p n k ≤ x < bernoulliSumAtom p n (k + 1)` (`k < n`),
`closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x = ∑_{j ≤ k} bernoulliSumMass p n j`. -/
theorem closedCDF_standardizedBernoulli_of_mem_Ico
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Ico (bernoulliSumAtom p n k) (bernoulliSumAtom p n (k + 1))) :
    closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x =
      ∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j := by
  classical
  have hn : 0 < n := by omega
  rw [closedCDF, normalizedSumLaw_standardizedBernoulli p hp n hn, Mixture.real_finset_sum]
  simp only [measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Set.indicator_apply,
    Pi.one_apply, Set.mem_Iic, bernoulliSumMass_eq_weight p hp]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hfilt :
      (Finset.range (n + 1)).filter (fun j => bernoulliSumAtom p n j ≤ x) =
        Finset.range (k + 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hjx⟩
      by_contra hnot
      have hkj : k + 1 ≤ j := by omega
      have hatom_le : bernoulliSumAtom p n (k + 1) ≤ bernoulliSumAtom p n j :=
        (bernoulliSumAtom_le_iff p hp n hn (k + 1) j).mpr hkj
      linarith [hx.2]
    · intro hjk
      refine ⟨by omega, ?_⟩
      have hatom_le : bernoulliSumAtom p n j ≤ bernoulliSumAtom p n k :=
        (bernoulliSumAtom_le_iff p hp n hn j k).mpr (by omega)
      exact hatom_le.trans hx.1
  rw [hfilt]

/-- Below the lowest atom `bernoulliSumAtom p n 0`, the closed CDF is zero. -/
theorem closedCDF_standardizedBernoulli_of_lt_first
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : x < bernoulliSumAtom p n 0) :
    closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x = 0 := by
  classical
  rw [closedCDF, normalizedSumLaw_standardizedBernoulli p hp n hn, Mixture.real_finset_sum]
  apply Finset.sum_eq_zero
  intro j _
  simp only [measureReal_nnreal_smul_apply, Measure.dirac_real_apply, Set.indicator_apply,
    Pi.one_apply, Set.mem_Iic]
  have h0j : bernoulliSumAtom p n 0 ≤ bernoulliSumAtom p n j :=
    (bernoulliSumAtom_le_iff p hp n hn 0 j).mpr (Nat.zero_le j)
  have hnot : ¬ bernoulliSumAtom p n j ≤ x := not_le.mpr (hx.trans_le h0j)
  simp [hnot]

/-- At or above the top atom `bernoulliSumAtom p n n`, the closed CDF is one. -/
theorem closedCDF_standardizedBernoulli_of_ge_last
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {x : ℝ}
    (hx : bernoulliSumAtom p n n ≤ x) :
    closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x = 1 := by
  have hle : closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x ≤ 1 := by
    rw [closedCDF]
    exact measureReal_le_one
  have hge : 1 ≤ closedCDF (normalizedSumLaw (standardizedBernoulli p hp) n) x := by
    rw [← closedCDF_standardizedBernoulli_sum_last p hp n hn]
    exact measureReal_mono (Set.Iic_subset_Iic.mpr hx)
  exact le_antisymm hle hge

/-- On `[bernoulliSumAtom p n k, bernoulliSumAtom p n (k + 1))` (`k < n`), the positive signed
CDF score `positiveCdfScore` is maximized at the left endpoint `bernoulliSumAtom p n k`. -/
theorem positiveCdfScore_standardizedBernoulli_le_left_atom
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {n k : ℕ} (hk : k < n) {x : ℝ}
    (hx : x ∈ Ico (bernoulliSumAtom p n k) (bernoulliSumAtom p n (k + 1))) :
    Mixture.positiveCdfScore (standardizedBernoulli p hp) n x ≤
      Mixture.positiveCdfScore (standardizedBernoulli p hp) n (bernoulliSumAtom p n k) := by
  have hn : 0 < n := by omega
  have hP : StandardizedLaw (standardizedBernoulli p hp) :=
    standardizedBernoulli_standardized p hp
  unfold Mixture.positiveCdfScore
  apply mul_le_mul_of_nonneg_left _
    (div_nonneg (Real.sqrt_nonneg _) hP.thirdAbsoluteMoment_pos.le)
  rw [closedCDF_standardizedBernoulli_of_mem_Ico hp hk hx,
    closedCDF_standardizedBernoulli_sum p hp n hn k hk.le]
  exact sub_le_sub_left (gaussianCDF_mono hx.1) _

private theorem exists_atom_interval_of_mem_Ico
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {n : ℕ} :
    ∀ m : ℕ, m ≤ n → ∀ x : ℝ,
      bernoulliSumAtom p n 0 ≤ x → x < bernoulliSumAtom p n m →
        ∃ k < m, x ∈ Ico (bernoulliSumAtom p n k) (bernoulliSumAtom p n (k + 1))
  | 0, _, _, h0, hlt => absurd (h0.trans_lt hlt) (lt_irrefl _)
  | m + 1, hmn, x, h0, hlt => by
    rcases lt_or_ge x (bernoulliSumAtom p n m) with hxm | hxm
    · obtain ⟨k, hkm, hxk⟩ := exists_atom_interval_of_mem_Ico hp m (by omega) x h0 hxm
      exact ⟨k, by omega, hxk⟩
    · exact ⟨m, Nat.lt_succ_self m, ⟨hxm, hlt⟩⟩

/-- **Pointwise all-threshold Bernoulli CDF error bound (`main.tex`, lines 4224–4233):**
if `U ≥ 0` bounds `F_B(k; p) - Φ(z_k(p)) ≤ U` for all `0 ≤ k ≤ n` and
`Φ(z_k(p)) - F_B(k - 1; p) ≤ U` for all `0 ≤ k ≤ n` (with `F_B(-1; p) = 0`, i.e. `∑_{j < k}`),
then `cdfError (standardizedBernoulli p hp) n x ≤ U` for **every** `x : ℝ`. -/
theorem cdfError_standardizedBernoulli_le_of_atoms
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {U : ℝ}
    (hclosed : ∀ k ≤ n,
      (∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) -
        gaussianCDF (bernoulliSumAtom p n k) ≤ U)
    (hstrict : ∀ k ≤ n,
      gaussianCDF (bernoulliSumAtom p n k) -
        (∑ j ∈ Finset.range k, bernoulliSumMass p n j) ≤ U)
    (x : ℝ) :
    cdfError (standardizedBernoulli p hp) n x ≤ U := by
  unfold cdfError
  rw [abs_sub_le_iff]
  rcases lt_or_ge x (bernoulliSumAtom p n 0) with hx_lt | hx_ge0
  · rw [closedCDF_standardizedBernoulli_of_lt_first hp hn hx_lt]
    constructor
    · have h0 := hstrict 0 (Nat.zero_le n)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
      linarith [gaussianCDF_nonneg x, gaussianCDF_nonneg (bernoulliSumAtom p n 0)]
    · have h0 := hstrict 0 (Nat.zero_le n)
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
      linarith [gaussianCDF_mono hx_lt.le]
  · rcases lt_or_ge x (bernoulliSumAtom p n n) with hx_lt_n | hx_ge_n
    · obtain ⟨k, hkn, hxk⟩ := exists_atom_interval_of_mem_Ico hp n le_rfl x hx_ge0 hx_lt_n
      rw [closedCDF_standardizedBernoulli_of_mem_Ico hp hkn hxk]
      constructor
      · exact (sub_le_sub_left (gaussianCDF_mono hxk.1) _).trans (hclosed k hkn.le)
      · have hle_next := gaussianCDF_mono hxk.2.le
        exact (sub_le_sub_right hle_next _).trans (hstrict (k + 1) (by omega))
    · rw [closedCDF_standardizedBernoulli_of_ge_last hp hn hx_ge_n]
      have hn_cl := hclosed n le_rfl
      rw [sum_bernoulliSumMass] at hn_cl
      have hΦ_le_one : gaussianCDF x ≤ 1 := by
        unfold gaussianCDF closedCDF
        exact measureReal_le_one
      constructor
      · exact (sub_le_sub_left (gaussianCDF_mono hx_ge_n) 1).trans hn_cl
      · have hU_nn : 0 ≤ U := by
          have h0 := hstrict 0 (Nat.zero_le n)
          simp only [Finset.range_zero, Finset.sum_empty, sub_zero] at h0
          exact (gaussianCDF_nonneg _).trans h0
        linarith

/-- **Uniform Kolmogorov-distance bound on `standardizedBernoulli p` from finite atom bounds:**
`kolmogorovDistance (standardizedBernoulli p hp) n ≤ U` whenever `U` bounds both closed and
left-limit discrepancies at all atoms `0 ≤ k ≤ n`. -/
theorem kolmogorovDistance_standardizedBernoulli_le_of_atoms
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) {n : ℕ} (hn : 0 < n) {U : ℝ}
    (hclosed : ∀ k ≤ n,
      (∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) -
        gaussianCDF (bernoulliSumAtom p n k) ≤ U)
    (hstrict : ∀ k ≤ n,
      gaussianCDF (bernoulliSumAtom p n k) -
        (∑ j ∈ Finset.range k, bernoulliSumMass p n j) ≤ U) :
    kolmogorovDistance (standardizedBernoulli p hp) n ≤ U := by
  unfold kolmogorovDistance
  apply csSup_le (Set.range_nonempty (cdfError (standardizedBernoulli p hp) n))
  rintro _ ⟨x, rfl⟩
  exact cdfError_standardizedBernoulli_le_of_atoms hp hn hclosed hstrict x

/-! ## 4. Clipped-mode binomial `$C^2$` ceiling and `$C^2$` chord discrepancy bounds -/

/-- **Clipped-mode upper bound on `|(F_B(j; p))''|` across `[l, h] ⊆ (0, 1)`
(`main.tex`, eq. 4242–4245):**
`|(F_B(j; p))''| ≤ n * bernoulliSumMass m_clip (n - 1) j * max |(n - 1) l - j| |(n - 1) h - j| / v_lo`
where `m_clip = min h (max l (j / (n - 1)))` (`1 < n`, `j < n`, `0 < v_lo ≤ p (1 - p)`). -/
theorem abs_secondDeriv_sum_bernoulliSumMass_le_clipped
    {n j : ℕ} (hn1 : 1 < n) (hj : j < n)
    {l h v_lo p : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hh : h < 1)
    (hv_lo_pos : 0 < v_lo) (hv_lo : ∀ x ∈ Icc l h, v_lo ≤ x * (1 - x))
    (hp : p ∈ Icc l h) :
    let m_clip := min h (max l ((j : ℝ) / ((n - 1 : ℕ) : ℝ)))
    let L_lin := max |((n - 1 : ℕ) : ℝ) * l - (j : ℝ)| |((n - 1 : ℕ) : ℝ) * h - (j : ℝ)|
    |(n : ℝ) * ((n - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) *
        (((n - 1 : ℕ) : ℝ) * p - (j : ℝ)) / (p * (1 - p))| ≤
      (n : ℝ) * bernoulliSumMass m_clip (n - 1) j * L_lin / v_lo := by
  dsimp only
  set m_clip := min h (max l ((j : ℝ) / ((n - 1 : ℕ) : ℝ)))
  set L_lin := max |((n - 1 : ℕ) : ℝ) * l - (j : ℝ)| |((n - 1 : ℕ) : ℝ) * h - (j : ℝ)|
  have hn1_pos : 0 < n - 1 := by omega
  have hjn1 : j ≤ n - 1 := by omega
  have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans_le hp.1, hp.2.trans_lt hh⟩
  have hvp_ge : v_lo ≤ p * (1 - p) := hv_lo p hp
  have hvp_pos : 0 < p * (1 - p) := hv_lo_pos.trans_le hvp_ge
  have hmass_le : bernoulliSumMass p (n - 1) j ≤ bernoulliSumMass m_clip (n - 1) j :=
    (bernoulliSumMass_enclosure_on_Icc hn1_pos hjn1 hl.le hlh hh.le hp).2
  have hmass_nn : 0 ≤ bernoulliSumMass p (n - 1) j := by
    unfold bernoulliSumMass
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp_ioo.1.le _))
      (pow_nonneg (sub_nonneg.mpr hp_ioo.2.le) _)
  have hlin_le : |((n - 1 : ℕ) : ℝ) * p - (j : ℝ)| ≤ L_lin := by
    have hn1R_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hlo : ((n - 1 : ℕ) : ℝ) * l - (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * p - (j : ℝ) := by
      nlinarith [hp.1]
    have hhi : ((n - 1 : ℕ) : ℝ) * p - (j : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * h - (j : ℝ) := by
      nlinarith [hp.2]
    rw [abs_le]
    have h1 := le_abs_self (((n - 1 : ℕ) : ℝ) * h - (j : ℝ))
    have h2 := neg_le_abs (((n - 1 : ℕ) : ℝ) * l - (j : ℝ))
    have hm1 := le_max_left |((n - 1 : ℕ) : ℝ) * l - (j : ℝ)| |((n - 1 : ℕ) : ℝ) * h - (j : ℝ)|
    have hm2 := le_max_right |((n - 1 : ℕ) : ℝ) * l - (j : ℝ)| |((n - 1 : ℕ) : ℝ) * h - (j : ℝ)|
    dsimp [L_lin]
    constructor <;> linarith
  have hrew :
      (n : ℝ) * ((n - 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n - 1 - j) *
          (((n - 1 : ℕ) : ℝ) * p - (j : ℝ)) / (p * (1 - p)) =
        (n : ℝ) * bernoulliSumMass p (n - 1) j * (((n - 1 : ℕ) : ℝ) * p - (j : ℝ)) /
          (p * (1 - p)) := by
    unfold bernoulliSumMass; ring
  rw [hrew, abs_div, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg n),
    abs_of_nonneg hmass_nn, abs_of_pos hvp_pos]
  calc
    (n : ℝ) * bernoulliSumMass p (n - 1) j * |((n - 1 : ℕ) : ℝ) * p - (j : ℝ)| / (p * (1 - p))
      ≤ (n : ℝ) * bernoulliSumMass m_clip (n - 1) j * L_lin / (p * (1 - p)) := by
          apply div_le_div_of_nonneg_right _ hvp_pos.le
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmass_le (Nat.cast_nonneg n))
            hlin_le (abs_nonneg _)
            (mul_nonneg (Nat.cast_nonneg n) (hmass_nn.trans hmass_le))
    _ ≤ (n : ℝ) * bernoulliSumMass m_clip (n - 1) j * L_lin / v_lo :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (hmass_nn.trans hmass_le))
              ((abs_nonneg _).trans hlin_le))
            hv_lo_pos hvp_ge

/-- **`$C^2$` chord upper bound for `F_B(k; p) - Φ(z_k(p))` on `[l, h] ⊆ (0, 1)`
(`main.tex`, eq. dc:chord, lines 4237–4253):**
if `M_B ≥ 0` bounds `|(F_B(k; x))''|` and `M_Φ ≥ 0` bounds `|(Φ ∘ z_k)''(x)|` across `[l, h]`,
then `F_B(k; p) - Φ(z_k(p)) ≤ max (endpt l) (endpt h) + (M_B + M_Φ) * (h - l)^2 / 8`. -/
theorem binary_closed_discrepancy_chord_le
    {n k : ℕ} (hn : 0 < n) (hk : k < n)
    {l h M_B M_Φ p : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hh : h < 1)
    (hMB0 : 0 ≤ M_B) (hMΦ0 : 0 ≤ M_Φ)
    (hMB : ∀ x ∈ Icc l h,
      |(n : ℝ) * ((n - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k) *
          (((n - 1 : ℕ) : ℝ) * x - (k : ℝ)) / (x * (1 - x))| ≤ M_B)
    (hMΦ : ∀ x ∈ Icc l h,
      |gaussianPDFReal 0 1 (bernoulliSumAtom x n k) *
        ((-((n : ℝ) - 2 * (k : ℝ)) /
            (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x)))) +
          3 * ((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) * (1 - 2 * x) /
            (4 * Real.sqrt (n : ℝ) * ((x * (1 - x)) ^ 2 * Real.sqrt (x * (1 - x))))) -
          bernoulliSumAtom x n k *
            (-((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) /
              (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x))))) ^ 2)| ≤ M_Φ)
    (hp : p ∈ Icc l h) :
    (∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) -
        gaussianCDF (bernoulliSumAtom p n k) ≤
      max ((∑ j ∈ Finset.range (k + 1), bernoulliSumMass l n j) -
            gaussianCDF (bernoulliSumAtom l n k))
          ((∑ j ∈ Finset.range (k + 1), bernoulliSumMass h n j) -
            gaussianCDF (bernoulliSumAtom h n k)) +
        (M_B + M_Φ) * (h - l) ^ 2 / 8 := by
  let FB : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (k + 1), bernoulliSumMass x n j
  let FB1 : ℝ → ℝ := fun x => -((n : ℝ) * ((n - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k))
  let FB2 : ℝ → ℝ := fun x =>
    (n : ℝ) * ((n - 1).choose k : ℝ) * x ^ k * (1 - x) ^ (n - 1 - k) *
      (((n - 1 : ℕ) : ℝ) * x - (k : ℝ)) / (x * (1 - x))
  let z : ℝ → ℝ := fun x => bernoulliSumAtom x n k
  let z₁ : ℝ → ℝ := fun x =>
    -((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) /
      (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x))))
  let z₂ : ℝ → ℝ := fun x =>
    -((n : ℝ) - 2 * (k : ℝ)) /
        (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x)))) +
      3 * ((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) * (1 - 2 * x) /
        (4 * Real.sqrt (n : ℝ) * ((x * (1 - x)) ^ 2 * Real.sqrt (x * (1 - x))))
  let G : ℝ → ℝ := fun x => gaussianCDF (z x)
  let G1 : ℝ → ℝ := fun x => gaussianPDFReal 0 1 (z x) * z₁ x
  let G2 : ℝ → ℝ := fun x => gaussianPDFReal 0 1 (z x) * (z₂ x - z x * (z₁ x) ^ 2)
  have hsub : Icc l h ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hh⟩
  exact c2_le_max_endpoints_add (f := fun x => FB x - G x)
    (f₁ := fun x => FB1 x - G1 x) (f₂ := fun x => FB2 x - G2 x)
    hlh (add_nonneg hMB0 hMΦ0)
    (fun x hx => (hasDerivAt_sum_bernoulliSumMass hk x).sub
      (abs_secondDeriv_gaussianCDF_comp_bernoulliSumAtom_le hn k (hsub hx) le_rfl).1)
    (fun x hx => (hasDerivAt_second_sum_bernoulliSumMass hk (hsub hx)).sub
      (abs_secondDeriv_gaussianCDF_comp_bernoulliSumAtom_le hn k (hsub hx) le_rfl).2.1)
    (fun x hx => (abs_sub _ _).trans (add_le_add (hMB x hx) (hMΦ x hx))) hp

/-- **`$C^2$` chord upper bound for the reflected jump `Φ(z_k(p)) - F_B(k - 1; p)` (`0 < k ≤ n`)
on `[l, h] ⊆ (0, 1)` (`main.tex`, eq. dc:chord, lines 4237–4253):** -/
theorem binary_strict_discrepancy_chord_le
    {n k : ℕ} (hn : 0 < n) (hk0 : 0 < k) (hk : k ≤ n)
    {l h M_B M_Φ p : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hh : h < 1)
    (hMB0 : 0 ≤ M_B) (hMΦ0 : 0 ≤ M_Φ)
    (hMB : ∀ x ∈ Icc l h,
      |(n : ℝ) * ((n - 1).choose (k - 1) : ℝ) * x ^ (k - 1) * (1 - x) ^ (n - 1 - (k - 1)) *
          (((n - 1 : ℕ) : ℝ) * x - ((k - 1 : ℕ) : ℝ)) / (x * (1 - x))| ≤ M_B)
    (hMΦ : ∀ x ∈ Icc l h,
      |gaussianPDFReal 0 1 (bernoulliSumAtom x n k) *
        ((-((n : ℝ) - 2 * (k : ℝ)) /
            (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x)))) +
          3 * ((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) * (1 - 2 * x) /
            (4 * Real.sqrt (n : ℝ) * ((x * (1 - x)) ^ 2 * Real.sqrt (x * (1 - x))))) -
          bernoulliSumAtom x n k *
            (-((k : ℝ) + ((n : ℝ) - 2 * (k : ℝ)) * x) /
              (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x))))) ^ 2)| ≤ M_Φ)
    (hp : p ∈ Icc l h) :
    gaussianCDF (bernoulliSumAtom p n k) -
        (∑ j ∈ Finset.range k, bernoulliSumMass p n j) ≤
      max (gaussianCDF (bernoulliSumAtom l n k) -
            (∑ j ∈ Finset.range k, bernoulliSumMass l n j))
          (gaussianCDF (bernoulliSumAtom h n k) -
            (∑ j ∈ Finset.range k, bernoulliSumMass h n j)) +
        (M_Φ + M_B) * (h - l) ^ 2 / 8 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0.ne'
  dsimp only [Nat.add_one_sub_one] at hMB
  have hmn : m < n := by omega
  let FB : ℝ → ℝ := fun x => ∑ j ∈ Finset.range (m + 1), bernoulliSumMass x n j
  let FB1 : ℝ → ℝ := fun x => -((n : ℝ) * ((n - 1).choose m : ℝ) * x ^ m * (1 - x) ^ (n - 1 - m))
  let FB2 : ℝ → ℝ := fun x =>
    (n : ℝ) * ((n - 1).choose m : ℝ) * x ^ m * (1 - x) ^ (n - 1 - m) *
      (((n - 1 : ℕ) : ℝ) * x - (m : ℝ)) / (x * (1 - x))
  let z : ℝ → ℝ := fun x => bernoulliSumAtom x n (m + 1)
  let z₁ : ℝ → ℝ := fun x =>
    -(((m + 1 : ℕ) : ℝ) + ((n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) * x) /
      (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x))))
  let z₂ : ℝ → ℝ := fun x =>
    -((n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) /
        (2 * Real.sqrt (n : ℝ) * ((x * (1 - x)) * Real.sqrt (x * (1 - x)))) +
      3 * (((m + 1 : ℕ) : ℝ) + ((n : ℝ) - 2 * ((m + 1 : ℕ) : ℝ)) * x) * (1 - 2 * x) /
        (4 * Real.sqrt (n : ℝ) * ((x * (1 - x)) ^ 2 * Real.sqrt (x * (1 - x))))
  let G : ℝ → ℝ := fun x => gaussianCDF (z x)
  let G1 : ℝ → ℝ := fun x => gaussianPDFReal 0 1 (z x) * z₁ x
  let G2 : ℝ → ℝ := fun x => gaussianPDFReal 0 1 (z x) * (z₂ x - z x * (z₁ x) ^ 2)
  have hsub : Icc l h ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hh⟩
  exact c2_le_max_endpoints_add (f := fun x => G x - FB x)
    (f₁ := fun x => G1 x - FB1 x) (f₂ := fun x => G2 x - FB2 x)
    hlh (add_nonneg hMΦ0 hMB0)
    (fun x hx => (abs_secondDeriv_gaussianCDF_comp_bernoulliSumAtom_le hn (m + 1)
      (hsub hx) le_rfl).1.sub (hasDerivAt_sum_bernoulliSumMass hmn x))
    (fun x hx => (abs_secondDeriv_gaussianCDF_comp_bernoulliSumAtom_le hn (m + 1)
      (hsub hx) le_rfl).2.1.sub (hasDerivAt_second_sum_bernoulliSumMass hmn (hsub hx)))
    (fun x hx => (abs_sub _ _).trans (add_le_add (hMΦ x hx) (hMB x hx))) hp

/-! ## 5. Whole-interval `normalizedScore` caps and signed `g`-reserve rule -/

/-- **Whole-interval `normalizedScore (standardizedBernoulli p hp) n` cap on `[l, h] ⊆ (0, 1 / 2]`
(`main.tex`, lines 4231–4233):**
multiplying a uniform discrepancy upper bound `U` across `0 ≤ k ≤ n` by the increasing factor
`√n / rhoB p` at `h` bounds `normalizedScore (standardizedBernoulli p hp) n` on all of `[l, h]`. -/
theorem normalizedScore_standardizedBernoulli_le_on_Icc
    {n : ℕ} (hn : 0 < n) {l h U : ℝ} (hl : 0 < l) (hh : h ≤ 1 / 2)
    (hclosed : ∀ p ∈ Icc l h, ∀ k ≤ n,
      (∑ j ∈ Finset.range (k + 1), bernoulliSumMass p n j) -
        gaussianCDF (bernoulliSumAtom p n k) ≤ U)
    (hstrict : ∀ p ∈ Icc l h, ∀ k ≤ n,
      gaussianCDF (bernoulliSumAtom p n k) -
        (∑ j ∈ Finset.range k, bernoulliSumMass p n j) ≤ U)
    {p : ℝ} (hp_mem : p ∈ Icc l h) (hp : p ∈ Ioo (0 : ℝ) 1) :
    normalizedScore (standardizedBernoulli p hp) n ≤
      (Real.sqrt (n : ℝ) / rhoB h) * U := by
  have hkol := kolmogorovDistance_standardizedBernoulli_le_of_atoms hp hn
    (hclosed p hp_mem) (hstrict p hp_mem)
  have hU_nn : 0 ≤ U :=
    (kolmogorovDistance_nonneg (standardizedBernoulli p hp) n).trans hkol
  have hrho_eq : thirdAbsoluteMoment (standardizedBernoulli p hp) = rhoB p :=
    thirdAbsoluteMoment_standardizedBernoulli p hp
  have hh_ioo : h ∈ Ioo (0 : ℝ) 1 := ⟨(hl.trans_le hp_mem.1).trans_le hp_mem.2, hh.trans_lt (by norm_num)⟩
  have hrho_h_pos : 0 < rhoB h := rhoB_pos_of_mem_Ioo hh_ioo
  have hrho_ge : rhoB h ≤ rhoB p := (rhoB_mem_Icc_of_mem_Icc hl hh hp_mem).1
  rw [normalizedScore, hrho_eq, ← div_mul_eq_mul_div]
  calc
    (Real.sqrt (n : ℝ) / rhoB p) * kolmogorovDistance (standardizedBernoulli p hp) n
      ≤ (Real.sqrt (n : ℝ) / rhoB p) * U :=
          mul_le_mul_of_nonneg_left hkol (div_nonneg (Real.sqrt_nonneg _) (rhoB_pos_of_mem_Ioo hp).le)
    _ ≤ (Real.sqrt (n : ℝ) / rhoB h) * U :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hrho_h_pos hrho_ge) hU_nn

/-- **Monotone endpoint whole-interval `normalizedScore` cap (`main.tex`, eq. 4227–4233):**
bounds `normalizedScore (standardizedBernoulli p hp) n` across the entire interval `p ∈ [l, h] ⊆ (0, 1 / 2]`
solely from rational/endpoint evaluations at `l` and `h` (with zero derivative evaluations). -/
theorem normalizedScore_standardizedBernoulli_le_of_monotone_endpoints
    {n : ℕ} (hn : 0 < n) {l h U : ℝ} (hl : 0 < l) (hlh : l ≤ h) (hh : h ≤ 1 / 2)
    (hclosed_end : ∀ k ≤ n,
      (∑ j ∈ Finset.range (k + 1), bernoulliSumMass l n j) -
        gaussianCDF (bernoulliSumAtom h n k) ≤ U)
    (hstrict_zero : gaussianCDF (bernoulliSumAtom l n 0) ≤ U)
    (hstrict_pos : ∀ k, 0 < k → k ≤ n →
      gaussianCDF (bernoulliSumAtom l n k) -
        (∑ j ∈ Finset.range k, bernoulliSumMass h n j) ≤ U)
    {p : ℝ} (hp_mem : p ∈ Icc l h) (hp : p ∈ Ioo (0 : ℝ) 1) :
    normalizedScore (standardizedBernoulli p hp) n ≤
      (Real.sqrt (n : ℝ) / rhoB h) * U := by
  refine normalizedScore_standardizedBernoulli_le_on_Icc hn hl hh ?_ ?_ hp_mem hp
  · intro q hq k hk
    exact (binary_discrepancy_endpoint_enclosures hn k hl hlh hh hq).1.trans (hclosed_end k hk)
  · intro q hq k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp only [Finset.range_zero, Finset.sum_empty, sub_zero]
      have hl_ioc : l ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hl, hlh.trans hh⟩
      have hq_ioc : q ∈ Ioc (0 : ℝ) (1 / 2) := ⟨hl.trans_le hq.1, hq.2.trans hh⟩
      have hz := (bernoulliSumAtom_strictAntiOn hn 0).antitoneOn hl_ioc hq_ioc hq.1
      exact (gaussianCDF_mono hz).trans hstrict_zero
    · exact ((binary_discrepancy_endpoint_enclosures hn k hl hlh hh hq).2 hk_pos).trans
        (hstrict_pos k hk_pos hk)

/-- **Signed `g`-reserve multiplication rule (`main.tex`, lines 4255–4260, `eq. dc:enclosures`):**
if `esseenConstant - C_B ≥ ε` on `p ∈ [l, h] ⊆ (0, 1 / 2]`, then `T - C_B ≥ ε + (T - esseenConstant)`,
so multiplying by `rhoB_lo ≤ rhoB h` when `0 ≤ ε + (T - esseenConstant)` or by `rhoB_hi ≥ rhoB l`
when `ε + (T - esseenConstant) ≤ 0` yields `g ≤ rhoB p * (T - C_B)` in both sign branches. -/
theorem binary_reserve_g_le_rhoB_mul
    {l h p C_B T ε rhoB_lo rhoB_hi g : ℝ}
    (hl : 0 < l) (hh : h ≤ 1 / 2) (hp : p ∈ Icc l h)
    (hgap : ε ≤ esseenConstant - C_B)
    (hrho_lo : rhoB_lo ≤ rhoB h)
    (hrho_hi : rhoB l ≤ rhoB_hi)
    (hg : (0 ≤ ε + (T - esseenConstant) ∧ g ≤ rhoB_lo * (ε + (T - esseenConstant))) ∨
          (ε + (T - esseenConstant) ≤ 0 ∧ g ≤ rhoB_hi * (ε + (T - esseenConstant)))) :
    g ≤ rhoB p * (T - C_B) := by
  have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hl.trans_le hp.1, (hp.2.trans hh).trans_lt (by norm_num)⟩
  have hrho_pos : 0 < rhoB p := rhoB_pos_of_mem_Ioo hp_ioo
  obtain ⟨hrho_ge_h, hrho_le_l, _⟩ := rhoB_mem_Icc_of_mem_Icc hl hh hp
  have hshift : ε + (T - esseenConstant) ≤ T - C_B := by linarith
  rcases hg with ⟨hnn, hg_lo⟩ | ⟨hnp, hg_hi⟩
  · calc
      g ≤ rhoB_lo * (ε + (T - esseenConstant)) := hg_lo
      _ ≤ rhoB p * (ε + (T - esseenConstant)) :=
          mul_le_mul_of_nonneg_right (hrho_lo.trans hrho_ge_h) hnn
      _ ≤ rhoB p * (T - C_B) := mul_le_mul_of_nonneg_left hshift hrho_pos.le
  · calc
      g ≤ rhoB_hi * (ε + (T - esseenConstant)) := hg_hi
      _ ≤ rhoB p * (ε + (T - esseenConstant)) :=
          mul_le_mul_of_nonpos_right (hrho_le_l.trans hrho_hi) hnp
      _ ≤ rhoB p * (T - C_B) := mul_le_mul_of_nonneg_left hshift hrho_pos.le

end BerryEsseen
