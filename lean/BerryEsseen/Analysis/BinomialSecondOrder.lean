module

public import BerryEsseen.Analysis.BinaryIntervalReserve
public import BerryEsseen.Analysis.StationaryBetaEnvelope
public import BerryEsseen.Probability.BernoulliSharpness
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Second-Order Central Binomial Asymptotics and Large-`n` Strict Reserve (`Proposition j:external:binomial`)

This module proves from first principles the quantitative second-order incomplete-Beta /
Laplace expansion of the central binomial CDF across `[1 / 5, 4 / 5]` and establishes
strict sub-optimality below `esseenConstant` for all `n ≥ 1,000,000`. The
expansion estimates hold from `n = 85,000`. The modules
`CriticalStationaryBinomial` and `OffCriticalStationaryBinomial` use them
to prove strict estimates from this lower cutoff.

1. **Robbins' two-sided Stirling remainder (`stirlingLogRemainder_ge`, `abs_stirlingLogRemainder_sub_inv_twelve_le`):**
   `1 / (12 * n + 1) ≤ stirlingLogRemainder n ≤ 1 / (12 * n)` and
   `|stirlingLogRemainder n - 1 / (12 * n)| ≤ 1 / (144 * n^2)` for all `1 ≤ n`.
2. **Quintic logarithm and cubic/quartic exponential remainder bounds:**
   - `-(1 / 4) * z^6 ≤ log(1 + z) - (z - z^2/2 + z^3/3 - z^4/4 + z^5/5) ≤ 0` on `[-1/5, 1/5]`.
   - `0 ≤ exp y - (1 + y + y^2/2 + y^3/6) ≤ (y^4 / 24) * max 1 (exp y)` for all `y : ℝ`.
3. **Truncated Gaussian moments.** Closed-form antiderivatives evaluate
   `u^k exp(-u^2 / 2)` for `k = 0..9`. Integration by parts gives the recurrence
   `truncated_even_moment`. The lemmas `integral_even_pow_exp_neg_half_caps`
   and `integral_even_pow_exp_neg_44_caps` use it to bound the even moments
   of `exp(-c u^2)` through degree twelve, uniformly in the upper endpoint
   for `c = 1/2` and `c = 11/25`.
4. **First-order radical identity and second-order quadratic deficit (`binomialSecondOrderDeficit`):**
   - `esseenConstant - binomialFirstOrderCoeff p = (3 + √10) * (p - pstar)^2 / (3 * √(2π) * (p^2 + (1 - p)^2))`.
   - `3 / 1000 ≤ binomialSecondOrderDeficit p δ` for all `p ∈ [1 / 5, 4 / 5]` and `δ : ℝ`.
5. **Non-asymptotic strict inequality (`Proposition j:external:binomial` for `n ≥ 1,000,000`):**
   For all `p ∈ [1 / 5, 4 / 5]`, `1,000,000 ≤ n`, and `|(j : ℝ) - n * p| ≤ 2`,
   `Mixture.positiveCdfScore (standardizedBernoulli p hp) n (bernoulliSumAtom p n j) < esseenConstant - (1 / 500) / n`,
   together with the step-interval consequence on `[bernoulliSumAtom p n j, bernoulliSumAtom p n (j + 1))`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators

namespace BerryEsseen

/-! ## 1. Robbins' two-sided Stirling inequality (`O(1 / n^2)` remainder) -/

private theorem log_one_add_sub_log_one_sub_ge {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 3)) :
    2 * t + 2 / 3 * t ^ 3 ≤ Real.log (1 + t) - Real.log (1 - t) := by
  let g : ℝ → ℝ := fun s => Real.log (1 + s) - Real.log (1 - s) - (2 * s + 2 / 3 * s ^ 3)
  have hg_deriv : ∀ s ∈ Icc (0 : ℝ) (1 / 3),
      HasDerivAt g (2 * s ^ 4 / ((1 + s) * (1 - s))) s := by
    intro s hs
    have h1s_pos : (1 + s : ℝ) ≠ 0 := by linarith [hs.1]
    have h1s_neg : (1 - s : ℝ) ≠ 0 := by linarith [hs.2]
    have hd1 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + s)) s := by
      simpa [one_div] using ((hasDerivAt_id s).const_add 1).log h1s_pos
    have hd2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-1 / (1 - s)) s := by
      simpa [neg_div] using ((hasDerivAt_id s).const_sub 1).log h1s_neg
    have hd3 : HasDerivAt (fun u : ℝ => 2 * u + 2 / 3 * u ^ 3) (2 + 2 * s ^ 2) s := by
      refine (((hasDerivAt_id s).const_mul 2).add
        ((hasDerivAt_pow 3 s).const_mul (2 / 3 : ℝ))).congr_deriv ?_
      ring
    refine ((hd1.sub hd2).sub hd3).congr_deriv ?_
    field_simp [h1s_pos, h1s_neg]
    ring
  have hmono : MonotoneOn g (Icc (0 : ℝ) (1 / 3)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 3))
    · exact continuousOn_of_forall_continuousAt fun s hs => (hg_deriv s hs).continuousAt
    · intro s hs
      rw [interior_Icc] at hs
      exact (hg_deriv s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hg_deriv s ⟨hs.1.le, hs.2.le⟩).deriv]
      exact div_nonneg (by positivity) (mul_nonneg (by linarith [hs.1]) (by linarith [hs.2]))
  have h0 : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ht ht.1
  have hg0 : g 0 = 0 := by simp [g]
  dsimp [g] at h0
  linarith

private theorem log_stirlingSeq_step_lower {m : ℕ} (hm : 0 < m) :
    1 / (3 * (2 * (m : ℝ) + 1)^2) ≤
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m+1)) := by
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  have hmR_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmR_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hdiff_eq :
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1)) =
        ((m : ℝ) + 1 / 2) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) - 1 := by
    have h1 := stirlingLogRemainder_eq_log_stirlingSeq hm
    have h2 := stirlingLogRemainder_eq_log_stirlingSeq hm1
    have hsub :
        Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1)) =
          stirlingLogRemainder m - stirlingLogRemainder (m + 1) := by linarith
    rw [hsub]
    unfold stirlingLogRemainder
    have hfact : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hm_fact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [hfact, Real.log_mul (by positivity) hm_fact_pos.ne', Nat.cast_add, Nat.cast_one,
      Real.log_mul (by positivity) hmR_pos.ne',
      Real.log_mul (by positivity) (show ((m : ℝ) + 1) ≠ 0 by positivity)]
    ring
  rw [hdiff_eq]
  set t : ℝ := 1 / (2 * (m : ℝ) + 1)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_mem : t ∈ Icc (0 : ℝ) (1 / 3) := by
    refine ⟨ht_pos.le, ?_⟩
    dsimp [t]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog_eq : Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) = Real.log (1 + t) - Real.log (1 - t) := by
    have h1t_pos : 0 < 1 + t := by linarith [ht_mem.1]
    have h1t_neg : 0 < 1 - t := by linarith [ht_mem.2]
    rw [← Real.log_div (by positivity) hmR_pos.ne', ← Real.log_div h1t_pos.ne' h1t_neg.ne']
    congr 1
    dsimp [t]
    have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hmR_pos.ne', h2m1]
    ring
  rw [hlog_eq]
  have hlog_lb := log_one_add_sub_log_one_sub_ge ht_mem
  have hstep1 :
      1 / (3 * (2 * (m : ℝ) + 1) ^ 2) ≤
        ((m : ℝ) + 1 / 2) * (Real.log (1 + t) - Real.log (1 - t)) - 1 := by
    have hmul := mul_le_mul_of_nonneg_left hlog_lb (show (0 : ℝ) ≤ (m : ℝ) + 1 / 2 by positivity)
    have hident : ((m : ℝ) + 1 / 2) * (2 * t + 2 / 3 * t ^ 3) - 1 =
        1 / (3 * (2 * (m : ℝ) + 1) ^ 2) := by
      dsimp [t]
      have h2m1 : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
      field_simp [h2m1]
      ring
    linarith
  exact hstep1

private theorem log_stirlingSeq_sdiff_ge {m : ℕ} (hm : 0 < m) :
    1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((m : ℝ) + 1) + 1) ≤
      Real.log (Stirling.stirlingSeq m) - Real.log (Stirling.stirlingSeq (m + 1)) := by
  have hmR_ge1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hstep1 := log_stirlingSeq_step_lower hm
  refine le_trans ?_ hstep1
  have hd1 : 0 < 12 * (m : ℝ) + 1 := by positivity
  have hd2 : 0 < 12 * ((m : ℝ) + 1) + 1 := by positivity
  have hd3 : 0 < 3 * (2 * (m : ℝ) + 1) ^ 2 := by positivity
  have hfrac :
      1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((m : ℝ) + 1) + 1) =
        12 / ((12 * (m : ℝ) + 1) * (12 * ((m : ℝ) + 1) + 1)) := by
    field_simp [hd1.ne', hd2.ne']
    ring
  rw [hfrac, div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
  nlinarith

private theorem log_stirlingSeq_sub_ge_telescoped {n : ℕ} (hn : 0 < n) :
    ∀ M : ℕ,
      1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + M : ℕ) : ℝ) + 1) ≤
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M))
  | 0 => by simp
  | M + 1 => by
    have ih := log_stirlingSeq_sub_ge_telescoped hn M
    have hstep := log_stirlingSeq_sdiff_ge (Nat.add_pos_left hn M)
    have hcast : ((n + (M + 1) : ℕ) : ℝ) = ((n + M : ℕ) : ℝ) + 1 := by push_cast; ring
    have hsplit :
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + (M + 1))) =
          (Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M))) +
            (Real.log (Stirling.stirlingSeq (n + M)) -
              Real.log (Stirling.stirlingSeq (n + M + 1))) := by
      rw [show n + (M + 1) = n + M + 1 by omega]
      ring
    rw [hsplit, hcast]
    linarith

/-- **Robbins' lower bound on `stirlingLogRemainder`:**
`1 / (12 * n + 1) ≤ stirlingLogRemainder n` for every `0 < n`. -/
theorem stirlingLogRemainder_ge {n : ℕ} (hn : 0 < n) :
    1 / (12 * (n : ℝ) + 1) ≤ stirlingLogRemainder n := by
  rw [stirlingLogRemainder_eq_log_stirlingSeq hn]
  have hshift : Tendsto (fun M : ℕ => Stirling.stirlingSeq (n + M)) atTop (𝓝 (Real.sqrt Real.pi)) := by
    refine (Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)).congr fun M => ?_
    simp [Nat.add_comm]
  have hinv_zero : Tendsto (fun M : ℕ => 1 / (12 * ((n + M : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
    have htop : Tendsto (fun M : ℕ => 12 * ((n + M : ℕ) : ℝ) + 1) atTop atTop := by
      rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [eventually_ge_atTop (Nat.ceil B)] with M hM
      have hBM : B ≤ (M : ℝ) := (Nat.le_ceil B).trans (by exact_mod_cast hM)
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      push_cast
      linarith
    exact tendsto_const_nhds.div_atTop htop
  have hlhs :
      Tendsto (fun M : ℕ => 1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + M : ℕ) : ℝ) + 1))
        atTop (𝓝 (1 / (12 * (n : ℝ) + 1))) := by
    simpa using tendsto_const_nhds.sub hinv_zero
  have hrhs :
      Tendsto (fun M : ℕ => Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + M)))
        atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (Real.sqrt Real.pi))) :=
    tendsto_const_nhds.sub
      ((Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp hshift)
  exact le_of_tendsto_of_tendsto' hlhs hrhs (log_stirlingSeq_sub_ge_telescoped hn)

/-- A rational Stirling lower bound with cubic error. The forward difference
of `k/(12k²+1)` is bounded by the first two terms in the logarithmic
difference of consecutive factorials. -/
theorem stirlingLogRemainder_ge_cubic {n : ℕ} (hn : 0 < n) :
    (n:ℝ)/(12*(n:ℝ)^2+1) ≤ stirlingLogRemainder n := by
  let F (m : ℕ) : ℝ := (m:ℝ)/(12*(m:ℝ)^2+1)
  have step (m : ℕ) (hm : 0 < m) :
      F m - F (m+1) ≤ stirlingLogRemainder m - stirlingLogRemainder (m+1) := by
    have h := log_stirlingSeq_step_lower hm
    rw [stirlingLogRemainder_eq_log_stirlingSeq hm,
      stirlingLogRemainder_eq_log_stirlingSeq (Nat.succ_pos m)]
    have algebra : F m - F (m+1) ≤ 1 / (3 * (2*(m:ℝ)+1)^2) := by
      dsimp only [F]
      push_cast
      field_simp
      ring_nf
      linarith
    linarith only [algebra,h]
  have telescope (k : ℕ) : F n - F (n+k) ≤ stirlingLogRemainder n - stirlingLogRemainder (n+k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h := step (n+k) (by omega)
      rw [Nat.add_succ]
      linarith only [ih,h]
  have zero : Tendsto (fun k : ℕ => 1/(12*((n+k:ℕ):ℝ))) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    rw [Filter.tendsto_atTop]
    intro b
    filter_upwards [eventually_ge_atTop (Nat.ceil b)] with k hk
    have cap := (Nat.le_ceil b).trans (show (Nat.ceil b:ℝ) ≤ k by exact_mod_cast hk)
    push_cast
    linarith only [cap,(Nat.cast_nonneg n : (0:ℝ) ≤ n),(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  apply le_of_tendsto_of_tendsto' (f:=fun k : ℕ => F n - 1/(12*((n+k:ℕ):ℝ)))
      (g:=fun _ => stirlingLogRemainder n) (by simpa [F] using tendsto_const_nhds.sub zero)
      tendsto_const_nhds
  intro k
  have p : (0:ℝ) < (n+k:ℕ) := by exact_mod_cast (show 0<n+k by omega)
  have bound : F (n+k) ≤ 1/(12*((n+k:ℕ):ℝ)) := by
    dsimp only [F]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only
  have nonneg : 0 ≤ stirlingLogRemainder (n+k) := (by positivity :
    (0:ℝ) ≤ 1/(12*((n+k:ℕ):ℝ)+1)).trans (stirlingLogRemainder_ge (by omega))
  linarith only [telescope k,bound,nonneg]

private theorem stirlingLogRemainder_ge_from_160 {n : ℕ} (hn : 160 ≤ n) :
    1/(12*(n:ℝ)+1/160) ≤ stirlingLogRemainder n := by
  have h : (160:ℝ) ≤ n := by exact_mod_cast hn
  apply le_trans _ (stirlingLogRemainder_ge_cubic (by omega))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [h]

/-- **Quantitative `O(1 / n^2)` Stirling remainder bound:**
`|stirlingLogRemainder n - 1 / (12 * n)| ≤ 1 / (144 * n^2)` for every `0 < n`. -/
theorem abs_stirlingLogRemainder_sub_inv_twelve_le {n : ℕ} (hn : 0 < n) :
    |stirlingLogRemainder n - 1 / (12 * (n : ℝ))| ≤ 1 / (144 * (n : ℝ) ^ 2) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlo := stirlingLogRemainder_ge hn
  have hhi := stirlingLogRemainder_le hn
  have hdiff :
      1 / (12 * (n : ℝ)) - 1 / (12 * (n : ℝ) + 1) ≤ 1 / (144 * (n : ℝ) ^ 2) := by
    have h1 : 0 < 12 * (n : ℝ) := by positivity
    have h2 : 0 < 12 * (n : ℝ) + 1 := by positivity
    have hsub :
        1 / (12 * (n : ℝ)) - 1 / (12 * (n : ℝ) + 1) =
          1 / ((12 * (n : ℝ)) * (12 * (n : ℝ) + 1)) := by
      field_simp [h1.ne', h2.ne']
      ring
    rw [hsub]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  exact abs_le.mpr ⟨by linarith, by linarith [hhi, show (0 : ℝ) ≤ 1 / (144 * (n : ℝ) ^ 2) by positivity]⟩

/-! ## 2. Quintic logarithm and cubic/quartic exponential remainder bounds -/

/-- **Quintic Taylor bounds for `log(1 + z)` on `[-1 / 5, 1 / 5]`:**
`-(1 / 4) * z^6 ≤ log(1 + z) - (z - z^2 / 2 + z^3 / 3 - z^4 / 4 + z^5 / 5) ≤ 0`. -/
theorem log_one_add_quintic_bounds {z : ℝ} (hz : z ∈ Icc (-1 / 5 : ℝ) (1 / 5)) :
    -(1 / 4 : ℝ) * z ^ 6 ≤
        Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5) ∧
      Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5) ≤ 0 := by
  let h : ℝ → ℝ := fun t => Real.log (1 + t) - (t - t ^ 2 / 2 + t ^ 3 / 3 - t ^ 4 / 4 + t ^ 5 / 5)
  have hh_deriv : ∀ t ∈ Icc (-1 / 5 : ℝ) (1 / 5), HasDerivAt h (-t ^ 5 / (1 + t)) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1t
    have hd2 : HasDerivAt (fun s : ℝ => s - s ^ 2 / 2 + s ^ 3 / 3 - s ^ 4 / 4 + s ^ 5 / 5)
        (1 - t + t ^ 2 - t ^ 3 + t ^ 4) t := by
      have hp2 := (hasDerivAt_pow 2 t).div_const 2
      have hp3 := (hasDerivAt_pow 3 t).div_const 3
      have hp4 := (hasDerivAt_pow 4 t).div_const 4
      have hp5 := (hasDerivAt_pow 5 t).div_const 5
      refine (((((hasDerivAt_id t).sub hp2).add hp3).sub hp4).add hp5).congr_deriv ?_
      ring
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [h1t]
    ring
  let ψ : ℝ → ℝ := fun t => h t + (1 / 4 : ℝ) * t ^ 6
  have hψ_deriv : ∀ t ∈ Icc (-1 / 5 : ℝ) (1 / 5),
      HasDerivAt ψ (t ^ 5 * (1 + 3 * t) / (2 * (1 + t))) t := by
    intro t ht
    have h1t : (1 + t : ℝ) ≠ 0 := by linarith [ht.1]
    refine ((hh_deriv t ht).add ((hasDerivAt_pow 6 t).const_mul (1 / 4 : ℝ))).congr_deriv ?_
    field_simp [h1t]
    ring
  have hh0 : h 0 = 0 := by simp [h]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hh0]
  constructor
  · suffices 0 ≤ ψ z by dsimp [ψ, h] at this; linarith
    rcases le_total z 0 with hz0 | hz0
    · have hanti : AntitoneOn ψ (Icc (-1 / 5 : ℝ) 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 5) 0)
        · exact continuousOn_of_forall_continuousAt fun t ht =>
            (hψ_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hψ_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hψ_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
          have ht5 : t ^ 5 ≤ 0 := by
            have ht2 : 0 ≤ t ^ 4 := by positivity
            nlinarith [ht.2]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg ht5 (by linarith [ht.1])) (by linarith [ht.1])
      simpa [hψ0] using hanti ⟨hz.1, hz0⟩ ⟨by norm_num, le_rfl⟩ hz0
    · have hmono : MonotoneOn ψ (Icc (0 : ℝ) (1 / 5)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5))
        · exact continuousOn_of_forall_continuousAt fun t ht =>
            (hψ_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hψ_deriv t ⟨by linarith [ht.1], ht.2.le⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hψ_deriv t ⟨by linarith [ht.1], ht.2.le⟩).deriv]
          exact div_nonneg (mul_nonneg (pow_nonneg ht.1.le 5) (by linarith [ht.1]))
            (by linarith [ht.1])
      simpa [hψ0] using hmono ⟨le_rfl, by norm_num⟩ ⟨hz0, hz.2⟩ hz0
  · change h z ≤ 0
    rcases le_total z 0 with hz0 | hz0
    · have hmono : MonotoneOn h (Icc (-1 / 5 : ℝ) 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc (-1 / 5) 0)
        · exact continuousOn_of_forall_continuousAt fun t ht =>
            (hh_deriv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hh_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hh_deriv t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
          have hnt5 : 0 ≤ -t ^ 5 := by
            have ht4 : 0 ≤ t ^ 4 := by positivity
            nlinarith [ht.2]
          exact div_nonneg hnt5 (by linarith [ht.1])
      simpa [hh0] using hmono ⟨hz.1, hz0⟩ ⟨by norm_num, le_rfl⟩ hz0
    · have hanti : AntitoneOn h (Icc (0 : ℝ) (1 / 5)) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 5))
        · exact continuousOn_of_forall_continuousAt fun t ht =>
            (hh_deriv t ⟨by linarith [ht.1], ht.2⟩).continuousAt
        · intro t ht
          rw [interior_Icc] at ht
          exact (hh_deriv t ⟨by linarith [ht.1], ht.2.le⟩).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          rw [(hh_deriv t ⟨by linarith [ht.1], ht.2.le⟩).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (by linarith [pow_nonneg ht.1.le 5]) (by linarith [ht.1])
      simpa [hh0] using hanti ⟨le_rfl, by norm_num⟩ ⟨hz0, hz.2⟩ hz0

/-- Absolute quintic Taylor error `|log(1 + z) - (z - z^2/2 + z^3/3 - z^4/4 + z^5/5)| ≤ z^6 / 4`
for `z ∈ [-1 / 5, 1 / 5]`. -/
theorem abs_log_one_add_sub_quintic_le {z : ℝ} (hz : z ∈ Icc (-1 / 5 : ℝ) (1 / 5)) :
    |Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3 - z ^ 4 / 4 + z ^ 5 / 5)| ≤ z ^ 6 / 4 := by
  obtain ⟨hlo, hhi⟩ := log_one_add_quintic_bounds hz
  have hz6 : 0 ≤ z ^ 6 := by positivity
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global cubic Taylor nonnegativity and Lagrange quartic upper bound for `Real.exp`:
`0 ≤ exp y - (1 + y + y^2 / 2 + y^3 / 6) ≤ (y^4 / 24) * max 1 (exp y)` for every `y : ℝ`. -/
theorem exp_sub_cubic_bounds (y : ℝ) :
    0 ≤ Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ∧
      Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ≤
        y ^ 4 / 24 * max 1 (Real.exp y) := by
  let E₂ : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
  have hE₂_deriv : ∀ t : ℝ, HasDerivAt E₂ (Real.exp t - (1 + t)) t := by
    intro t
    refine ((Real.hasDerivAt_exp t).sub
      (((hasDerivAt_id t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv ?_
    ring
  have hE₂_mono : Monotone E₂ := by
    apply monotone_of_deriv_nonneg
    · exact fun t => (hE₂_deriv t).differentiableAt
    · intro t; rw [(hE₂_deriv t).deriv]; linarith [Real.add_one_le_exp t]
  have hE₂0 : E₂ 0 = 0 := by simp [E₂]
  let E₃ : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hE₃_deriv : ∀ t : ℝ, HasDerivAt E₃ (E₂ t) t := by
    intro t
    refine ((Real.hasDerivAt_exp t).sub
      ((((hasDerivAt_id t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv ?_
    dsimp [E₂]; ring
  have hE₃0 : E₃ 0 = 0 := by simp [E₃]
  have hE₃_nonneg : ∀ t : ℝ, 0 ≤ E₃ t := by
    intro t
    rcases le_total t 0 with ht0 | ht0
    · have hanti : AntitoneOn E₃ (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact (Differentiable.continuous fun s => (hE₃_deriv s).differentiableAt).continuousOn
        · exact fun s _ => (hE₃_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Iic] at hs; rw [(hE₃_deriv s).deriv]
          have := hE₂_mono hs.le; linarith [hE₂0]
      simpa [hE₃0] using hanti (mem_Iic.mpr ht0) (mem_Iic.mpr le_rfl) ht0
    · have hmono : MonotoneOn E₃ (Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact (Differentiable.continuous fun s => (hE₃_deriv s).differentiableAt).continuousOn
        · exact fun s _ => (hE₃_deriv s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Ici] at hs; rw [(hE₃_deriv s).deriv]
          have := hE₂_mono hs.le; linarith [hE₂0]
      simpa [hE₃0] using hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht0) ht0
  refine ⟨hE₃_nonneg y, ?_⟩
  rcases le_total y 0 with hy0 | hy0
  · let F : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 - Real.exp t
    have hF_deriv : ∀ t : ℝ, HasDerivAt F (-E₃ t) t := by
      intro t
      refine ((((((hasDerivAt_id t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        (Real.hasDerivAt_exp t)).congr_deriv ?_
      dsimp [E₃]; ring
    have hF_anti : Antitone F := by
      apply antitone_of_deriv_nonpos
      · exact fun t => (hF_deriv t).differentiableAt
      · intro t; rw [(hF_deriv t).deriv]; linarith [hE₃_nonneg t]
    have hFy : 0 ≤ F y := by simpa [F] using hF_anti hy0
    have hy4_le : y ^ 4 / 24 ≤ y ^ 4 / 24 * max 1 (Real.exp y) :=
      le_mul_of_one_le_right (by positivity) (le_max_left 1 _)
    dsimp [F] at hFy
    linarith
  · set M : ℝ := Real.exp y
    let h₁ : ℝ → ℝ := fun t => 1 + M * t - Real.exp t
    let h₂ : ℝ → ℝ := fun t => 1 + t + M * (t ^ 2 / 2) - Real.exp t
    let h₃ : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + M * (t ^ 3 / 6) - Real.exp t
    let h₄ : ℝ → ℝ := fun t => 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + M * (t ^ 4 / 24) - Real.exp t
    have hh₁_d : ∀ t : ℝ, HasDerivAt h₁ (M - Real.exp t) t := fun t =>
      (((hasDerivAt_id t).const_mul M).const_add 1 |>.sub (Real.hasDerivAt_exp t)).congr_deriv (by ring)
    have hh₂_d : ∀ t : ℝ, HasDerivAt h₂ (h₁ t) t := fun t =>
      ((((hasDerivAt_id t).const_add 1).add (((hasDerivAt_pow 2 t).div_const 2).const_mul M)).sub
        (Real.hasDerivAt_exp t)).congr_deriv (by dsimp [h₁]; ring)
    have hh₃_d : ∀ t : ℝ, HasDerivAt h₃ (h₂ t) t := fun t =>
      (((((hasDerivAt_id t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2)).add
        (((hasDerivAt_pow 3 t).div_const 6).const_mul M)).sub
        (Real.hasDerivAt_exp t)).congr_deriv (by dsimp [h₂]; ring)
    have hh₄_d : ∀ t : ℝ, HasDerivAt h₄ (h₃ t) t := fun t =>
      ((((((hasDerivAt_id t).const_add 1).add ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 3 t).div_const 6)).add
        (((hasDerivAt_pow 4 t).div_const 24).const_mul M)).sub
        (Real.hasDerivAt_exp t)).congr_deriv (by dsimp [h₃]; ring)
    have hh₁_nn : ∀ t ∈ Icc 0 y, 0 ≤ h₁ t := by
      have hm : MonotoneOn h₁ (Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · exact (Differentiable.continuous fun s => (hh₁_d s).differentiableAt).continuousOn
        · exact fun s _ => (hh₁_d s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs; rw [(hh₁_d s).deriv]
          linarith [Real.exp_le_exp.mpr hs.2.le]
      intro t ht; simpa [h₁] using hm ⟨le_rfl, hy0⟩ ht ht.1
    have hh₂_nn : ∀ t ∈ Icc 0 y, 0 ≤ h₂ t := by
      have hm : MonotoneOn h₂ (Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · exact (Differentiable.continuous fun s => (hh₂_d s).differentiableAt).continuousOn
        · exact fun s _ => (hh₂_d s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs; rw [(hh₂_d s).deriv]
          exact hh₁_nn s ⟨hs.1.le, hs.2.le⟩
      intro t ht; simpa [h₂] using hm ⟨le_rfl, hy0⟩ ht ht.1
    have hh₃_nn : ∀ t ∈ Icc 0 y, 0 ≤ h₃ t := by
      have hm : MonotoneOn h₃ (Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · exact (Differentiable.continuous fun s => (hh₃_d s).differentiableAt).continuousOn
        · exact fun s _ => (hh₃_d s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs; rw [(hh₃_d s).deriv]
          exact hh₂_nn s ⟨hs.1.le, hs.2.le⟩
      intro t ht; simpa [h₃] using hm ⟨le_rfl, hy0⟩ ht ht.1
    have hh₄_y : 0 ≤ h₄ y := by
      have hm : MonotoneOn h₄ (Icc 0 y) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
        · exact (Differentiable.continuous fun s => (hh₄_d s).differentiableAt).continuousOn
        · exact fun s _ => (hh₄_d s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [interior_Icc] at hs; rw [(hh₄_d s).deriv]
          exact hh₃_nn s ⟨hs.1.le, hs.2.le⟩
      simpa [h₄] using hm ⟨le_rfl, hy0⟩ ⟨hy0, le_rfl⟩ hy0
    have hy4_le : M * (y ^ 4 / 24) ≤ y ^ 4 / 24 * max 1 M := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right 1 M) (by positivity)
    dsimp [h₄] at hh₄_y
    linarith

/-- One-sided cubic+quartic upper bound `exp y ≤ 1 + y + y^2/2 + y^3/6 + (y^4/24) * max 1 (exp y)`. -/
theorem exp_le_cubic_add_quartic_max (y : ℝ) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 * max 1 (Real.exp y) := by
  linarith [(exp_sub_cubic_bounds y).2]

/-- Quadratic Taylor bound `|exp y - (1 + y + y^2 / 2)| ≤ |y|^3` for `y ∈ [-1 / 2, 1 / 2]`. -/
theorem abs_exp_sub_quad_le_cubic {y : ℝ} (hy : y ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    |Real.exp y - (1 + y + y ^ 2 / 2)| ≤ |y| ^ 3 := by
  obtain ⟨hlo, hhi⟩ := exp_sub_cubic_bounds y
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have h := Real.add_one_le_exp (-(1 / 2 : ℝ))
    have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hprod := mul_le_mul_of_nonneg_right h hpos.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
    linarith
  have hmax_le : max 1 (Real.exp y) ≤ 2 :=
    max_le (by norm_num) ((Real.exp_le_exp.mpr hy.2).trans hexp_half)
  have hy4_bound : y ^ 4 / 24 * max 1 (Real.exp y) ≤ |y| ^ 4 / 12 := by
    have hy4_abs : y ^ 4 = |y| ^ 4 := by
      calc
        y ^ 4 = (y ^ 2) ^ 2 := by ring
        _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |y| ^ 4 := by ring
    rw [hy4_abs]
    have hm := mul_le_mul_of_nonneg_left hmax_le (show 0 ≤ |y| ^ 4 / 24 by positivity)
    linarith
  have habs_le_half : |y| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  have hy4_le_y3 : |y| ^ 4 ≤ (1 / 2 : ℝ) * |y| ^ 3 := by
    calc
      |y| ^ 4 = |y| * |y| ^ 3 := by ring
      _ ≤ (1 / 2 : ℝ) * |y| ^ 3 := mul_le_mul_of_nonneg_right habs_le_half (by positivity)
  have hy3_lo : -|y| ^ 3 ≤ y ^ 3 := by
    have h := neg_abs_le y
    have h2 : |y ^ 3| = |y| ^ 3 := abs_pow y 3
    linarith [neg_abs_le (y ^ 3)]
  have hy3_hi : y ^ 3 ≤ |y| ^ 3 := by
    have h2 : |y ^ 3| = |y| ^ 3 := abs_pow y 3
    linarith [le_abs_self (y ^ 3)]
  exact abs_le.mpr ⟨by linarith [abs_nonneg y], by linarith [abs_nonneg y]⟩

/-! ## 3. Exact `[0, s]` Gaussian moments and elementary rational FTC caps -/

private theorem integral_zero_to_pow_mul_exp_neg_sq_div_two_even (s : ℝ) :
    (∫ u in (0 : ℝ)..s, u ^ 2 * Real.exp (-u ^ 2 / 2)) =
        (∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2)) - s * Real.exp (-s ^ 2 / 2) ∧
      (∫ u in (0 : ℝ)..s, u ^ 4 * Real.exp (-u ^ 2 / 2)) =
        3 * (∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2)) - (s ^ 3 + 3 * s) * Real.exp (-s ^ 2 / 2) ∧
      (∫ u in (0 : ℝ)..s, u ^ 6 * Real.exp (-u ^ 2 / 2)) =
        15 * (∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2)) -
          (s ^ 5 + 5 * s ^ 3 + 15 * s) * Real.exp (-s ^ 2 / 2) := by
  have hint0 : IntervalIntegrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have hint2 : IntervalIntegrable (fun u : ℝ => u ^ 2 * Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have hint4 : IntervalIntegrable (fun u : ℝ => u ^ 4 * Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have hint6 : IntervalIntegrable (fun u : ℝ => u ^ 6 * Real.exp (-u ^ 2 / 2)) volume 0 s :=
    Continuous.intervalIntegrable (by fun_prop) 0 s
  have hq : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-t) t := fun t =>
    ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · have hd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -v * Real.exp (-v ^ 2 / 2))
        ((t ^ 2 - 1) * Real.exp (-t ^ 2 / 2)) t := fun t =>
      (((hasDerivAt_id t).neg).mul (hq t).exp).congr_deriv (by dsimp; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hint2.sub hint0 |>.congr fun u _ => by ring)
    have hsub : (∫ u in (0 : ℝ)..s, (u ^ 2 - 1) * Real.exp (-u ^ 2 / 2)) =
        (∫ u in (0 : ℝ)..s, u ^ 2 * Real.exp (-u ^ 2 / 2)) -
          ∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2) := by
      rw [← intervalIntegral.integral_sub hint2 hint0]
      congr 1; funext u; ring
    rw [hsub] at hftc
    simp at hftc
    linarith
  · have hd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -(v ^ 3 + 3 * v) * Real.exp (-v ^ 2 / 2))
        ((t ^ 4 - 3) * Real.exp (-t ^ 2 / 2)) t := fun t =>
      ((((hasDerivAt_pow 3 t).add ((hasDerivAt_id t).const_mul 3)).neg).mul
        (hq t).exp).congr_deriv (by dsimp; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hint4.sub (hint0.const_mul 3)).congr fun u _ => by ring)
    have hsub : (∫ u in (0 : ℝ)..s, (u ^ 4 - 3) * Real.exp (-u ^ 2 / 2)) =
        (∫ u in (0 : ℝ)..s, u ^ 4 * Real.exp (-u ^ 2 / 2)) -
          3 * ∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint4 (hint0.const_mul 3)]
      congr 1; funext u; ring
    rw [hsub] at hftc
    simp at hftc
    linarith
  · have hd : ∀ t : ℝ,
        HasDerivAt (fun v : ℝ => -(v ^ 5 + 5 * v ^ 3 + 15 * v) * Real.exp (-v ^ 2 / 2))
          ((t ^ 6 - 15) * Real.exp (-t ^ 2 / 2)) t := fun t =>
      ((((((hasDerivAt_pow 5 t).add ((hasDerivAt_pow 3 t).const_mul 5)).add
        ((hasDerivAt_id t).const_mul 15)).neg)).mul (hq t).exp).congr_deriv (by dsimp; ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hint6.sub (hint0.const_mul 15)).congr fun u _ => by ring)
    have hsub : (∫ u in (0 : ℝ)..s, (u ^ 6 - 15) * Real.exp (-u ^ 2 / 2)) =
        (∫ u in (0 : ℝ)..s, u ^ 6 * Real.exp (-u ^ 2 / 2)) -
          15 * ∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hint6 (hint0.const_mul 15)]
      congr 1; funext u; ring
    rw [hsub] at hftc
    simp at hftc
    linarith

private theorem integral_zero_to_pow_mul_exp_neg_sq_div_two_odd (s : ℝ) :
    (∫ u in (0 : ℝ)..s, u ^ 5 * Real.exp (-u ^ 2 / 2)) =
        8 - (s ^ 4 + 4 * s ^ 2 + 8) * Real.exp (-s ^ 2 / 2) ∧
      (∫ u in (0 : ℝ)..s, u ^ 7 * Real.exp (-u ^ 2 / 2)) =
        48 - (s ^ 6 + 6 * s ^ 4 + 24 * s ^ 2 + 48) * Real.exp (-s ^ 2 / 2) ∧
      (∫ u in (0 : ℝ)..s, u ^ 9 * Real.exp (-u ^ 2 / 2)) =
        384 - (s ^ 8 + 8 * s ^ 6 + 48 * s ^ 4 + 192 * s ^ 2 + 384) * Real.exp (-s ^ 2 / 2) := by
  have hq : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-t) t := fun t =>
    ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · have hd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -(v ^ 4 + 4 * v ^ 2 + 8) * Real.exp (-v ^ 2 / 2))
        (t ^ 5 * Real.exp (-t ^ 2 / 2)) t := fun t =>
      ((((((hasDerivAt_pow 4 t).add ((hasDerivAt_pow 2 t).const_mul 4)).add_const 8).neg)).mul
        (hq t).exp).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
    simp; ring
  · have hd : ∀ t : ℝ,
        HasDerivAt (fun v : ℝ => -(v ^ 6 + 6 * v ^ 4 + 24 * v ^ 2 + 48) * Real.exp (-v ^ 2 / 2))
          (t ^ 7 * Real.exp (-t ^ 2 / 2)) t := fun t =>
      (((((((hasDerivAt_pow 6 t).add ((hasDerivAt_pow 4 t).const_mul 6)).add
        ((hasDerivAt_pow 2 t).const_mul 24)).add_const 48).neg)).mul
        (hq t).exp).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
    simp; ring
  · have hd : ∀ t : ℝ,
        HasDerivAt
          (fun v : ℝ => -(v ^ 8 + 8 * v ^ 6 + 48 * v ^ 4 + 192 * v ^ 2 + 384) * Real.exp (-v ^ 2 / 2))
          (t ^ 9 * Real.exp (-t ^ 2 / 2)) t := fun t =>
      ((((((((hasDerivAt_pow 8 t).add ((hasDerivAt_pow 6 t).const_mul 8)).add
        ((hasDerivAt_pow 4 t).const_mul 48)).add ((hasDerivAt_pow 2 t).const_mul 192)).add_const 384).neg)).mul
        (hq t).exp).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
    simp; ring

private theorem integral_odd_pow_mul_exp_neg_le {c : ℝ} (hc : 0 < c) {s : ℝ} (_hs : 0 ≤ s) :
    ∀ m : ℕ, (∫ u in (0 : ℝ)..s, u ^ (2 * m + 1) * Real.exp (-c * u ^ 2)) ≤
      (m.factorial : ℝ) / (2 * c ^ (m + 1))
  | 0 => by
    have hd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -(1 / (2 * c)) * Real.exp (-c * v ^ 2))
        (t ^ 1 * Real.exp (-c * t ^ 2)) t := by
      intro t
      refine (((hasDerivAt_pow 2 t).const_mul (-c)).exp.const_mul (-(1 / (2 * c)))).congr_deriv ?_
      field_simp [hc.ne']; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
    simp only [Nat.factorial_zero, Nat.cast_one, zero_add, pow_one, sq, mul_zero, Real.exp_zero, mul_one]
    have hnn : 0 ≤ 1 / (2 * c) * Real.exp (-c * (s * s)) := by positivity
    linarith
  | m + 1 => by
    have ih := integral_odd_pow_mul_exp_neg_le hc _hs m
    have hint_hi : IntervalIntegrable (fun u : ℝ => u ^ (2 * (m + 1) + 1) * Real.exp (-c * u ^ 2))
        volume 0 s := Continuous.intervalIntegrable (by fun_prop) 0 s
    have hint_lo : IntervalIntegrable (fun u : ℝ => u ^ (2 * m + 1) * Real.exp (-c * u ^ 2))
        volume 0 s := Continuous.intervalIntegrable (by fun_prop) 0 s
    have hd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -(1 / (2 * c)) * v ^ (2 * m + 2) * Real.exp (-c * v ^ 2))
        (t ^ (2 * (m + 1) + 1) * Real.exp (-c * t ^ 2) -
          ((m + 1 : ℕ) : ℝ) / c * (t ^ (2 * m + 1) * Real.exp (-c * t ^ 2))) t := by
      intro t
      have hp := (hasDerivAt_pow (2 * m + 2) t).const_mul (-(1 / (2 * c)))
      have he := ((hasDerivAt_pow 2 t).const_mul (-c)).exp
      refine (hp.mul he).congr_deriv ?_
      have hpow1 : t ^ (2 * m + 2) * t = t ^ (2 * (m + 1) + 1) := by ring
      have hpow2 : t ^ (2 * m + 2 - 1) = t ^ (2 * m + 1) := rfl
      have hpow3 : t ^ (2 - 1) = t := pow_one t
      rw [hpow2, hpow3]
      push_cast
      field_simp [hc.ne']
      linear_combination 2 * c * Real.exp (-c * t ^ 2) * hpow1
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hint_hi.sub (hint_lo.const_mul (((m + 1 : ℕ) : ℝ) / c)))
    rw [intervalIntegral.integral_sub hint_hi (hint_lo.const_mul _),
      intervalIntegral.integral_const_mul] at hftc
    have h0 : (0 : ℝ) ^ (2 * m + 2) = 0 := zero_pow (by omega)
    rw [h0] at hftc
    have hs_term : -(1 / (2 * c)) * s ^ (2 * m + 2) * Real.exp (-c * s ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [ show 0 ≤ 1 / (2 * c) by positivity])
          (pow_nonneg _hs _)) (Real.exp_pos _).le
    have hrec :
        ((m + 1 : ℕ) : ℝ) / c * ((m.factorial : ℝ) / (2 * c ^ (m + 1))) =
          ((m + 1).factorial : ℝ) / (2 * c ^ (m + 2)) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hc.ne']
      ring
    have hmul := mul_le_mul_of_nonneg_left ih (show 0 ≤ ((m + 1 : ℕ) : ℝ) / c by positivity)
    linarith

/-- Integration by parts bounds every even truncated Gaussian moment by
the exact half-line recurrence. The boundary term at the upper end is
nonpositive. -/
private def evenMomentCap (c base : ℝ) : ℕ → ℝ
  | 0 => base
  | k+1 => ((2*k+1:ℕ):ℝ)/(2*c) * evenMomentCap c base k

private theorem truncated_even_moment {c s base : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (hb : Real.sqrt (Real.pi/c)/2 ≤ base) (k : ℕ) :
    (∫ u in (0:ℝ)..s, u^(2*k)*Real.exp (-c*u^2)) ≤ evenMomentCap c base k := by
  induction k with
  | zero =>
    simp only [Nat.mul_zero, pow_zero, one_mul, evenMomentCap, intervalIntegral.integral_of_le hs]
    apply le_trans _ hb
    rw [← integral_gaussian_Ioi]
    exact setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun x hx => hx.1)
  | succ k ih =>
    let a := ((2*k+1:ℕ):ℝ)/(2*c)
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have D (u : ℝ) : HasDerivAt (fun x : ℝ => -(1/(2*c))*x^(2*k+1)*Real.exp (-c*x^2))
        (u^(2*(k+1))*Real.exp (-c*u^2) - a*(u^(2*k)*Real.exp (-c*u^2))) u := by
      refine ((((hasDerivAt_pow (2*k+1) u).const_mul (-(1/(2*c)))).mul
        (((hasDerivAt_pow 2 u).const_mul (-c)).exp))).congr_deriv ?_
      have powers : u^(2*(k+1)) = u^(2*k+1)*u := by rw [← pow_succ]; congr 1
      simp only [Nat.add_sub_cancel, Nat.reduceSub, pow_one, powers]
      dsimp [a]
      push_cast
      field_simp [hc.ne']
      ring
    have I (m : ℕ) : IntervalIntegrable (fun u : ℝ => u^m*Real.exp (-c*u^2)) volume 0 s :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => D x)
      ((I _).sub ((I _).const_mul a))
    rw [intervalIntegral.integral_sub (I _) ((I _).const_mul a),intervalIntegral.integral_const_mul] at E
    rw [zero_pow (by omega : 2*k+1 ≠ 0)] at E
    have neg : -(1/(2*c))*s^(2*k+1)*Real.exp (-c*s^2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (pow_nonneg hs _)) (Real.exp_pos _).le
    change _ ≤ a * evenMomentCap c base k
    exact le_trans (by linarith only [E,neg]) (mul_le_mul_of_nonneg_left ih ha)

private theorem integral_even_pow_exp_neg_half_caps {s : ℝ} (hs : 0 ≤ s) :
    (∫ u in (0:ℝ)..s, u^4 * Real.exp (-(1 / 2:ℝ)*u^2)) ≤ 377/100 ∧
    (∫ u in (0:ℝ)..s, u^6 * Real.exp (-(1 / 2:ℝ)*u^2)) ≤ 1881/100 ∧
    (∫ u in (0:ℝ)..s, u^8 * Real.exp (-(1 / 2:ℝ)*u^2)) ≤ 1317/10 ∧
    (∫ u in (0:ℝ)..s, u^10 * Real.exp (-(1 / 2:ℝ)*u^2)) ≤ 1185 ∧
    (∫ u in (0:ℝ)..s, u^12 * Real.exp (-(1 / 2:ℝ)*u^2)) ≤ 13040 := by
  have top : Real.sqrt (Real.pi/(1 / 2))/2 ≤ 12534/10000 := by
    have root : Real.sqrt (Real.pi/(1 / 2)) ≤ 2*(12534/10000) := (Real.sqrt_le_left (by norm_num)).2 (by linarith only [certConstPi_upper])
    linarith only [root]
  have b := truncated_even_moment (by norm_num : (0:ℝ) < 1 / 2) hs top
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (b 2).trans (by norm_num [evenMomentCap])
  · exact (b 3).trans (by norm_num [evenMomentCap])
  · exact (b 4).trans (by norm_num [evenMomentCap])
  · exact (b 5).trans (by norm_num [evenMomentCap])
  · exact (b 6).trans (by norm_num [evenMomentCap])

private theorem integral_even_pow_exp_neg_44_caps {s : ℝ} (hs : 0 ≤ s) :
    (∫ u in (0:ℝ)..s, u^4 * Real.exp (-(11 / 25:ℝ)*u^2)) ≤ 519/100 ∧
    (∫ u in (0:ℝ)..s, u^6 * Real.exp (-(11 / 25:ℝ)*u^2)) ≤ 295/10 ∧
    (∫ u in (0:ℝ)..s, u^8 * Real.exp (-(11 / 25:ℝ)*u^2)) ≤ 235 ∧
    (∫ u in (0:ℝ)..s, u^10 * Real.exp (-(11 / 25:ℝ)*u^2)) ≤ 2400 ∧
    (∫ u in (0:ℝ)..s, u^12 * Real.exp (-(11 / 25:ℝ)*u^2)) ≤ 30000 := by
  have top : Real.sqrt (Real.pi/(11 / 25))/2 ≤ 13361/10000 := by
    have root : Real.sqrt (Real.pi/(11 / 25)) ≤ 2*(13361/10000) := (Real.sqrt_le_left (by norm_num)).2 (by linarith only [certConstPi_upper])
    linarith only [root]
  have b := truncated_even_moment (by norm_num : (0:ℝ) < 11 / 25) hs top
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact (b 2).trans (by norm_num [evenMomentCap])
  · exact (b 3).trans (by norm_num [evenMomentCap])
  · exact (b 4).trans (by norm_num [evenMomentCap])
  · exact (b 5).trans (by norm_num [evenMomentCap])
  · exact (b 6).trans (by norm_num [evenMomentCap])

/-! ## 4. First-order radical identity and second-order quadratic deficit -/

/-- Asymptotic first-order normalized Bernoulli score coefficient
`c_0(p) = (2 - p) / (3 * √(2π) * (p^2 + (1 - p)^2))` (`Proposition j:external:limit`). -/
def binomialFirstOrderCoeff (p : ℝ) : ℝ :=
  (2 - p) / (3 * Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2))

/-- **Exact quadratic-deficit factorization of `esseenConstant - binomialFirstOrderCoeff p`:**
`esseenConstant - binomialFirstOrderCoeff p = (3 + √10) * (p - pstar)^2 / (3 * √(2π) * (p^2 + (1 - p)^2))`
for every `p : ℝ`. -/
theorem esseenConstant_sub_binomialFirstOrderCoeff (p : ℝ) :
    esseenConstant - binomialFirstOrderCoeff p =
      (3 + Real.sqrt 10) * (p - pstar) ^ 2 /
        (3 * Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2)) := by
  unfold esseenConstant binomialFirstOrderCoeff pstar
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hp2q2_pos : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  field_simp [h2pi_pos.ne', hp2q2_pos.ne']
  linear_combination (30 - 24 * p - 6 * Real.sqrt 10) * hsq10

/-- Global upper bound `binomialFirstOrderCoeff p ≤ esseenConstant` for all `p : ℝ`. -/
theorem binomialFirstOrderCoeff_le_esseenConstant (p : ℝ) :
    binomialFirstOrderCoeff p ≤ esseenConstant := by
  have hsub := esseenConstant_sub_binomialFirstOrderCoeff p
  have hp2q2_pos : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have hnn :
      0 ≤ (3 + Real.sqrt 10) * (p - pstar) ^ 2 /
        (3 * Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2)) := by positivity
  linarith

/-- Equality characterization `binomialFirstOrderCoeff p = esseenConstant ↔ p = pstar`. -/
theorem binomialFirstOrderCoeff_eq_esseenConstant_iff (p : ℝ) :
    binomialFirstOrderCoeff p = esseenConstant ↔ p = pstar := by
  constructor
  · intro heq
    have hsub := esseenConstant_sub_binomialFirstOrderCoeff p
    rw [heq, sub_self] at hsub
    have hp2q2_pos : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hden_pos : 0 < 3 * Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2) := by positivity
    have hnum_zero : (3 + Real.sqrt 10) * (p - pstar) ^ 2 = 0 := by
      have := (div_eq_zero_iff.mp hsub.symm).resolve_right hden_pos.ne'
      exact this
    have h310_pos : 0 < 3 + Real.sqrt 10 := by positivity
    have hsq_zero : (p - pstar) ^ 2 = 0 := (mul_eq_zero.mp hnum_zero).resolve_left h310_pos.ne'
    nlinarith
  · rintro rfl
    have hsub := esseenConstant_sub_binomialFirstOrderCoeff pstar
    rw [sub_self] at hsub
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div] at hsub
    linarith

/-- Quantitative off-critical reserve: for `p ∈ [1 / 5, 83 / 200]` or `p ∈ [423 / 1000, 4 / 5]`,
`binomialFirstOrderCoeff p ≤ esseenConstant - 17 / 1000000`. -/
theorem binomialFirstOrderCoeff_le_esseenConstant_sub_off_critical {p : ℝ}
    (hp_range : p ∈ Icc (1 / 5 : ℝ) (4 / 5))
    (hp_off : p ≤ 83 / 200 ∨ 423 / 1000 ≤ p) :
    binomialFirstOrderCoeff p ≤ esseenConstant - 17 / 1000000 := by
  have hsub := esseenConstant_sub_binomialFirstOrderCoeff p
  have hsq10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hsqrt10_nn : 0 ≤ Real.sqrt 10 := Real.sqrt_nonneg 10
  have hsqrt10_lo : (31622 / 10000 : ℝ) < Real.sqrt 10 := by nlinarith
  have hsqrt10_hi : Real.sqrt 10 < (31623 / 10000 : ℝ) := by nlinarith
  have hpstar_lo : (4188 / 10000 : ℝ) < pstar := by unfold pstar; linarith
  have hpstar_hi : pstar < (4189 / 10000 : ℝ) := by unfold pstar; linarith
  have hdiff_sq : (38 / 10000 : ℝ) ^ 2 ≤ (p - pstar) ^ 2 := by
    rcases hp_off with hle | hge
    · have : p - pstar ≤ -(38 / 10000 : ℝ) := by linarith
      nlinarith
    · have : (41 / 10000 : ℝ) ≤ p - pstar := by linarith
      nlinarith
  have hp2q2_le : p ^ 2 + (1 - p) ^ 2 ≤ 17 / 25 := by
    nlinarith [hp_range.1, hp_range.2]
  have hp2q2_pos : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
  have h2pi_hi : Real.sqrt (2 * Real.pi) < 251 / 100 := by
    have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
    nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
  have hden_le :
      3 * Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2) ≤ 3 * (251 / 100) * (17 / 25) := by
    have h1 : 3 * Real.sqrt (2 * Real.pi) ≤ 3 * (251 / 100) := by linarith
    exact mul_le_mul h1 hp2q2_le hp2q2_pos.le (by norm_num)
  have hnum_ge : (616 / 100 : ℝ) * (38 / 10000) ^ 2 ≤ (3 + Real.sqrt 10) * (p - pstar) ^ 2 :=
    mul_le_mul (by linarith) hdiff_sq (by norm_num) (by positivity)
  have hquot_ge :
      (17 / 1000000 : ℝ) ≤
        (3 + Real.sqrt 10) * (p - pstar) ^ 2 /
          (3 * Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2)) := by
    have hden_pos : 0 < 3 * Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2) := by positivity
    calc
      (17 / 1000000 : ℝ)
        ≤ (616 / 100 : ℝ) * (38 / 10000) ^ 2 / (3 * (251 / 100) * (17 / 25)) := by norm_num
      _ ≤ (616 / 100 : ℝ) * (38 / 10000) ^ 2 /
            (3 * Real.sqrt (2 * Real.pi) * (p ^ 2 + (1 - p) ^ 2)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
      _ ≤ _ := div_le_div_of_nonneg_right hnum_ge hden_pos.le
  linarith [hsub, hquot_ge]

/-- Numerator quadratic polynomial of the `O(1 / n)` central binomial deficit:
`binomialSecondOrderDeficit p δ = (1 - p) / 2 * δ^2 + (5 - 7 * p + p^2) / 12 * δ + (46 - 69 * p + 21 * p^2 + p^3) / 540`. -/
def binomialSecondOrderDeficit (p δ : ℝ) : ℝ :=
  (1 - p) / 2 * δ ^ 2 + (5 - 7 * p + p ^ 2) / 12 * δ +
    (46 - 69 * p + 21 * p ^ 2 + p ^ 3) / 540

/-- Exact completed-square identity for `(1 - p) * binomialSecondOrderDeficit p δ`. -/
theorem one_sub_mul_binomialSecondOrderDeficit (p δ : ℝ) :
    (1 - p) * binomialSecondOrderDeficit p δ =
      ((1 - p) * δ + (5 - 7 * p + p ^ 2) / 12) ^ 2 / 2 +
        (-7 + 130 * p - 165 * p ^ 2 + 50 * p ^ 3 - 23 * p ^ 4) / 4320 := by
  unfold binomialSecondOrderDeficit
  ring

private theorem binomialSecondOrderDiscriminant_ge {p : ℝ}
    (hp : p ∈ Icc (1 / 5 : ℝ) (4 / 5)) :
    (37 / 5 : ℝ) ≤ -7 + 130 * p - 165 * p ^ 2 + 50 * p ^ 3 - 23 * p ^ 4 ∧
      ((1 - p ≤ 1 / 2 ∧ (37 / 5 : ℝ) ≤ -7 + 130 * p - 165 * p ^ 2 + 50 * p ^ 3 - 23 * p ^ 4) ∨
        (1 - p ≤ 4 / 5 ∧ (11 : ℝ) ≤ -7 + 130 * p - 165 * p ^ 2 + 50 * p ^ 3 - 23 * p ^ 4)) := by
  set t : ℝ := p - 1 / 2
  have hpoly :
      -7 + 130 * p - 165 * p ^ 2 + 50 * p ^ 3 - 23 * p ^ 4 =
        345 / 16 - 9 * t - 249 / 2 * t ^ 2 + 4 * t ^ 3 - 23 * t ^ 4 := by
    dsimp [t]; ring
  rw [hpoly]
  have ht_lo : -(3 / 10 : ℝ) ≤ t := by dsimp [t]; linarith [hp.1]
  have ht_hi : t ≤ 3 / 10 := by dsimp [t]; linarith [hp.2]
  have ht2 : t ^ 2 ≤ 9 / 100 := by nlinarith
  have ht4 : t ^ 4 ≤ 81 / 10000 := by nlinarith [sq_nonneg t]
  rcases le_total t 0 with ht0 | ht0
  · have ht3_lo : -(27 / 1000 : ℝ) ≤ t ^ 3 := by nlinarith [sq_nonneg (t + 3 / 10)]
    have h11 : (11 : ℝ) ≤ 345 / 16 - 9 * t - 249 / 2 * t ^ 2 + 4 * t ^ 3 - 23 * t ^ 4 := by
      rcases le_total t (-(1 / 5 : ℝ)) with ht15 | ht15
      · linarith
      · have ht2' : t ^ 2 ≤ 1 / 25 := by nlinarith
        linarith
    exact ⟨by linarith, Or.inr ⟨by linarith [hp.1], h11⟩⟩
  · have ht3_nn : 0 ≤ t ^ 3 := pow_nonneg ht0 3
    have h74 : (37 / 5 : ℝ) ≤ 345 / 16 - 9 * t - 249 / 2 * t ^ 2 + 4 * t ^ 3 - 23 * t ^ 4 := by
      linarith
    exact ⟨h74, Or.inl ⟨by dsimp [t] at ht0; linarith, h74⟩⟩

/-- **Global strict positivity `3 / 1000 ≤ binomialSecondOrderDeficit p δ`** across all
`p ∈ [1 / 5, 4 / 5]` and all real phases `δ : ℝ`. -/
theorem binomialSecondOrderDeficit_ge_three_thousandths {p : ℝ}
    (hp : p ∈ Icc (1 / 5 : ℝ) (4 / 5)) (δ : ℝ) :
    (3 / 1000 : ℝ) ≤ binomialSecondOrderDeficit p δ := by
  have hq_pos : 0 < 1 - p := by linarith [hp.2]
  have hcs := one_sub_mul_binomialSecondOrderDeficit p δ
  have hsq_nn : 0 ≤ ((1 - p) * δ + (5 - 7 * p + p ^ 2) / 12) ^ 2 / 2 := by positivity
  obtain ⟨_, hcases⟩ := binomialSecondOrderDiscriminant_ge hp
  rw [← mul_le_mul_iff_right₀ hq_pos]
  rcases hcases with ⟨hq_half, hd⟩ | ⟨hq_45, hd⟩ <;> linarith

/-! ## 5. Quantitative `O(1 / n^2)` prefactor, core, and tail bounds -/

/-- Second-order `1 / n` coefficient in `log (binomialBetaPrefactor p n j)` for `δ = j - n * p`:
`-(6 * δ * (δ + 1) + 1 - p * (1 - p)) / (12 * p * (1 - p))`. -/
def binomialPrefactorLP2 (p δ : ℝ) : ℝ :=
  -(6 * δ * (δ + 1) + 1 - p * (1 - p)) / (12 * p * (1 - p))

-- A pointwise exponential lower bound propagates to the right of its base point.
private theorem mul_le_exp_on_ray {a t k : ℝ} (ha : 1 ≤ a) (hat : a ≤ t)
    (hk : 0 ≤ k) (h : k*a ≤ Real.exp a) : k*t ≤ Real.exp t := by
  have shift : 1+(t-a) ≤ Real.exp (t-a) := by linarith only [Real.add_one_le_exp (t-a)]
  have prod := mul_le_mul h shift (by linarith only [hat]) (Real.exp_pos _).le
  rw [← Real.exp_add, show a+(t-a) = t by ring] at prod
  nlinarith only [prod, mul_nonneg hk (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hat))]

-- At either stationary cutoff M = c n^(1/8), M² ≥ 90. The exponential
-- bounds below grow as n² and n³, respectively. The latter also absorbs
-- the degree-eight polynomial in the truncated Gaussian moment.
private theorem stationary_scale_tails {n : ℕ} {c : ℝ} (hn : 0 < n) (hc : 3 ≤ c)
    (hM : 90 ≤ (c*fourthSqrt n^2)^2) :
    let M := c*fourthSqrt n^2
    Real.exp (-(1/4:ℝ)*M^2) ≤ (1/7:ℝ)/(n:ℝ)^2 ∧
    (M^8+8*M^6+48*M^4+192*M^2+384)*Real.exp (-M^2/2) ≤ (1/1000:ℝ)/(n:ℝ)^2 := by
  have c0 : 0 ≤ c := by linarith only [hc]
  have c2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hc 2
  have c8 : 7 ≤ (5*c^2/32)^8 :=
    (by norm_num : (7:ℝ) ≤ (5*3^2/32:ℝ)^8).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [c2]) 8)
  have c16 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hc 16
  have c12 : 1100*c^8 ≤ (10*c^2/24)^12 := by
    have v : (1100:ℝ) ≤ (10/24:ℝ)^12*c^16 := by linarith only [c16]
    linarith only [mul_le_mul_of_nonneg_right v (pow_nonneg c0 8)]
  let M := c*fourthSqrt n^2
  have h16 := fourthSqrt_pow_sixteen n
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  change 90 ≤ M^2 at hM
  constructor
  · let t := M^2/32
    have base : 5*(45/16:ℝ) ≤ Real.exp (45/16:ℝ) := by
      have sum := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 45/16) 7
      norm_num [Finset.sum_range_succ,Nat.factorial] at sum
      linarith only [sum]
    have lower := mul_le_exp_on_ray (by norm_num : (1:ℝ) ≤ 45/16)
      (by dsimp [t]; linarith only [hM] : 45/16 ≤ t) (by norm_num) base
    have h := pow_le_pow_left₀ (show 0 ≤ 5*t by dsimp [t]; positivity) lower 8
    rw [← Real.exp_nat_mul,show (8:ℕ)*t=(1/4:ℝ)*M^2 by dsimp [t];norm_num;ring] at h
    have eq : (5*t)^8 = (5*c^2/32)^8*(n:ℝ)^2 := by rw [← h16]; dsimp [t,M];ring
    rw [eq] at h
    have maj := (mul_le_mul_of_nonneg_right c8 (sq_nonneg (n:ℝ))).trans h
    change Real.exp (-(1/4:ℝ)*M^2) ≤ _
    rw [show -(1/4:ℝ)*M^2 = -((1/4:ℝ)*M^2) by ring,Real.exp_neg,
      show (1/7:ℝ)/(n:ℝ)^2=(7*(n:ℝ)^2)⁻¹ by ring]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr maj
  · have rt : M^8+8*M^6+48*M^4+192*M^2+384 ≤ (11/10:ℝ)*M^8 := by
      nlinarith only [hM,mul_le_mul_of_nonneg_right hM (sq_nonneg M),
        mul_le_mul_of_nonneg_right hM (pow_nonneg (show 0 ≤ M by dsimp [M]; positivity) 4),
        mul_le_mul_of_nonneg_right hM (pow_nonneg (show 0 ≤ M by dsimp [M]; positivity) 6)]
    let t := M^2/24
    have base : 10*(15/4:ℝ) ≤ Real.exp (15/4:ℝ) := by
      have sum := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 15/4) 8
      norm_num [Finset.sum_range_succ,Nat.factorial] at sum
      linarith only [sum]
    have lower := mul_le_exp_on_ray (by norm_num : (1:ℝ) ≤ 15/4)
      (by dsimp [t]; linarith only [hM] : 15/4 ≤ t) (by norm_num) base
    have h := pow_le_pow_left₀ (show 0 ≤ 10*t by dsimp [t]; positivity) lower 12
    rw [← Real.exp_nat_mul,show (12:ℕ)*t = M^2/2 by dsimp [t];ring] at h
    have eq : (10*t)^12 = (10*c^2/24)^12*(n:ℝ)^3 := by rw [← h16]; dsimp [t,M];ring
    rw [eq] at h
    have maj := (mul_le_mul_of_nonneg_right c12 (pow_nonneg np.le 3)).trans h
    have m8 : M^8=c^8*(n:ℝ) := by rw [← h16];dsimp [M];ring
    rw [m8] at rt
    change (M^8+8*M^6+48*M^4+192*M^2+384)*Real.exp (-M^2/2) ≤ _
    rw [show -M^2/2 = -(M^2/2) by ring,Real.exp_neg,← div_eq_mul_inv,
      div_le_div_iff₀ (Real.exp_pos _) (sq_pos_of_pos np)]
    rw [m8]
    linarith only [maj,mul_le_mul_of_nonneg_right rt (sq_nonneg (n:ℝ))]

private theorem scale_bounds_from_10000 {n : ℕ} (hn : 10000 ≤ n) :
    let s := fourthSqrt n
    100 ≤ Real.sqrt (n : ℝ) ∧ 10 ≤ s^4 ∧ 3 ≤ s^2 ∧ 30 ≤ s^6 ∧
      (3*s^2)/Real.sqrt (n:ℝ) ≤ 1/10 ∧
      Real.exp (-(9/4:ℝ)*s^4) ≤ (1/7:ℝ)/(n:ℝ)^2 ∧
      ((3*s^2)^8 + 8*(3*s^2)^6 + 48*(3*s^2)^4 + 192*(3*s^2)^2 + 384) *
        Real.exp (-(3*s^2)^2/2) ≤ (1/1000:ℝ)/(n:ℝ)^2 := by
  dsimp only
  set s := fourthSqrt n
  have nr : (10000:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith only [nr]
  have sp : 0 < s := fourthSqrt_pos (by omega)
  have h16 : s^16 = (n:ℝ) := fourthSqrt_pow_sixteen n
  have h8 : s^8 = Real.sqrt (n:ℝ) := fourthSqrt_pow_eight n
  have h4 : 10 ≤ s^4 := by
    by_contra! h
    have l := pow_lt_pow_left₀ h (pow_nonneg sp.le 4) (by decide : 4 ≠ 0)
    rw [← pow_mul] at l
    norm_num [h16] at l
    omega
  have h2 : 3 ≤ s^2 := by
    by_contra! h
    have l := pow_lt_pow_left₀ h (sq_nonneg s) (by decide : 2 ≠ 0)
    nlinarith only [l,h4]
  have h6 : 30 ≤ s^6 := by
    linarith only [mul_le_mul h4 h2 (by norm_num) (pow_nonneg sp.le 4)]
  have tails := stationary_scale_tails (n:=n) (c:=(3:ℝ)) (by omega) (by norm_num)
    (by linarith only [h4])
  refine ⟨Real.le_sqrt_of_sq_le (by linarith only [nr]),h4,h2,h6,?_,?_,tails.2⟩
  · rw [← h8, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h6 (sq_nonneg s)]
  · convert tails.1 using 2; ring

private theorem scale_bounds_from_4900 {n : ℕ} (hn : 4900 ≤ n) :
    let s := fourthSqrt n
    70 ≤ Real.sqrt (n : ℝ) ∧ 83/10 ≤ s^4 ∧ 57/20 ≤ s^2 ∧ 70/3 ≤ s^6 ∧
      ((10/3:ℝ)*s^2)/Real.sqrt (n:ℝ) ≤ 1/7 ∧
      Real.exp (-(1/4:ℝ)*((10/3:ℝ)*s^2)^2) ≤ (1/7:ℝ)/(n:ℝ)^2 ∧
      (((10/3:ℝ)*s^2)^8 + 8*((10/3:ℝ)*s^2)^6 + 48*((10/3:ℝ)*s^2)^4 + 192*((10/3:ℝ)*s^2)^2 + 384) *
        Real.exp (-((10/3:ℝ)*s^2)^2/2) ≤ (1/1000:ℝ)/(n:ℝ)^2 := by
  dsimp only
  set s := fourthSqrt n
  have nr : (4900:ℝ) ≤ n := by exact_mod_cast hn
  have np : 0 < (n:ℝ) := by linarith only [nr]
  have sp : 0 < s := fourthSqrt_pos (by omega)
  have h16 : s^16 = (n:ℝ) := fourthSqrt_pow_sixteen n
  have h8 : s^8 = Real.sqrt (n:ℝ) := fourthSqrt_pow_eight n
  have h4 : 83/10 ≤ s^4 := by
    by_contra! h
    have l := pow_lt_pow_left₀ h (pow_nonneg sp.le 4) (by decide : 4 ≠ 0)
    rw [← pow_mul] at l
    norm_num [h16] at l
    linarith only [nr,l]
  have h2 : 57/20 ≤ s^2 := by
    by_contra! h
    have l := pow_lt_pow_left₀ h (sq_nonneg s) (by decide : 2 ≠ 0)
    nlinarith only [l,h4]
  have h6 : 70/3 ≤ s^6 := by
    linarith only [mul_le_mul h4 h2 (by norm_num) (pow_nonneg sp.le 4)]
  have tails := stationary_scale_tails (n:=n) (c:=(10/3:ℝ)) (by omega) (by norm_num)
    (by linarith only [h4])
  refine ⟨Real.le_sqrt_of_sq_le (by linarith only [nr]),h4,h2,h6,?_,?_,tails.2⟩
  · rw [← h8, div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right h6 (sq_nonneg s)]
  · exact tails.1

-- A fixed cutoff of 9.5 lies just above the minimum squared cutoff 90
-- for the Gaussian tail lemma. It covers the entire overlap up to 4,900.
private theorem stationary_scale_fixed_from_2500 {n : ℕ} (hn : 2500 ≤ n) (htop : n ≤ 4900) :
    50 ≤ Real.sqrt (n:ℝ) ∧ (19/2)/Real.sqrt (n:ℝ) ≤ 19/100 ∧
      Real.exp (-(1/4:ℝ)*(19/2)^2) ≤ (1/7:ℝ)/(n:ℝ)^2 ∧
      (((19/2:ℝ)^8+8*(19/2)^6+48*(19/2)^4+192*(19/2)^2+384)*Real.exp (-(19/2)^2/2))
        ≤ (1/1000:ℝ)/(n:ℝ)^2 := by
  have nr : (2500:ℝ) ≤ n := by exact_mod_cast hn
  have root : 50 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [nr])
  have pos := fourthSqrt_pos (by omega : 0 < n)
  have h : fourthSqrt n^2 ≤ 3 := by
    by_contra! bad
    have q := pow_lt_pow_left₀ bad (by norm_num : (0:ℝ) ≤ 3) (by decide : 8 ≠ 0)
    rw [← pow_mul,show 2*8=16 by decide,fourthSqrt_pow_sixteen] at q
    have hi : (n:ℝ) ≤ 4900 := by exact_mod_cast htop
    linarith only [q,hi]
  let c : ℝ := (19/2)/(fourthSqrt n)^2
  have cut : c*fourthSqrt n^2 = 19/2 := div_mul_cancel₀ _ (by positivity)
  have low : 3 ≤ c := (le_div_iff₀ (by positivity)).2 (by linarith only [h])
  have tails := stationary_scale_tails (n:=n) (by omega) low (by rw [cut]; norm_num)
  rw [cut] at tails
  exact ⟨root,(div_le_iff₀ (by linarith only [root])).2 (by linarith only [root]),tails⟩

private theorem stationary_scale_fixed_from_421 {n : ℕ} (hn : 421 ≤ n) (htop : n ≤ 2916) :
    20 ≤ Real.sqrt (n:ℝ) ∧ (73/8)/Real.sqrt (n:ℝ) ≤ 46/100 ∧
      Real.exp (-(1/4:ℝ)*(73/8)^2) ≤ (1/7:ℝ)/(n:ℝ)^2 ∧
      (((73/8:ℝ)^8+8*(73/8)^6+48*(73/8)^4+192*(73/8)^2+384)*Real.exp (-(73/8)^2/2))
        ≤ (1/1000:ℝ)/(n:ℝ)^2 := by
  have low : (421:ℝ) ≤ n := by exact_mod_cast hn
  have root : 20 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [low])
  have expBound (k : ℕ) : Real.exp (-(k:ℝ)) ≤ 1/(271/100:ℝ)^k := by
    rw [Real.exp_neg,←one_div,show (k:ℝ) = k * (1:ℝ) by ring,Real.exp_nat_mul]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num)
      (by linarith only [Real.exp_one_gt_d9]) k)
  have e := (Real.exp_le_exp.mpr (show -(1/4:ℝ)*(73/8)^2 ≤ -(20:ℝ) by norm_num)).trans (expBound 20)
  have f := (Real.exp_le_exp.mpr (show -(73/8:ℝ)^2/2 ≤ -(41:ℝ) by norm_num)).trans (expBound 41)
  have nsq : (n:ℝ)^2 ≤ (2916:ℝ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg n) (by exact_mod_cast htop) 2
  have pos : 0 < (n:ℝ)^2 := sq_pos_of_pos (by linarith only [low])
  refine ⟨root,(div_le_iff₀ (by linarith only [root])).2 (by linarith only [root]),?_,?_⟩
  · apply e.trans
    exact (by norm_num : 1/(271/100:ℝ)^20 ≤ (1/7:ℝ)/(2916:ℝ)^2).trans
      (div_le_div_of_nonneg_left (by norm_num) pos nsq)
  · apply (mul_le_mul_of_nonneg_left f (by norm_num)).trans
    rw [mul_one_div]
    exact (by norm_num : (((73/8:ℝ)^8+8*(73/8)^6+48*(73/8)^4+192*(73/8)^2+384)/(271/100)^41)
      ≤ (1/1000:ℝ)/(2916:ℝ)^2).trans (div_le_div_of_nonneg_left (by norm_num) pos nsq)

private theorem stationary_scale_fixed_from_625 {n : ℕ} (hn : 625 ≤ n) (htop : n ≤ 2916) :
    25 ≤ Real.sqrt (n:ℝ) ∧ (73/8)/Real.sqrt (n:ℝ) ≤ 365/1000 ∧
      Real.exp (-(1/4:ℝ)*(73/8)^2) ≤ (1/7:ℝ)/(n:ℝ)^2 ∧
      (((73/8:ℝ)^8+8*(73/8)^6+48*(73/8)^4+192*(73/8)^2+384)*Real.exp (-(73/8)^2/2))
        ≤ (1/1000:ℝ)/(n:ℝ)^2 := by
  obtain ⟨_,_,e,g⟩ := stationary_scale_fixed_from_421 (by omega : 421 ≤ n) htop
  have N : (625:ℝ) ≤ n := by exact_mod_cast hn
  have root : 25 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [N])
  exact ⟨root,(div_le_iff₀ (by linarith only [root])).2 (by linarith only [root]),e,g⟩

private theorem stationary_scale_fixed_from_700 {n : ℕ} (hn : 700 ≤ n) (htop : n ≤ 2916) :
    2645/100 ≤ Real.sqrt (n:ℝ) ∧ (73/8)/Real.sqrt (n:ℝ) ≤ 345/1000 ∧
      Real.exp (-(1/4:ℝ)*(73/8)^2) ≤ (1/7:ℝ)/(n:ℝ)^2 ∧
      (((73/8:ℝ)^8+8*(73/8)^6+48*(73/8)^4+192*(73/8)^2+384)*Real.exp (-(73/8)^2/2))
        ≤ (1/1000:ℝ)/(n:ℝ)^2 := by
  obtain ⟨_,_,e,g⟩ := stationary_scale_fixed_from_625 (by omega : 625 ≤ n) htop
  have N : (700:ℝ) ≤ n := by exact_mod_cast hn
  have root : 2645/100 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [N])
  exact ⟨root,(div_le_iff₀ (by linarith only [root])).2 (by linarith only [root]),e,g⟩

private theorem scale_bounds_from_85000 {n : ℕ} (hn : 85000 ≤ n) :
    let s := fourthSqrt n
    291 ≤ Real.sqrt (n : ℝ) ∧
      17 ≤ s ^ 4 ∧
      103 / 25 ≤ s ^ 2 ∧
      70 ≤ s ^ 6 ∧
      (5 * s ^ 2) / Real.sqrt (n : ℝ) ≤ 5 / 70 ∧
      Real.exp (-(25 / 12 : ℝ) * s ^ 4) ≤ (1 / 7 : ℝ) / (n : ℝ) ^ 2 ∧
      ((5 * s ^ 2) ^ 8 + 8 * (5 * s ^ 2) ^ 6 + 48 * (5 * s ^ 2) ^ 4 +
          192 * (5 * s ^ 2) ^ 2 + 384) * Real.exp (-(5 * s ^ 2) ^ 2 / 2) ≤
        (1 / 1000 : ℝ) / (n : ℝ) ^ 2 := by
  dsimp only
  set s : ℝ := fourthSqrt n
  have hnR : (85000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hs_pos : 0 < s := fourthSqrt_pos (by omega)
  have hs_nn : 0 ≤ s := hs_pos.le
  have hs16 : s ^ 16 = (n : ℝ) := fourthSqrt_pow_sixteen n
  have hs8 : s ^ 8 = Real.sqrt (n : ℝ) := fourthSqrt_pow_eight n
  have hsqrt_ge : (291 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have h1 : (291 : ℝ) ^ 2 ≤ (n : ℝ) := by linarith
    simpa using Real.sqrt_le_sqrt h1
  have hs4_ge : (17 : ℝ) ≤ s ^ 4 := by
    by_contra hlt
    have hlt' : s ^ 4 < 17 := lt_of_not_ge hlt
    have hp : (s ^ 4) ^ 4 < (17 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt' (by positivity) (by norm_num)
    have heq : (s ^ 4) ^ 4 = (n : ℝ) := by rw [← hs16]; ring
    rw [heq] at hp
    norm_num at hp
    linarith
  have hs2_ge : (103 / 25 : ℝ) ≤ s ^ 2 := by
    by_contra hlt
    have hlt' : s ^ 2 < 103 / 25 := lt_of_not_ge hlt
    have hp : (s ^ 2) ^ 2 < (103 / 25 : ℝ) ^ 2 := pow_lt_pow_left₀ hlt' (by positivity) (by norm_num)
    have heq : (s ^ 2) ^ 2 = s ^ 4 := by ring
    rw [heq] at hp
    norm_num at hp
    linarith
  have hs6_ge : (70 : ℝ) ≤ s ^ 6 := by
    have heq : s ^ 6 = s ^ 4 * s ^ 2 := by ring
    rw [heq]
    exact (by norm_num : (70:ℝ) ≤ 17 * (103/25)).trans (mul_le_mul hs4_ge hs2_ge (by norm_num) (by positivity))
  have hratio : (5 * s ^ 2) / Real.sqrt (n : ℝ) ≤ 5 / 70 := by
    rw [← hs8, div_le_div_iff₀ (by positivity) (by norm_num)]
    have heq : s ^ 8 = s ^ 6 * s ^ 2 := by ring
    rw [heq]
    nlinarith [show 0 ≤ s ^ 2 by positivity]
  have hexp1 : Real.exp (-(25 / 12 : ℝ) * s ^ 4) ≤ (1 / 7 : ℝ) / (n : ℝ) ^ 2 := by
    let t := (25/96:ℝ) * s^4
    have ht : 4 ≤ t := by dsimp [t]; linarith only [hs4_ge]
    have htpos : 0 ≤ t := by linarith
    have sum := Real.sum_le_exp_of_nonneg htpos 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at sum
    norm_num at sum
    have lower : 5*t ≤ Real.exp t := by
      have sq := mul_le_mul_of_nonneg_right ht htpos
      have cube := mul_le_mul_of_nonneg_right ht (sq_nonneg t)
      linarith only [sum,sq,cube,ht]
    have power := pow_le_pow_left₀ (by positivity) lower 8
    rw [← Real.exp_nat_mul] at power
    have expArg : (8:ℝ)*t = (25/12)*s^4 := by dsimp [t]; ring
    norm_num only [Nat.cast_ofNat] at power
    rw [expArg] at power
    have ident : (5*t)^8 = (125/96:ℝ)^8 * (s^16)^2 := by dsimp [t]; ring
    rw [ident,hs16] at power
    have hn2_le := mul_le_mul_of_nonneg_right (by norm_num : (7:ℝ) ≤ (125/96:ℝ)^8) (sq_nonneg (n:ℝ))
    have hprod := mul_le_mul_of_nonneg_left (hn2_le.trans power)
      (show 0 ≤ Real.exp (-(25 / 12 : ℝ) * s ^ 4) by positivity)
    rw [← Real.exp_add, show -(25 / 12 : ℝ) * s ^ 4 + (25 / 12 : ℝ) * s ^ 4 = 0 by ring,
      Real.exp_zero] at hprod
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hexp2 :
      ((5 * s ^ 2) ^ 8 + 8 * (5 * s ^ 2) ^ 6 + 48 * (5 * s ^ 2) ^ 4 +
          192 * (5 * s ^ 2) ^ 2 + 384) * Real.exp (-(5 * s ^ 2) ^ 2 / 2) ≤
        (1 / 1000 : ℝ) / (n : ℝ) ^ 2 := by
    have hs1 : 1 ≤ s := by nlinarith [hs2_ge]
    have hpoly_le :
        (5 * s ^ 2) ^ 8 + 8 * (5 * s ^ 2) ^ 6 + 48 * (5 * s ^ 2) ^ 4 +
            192 * (5 * s ^ 2) ^ 2 + 384 ≤ (2 ^ 25 : ℝ) * s ^ 16 := by
      have hs12 : s ^ 12 ≤ s ^ 16 := pow_le_pow_right₀ hs1 (by norm_num)
      have hs8_16 : s ^ 8 ≤ s ^ 16 := pow_le_pow_right₀ hs1 (by norm_num)
      have hs4_16 : s ^ 4 ≤ s ^ 16 := pow_le_pow_right₀ hs1 (by norm_num)
      have h1_16 : (1 : ℝ) ≤ s ^ 16 := one_le_pow₀ hs1
      ring_nf
      linarith
    let t := (25/16:ℝ) * s^4
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have hsum := Real.sum_le_exp_of_nonneg ht 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    have low : t^3/6 ≤ Real.exp t := by linarith only [hsum,ht,sq_nonneg t]
    have hp8 := pow_le_pow_left₀ (by positivity) low 8
    rw [← Real.exp_nat_mul] at hp8
    norm_num only [Nat.cast_ofNat] at hp8
    rw [show 8*t = (5*s^2)^2/2 by dsimp [t]; ring] at hp8
    have heq : (t^3/6)^8 = ((25/16:ℝ)^24/6^8) * ((s^16)^3) * (s^16)^3 := by dsimp [t]; ring
    rw [heq,hs16] at hp8
    have hcoef := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 85000) hnR 3)
      (by norm_num : (0:ℝ) ≤ (25/16:ℝ)^24/6^8)
    have hc : (1000*2^25:ℝ) ≤ ((25/16:ℝ)^24/6^8)*(n:ℝ)^3 :=
      le_trans (by norm_num) hcoef
    have hbig : 1000 * ((2 ^ 25 : ℝ) * s ^ 16) * (n : ℝ) ^ 2 ≤
        ((25/16:ℝ)^24/6^8) * (n:ℝ)^3 * (n:ℝ)^3 := by
      rw [hs16]
      linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg hnR_pos.le 3)]
    have hexp_rew : -(5 * s ^ 2) ^ 2 / 2 = -((5 * s ^ 2) ^ 2 / 2) := by ring
    have hprod := mul_le_mul_of_nonneg_left (hbig.trans hp8)
      (show 0 ≤ Real.exp (-((5 * s ^ 2) ^ 2 / 2)) by positivity)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
    rw [hexp_rew, le_div_iff₀ (by positivity)]
    have hm := mul_le_mul_of_nonneg_right hpoly_le
      (mul_nonneg (Real.exp_pos (-((5 * s ^ 2) ^ 2 / 2))).le (sq_nonneg (n : ℝ)))
    nlinarith
  exact ⟨hsqrt_ge, hs4_ge, hs2_ge, hs6_ge, hratio, hexp1, hexp2⟩

private theorem abs_shifted_log_one_add_quad_le {W a d_abs : ℝ}
    (hW : 1000 ≤ W) (hd : |a| ≤ d_abs) (hd_hi : d_abs ≤ 3) :
    |-(W + a + 1 / 2) * Real.log (1 + a / W) + a - (-a * (a + 1) / (2 * W))| ≤
      ((21 / 50 : ℝ) * d_abs ^ 3 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2) / W ^ 2 := by
  have hW_pos : 0 < W := by linarith
  have hd_nn : 0 ≤ d_abs := (abs_nonneg a).trans hd
  set z : ℝ := a / W
  have hz_abs : |z| ≤ d_abs / W := by
    dsimp [z]; rw [abs_div, abs_of_pos hW_pos]; exact div_le_div_of_nonneg_right hd hW_pos.le
  have hz_small : |z| ≤ 3 / 1000 := by
    refine hz_abs.trans ?_
    rw [div_le_div_iff₀ hW_pos (by norm_num)]
    nlinarith
  have hz_mem : z ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have h := abs_le.mp hz_small
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_add_cubic_bounds hz_mem
  have hlog_rem : |Real.log (1 + z) - (z - z ^ 2 / 2)| ≤ (2 / 5 : ℝ) * |z| ^ 3 := by
    let r := Real.log (1 + z) - (z - z ^ 2 / 2 + z ^ 3 / 3)
    have hr_abs : |r| ≤ (1 / 2 : ℝ) * z ^ 4 := by
      dsimp only [r]
      exact abs_le.mpr ⟨by linarith only [hlog_lo], by linarith only [hlog_hi, show 0 ≤ z ^ 4 by positivity]⟩
    have hz4_eq : z ^ 4 = |z| * |z| ^ 3 := by
      calc
        z ^ 4 = (z ^ 2) ^ 2 := by ring
        _ = (|z| ^ 2) ^ 2 := by rw [sq_abs]
        _ = |z| * |z| ^ 3 := by ring
    have hz3_abs : |z ^ 3 / 3| = |z| ^ 3 / 3 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hsplit : Real.log (1 + z) - (z - z ^ 2 / 2) = r + z ^ 3 / 3 := by dsimp [r]; ring
    rw [hsplit]
    have htri := abs_add_le r (z ^ 3 / 3)
    rw [hz3_abs] at htri
    rw [hz4_eq] at hr_abs
    have hm := mul_le_mul_of_nonneg_right hz_small (show 0 ≤ |z| ^ 3 by positivity)
    linarith
  have halg :
      -(W + a + 1 / 2) * Real.log (1 + z) + a - (-a * (a + 1) / (2 * W)) =
        -(W + a + 1 / 2) * (Real.log (1 + z) - (z - z ^ 2 / 2)) +
          (a + 1 / 2) * (z ^ 2 / 2) := by
    dsimp [z]
    field_simp [hW_pos.ne']
    ring
  rw [halg]
  have hW_coeff : |-(W + a + 1 / 2)| ≤ (21 / 20 : ℝ) * W := by
    have ha_bounds := abs_le.mp (hd.trans hd_hi)
    rw [abs_neg, abs_of_pos (by linarith)]
    linarith
  have hz3_le : |z| ^ 3 ≤ d_abs ^ 3 / W ^ 3 := by
    calc
      |z| ^ 3 ≤ (d_abs / W) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz_abs 3
      _ = d_abs ^ 3 / W ^ 3 := div_pow _ _ 3
  have hz2_le : z ^ 2 ≤ d_abs ^ 2 / W ^ 2 := by
    calc
      z ^ 2 = |z| ^ 2 := (sq_abs z).symm
      _ ≤ (d_abs / W) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz_abs 2
      _ = d_abs ^ 2 / W ^ 2 := div_pow _ _ 2
  have hterm1 :
      |-(W + a + 1 / 2) * (Real.log (1 + z) - (z - z ^ 2 / 2))| ≤
        (21 / 50 : ℝ) * d_abs ^ 3 / W ^ 2 := by
    rw [abs_mul]
    calc
      |-(W + a + 1 / 2)| * |Real.log (1 + z) - (z - z ^ 2 / 2)|
        ≤ ((21 / 20 : ℝ) * W) * ((2 / 5 : ℝ) * (d_abs ^ 3 / W ^ 3)) :=
          mul_le_mul hW_coeff
            (hlog_rem.trans (mul_le_mul_of_nonneg_left hz3_le (by norm_num)))
            (abs_nonneg _) (by positivity)
      _ = (21 / 50 : ℝ) * d_abs ^ 3 / W ^ 2 := by field_simp [hW_pos.ne']; ring
  have hterm2 :
      |(a + 1 / 2) * (z ^ 2 / 2)| ≤ (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2 / W ^ 2 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ z ^ 2 / 2 by positivity)]
    have ha12 : |a + 1 / 2| ≤ d_abs + 1 / 2 :=
      (abs_add_le a (1 / 2)).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)
    calc
      |a + 1 / 2| * (z ^ 2 / 2) ≤ (d_abs + 1 / 2) * (d_abs ^ 2 / W ^ 2 / 2) :=
        mul_le_mul ha12 (div_le_div_of_nonneg_right hz2_le (by norm_num))
          (by positivity) (by positivity)
      _ = (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2 / W ^ 2 := by ring
  have htri := abs_add_le (-(W + a + 1 / 2) * (Real.log (1 + z) - (z - z ^ 2 / 2)))
    ((a + 1 / 2) * (z ^ 2 / 2))
  have hadd_div :
      (21 / 50 : ℝ) * d_abs ^ 3 / W ^ 2 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2 / W ^ 2 =
        ((21 / 50 : ℝ) * d_abs ^ 3 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2) / W ^ 2 := by ring
  linarith

private def prefactorErrConst (p_lo p_hi d_abs d1_abs LP2_hi : ℝ) : ℝ :=
  let q_lo := 1 - p_hi
  let stirl := (1 / 144 : ℝ) * (1 + (21 / 20) / p_lo ^ 2 + (21 / 20) / q_lo ^ 2) +
    (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2) + d1_abs / (12 * q_lo ^ 2))
  let log_p := ((21 / 50 : ℝ) * d_abs ^ 3 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2) / p_lo ^ 2
  let log_q := ((21 / 50 : ℝ) * d1_abs ^ 3 + (1 / 2 : ℝ) * (d1_abs + 1 / 2) * d1_abs ^ 2) / q_lo ^ 2
  stirl + log_p + log_q + (LP2_hi + 1 / 50) ^ 2

private theorem log_binomialBetaPrefactor_split {p : ℝ} {n j : ℕ}
    (hp_pos : 0 < p) (hp_lt : p < 1) (hj_pos : 0 < j) (hjn : j+2 ≤ n) :
    let q := 1-p
    let δ := (j:ℝ)-(n:ℝ)*p
    let m := n-1-j
    (Real.log (binomialBetaPrefactor p n j) =
        (stirlingLogRemainder n - stirlingLogRemainder j - stirlingLogRemainder m) +
          (-((n : ℝ) * p + δ + 1 / 2) * Real.log (1 + δ / ((n : ℝ) * p)) + δ) +
          (-((n : ℝ) * q + -(1 + δ) + 1 / 2) * Real.log (1 + -(1 + δ) / ((n : ℝ) * q)) + -(1 + δ))) ∧
    binomialPrefactorLP2 p δ / (n : ℝ) =
        (1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * ((n : ℝ) * q))) +
          (-δ * (δ + 1) / (2 * ((n : ℝ) * p))) +
          (-(-(1 + δ)) * (-(1 + δ) + 1) / (2 * ((n : ℝ) * q))) := by
  let q := 1-p
  let δ := (j:ℝ)-(n:ℝ)*p
  let m := n-1-j
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0:ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hm_pos : 0 < m := by dsimp [m];omega
  have hj_le_pred : j ≤ n-1 := by omega
  have hjR_pos : (0:ℝ) < j := Nat.cast_pos.mpr hj_pos
  have hmR_pos : (0:ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hq_def : q = 1-p := rfl
  have hq_pos : 0 < q := sub_pos.mpr hp_lt
  have hmR_eq : (m:ℝ) = (n:ℝ)*q-(1+δ) := by
    dsimp only [m,q,δ]
    rw [Nat.cast_sub hj_le_pred, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hchoose_eq :
      (n : ℝ) * ((n - 1).choose j : ℝ) =
        (n.factorial : ℝ) / ((j.factorial : ℝ) * (m.factorial : ℝ)) := by
    have hfact_nat : n * (n - 1).choose j * (j.factorial * m.factorial) = n.factorial := by
      have hc := Nat.choose_mul_factorial_mul_factorial hj_le_pred
      calc
        n * (n - 1).choose j * (j.factorial * m.factorial) =
            n * ((n - 1).choose j * j.factorial * m.factorial) := by ring
        _ = n * (n - 1).factorial := by rw [hc]
        _ = n.factorial := Nat.mul_factorial_pred hn_pos.ne'
    have hjf : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    rw [eq_div_iff (mul_pos hjf hmf).ne']
    exact_mod_cast hfact_nat
  have hlog_eq :
      Real.log (binomialBetaPrefactor p n j) =
        (stirlingLogRemainder n - stirlingLogRemainder j - stirlingLogRemainder m) +
          (-((n : ℝ) * p + δ + 1 / 2) * Real.log (1 + δ / ((n : ℝ) * p)) + δ) +
          (-((n : ℝ) * q + -(1 + δ) + 1 / 2) * Real.log (1 + -(1 + δ) / ((n : ℝ) * q)) + -(1 + δ)) := by
    have hjf : (0 : ℝ) < (j.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos j)
    have hmf : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have hnf : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hj_rat : 1 + δ / ((n : ℝ) * p) = (j : ℝ) / ((n : ℝ) * p) := by
      dsimp [δ]; field_simp [hnR_pos.ne', hp_pos.ne']; ring
    have hm_rat : 1 + -(1 + δ) / ((n : ℝ) * q) = (m : ℝ) / ((n : ℝ) * q) := by
      rw [hmR_eq]; field_simp [hnR_pos.ne', hq_pos.ne']; ring
    unfold binomialBetaPrefactor
    rw [hchoose_eq, hj_rat, hm_rat]
    change Real.log _ = _
    rw [show 1 - p = q from rfl,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_div hnf.ne' (mul_pos hjf hmf).ne',
      Real.log_mul hjf.ne' hmf.ne',
      Real.log_pow, Real.log_pow,
      Real.log_sqrt (by positivity),
      Real.log_div (by positivity) (by positivity),
      Real.log_sqrt (mul_pos hp_pos hq_pos).le, Real.log_sqrt hnR_pos.le,
      Real.log_mul hp_pos.ne' hq_pos.ne',
      Real.log_div hjR_pos.ne' (by positivity),
      Real.log_mul hnR_pos.ne' hp_pos.ne',
      Real.log_div hmR_pos.ne' (by positivity),
      Real.log_mul hnR_pos.ne' hq_pos.ne']
    have hst_n : Real.log (n.factorial : ℝ) = stirlingLogRemainder n +
        ((n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + (Real.log (2 * Real.pi) + Real.log (n : ℝ)) / 2) := by
      unfold stirlingLogRemainder; rw [Real.log_mul (by positivity) hnR_pos.ne']; ring
    have hst_j : Real.log (j.factorial : ℝ) = stirlingLogRemainder j +
        ((j : ℝ) * Real.log (j : ℝ) - (j : ℝ) + (Real.log (2 * Real.pi) + Real.log (j : ℝ)) / 2) := by
      unfold stirlingLogRemainder; rw [Real.log_mul (by positivity) hjR_pos.ne']; ring
    have hst_m : Real.log (m.factorial : ℝ) = stirlingLogRemainder m +
        ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ) + (Real.log (2 * Real.pi) + Real.log (m : ℝ)) / 2) := by
      unfold stirlingLogRemainder; rw [Real.log_mul (by positivity) hmR_pos.ne']; ring
    rw [hst_n, hst_j, hst_m, show (n : ℝ) * p + δ = (j : ℝ) by dsimp [δ]; ring,
      show (n : ℝ) * q + -(1 + δ) = (m : ℝ) by rw [hmR_eq]; ring, hmR_eq]
    dsimp [q, δ]; ring
  -- Main term identity for LP2 / n:
  have hLP2_split :
      binomialPrefactorLP2 p δ / (n : ℝ) =
        (1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * ((n : ℝ) * q))) +
          (-δ * (δ + 1) / (2 * ((n : ℝ) * p))) +
          (-(-(1 + δ)) * (-(1 + δ) + 1) / (2 * ((n : ℝ) * q))) := by
    unfold binomialPrefactorLP2
    dsimp [q]
    have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
    field_simp [hnR_pos.ne', hp_pos.ne', hq_ne]
    ring
  exact ⟨hlog_eq,hLP2_split⟩

private theorem abs_binomialBetaPrefactor_sub_one_add_LP2_le_of_gate
    {p p_lo p_hi d_abs d1_abs LP2_hi : ℝ} {n j : ℕ}
    (hp_lo : 1 / 5 ≤ p_lo) (hp_hi : p_hi ≤ 4 / 5) (hp : p ∈ Icc p_lo p_hi)
    (hn : 10000 ≤ n) (gate : 50000 ≤ n ∨ d_abs ≤ 1 ∧ d1_abs ≤ 1)
    (hd : |(j : ℝ) - (n : ℝ) * p| ≤ d_abs) (hd_hi : d_abs ≤ 2)
    (hd1 : |1 + ((j : ℝ) - (n : ℝ) * p)| ≤ d1_abs) (hd1_hi : d1_abs ≤ 3)
    (hLP2 : |binomialPrefactorLP2 p ((j : ℝ) - (n : ℝ) * p)| ≤ LP2_hi)
    (hLP2_hi : LP2_hi ≤ 20) :
    |binomialBetaPrefactor p n j -
        (1 + binomialPrefactorLP2 p ((j : ℝ) - (n : ℝ) * p) / (n : ℝ))| ≤
      prefactorErrConst p_lo p_hi d_abs d1_abs LP2_hi / (n : ℝ) ^ 2 := by
  set δ : ℝ := (j : ℝ) - (n : ℝ) * p
  set q : ℝ := 1 - p with hq_def
  set q_lo : ℝ := 1 - p_hi with hq_lo_def
  have hp_pos : 0 < p := by linarith [hp.1]
  have hq_pos : 0 < q := by dsimp [q]; linarith [hp.2]
  have hp_lo_pos : 0 < p_lo := by linarith
  have hq_lo_pos : 0 < q_lo := by dsimp [q_lo]; linarith
  have hq_ge : q_lo ≤ q := by dsimp [q, q_lo]; linarith [hp.2]
  have hn_pos : 0 < n := by omega
  have hnR : (10000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_pos : 0 < (n : ℝ) := by linarith
  have hδ_bounds := abs_le.mp (hd.trans hd_hi)
  have hnp_ge : 2000 ≤ (n : ℝ) * p := by nlinarith [hp.1]
  have hnq_ge : 2000 ≤ (n : ℝ) * q := by nlinarith [hq_ge]
  have hj_pos : 0 < j := by
    have : ((1 : ℕ) : ℝ) ≤ (j : ℝ) := by push_cast; dsimp [δ] at hδ_bounds; linarith only [hnp_ge, hδ_bounds.1]
    exact Nat.lt_of_succ_le (Nat.cast_le.mp this)
  have hj2_le_n : j + 2 ≤ n := by
    have hR : ((j + 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; dsimp [δ] at hδ_bounds; nlinarith [hp.2]
    exact Nat.cast_le.mp hR
  set m : ℕ := n - 1 - j
  have hm_pos : 0 < m := by omega
  have hj_le_pred : j ≤ n - 1 := by omega
  have hjR_pos : 0 < (j : ℝ) := Nat.cast_pos.mpr hj_pos
  have hmR_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hmR_eq : (m : ℝ) = (n : ℝ) * q - (1 + δ) := by
    have hm_cast : (m : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub hj_le_pred, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hm_cast]; dsimp [q, δ]; ring
  obtain ⟨hlog_eq,hLP2_split⟩ := log_binomialBetaPrefactor_split hp_pos
    (by linarith only [hp.2,hp_hi]) hj_pos hj2_le_n
  change Real.log (binomialBetaPrefactor p n j) =
        (stirlingLogRemainder n - stirlingLogRemainder j - stirlingLogRemainder m) +
          (-((n : ℝ) * p + δ + 1 / 2) * Real.log (1 + δ / ((n : ℝ) * p)) + δ) +
          (-((n : ℝ) * q + -(1 + δ) + 1 / 2) * Real.log (1 + -(1 + δ) / ((n : ℝ) * q)) + -(1 + δ)) at hlog_eq
  change binomialPrefactorLP2 p δ / (n : ℝ) =
        (1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * ((n : ℝ) * q))) +
          (-δ * (δ + 1) / (2 * ((n : ℝ) * p))) +
          (-(-(1 + δ)) * (-(1 + δ) + 1) / (2 * ((n : ℝ) * q))) at hLP2_split
  have hq_lo_lb : 1 / 5 ≤ q_lo := by rw [hq_lo_def]; linarith only [hp_hi]
  clear_value q q_lo
  -- Bound Stirling difference from 1/(12n) - 1/(12np) - 1/(12nq):
  have hj_lb : (49 / 50 : ℝ) * ((n : ℝ) * p_lo) ≤ (j : ℝ) := by
    have h1 : (n : ℝ) * p_lo - 2 ≤ (j : ℝ) := by
      have : (n : ℝ) * p_lo ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left hp.1 hnR_pos.le
      dsimp [δ] at hδ_bounds
      linarith only [this, hδ_bounds.1]
    have h2 : (2000 : ℝ) ≤ (n : ℝ) * p_lo := by nlinarith only [hnR, hp_lo]
    linarith only [h1, h2]
  have hm_lb : (49 / 50 : ℝ) * ((n : ℝ) * q_lo) ≤ (m : ℝ) := by
    have h1d := abs_le.mp (hd1.trans hd1_hi)
    have h1 : (n : ℝ) * q_lo - 3 ≤ (m : ℝ) := by
      have : (n : ℝ) * q_lo ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_left hq_ge hnR_pos.le
      rw [hmR_eq]
      linarith only [this, h1d.2]
    have h2 : (2000 : ℝ) ≤ (n : ℝ) * q_lo := by nlinarith only [hnR, hq_lo_lb]
    linarith only [h1, h2]
  have hinv_j2 : 1 / (j : ℝ) ^ 2 ≤ (21 / 20 : ℝ) / ((n : ℝ) ^ 2 * p_lo ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := pow_le_pow_left₀ (by positivity) hj_lb 2
    have hrew : ((49 / 50 : ℝ) * ((n : ℝ) * p_lo)) ^ 2 = (2401 / 2500 : ℝ) * ((n : ℝ) ^ 2 * p_lo ^ 2) := by ring
    rw [hrew] at hsq
    have hpos_np : 0 ≤ (n : ℝ) ^ 2 * p_lo ^ 2 := by positivity
    linarith only [hsq, hpos_np]
  have hinv_m2 : 1 / (m : ℝ) ^ 2 ≤ (21 / 20 : ℝ) / ((n : ℝ) ^ 2 * q_lo ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq := pow_le_pow_left₀ (by positivity) hm_lb 2
    have hrew : ((49 / 50 : ℝ) * ((n : ℝ) * q_lo)) ^ 2 = (2401 / 2500 : ℝ) * ((n : ℝ) ^ 2 * q_lo ^ 2) := by ring
    rw [hrew] at hsq
    have hpos_nq : 0 ≤ (n : ℝ) ^ 2 * q_lo ^ 2 := by positivity
    linarith only [hsq, hpos_nq]
  have hinv_npj : 1 / (((n : ℝ) * p) * (j : ℝ)) ≤ (21 / 20 : ℝ) / ((n : ℝ) ^ 2 * p_lo ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnp_lo : (n : ℝ) * p_lo ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left hp.1 hnR_pos.le
    have hmul := mul_le_mul hnp_lo hj_lb (by positivity) (by positivity)
    have hrew : ((n : ℝ) * p_lo) * ((49 / 50 : ℝ) * ((n : ℝ) * p_lo)) =
        (49 / 50 : ℝ) * ((n : ℝ) ^ 2 * p_lo ^ 2) := by ring
    rw [hrew] at hmul
    have hpos_np : 0 ≤ (n : ℝ) ^ 2 * p_lo ^ 2 := by positivity
    linarith only [hmul, hpos_np]
  have hinv_nqm : 1 / (((n : ℝ) * q) * (m : ℝ)) ≤ (21 / 20 : ℝ) / ((n : ℝ) ^ 2 * q_lo ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnq_lo : (n : ℝ) * q_lo ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_left hq_ge hnR_pos.le
    have hmul := mul_le_mul hnq_lo hm_lb (by positivity) (by positivity)
    have hrew : ((n : ℝ) * q_lo) * ((49 / 50 : ℝ) * ((n : ℝ) * q_lo)) =
        (49 / 50 : ℝ) * ((n : ℝ) ^ 2 * q_lo ^ 2) := by ring
    rw [hrew] at hmul
    have hpos_nq : 0 ≤ (n : ℝ) ^ 2 * q_lo ^ 2 := by positivity
    linarith only [hmul, hpos_nq]
  have hstirl_diff :
      |(stirlingLogRemainder n - stirlingLogRemainder j - stirlingLogRemainder m) -
          (1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * ((n : ℝ) * q)))| ≤
        ((1 / 144 : ℝ) * (1 + (21 / 20) / p_lo ^ 2 + (21 / 20) / q_lo ^ 2) +
          (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2) + d1_abs / (12 * q_lo ^ 2))) / (n : ℝ) ^ 2 := by
    have hrn := abs_stirlingLogRemainder_sub_inv_twelve_le hn_pos
    have hrj := abs_stirlingLogRemainder_sub_inv_twelve_le hj_pos
    have hrm := abs_stirlingLogRemainder_sub_inv_twelve_le hm_pos
    have hdj : |1 / (12 * ((n : ℝ) * p)) - 1 / (12 * (j : ℝ))| ≤
        (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2)) / (n : ℝ) ^ 2 := by
      have hd_pos : 0 < 12 * (((n : ℝ) * p) * (j : ℝ)) := by positivity
      have heq : 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * (j : ℝ)) =
          δ / (12 * (((n : ℝ) * p) * (j : ℝ))) := by
        dsimp [δ]; field_simp [hnR_pos.ne', hp_pos.ne', hjR_pos.ne']
      rw [heq, abs_div, abs_of_pos hd_pos]
      calc
        |δ| / (12 * (((n : ℝ) * p) * (j : ℝ)))
          ≤ d_abs * ((1 / 12 : ℝ) * (1 / (((n : ℝ) * p) * (j : ℝ)))) := by
            rw [show |δ| / (12 * (((n : ℝ) * p) * (j : ℝ))) =
              |δ| * ((1 / 12 : ℝ) * (1 / (((n : ℝ) * p) * (j : ℝ)))) by ring]
            exact mul_le_mul_of_nonneg_right hd (by positivity)
        _ ≤ d_abs * ((1 / 12 : ℝ) * ((21 / 20 : ℝ) / ((n : ℝ) ^ 2 * p_lo ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_npj (by norm_num)) ((abs_nonneg _).trans hd)
        _ = (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2)) / (n : ℝ) ^ 2 := by ring
    have hdm : |1 / (12 * ((n : ℝ) * q)) - 1 / (12 * (m : ℝ))| ≤
        (21 / 20 : ℝ) * (d1_abs / (12 * q_lo ^ 2)) / (n : ℝ) ^ 2 := by
      have hd_pos : 0 < 12 * (((n : ℝ) * q) * (m : ℝ)) := by positivity
      have heq : 1 / (12 * ((n : ℝ) * q)) - 1 / (12 * (m : ℝ)) =
          -(1 + δ) / (12 * (((n : ℝ) * q) * (m : ℝ))) := by
        field_simp [hnR_pos.ne', hq_pos.ne', hmR_pos.ne']; rw [hmR_eq]; ring
      rw [heq, abs_div, abs_neg, abs_of_pos hd_pos]
      calc
        |1 + δ| / (12 * (((n : ℝ) * q) * (m : ℝ)))
          ≤ d1_abs * ((1 / 12 : ℝ) * (1 / (((n : ℝ) * q) * (m : ℝ)))) := by
            rw [show |1 + δ| / (12 * (((n : ℝ) * q) * (m : ℝ))) =
              |1 + δ| * ((1 / 12 : ℝ) * (1 / (((n : ℝ) * q) * (m : ℝ)))) by ring]
            exact mul_le_mul_of_nonneg_right hd1 (by positivity)
        _ ≤ d1_abs * ((1 / 12 : ℝ) * ((21 / 20 : ℝ) / ((n : ℝ) ^ 2 * q_lo ^ 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinv_nqm (by norm_num)) ((abs_nonneg _).trans hd1)
        _ = (21 / 20 : ℝ) * (d1_abs / (12 * q_lo ^ 2)) / (n : ℝ) ^ 2 := by ring
    have hrj' : |stirlingLogRemainder j - 1 / (12 * (j : ℝ))| ≤
        (1 / 144 : ℝ) * ((21 / 20) / p_lo ^ 2) / (n : ℝ) ^ 2 := by
      refine hrj.trans ?_
      rw [show 1 / (144 * (j : ℝ) ^ 2) = (1 / 144 : ℝ) * (1 / (j : ℝ) ^ 2) by ring,
        show (1 / 144 : ℝ) * ((21 / 20) / p_lo ^ 2) / (n : ℝ) ^ 2 =
          (1 / 144 : ℝ) * ((21 / 20 : ℝ) / ((n : ℝ) ^ 2 * p_lo ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left hinv_j2 (by norm_num)
    have hrm' : |stirlingLogRemainder m - 1 / (12 * (m : ℝ))| ≤
        (1 / 144 : ℝ) * ((21 / 20) / q_lo ^ 2) / (n : ℝ) ^ 2 := by
      refine hrm.trans ?_
      rw [show 1 / (144 * (m : ℝ) ^ 2) = (1 / 144 : ℝ) * (1 / (m : ℝ) ^ 2) by ring,
        show (1 / 144 : ℝ) * ((21 / 20) / q_lo ^ 2) / (n : ℝ) ^ 2 =
          (1 / 144 : ℝ) * ((21 / 20 : ℝ) / ((n : ℝ) ^ 2 * q_lo ^ 2)) by ring]
      exact mul_le_mul_of_nonneg_left hinv_m2 (by norm_num)
    set s1 := stirlingLogRemainder n - 1 / (12 * (n : ℝ))
    set s2 := -(stirlingLogRemainder j - 1 / (12 * (j : ℝ)))
    set s3 := -(stirlingLogRemainder m - 1 / (12 * (m : ℝ)))
    set s4 := 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * (j : ℝ))
    set s5 := 1 / (12 * ((n : ℝ) * q)) - 1 / (12 * (m : ℝ))
    have hcomb :
        (stirlingLogRemainder n - stirlingLogRemainder j - stirlingLogRemainder m) -
            (1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * ((n : ℝ) * q))) =
          (((s1 + s2) + s3) + s4) + s5 := by dsimp [s1, s2, s3, s4, s5]; ring
    rw [hcomb]
    have ht1 := abs_add_le (((s1 + s2) + s3) + s4) s5
    have ht2 := abs_add_le ((s1 + s2) + s3) s4
    have ht3 := abs_add_le (s1 + s2) s3
    have ht4 := abs_add_le s1 s2
    have habs_s2 : |s2| = |stirlingLogRemainder j - 1 / (12 * (j : ℝ))| := abs_neg _
    have habs_s3 : |s3| = |stirlingLogRemainder m - 1 / (12 * (m : ℝ))| := abs_neg _
    have hrhs_eq :
        1 / (144 * (n : ℝ) ^ 2) + (1 / 144 : ℝ) * ((21 / 20) / p_lo ^ 2) / (n : ℝ) ^ 2 +
            (1 / 144 : ℝ) * ((21 / 20) / q_lo ^ 2) / (n : ℝ) ^ 2 +
            (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2)) / (n : ℝ) ^ 2 +
            (21 / 20 : ℝ) * (d1_abs / (12 * q_lo ^ 2)) / (n : ℝ) ^ 2 =
          ((1 / 144 : ℝ) * (1 + (21 / 20) / p_lo ^ 2 + (21 / 20) / q_lo ^ 2) +
            (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2) + d1_abs / (12 * q_lo ^ 2))) / (n : ℝ) ^ 2 := by
      ring
    linarith only [ht1, ht2, ht3, ht4, habs_s2, habs_s3, hrn, hrj', hrm', hdj, hdm, hrhs_eq]
  have hlog_p := abs_shifted_log_one_add_quad_le (W := (n : ℝ) * p) (a := δ) (d_abs := d_abs)
    (by linarith only [hnp_ge]) hd (hd_hi.trans (by norm_num))
  have hlog_q := abs_shifted_log_one_add_quad_le (W := (n : ℝ) * q) (a := -(1 + δ)) (d_abs := d1_abs)
    (by linarith only [hnq_ge]) (by rwa [abs_neg]) hd1_hi
  have hlog_p' :
      |-((n : ℝ) * p + δ + 1 / 2) * Real.log (1 + δ / ((n : ℝ) * p)) + δ -
          (-δ * (δ + 1) / (2 * ((n : ℝ) * p)))| ≤
        (((21 / 50 : ℝ) * d_abs ^ 3 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2) / p_lo ^ 2) /
          (n : ℝ) ^ 2 := by
    refine hlog_p.trans ?_
    have hd_nn : 0 ≤ d_abs := (abs_nonneg _).trans hd
    rw [div_div, mul_comm (p_lo ^ 2)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp_lo_pos.le hp.1 2) (by positivity)
  have hlog_q' :
      |-((n : ℝ) * q + -(1 + δ) + 1 / 2) * Real.log (1 + -(1 + δ) / ((n : ℝ) * q)) + -(1 + δ) -
          (-(-(1 + δ)) * (-(1 + δ) + 1) / (2 * ((n : ℝ) * q)))| ≤
        (((21 / 50 : ℝ) * d1_abs ^ 3 + (1 / 2 : ℝ) * (d1_abs + 1 / 2) * d1_abs ^ 2) / q_lo ^ 2) /
          (n : ℝ) ^ 2 := by
    refine hlog_q.trans ?_
    have hd1_nn : 0 ≤ d1_abs := (abs_nonneg _).trans hd1
    rw [div_div, mul_comm (q_lo ^ 2)]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq_lo_pos.le hq_ge 2) (by positivity)
  set C_logA : ℝ :=
    ((1 / 144 : ℝ) * (1 + (21 / 20) / p_lo ^ 2 + (21 / 20) / q_lo ^ 2) +
      (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2) + d1_abs / (12 * q_lo ^ 2))) +
      (((21 / 50 : ℝ) * d_abs ^ 3 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2) / p_lo ^ 2) +
      (((21 / 50 : ℝ) * d1_abs ^ 3 + (1 / 2 : ℝ) * (d1_abs + 1 / 2) * d1_abs ^ 2) / q_lo ^ 2) with hC_logA_def
  clear_value C_logA
  have hlogA_diff :
      |Real.log (binomialBetaPrefactor p n j) - binomialPrefactorLP2 p δ / (n : ℝ)| ≤
        C_logA / (n : ℝ) ^ 2 := by
    rw [hlog_eq, hLP2_split]
    set u1 := (stirlingLogRemainder n - stirlingLogRemainder j - stirlingLogRemainder m) -
      (1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * ((n : ℝ) * q)))
    set u2 := (-((n : ℝ) * p + δ + 1 / 2) * Real.log (1 + δ / ((n : ℝ) * p)) + δ) -
      (-δ * (δ + 1) / (2 * ((n : ℝ) * p)))
    set u3 := (-((n : ℝ) * q + -(1 + δ) + 1 / 2) * Real.log (1 + -(1 + δ) / ((n : ℝ) * q)) + -(1 + δ)) -
      (-(-(1 + δ)) * (-(1 + δ) + 1) / (2 * ((n : ℝ) * q)))
    have heq :
        ((stirlingLogRemainder n - stirlingLogRemainder j - stirlingLogRemainder m) +
          (-((n : ℝ) * p + δ + 1 / 2) * Real.log (1 + δ / ((n : ℝ) * p)) + δ) +
          (-((n : ℝ) * q + -(1 + δ) + 1 / 2) * Real.log (1 + -(1 + δ) / ((n : ℝ) * q)) + -(1 + δ))) -
          ((1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) * p)) - 1 / (12 * ((n : ℝ) * q))) +
            (-δ * (δ + 1) / (2 * ((n : ℝ) * p))) +
            (-(-(1 + δ)) * (-(1 + δ) + 1) / (2 * ((n : ℝ) * q)))) = (u1 + u2) + u3 := by
      dsimp [u1, u2, u3]; ring
    rw [heq]
    have ht1 := abs_add_le (u1 + u2) u3
    have ht2 := abs_add_le u1 u2
    have hrhs : C_logA / (n : ℝ) ^ 2 =
        ((1 / 144 : ℝ) * (1 + (21 / 20) / p_lo ^ 2 + (21 / 20) / q_lo ^ 2) +
          (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2) + d1_abs / (12 * q_lo ^ 2))) / (n : ℝ) ^ 2 +
        (((21 / 50 : ℝ) * d_abs ^ 3 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2) / p_lo ^ 2) / (n : ℝ) ^ 2 +
        (((21 / 50 : ℝ) * d1_abs ^ 3 + (1 / 2 : ℝ) * (d1_abs + 1 / 2) * d1_abs ^ 2) / q_lo ^ 2) / (n : ℝ) ^ 2 := by
      rw [hC_logA_def]; ring
    linarith only [ht1, ht2, hstirl_diff, hlog_p', hlog_q', hrhs]
  have logCap (a b : ℝ) (ha : d_abs ≤ a) (hb : d1_abs ≤ b) :
      C_logA ≤ (1/144:ℝ)*(1+2*(21/20)*25)+(21/20)*((a+b)/12)*25+
        ((21/50)*a^3+(1/2)*(a+1/2)*a^2)*25+
        ((21/50)*b^3+(1/2)*(b+1/2)*b^2)*25 := by
    have hp_lo2 : (1 / 25 : ℝ) ≤ p_lo ^ 2 := by nlinarith only [hp_lo]
    have hq_lo2 : (1 / 25 : ℝ) ≤ q_lo ^ 2 := by
      nlinarith only [hq_lo_lb]
    have hinv_p : 1 / p_lo ^ 2 ≤ 25 := by rw [div_le_iff₀ (by positivity)]; linarith only [hp_lo2]
    have hinv_q : 1 / q_lo ^ 2 ≤ 25 := by rw [div_le_iff₀ (by positivity)]; linarith only [hq_lo2]
    have hd_nn : 0 ≤ d_abs := (abs_nonneg _).trans hd
    have hd1_nn : 0 ≤ d1_abs := (abs_nonneg _).trans hd1
    have ha_nn := hd_nn.trans ha
    have hb_nn := hd1_nn.trans hb
    have hd3 := pow_le_pow_left₀ hd_nn ha 3
    have hd2 := pow_le_pow_left₀ hd_nn ha 2
    have hd1_3 := pow_le_pow_left₀ hd1_nn hb 3
    have hd1_2 := pow_le_pow_left₀ hd1_nn hb 2
    rw [hC_logA_def]
    have hs1 : (21 / 20 : ℝ) / p_lo ^ 2 ≤ (21 / 20) * 25 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_p (by norm_num)
    have hs2 : (21 / 20 : ℝ) / q_lo ^ 2 ≤ (21 / 20) * 25 := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hinv_q (by norm_num)
    have hs3 : d_abs / (12 * p_lo ^ 2) ≤ a * (1 / 12) * 25 := by
      calc
        d_abs / (12 * p_lo ^ 2) = d_abs * (1 / 12) * (1 / p_lo ^ 2) := by ring
        _ ≤ a * (1 / 12) * 25 := mul_le_mul (by linarith only [ha]) hinv_p (by positivity) (by positivity)
    have hs4 : d1_abs / (12 * q_lo ^ 2) ≤ b * (1 / 12) * 25 := by
      calc
        d1_abs / (12 * q_lo ^ 2) = d1_abs * (1 / 12) * (1 / q_lo ^ 2) := by ring
        _ ≤ b * (1 / 12) * 25 := mul_le_mul (by linarith only [hb]) hinv_q (by positivity) (by positivity)
    have hs5 : ((21 / 50 : ℝ) * d_abs ^ 3 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2) / p_lo ^ 2 ≤
        ((21 / 50) * a^3 + (1 / 2) * (a+1/2) * a^2) * 25 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (by nlinarith only [hd3, mul_le_mul (show d_abs+1/2 ≤ a+1/2 by linarith only [ha]) hd2 (sq_nonneg _) (by positivity)]) hinv_p (by positivity) (by positivity)
    have hs6 : ((21 / 50 : ℝ) * d1_abs ^ 3 + (1 / 2 : ℝ) * (d1_abs + 1 / 2) * d1_abs ^ 2) / q_lo ^ 2 ≤
        ((21 / 50) * b^3 + (1 / 2) * (b+1/2) * b^2) * 25 := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (by nlinarith only [hd1_3, mul_le_mul (show d1_abs+1/2 ≤ b+1/2 by linarith only [hb]) hd1_2 (sq_nonneg _) (by positivity)]) hinv_q (by positivity) (by positivity)
    linarith only [hs1, hs2, hs3, hs4, hs5, hs6]
  have hC_logA_le : C_logA ≤ (n:ℝ)/50 := by
    rcases gate with large | small
    · have nr : (50000:ℝ) ≤ n := by exact_mod_cast large
      linarith only [logCap 2 3 hd_hi hd1_hi,nr]
    · linarith only [logCap 1 1 small.1 small.2,hnR]
  -- Exponentiate using exp_sub_one_sub_bounds:
  have hA_pos : 0 < binomialBetaPrefactor p n j := by
    unfold binomialBetaPrefactor
    have hc : 0 < ((n - 1).choose j : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hj_le_pred)
    have hq' : 0 < 1 - p := by rwa [← hq_def]
    positivity
  set y : ℝ := Real.log (binomialBetaPrefactor p n j) with hy_def
  clear_value y
  have hy_abs : |y| ≤ (LP2_hi + 1 / 50) / (n : ℝ) := by
    have h1 := abs_add_le (y - binomialPrefactorLP2 p δ / (n : ℝ))
      (binomialPrefactorLP2 p δ / (n : ℝ))
    rw [sub_add_cancel] at h1
    have h2 : |binomialPrefactorLP2 p δ / (n : ℝ)| ≤ LP2_hi / (n : ℝ) := by
      rw [abs_div, abs_of_pos hnR_pos]; exact div_le_div_of_nonneg_right hLP2 hnR_pos.le
    have h3 : C_logA / (n : ℝ) ^ 2 ≤ (1 / 50 : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hnR_pos]
      linarith only [mul_le_mul_of_nonneg_right hC_logA_le hnR_pos.le]
    have hr : LP2_hi / (n : ℝ) + (1 / 50 : ℝ) / (n : ℝ) = (LP2_hi + 1 / 50) / (n : ℝ) := by ring
    linarith only [h1, h2, h3, hr, hlogA_diff]
  have hy_half : y ≤ 1 / 2 := by
    refine (le_abs_self y).trans (hy_abs.trans ?_)
    rw [div_le_div_iff₀ hnR_pos (by norm_num)]
    linarith only [hLP2_hi, hnR]
  obtain ⟨hexp_lo, hexp_hi⟩ := exp_sub_one_sub_bounds hy_half
  rw [hy_def, Real.exp_log hA_pos, ← hy_def] at hexp_lo hexp_hi
  have hexp_abs : |binomialBetaPrefactor p n j - (1 + y)| ≤ y ^ 2 :=
    abs_le.mpr ⟨by linarith only [hexp_lo, sq_nonneg y], hexp_hi⟩
  have hy2_le : y ^ 2 ≤ (LP2_hi + 1 / 50) ^ 2 / (n : ℝ) ^ 2 := by
    calc
      y ^ 2 = |y| ^ 2 := (sq_abs y).symm
      _ ≤ ((LP2_hi + 1 / 50) / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hy_abs 2
      _ = (LP2_hi + 1 / 50) ^ 2 / (n : ℝ) ^ 2 := div_pow _ _ 2
  have hsplit_final :
      binomialBetaPrefactor p n j - (1 + binomialPrefactorLP2 p δ / (n : ℝ)) =
        (binomialBetaPrefactor p n j - (1 + y)) + (y - binomialPrefactorLP2 p δ / (n : ℝ)) := by ring
  rw [hsplit_final]
  have htri_f := abs_add_le (binomialBetaPrefactor p n j - (1 + y))
    (y - binomialPrefactorLP2 p δ / (n : ℝ))
  unfold prefactorErrConst
  have hC_eq :
      ((1 / 144 : ℝ) * (1 + (21 / 20) / p_lo ^ 2 + (21 / 20) / (1 - p_hi) ^ 2) +
        (21 / 20 : ℝ) * (d_abs / (12 * p_lo ^ 2) + d1_abs / (12 * (1 - p_hi) ^ 2)) +
        ((21 / 50 : ℝ) * d_abs ^ 3 + (1 / 2 : ℝ) * (d_abs + 1 / 2) * d_abs ^ 2) / p_lo ^ 2 +
        ((21 / 50 : ℝ) * d1_abs ^ 3 + (1 / 2 : ℝ) * (d1_abs + 1 / 2) * d1_abs ^ 2) / (1 - p_hi) ^ 2 +
        (LP2_hi + 1 / 50) ^ 2) / (n : ℝ) ^ 2 =
        (LP2_hi + 1 / 50) ^ 2 / (n : ℝ) ^ 2 + C_logA / (n : ℝ) ^ 2 := by
    rw [hC_logA_def, ← hq_lo_def]; ring
  rw [hC_eq]
  linarith only [htri_f, hexp_abs, hy2_le, hlogA_diff]

private theorem abs_binomialBetaPrefactor_sub_one_add_LP2_le
    {p p_lo p_hi d_abs d1_abs LP2_hi : ℝ} {n j : ℕ}
    (hp_lo : 1 / 5 ≤ p_lo) (hp_hi : p_hi ≤ 4 / 5) (hp : p ∈ Icc p_lo p_hi)
    (hn : 85000 ≤ n)
    (hd : |(j : ℝ) - (n : ℝ) * p| ≤ d_abs) (hd_hi : d_abs ≤ 2)
    (hd1 : |1 + ((j : ℝ) - (n : ℝ) * p)| ≤ d1_abs) (hd1_hi : d1_abs ≤ 3)
    (hLP2 : |binomialPrefactorLP2 p ((j : ℝ) - (n : ℝ) * p)| ≤ LP2_hi)
    (hLP2_hi : LP2_hi ≤ 20) :
    |binomialBetaPrefactor p n j -
        (1 + binomialPrefactorLP2 p ((j : ℝ) - (n : ℝ) * p) / (n : ℝ))| ≤
      prefactorErrConst p_lo p_hi d_abs d1_abs LP2_hi / (n : ℝ) ^ 2 :=
  abs_binomialBetaPrefactor_sub_one_add_LP2_le_of_gate hp_lo hp_hi hp (by omega) (Or.inl (by omega))
    hd hd_hi hd1 hd1_hi hLP2 hLP2_hi

/-! ## 6. Core and tail Laplace bounds, parametric box assembly, and `Proposition j:external:binomial` -/

-- Both cutoffs use the same cubic log and Gaussian envelope. The two count
-- assumptions retain the phase cancellation in the linear term.
private theorem binomialLaplaceIntegrand_core_of_bounds {p u : ℝ} {n j : ℕ}
    (hp_lo : 1/5 ≤ p) (hq_pos : 0 < 1-p) (hnR_pos : 0 < (n:ℝ)) (hj_lt_n : j < n)
    (hu : 0 ≤ u) (hzp : Real.sqrt (p*(1-p))*u/(p*Real.sqrt (n:ℝ)) ≤ 1/4)
    (band : Real.sqrt (p*(1-p))*u/(p*Real.sqrt (n:ℝ)) ≤ 9/50 ∨ 408/1000 ≤ p)
    (hzq : -(1/5:ℝ) ≤ -(Real.sqrt (p*(1-p))*u/((1-p)*Real.sqrt (n:ℝ))))
    (hoff : p+((j:ℝ)-(n:ℝ)*p) ≤ (1/40:ℝ)*(Real.sqrt (p*(1-p))*Real.sqrt (n:ℝ)))
    (hj_ge : (999/1000:ℝ)*((n:ℝ)*p) ≤ (j:ℝ))
    (hm_ge : (999/1000:ℝ)*((n:ℝ)*(1-p)) ≤ ((n-1-j:ℕ):ℝ)) :
    binomialLaplaceIntegrand p n j u ≤ (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2) := by
  have hp_pos : 0 < p := by linarith only [hp_lo]
  have hn_sqrt_pos := Real.sqrt_pos.mpr hnR_pos
  set σ : ℝ := Real.sqrt (p*(1-p))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)
  have hσ_sq : σ^2 = p*(1-p) := Real.sq_sqrt (mul_pos hp_pos hq_pos).le
  set δ : ℝ := (j:ℝ)-(n:ℝ)*p
  set m : ℕ := n - 1 - j
  have hmR_eq : (m : ℝ) = (n : ℝ) * (1 - p) - (1 + δ) := by
    have : (m : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [this]; dsimp [δ]; ring
  set z₁ : ℝ := σ * u / (p * Real.sqrt (n : ℝ))
  set z₂ : ℝ := -(σ * u / ((1 - p) * Real.sqrt (n : ℝ)))
  have hz₁_nn : 0 ≤ z₁ := by dsimp [z₁]; positivity
  have hz₂_np : z₂ ≤ 0 := by dsimp [z₂]; exact neg_nonpos.mpr (by positivity)
  have hz₁_hi : z₁ ≤ 1/4 := hzp
  have hz₂_lo : -(1/5:ℝ) ≤ z₂ := hzq
  have hl1 := (log_one_add_cubic_bounds (z := z₁) ⟨by linarith only [hz₁_nn], by linarith only [hz₁_hi]⟩).2
  have hl2 := (log_one_add_cubic_bounds (z := z₂) ⟨by linarith only [hz₂_lo], by linarith only [hz₂_np]⟩).2
  have hz₁_quad (c : ℝ) (hz : z₁ ≤ c) : Real.log (1+z₁) ≤ z₁-(1/2-c/3)*z₁^2 := by
    linarith only [hl1,mul_le_mul_of_nonneg_right hz (sq_nonneg z₁)]
  have hz₂_quad : Real.log (1 + z₂) ≤ z₂ - (1 / 2 : ℝ) * z₂ ^ 2 := by
    have hc : z₂ ^ 3 ≤ 0 := by nlinarith only [hz₂_np, sq_nonneg z₂]
    linarith only [hl2, hc, sq_nonneg z₂]
  have hfeq : binomialLaplaceIntegrand p n j u =
      Real.exp ((j : ℝ) * Real.log (1 + z₁) + (m : ℝ) * Real.log (1 + z₂)) := by
    unfold binomialLaplaceIntegrand
    have hsub : 1 - σ * u / ((1 - p) * Real.sqrt (n : ℝ)) = 1 + z₂ := by dsimp [z₂]; ring
    change (1 + z₁) ^ j * (1 - σ * u / ((1 - p) * Real.sqrt (n : ℝ))) ^ m = _
    rw [hsub, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by linarith only [hz₁_nn]), Real.exp_log (by linarith only [hz₂_lo])]
  rw [hfeq]
  -- Combining the two count offsets first leaves just (p+δ)u/(σ√n).
  have hlin : (j : ℝ) * z₁ + (m : ℝ) * z₂ ≤ (1 / 40 : ℝ) * u := by
    have hjR : (j:ℝ) = (n:ℝ)*p+δ := by dsimp [δ]; ring
    have eq : (j : ℝ) * z₁ + (m : ℝ) * z₂ = ((p+δ)/(σ*Real.sqrt (n:ℝ)))*u := by
      rw [hjR,hmR_eq]
      dsimp [z₁,z₂]; field_simp [hp_pos.ne',hq_pos.ne',hn_sqrt_pos.ne',hσ_pos.ne']
      rw [hσ_sq]; ring
    rw [eq]
    apply mul_le_mul_of_nonneg_right _ hu
    apply (div_le_iff₀ (mul_pos hσ_pos hn_sqrt_pos)).2
    exact hoff
  have hquad : (999 / 1000 : ℝ) * u ^ 2 ≤ (j : ℝ) * z₁ ^ 2 + (m : ℝ) * z₂ ^ 2 := by
    have hsum_sq : ((n : ℝ) * p) * z₁ ^ 2 + ((n : ℝ) * (1 - p)) * z₂ ^ 2 = u ^ 2 := by
      dsimp [z₁, z₂]
      simp_rw [neg_sq, div_pow, mul_pow]
      rw [hσ_sq, Real.sq_sqrt hnR_pos.le]
      field_simp [hp_pos.ne', hq_pos.ne', hnR_pos.ne']
      ring
    have hm1 := mul_le_mul_of_nonneg_right hj_ge (sq_nonneg z₁)
    have hm2 := mul_le_mul_of_nonneg_right hm_ge (sq_nonneg z₂)
    linarith only [hm1, hm2, hsum_sq]
  have negative_quad (lo : ℝ) (hl : lo ≤ p) : (999/1000:ℝ)*lo*u^2 ≤ (m:ℝ)*z₂^2 := by
    have exact_sq : ((n:ℝ)*(1-p))*z₂^2 = p*u^2 := by
      dsimp [z₂]; rw [neg_sq,div_pow,mul_pow,mul_pow,hσ_sq,Real.sq_sqrt hnR_pos.le]
      field_simp [hq_pos.ne',hnR_pos.ne']
    linarith only [exact_sq,mul_le_mul_of_nonneg_right hm_ge (sq_nonneg z₂),
      mul_le_mul_of_nonneg_right hl (sq_nonneg u),sq_nonneg u]
  have hexp_arg :
      (j : ℝ) * Real.log (1 + z₁) + (m : ℝ) * Real.log (1 + z₂) ≤
        9 / 500 - (11 / 25 : ℝ) * u ^ 2 := by
    have hm2 := mul_le_mul_of_nonneg_left hz₂_quad (Nat.cast_nonneg m)
    have hcs : (1 / 40 : ℝ) * u ≤ 9 / 500 + (9 / 1000 : ℝ) * u ^ 2 := by
      nlinarith only [sq_nonneg (18*u-25)]
    rcases band with narrow | central
    · have hm1 := mul_le_mul_of_nonneg_left (hz₁_quad _ narrow) (Nat.cast_nonneg j)
      linarith only [hm1,hm2,hlin,hquad,negative_quad _ hp_lo,hcs,sq_nonneg u]
    · have hm1 := mul_le_mul_of_nonneg_left (hz₁_quad _ hz₁_hi) (Nat.cast_nonneg j)
      linarith only [hm1,hm2,hlin,hquad,negative_quad _ central,hcs,sq_nonneg u]
  have hexp_100 : Real.exp (9 / 500 : ℝ) ≤ 51 / 50 := by
    have h := Real.add_one_le_exp (-(9 / 500 : ℝ))
    have hpos : 0 < Real.exp (9 / 500 : ℝ) := Real.exp_pos _
    have hprod := mul_le_mul_of_nonneg_right h hpos.le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hprod
    linarith only [hprod]
  calc
    Real.exp ((j : ℝ) * Real.log (1 + z₁) + (m : ℝ) * Real.log (1 + z₂))
      ≤ Real.exp (9 / 500 - (11 / 25 : ℝ) * u ^ 2) := Real.exp_le_exp.mpr hexp_arg
    _ = Real.exp (9 / 500 : ℝ) * Real.exp (-(11 / 25 : ℝ) * u ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ (51 / 50 : ℝ) * Real.exp (-(11 / 25 : ℝ) * u ^ 2) :=
        mul_le_mul_of_nonneg_right hexp_100 (Real.exp_pos _).le

private theorem binomialLaplaceIntegrand_core_and_tail_upper
    {p : ℝ} (hp : p ∈ Icc (1 / 5 : ℝ) (4 / 5)) {n j : ℕ} (hn : 85000 ≤ n)
    (hδ : |(j : ℝ) - (n : ℝ) * p| ≤ 2) :
    let M := 5 * fourthSqrt n ^ 2
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0 : ℝ) M,
        binomialLaplaceIntegrand p n j u ≤ (51 / 50 : ℝ) * Real.exp (-(11 / 25 : ℝ) * u ^ 2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1 / 10 : ℝ) / (n : ℝ) ^ 2 := by
  dsimp only
  obtain ⟨hsqrt_ge, hs4_ge, hs2_ge, hs6_ge, hM_ratio, hexp_tail, _⟩ := scale_bounds_from_85000 hn
  set s : ℝ := fourthSqrt n
  set M : ℝ := 5 * s ^ 2
  have hnR : (85000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsqrt_ge]
  have hp_pos : 0 < p := by linarith only [hp.1]
  have hq_pos : 0 < 1 - p := by linarith only [hp.2]
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)
  have hσ_sq : σ ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp_pos hq_pos).le
  have hσ_le_half : σ ≤ 1 / 2 := by
    have : σ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [hσ_sq]; nlinarith only [sq_nonneg (p - 1 / 2)]
    nlinarith only [this, hσ_pos]
  have hM_ge : 20 ≤ M := by dsimp [M]; linarith only [hs2_ge]
  have hM_le_U : M ≤ binomialLaplaceUpper p n := by
    unfold binomialLaplaceUpper
    change M ≤ (1 - p) * Real.sqrt (n : ℝ) / σ
    rw [le_div_iff₀ hσ_pos, ← fourthSqrt_pow_eight]
    change M * σ ≤ (1 - p) * s ^ 8
    have h1 : M * σ ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hσ_le_half (by linarith only [hM_ge])
    have h2 : (1 / 5 : ℝ) * s ^ 8 ≤ (1 - p) * s ^ 8 :=
      mul_le_mul_of_nonneg_right (by linarith only [hp.2]) (by positivity)
    have h3 : M * (1 / 2) ≤ (1 / 5 : ℝ) * s ^ 8 := by
      dsimp [M]
      have heq : s ^ 8 = s ^ 6 * s ^ 2 := by ring
      rw [heq]
      nlinarith only [hs6_ge, hs2_ge]
    linarith only [h1, h2, h3]
  set δ : ℝ := (j : ℝ) - (n : ℝ) * p
  have hδ_b := abs_le.mp hδ
  have hj_lt_n : j < n := by
    have hR : (j : ℝ) < (n : ℝ) := by dsimp [δ] at hδ_b; nlinarith only [hp.2, hnR, hδ_b.2]
    exact Nat.cast_lt.mp hR
  set m : ℕ := n - 1 - j
  have hmR_eq : (m : ℝ) = (n : ℝ) * (1 - p) - (1 + δ) := by
    have : (m : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
      dsimp [m]; rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [this]; dsimp [δ]; ring
  -- Core upper bound on [0, M]:
  have hcore : ∀ u ∈ Icc (0 : ℝ) M,
      binomialLaplaceIntegrand p n j u ≤ (51 / 50 : ℝ) * Real.exp (-(11 / 25 : ℝ) * u ^ 2) := by
    intro u hu
    set z₁ : ℝ := σ * u / (p * Real.sqrt (n : ℝ))
    set z₂ : ℝ := -(σ * u / ((1 - p) * Real.sqrt (n : ℝ)))
    have hu_rat : u / Real.sqrt (n : ℝ) ≤ 5 / 70 :=
      (div_le_div_of_nonneg_right hu.2 hn_sqrt_pos.le).trans hM_ratio
    have hz₁_nn : 0 ≤ z₁ := div_nonneg (mul_nonneg hσ_pos.le hu.1) (by positivity)
    have hz₂_np : z₂ ≤ 0 := neg_nonpos.mpr (div_nonneg (mul_nonneg hσ_pos.le hu.1) (by positivity))
    have hz₁_hi : z₁ ≤ 10 / 70 := by
      have hsp : σ / p ≤ 2 := by
        rw [div_le_iff₀ hp_pos]
        nlinarith only [hσ_sq, hp_pos, mul_nonneg hp_pos.le (show 0 ≤ 5*p-1 by linarith only [hp.1])]
      calc
        z₁ = (σ / p) * (u / Real.sqrt (n : ℝ)) := by dsimp [z₁]; ring
        _ ≤ (2 : ℝ) * (5 / 70) :=
            mul_le_mul hsp hu_rat (div_nonneg hu.1 hn_sqrt_pos.le) (by norm_num)
        _ = 10 / 70 := by norm_num
    have hz₂_lo : -(10 / 70 : ℝ) ≤ z₂ := by
      have hsq' : σ / (1 - p) ≤ 2 := by
        rw [div_le_iff₀ hq_pos]
        nlinarith only [hσ_sq, hq_pos, mul_nonneg hq_pos.le (show 0 ≤ 4-5*p by linarith only [hp.2])]
      have : -z₂ ≤ 10 / 70 := by
        calc
          -z₂ = (σ / (1 - p)) * (u / Real.sqrt (n : ℝ)) := by dsimp [z₂]; rw [neg_neg, ← div_mul_div_comm]
          _ ≤ (2 : ℝ) * (5 / 70) :=
              mul_le_mul hsq' hu_rat (div_nonneg hu.1 hn_sqrt_pos.le) (by norm_num)
          _ = 10 / 70 := by norm_num
      linarith only [this]
    apply binomialLaplaceIntegrand_core_of_bounds hp.1 hq_pos hnR_pos hj_lt_n hu.1
      (by linarith only [hz₁_hi]) (Or.inl (by linarith only [hz₁_hi])) (by linarith only [hz₂_lo])
    · have hv : 4/25 ≤ σ^2 := by
        rw [hσ_sq]; nlinarith only [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
      have σlo : 2/5 ≤ σ := by nlinarith only [hv,hσ_pos]
      linarith only [mul_le_mul σlo hsqrt_ge (by norm_num) hσ_pos.le,hp.2,hδ_b.2]
    · have : (n:ℝ)*p-2 ≤ (j:ℝ) := by linarith only [hδ_b.1]
      nlinarith only [this,hnR,hp.1]
    · have : (n:ℝ)*(1-p)-3 ≤ (m:ℝ) := by rw [hmR_eq]; linarith only [hδ_b.2]
      nlinarith only [this,hnR,hp.2]
  -- Outer tail on [M, U_n]:
  have houter_pw : ∀ u ∈ Icc M (binomialLaplaceUpper p n),
      0 ≤ binomialLaplaceIntegrand p n j u ∧
        binomialLaplaceIntegrand p n j u ≤ Real.exp (-(1 / 12 : ℝ) * u ^ 2) := by
    intro u hu
    have hu_nn : 0 ≤ u := by linarith only [hM_ge, hu.1]
    set x : ℝ := σ * u / (p * Real.sqrt (n : ℝ))
    set w : ℝ := σ * u / ((1 - p) * Real.sqrt (n : ℝ))
    have hx_nn : 0 ≤ x := div_nonneg (mul_nonneg hσ_pos.le hu_nn) (by positivity)
    have hw_nn : 0 ≤ w := div_nonneg (mul_nonneg hσ_pos.le hu_nn) (by positivity)
    have hw_le_1 : w ≤ 1 := by
      dsimp [w]; rw [div_le_one (by positivity)]
      have hU := hu.2; unfold binomialLaplaceUpper at hU
      rw [le_div_iff₀ hσ_pos] at hU; linarith only [hU]
    refine ⟨?_, ?_⟩
    · unfold binomialLaplaceIntegrand
      exact mul_nonneg (pow_nonneg (by linarith only [hx_nn]) j)
        (pow_nonneg (by linarith only [hw_le_1]) m)
    · have h1 : (1 + x) ^ j ≤ Real.exp ((j : ℝ) * x) := by
        calc
          (1 + x) ^ j ≤ (Real.exp x) ^ j :=
            pow_le_pow_left₀ (by linarith only [hx_nn]) (by linarith [Real.add_one_le_exp x]) j
          _ = Real.exp ((j : ℝ) * x) := (Real.exp_nat_mul x j).symm
      have h2 : (1 - w) ^ m ≤ Real.exp (-(m : ℝ) * w - (m : ℝ) * w ^ 2 / 2) := by
        calc
          (1 - w) ^ m ≤ (Real.exp (-w - w ^ 2 / 2)) ^ m :=
            pow_le_pow_left₀ (by linarith only [hw_le_1]) (one_sub_le_exp_neg_sub_sq hw_nn) m
          _ = Real.exp ((m : ℝ) * (-w - w ^ 2 / 2)) := (Real.exp_nat_mul _ m).symm
          _ = Real.exp (-(m : ℝ) * w - (m : ℝ) * w ^ 2 / 2) := by congr 1; ring
      unfold binomialLaplaceIntegrand
      change (1 + x) ^ j * (1 - w) ^ m ≤ _
      have hprod := mul_le_mul h1 h2 (pow_nonneg (by linarith only [hw_le_1]) m) (Real.exp_pos _).le
      rw [← Real.exp_add] at hprod
      have hlin_o : (j : ℝ) * x - (m : ℝ) * w ≤ (1 / 200 : ℝ) * u ^ 2 := by
        have heq : (j : ℝ) * x - (m : ℝ) * w = δ * x + (1 + δ) * w := by
          have hj_eq : (j : ℝ) = (n : ℝ) * p + δ := by dsimp [δ]; ring
          rw [hj_eq, hmR_eq]
          have hc : ((n : ℝ) * p) * x - ((n : ℝ) * (1 - p)) * w = 0 := by
            dsimp [x, w]; field_simp [hp_pos.ne', hq_pos.ne', hn_sqrt_pos.ne']; ring
          linarith only [hc, show ((n : ℝ) * p + δ) * x - ((n : ℝ) * (1 - p) - (1 + δ)) * w =
            (((n : ℝ) * p) * x - ((n : ℝ) * (1 - p)) * w) + (δ * x + (1 + δ) * w) by ring]
        rw [heq]
        have hxu : x ≤ (5 / 2 : ℝ) * (u / 291) := by
          have hsp : σ / p ≤ 5 / 2 := by rw [div_le_iff₀ hp_pos]; linarith only [hp.1, hσ_le_half]
          have hsqn : u / Real.sqrt (n : ℝ) ≤ u / 291 :=
            div_le_div_of_nonneg_left hu_nn (by norm_num) hsqrt_ge
          calc
            x = (σ / p) * (u / Real.sqrt (n : ℝ)) := by dsimp [x]; ring
            _ ≤ (5 / 2 : ℝ) * (u / 291) :=
                mul_le_mul hsp hsqn (div_nonneg hu_nn hn_sqrt_pos.le) (by norm_num)
        have hwu : w ≤ (5 / 2 : ℝ) * (u / 291) := by
          have hsq' : σ / (1 - p) ≤ 5 / 2 := by rw [div_le_iff₀ hq_pos]; linarith only [hp.2, hσ_le_half]
          have hsqn : u / Real.sqrt (n : ℝ) ≤ u / 291 :=
            div_le_div_of_nonneg_left hu_nn (by norm_num) hsqrt_ge
          calc
            w = (σ / (1 - p)) * (u / Real.sqrt (n : ℝ)) := by dsimp [w]; rw [← div_mul_div_comm]
            _ ≤ (5 / 2 : ℝ) * (u / 291) :=
                mul_le_mul hsq' hsqn (div_nonneg hu_nn hn_sqrt_pos.le) (by norm_num)
        have hdx : δ * x ≤ 2 * ((5 / 2 : ℝ) * (u / 291)) := by nlinarith only [hδ_b.2, hx_nn, hxu]
        have hdw : (1 + δ) * w ≤ 3 * ((5 / 2 : ℝ) * (u / 291)) := by nlinarith only [hδ_b.2, hw_nn, hwu]
        have hu_20 : 20 * u ≤ u ^ 2 := by nlinarith only [hM_ge, hu.1]
        linarith only [hdx, hdw, hu_20, hu_nn]
      have hquad_o : (9 / 100 : ℝ) * u ^ 2 ≤ (m : ℝ) * w ^ 2 / 2 := by
        have hm_near : (9/10:ℝ) * ((n : ℝ) * (1 - p)) ≤ (m : ℝ) := by
          have : (n : ℝ) * (1 - p) - 3 ≤ (m : ℝ) := by rw [hmR_eq]; linarith only [hδ_b.2]
          nlinarith only [this, hnR, hp.2]
        have hw2 : w ^ 2 = p * u ^ 2 / ((1 - p) * (n : ℝ)) := by
          dsimp [w]; rw [div_pow, mul_pow, mul_pow, hσ_sq, Real.sq_sqrt hnR_pos.le]
          field_simp [hq_pos.ne', hnR_pos.ne']
        have h1' : (9 / 100 : ℝ) * u ^ 2 ≤ (9*p / 20) * u ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hp.1]) (sq_nonneg u)
        have h2' : (9*p / 20) * u ^ 2 = ((9/10:ℝ)*((n : ℝ) * (1 - p))) * w ^ 2 / 2 := by
          rw [hw2]; field_simp [hq_pos.ne', hnR_pos.ne']; ring
        have h3' := mul_le_mul_of_nonneg_right hm_near (sq_nonneg w)
        linarith only [h1', h2', h3']
      have hexp_le : Real.exp ((j : ℝ) * x + (-(m : ℝ) * w - (m : ℝ) * w ^ 2 / 2)) ≤
          Real.exp (-(1 / 12 : ℝ) * u ^ 2) := Real.exp_le_exp.mpr (by linarith only [hlin_o, hquad_o, sq_nonneg u])
      exact hprod.trans hexp_le
  have hint_f : IntervalIntegrable (binomialLaplaceIntegrand p n j) volume M (binomialLaplaceUpper p n) := by
    unfold binomialLaplaceIntegrand; exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_maj : IntervalIntegrable (fun u : ℝ => u * Real.exp (-(1 / 12 : ℝ) * u ^ 2))
      volume M (binomialLaplaceUpper p n) := Continuous.intervalIntegrable (by fun_prop) _ _
  have h_nn : 0 ≤ ∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u :=
    intervalIntegral.integral_nonneg hM_le_U fun u hu => (houter_pw u hu).1
  have hftc_maj :
      (∫ u in M..binomialLaplaceUpper p n, u * Real.exp (-(1 / 12 : ℝ) * u ^ 2)) ≤
        6 * Real.exp (-(25 / 12 : ℝ) * s ^ 4) := by
    let G : ℝ → ℝ := fun t => -6 * Real.exp (-(1 / 12 : ℝ) * t ^ 2)
    have hG_d : ∀ t : ℝ, HasDerivAt G (t * Real.exp (-(1 / 12 : ℝ) * t ^ 2)) t := fun t =>
      (((hasDerivAt_pow 2 t).const_mul (-(1 / 12 : ℝ))).exp.const_mul (-6)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG_d t) hint_maj]
    have hM2 : -(1 / 12 : ℝ) * M ^ 2 = -(25 / 12 : ℝ) * s ^ 4 := by dsimp [M]; ring
    dsimp [G]
    rw [hM2]
    linarith [show 0 ≤ 6 * Real.exp (-(1 / 12 : ℝ) * binomialLaplaceUpper p n ^ 2) by positivity]
  have h_le_maj_sharp :
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1 / 10 : ℝ) / (n : ℝ) ^ 2 := by
    have hint_maj2 : IntervalIntegrable
        (fun u : ℝ => (1 / 20 : ℝ) * (u * Real.exp (-(1 / 12 : ℝ) * u ^ 2)))
        volume M (binomialLaplaceUpper p n) := hint_maj.const_mul _
    have hpw2 : ∀ u ∈ Icc M (binomialLaplaceUpper p n),
        binomialLaplaceIntegrand p n j u ≤
          (1 / 20 : ℝ) * (u * Real.exp (-(1 / 12 : ℝ) * u ^ 2)) := by
      intro u hu
      have hu1 : 1 ≤ (1 / 20 : ℝ) * u := by linarith only [hM_ge, hu.1]
      calc
        _ ≤ Real.exp (-(1 / 12 : ℝ) * u ^ 2) := (houter_pw u hu).2
        _ ≤ ((1 / 20 : ℝ) * u) * _ := le_mul_of_one_le_left (Real.exp_pos _).le hu1
        _ = _ := by ring
    have hm2 := intervalIntegral.integral_mono_on hM_le_U hint_f hint_maj2 hpw2
    rw [intervalIntegral.integral_const_mul] at hm2
    have h1 : (1 / 20 : ℝ) * ∫ u in M..binomialLaplaceUpper p n, u * Real.exp (-(1 / 12 : ℝ) * u ^ 2) ≤
        (3 / 10 : ℝ) * Real.exp (-(25 / 12 : ℝ) * s ^ 4) := by
      calc (1 / 20 : ℝ) * _ ≤ (1 / 20 : ℝ) * (6 * Real.exp (-(25 / 12 : ℝ) * s ^ 4)) :=
            mul_le_mul_of_nonneg_left hftc_maj (by norm_num)
        _ = (3 / 10 : ℝ) * Real.exp (-(25 / 12 : ℝ) * s ^ 4) := by ring
    have h2 := mul_le_mul_of_nonneg_left hexp_tail (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h3 : (3 / 10 : ℝ) * ((1 / 7 : ℝ) / (n : ℝ) ^ 2) ≤ (1 / 10 : ℝ) / (n : ℝ) ^ 2 := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith only [hm2, h1, h2, h3]
  exact ⟨hM_le_U, hcore, h_nn, h_le_maj_sharp⟩

-- On the stationary probability band the positive logarithmic coordinate
-- never exceeds two, even at the far endpoint of the beta integral.
private theorem one_add_le_exp_sub_sq_sixth {x : ℝ} (hx : 0 ≤ x) (hi : x ≤ 2) :
    1+x ≤ Real.exp (x-x^2/6) := by
  let t := x-x^2/6
  have ht : (2/3:ℝ)*x ≤ t := by
    dsimp [t]; nlinarith only [mul_nonneg hx (sub_nonneg.mpr hi)]
  have ht₀ : 0 ≤ t := (mul_nonneg (by norm_num) hx).trans ht
  have s := Real.sum_le_exp_of_nonneg ht₀ 3
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,Nat.factorial] at s
  norm_num at s
  have sq := pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 2/3) hx) ht 2
  linarith only [s,sq,show t = x-x^2/6 by rfl,sq_nonneg x]

private theorem binomialLaplaceIntegrand_stationary_core_and_tail_wide_at {p : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) {n j : ℕ} (hn : 421 ≤ n)
    (hphase : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) {M : ℝ} (hM : 9 ≤ M)
    (ratio : M/Real.sqrt (n:ℝ) ≤ 46/100) (etail : Real.exp (-(1/4:ℝ)*M^2) ≤ (1/7:ℝ)/(n:ℝ)^2) :
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
        (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/10:ℝ)/(n:ℝ)^2 := by
  have nn : (421:ℝ) ≤ n := by exact_mod_cast hn
  have root : 20 ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [nn])
  have ns : 0 < Real.sqrt (n:ℝ) := by linarith only [root]
  have np : 0 < (n:ℝ) := by linarith only [nn]
  have pp : 0 < p := by linarith only [hp.1]
  have qp : 0 < 1-p := by linarith only [hp.2]
  let σ := Real.sqrt (p*(1-p))
  have sp : 0 < σ := Real.sqrt_pos.mpr (mul_pos pp qp)
  have ss : σ^2 = p*(1-p) := Real.sq_sqrt (mul_pos pp qp).le
  have shi : σ ≤ 1/2 := by nlinarith only [ss,sp,sq_nonneg (p-1/2)]
  have slo : 48/100 ≤ σ := by
    nlinarith only [sp,ss,mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2),hp.1]
  have Mle : M ≤ binomialLaplaceUpper p n := by
    change M ≤ (1-p)*Real.sqrt (n:ℝ)/σ
    rw [le_div_iff₀ sp]
    have rm : M ≤ (46/100:ℝ)*Real.sqrt (n:ℝ) := (div_le_iff₀ ns).mp ratio
    linarith only [mul_le_mul shi rm (by linarith only [hM]) (by norm_num),
      mul_le_mul_of_nonneg_right (show (23/100:ℝ) ≤ 1-p by linarith only [hp.2]) ns.le]
  let m := n-1-j
  have jn : j < n := Nat.cast_lt.mp (by nlinarith only [hp.2,hphase.2,nn] : (j:ℝ) < n)
  have meq : (m:ℝ) = (n:ℝ)-1-(j:ℝ) := by
    dsimp [m]; rw [Nat.cast_sub (by omega : j ≤ n-1),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have jlo : (996/1000:ℝ)*((n:ℝ)*p) ≤ j := by nlinarith only [hphase.1,nn,hp.1]
  have mlo : (996/1000:ℝ)*((n:ℝ)*(1-p)) ≤ m := by rw [meq]; nlinarith only [hphase.2,nn,hp.2]
  have core : ∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
      (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2) := by
    intro u hu
    apply stationary_beta_gaussian_shape_wide_421 hp (by omega) hphase hu.1
    linarith only [hu.2,(div_le_iff₀ ns).mp ratio,ns]

  have outer : ∀ u ∈ Icc M (binomialLaplaceUpper p n),
      0 ≤ binomialLaplaceIntegrand p n j u ∧
      binomialLaplaceIntegrand p n j u ≤ Real.exp (-(1/4:ℝ)*u^2) := by
    intro u hu
    have u9 : 9 ≤ u := hM.trans hu.1
    have u0 : 0 ≤ u := by linarith only [u9]
    let x := σ*u/(p*Real.sqrt (n:ℝ))
    let w := σ*u/((1-p)*Real.sqrt (n:ℝ))
    have x0 : 0 ≤ x := div_nonneg (mul_nonneg sp.le u0) (by positivity)
    have w0 : 0 ≤ w := div_nonneg (mul_nonneg sp.le u0) (by positivity)
    have ucap : u*σ ≤ (1-p)*Real.sqrt (n:ℝ) := (le_div_iff₀ sp).mp hu.2
    have w1 : w ≤ 1 := (div_le_one (by positivity)).2 (by linarith only [ucap])
    have x2 : x ≤ 2 := (div_le_iff₀ (by positivity)).2 (by
      linarith only [ucap,mul_le_mul_of_nonneg_right (show 1-p ≤ 2*p by linarith only [hp.1]) ns.le])
    have eq : binomialLaplaceIntegrand p n j u = (1+x)^j*(1-w)^m := rfl
    rw [eq]
    refine ⟨mul_nonneg (pow_nonneg (by linarith only [x0]) _) (pow_nonneg (by linarith only [w1]) _),?_⟩
    have e1 := pow_le_pow_left₀ (show 0 ≤ 1+x by linarith only [x0]) (one_add_le_exp_sub_sq_sixth x0 x2) j
    have e2 := pow_le_pow_left₀ (sub_nonneg.mpr w1) (one_sub_le_exp_neg_sub_sq w0) m
    rw [← Real.exp_nat_mul] at e1 e2
    have ep := mul_le_mul e1 e2 (by positivity [sub_nonneg.mpr w1]) (Real.exp_pos _).le
    rw [← Real.exp_add] at ep
    apply ep.trans (Real.exp_le_exp.mpr ?_)
    have lin : (j:ℝ)*x-(m:ℝ)*w ≤ (1/20:ℝ)*u := by
      have zero : ((n:ℝ)*p)*x = ((n:ℝ)*(1-p))*w := by
        dsimp [x,w]; field_simp [pp.ne',qp.ne',ns.ne']
      have jle := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ (n:ℝ)*p by linarith only [hphase.2]) x0
      have mc : (n:ℝ)*(1-p)-1 ≤ m := by rw [meq]; linarith only [hphase.2]
      have mle := mul_le_mul_of_nonneg_right mc w0
      have wt : w ≤ (1/20:ℝ)*u := by
        have A := mul_le_mul ((div_le_one qp).2 (by linarith only [shi,hp.2]: σ ≤ 1-p))
          (div_le_div_of_nonneg_left u0 (by norm_num : (0:ℝ) < 20) root) (div_nonneg u0 ns.le) zero_le_one
        dsimp [w]; rw [div_mul_div_comm] at A
        linarith only [A]
      linarith only [zero,jle,mle,wt]
    have xs : ((n:ℝ)*p)*x^2 = (1-p)*u^2 := by
      dsimp [x]; rw [div_pow,mul_pow,mul_pow,ss,Real.sq_sqrt np.le]
      field_simp [pp.ne',np.ne']
    have ws : ((n:ℝ)*(1-p))*w^2 = p*u^2 := by
      dsimp [w]; rw [div_pow,mul_pow,mul_pow,ss,Real.sq_sqrt np.le]
      field_simp [qp.ne',np.ne']
    have xs' := mul_le_mul_of_nonneg_right jlo (sq_nonneg x)
    have ws' := mul_le_mul_of_nonneg_right mlo (sq_nonneg w)
    have coarse := mul_le_mul_of_nonneg_right hp.1 (sq_nonneg u)
    linarith only [lin,xs,ws,xs',ws',coarse,mul_nonneg u0 (sub_nonneg.mpr u9),sq_nonneg u]
  have hf : IntervalIntegrable (binomialLaplaceIntegrand p n j) volume M (binomialLaplaceUpper p n) := by
    unfold binomialLaplaceIntegrand;exact Continuous.intervalIntegrable (by fun_prop) _ _
  let g : ℝ → ℝ := fun u => u*Real.exp (-(1/4:ℝ)*u^2)
  have hg : IntervalIntegrable g volume M (binomialLaplaceUpper p n) :=
    Continuous.intervalIntegrable (by dsimp [g];fun_prop) _ _
  have compare : (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/9:ℝ)*∫ u in M..binomialLaplaceUpper p n,g u := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on Mle hf (hg.const_mul _)
    intro u hu
    apply (outer u hu).2.trans
    dsimp [g]; rw [← mul_assoc]
    exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith only [hM,hu.1])
  have intBound : (∫ u in M..binomialLaplaceUpper p n,g u) ≤ 2*Real.exp (-(1/4:ℝ)*M^2) := by
    let G : ℝ → ℝ := fun t => -2*Real.exp (-(1/4:ℝ)*t^2)
    have der (t : ℝ) : HasDerivAt G (g t) t :=
      (((hasDerivAt_pow 2 t).const_mul (-(1/4:ℝ))).exp.const_mul (-2)).congr_deriv (by dsimp [g];ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => der t) hg]
    dsimp [G]
    linarith only [(Real.exp_pos (-(1/4:ℝ)*(binomialLaplaceUpper p n)^2)).le]
  refine ⟨Mle,core,intervalIntegral.integral_nonneg Mle (fun u hu => (outer u hu).1),?_⟩
  calc
    _ ≤ _ := compare
    _ ≤ (1/9:ℝ)*(2*((1/7:ℝ)/(n:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left (intBound.trans (mul_le_mul_of_nonneg_left etail (by norm_num))) (by norm_num)
    _ = (2/63:ℝ)/(n:ℝ)^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg (n:ℝ))

private theorem binomialLaplaceIntegrand_stationary_core_and_tail_at {p : ℝ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) {n j : ℕ} (hn : 2500 ≤ n)
    (hphase : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) {M : ℝ} (hM : 9 ≤ M)
    (ratio : M/Real.sqrt (n:ℝ) ≤ 19/100) (etail : Real.exp (-(1/4:ℝ)*M^2) ≤ (1/7:ℝ)/(n:ℝ)^2) :
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
        (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/10:ℝ)/(n:ℝ)^2 := by
  apply binomialLaplaceIntegrand_stationary_core_and_tail_wide_at
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ (by omega)
    ⟨by linarith only [hphase.1],by linarith only [hphase.2]⟩ hM (ratio.trans (by norm_num)) etail

private theorem binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_421 {p : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) {n j : ℕ} (hn : 421 ≤ n) (htop : n ≤ 2916)
    (hphase : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    let M := (73/8:ℝ)
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
        (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/10:ℝ)/(n:ℝ)^2 := by
  obtain ⟨_,ratio,etail,_⟩ := stationary_scale_fixed_from_421 hn htop
  apply binomialLaplaceIntegrand_stationary_core_and_tail_wide_at
    ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ hn
    ⟨by linarith only [hphase.1],by linarith only [hphase.2]⟩ (by norm_num) ratio etail

private theorem binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_625 {p : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) {n j : ℕ} (hn : 625 ≤ n) (htop : n ≤ 2916)
    (hphase : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    let M := (73/8:ℝ)
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
        (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/10:ℝ)/(n:ℝ)^2 := by
  exact binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_421 hp (by omega) htop hphase

private theorem binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_700 {p : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) {n j : ℕ} (hn : 700 ≤ n) (htop : n ≤ 2916)
    (hphase : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    let M := (73/8:ℝ)
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
        (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/10:ℝ)/(n:ℝ)^2 := by
  exact binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_625 hp (by omega) htop hphase

private theorem binomialLaplaceIntegrand_stationary_core_and_tail_upper {p : ℝ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) {n j : ℕ} (hn : 10000 ≤ n)
    (hphase : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    let M := 3*fourthSqrt n^2
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
        (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/10:ℝ)/(n:ℝ)^2 := by
  obtain ⟨_,_,h2,_,ratio,tail,_⟩ := scale_bounds_from_10000 hn
  apply binomialLaplaceIntegrand_stationary_core_and_tail_at hp (by omega) hphase
    (by linarith only [h2]) (ratio.trans (by norm_num))
  convert tail using 2; ring

private theorem binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_4900 {p : ℝ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) {n j : ℕ} (hn : 4900 ≤ n)
    (hphase : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    let M := (10/3:ℝ)*fourthSqrt n^2
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
        (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/10:ℝ)/(n:ℝ)^2 := by
  obtain ⟨_,_,h2,_,ratio,tail,_⟩ := scale_bounds_from_4900 hn
  exact binomialLaplaceIntegrand_stationary_core_and_tail_at hp (by omega) hphase
    (by linarith only [h2]) (ratio.trans (by norm_num)) tail

private theorem binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_2500 {p : ℝ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) {n j : ℕ} (hn : 2500 ≤ n) (htop : n ≤ 4900)
    (hphase : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    let M := (19/2:ℝ)
    M ≤ binomialLaplaceUpper p n ∧
      (∀ u ∈ Icc (0:ℝ) M, binomialLaplaceIntegrand p n j u ≤
        (51/50:ℝ)*Real.exp (-(11/25:ℝ)*u^2)) ∧
      0 ≤ (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ∧
      (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
        (1/10:ℝ)/(n:ℝ)^2 := by
  obtain ⟨_,ratio,tail,_⟩ := stationary_scale_fixed_from_2500 hn htop
  exact binomialLaplaceIntegrand_stationary_core_and_tail_at hp hn hphase (by norm_num) ratio tail

/-- Third-order Gaussian polynomial comparison model on `[0, M_n]`:
`1 + w_1(u) + (w_2(u) + w_1(u)^2 / 2) + (w_3(u) + w_1(u) w_2(u) + w_1(u)^3 / 6)`. -/
def binomialModelPoly3 (p : ℝ) (n : ℕ) (δ u : ℝ) : ℝ :=
  let σ := Real.sqrt (p * (1 - p))
  let w1 := ((p + δ) * u + (1 - 2 * p) / 3 * u ^ 3) / (σ * Real.sqrt (n : ℝ))
  let w2 := ((p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2 - (p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4) /
    ((n : ℝ) * p * (1 - p))
  let w3 := ((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 * u ^ 3 + ((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5) /
    ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p))
  1 + w1 + (w2 + w1 ^ 2 / 2) + (w3 + w1 * w2 + w1 ^ 3 / 6)

private structure SecondOrderBoxCert where
  p_lo : ℝ
  p_hi : ℝ
  d_lo : ℝ
  d_hi : ℝ
  a1_num : ℝ
  d_abs : ℝ
  d1_abs : ℝ
  v_lo : ℝ
  s_lo : ℝ
  s_hi : ℝ
  rho_lo : ℝ
  skew_hi : ℝ
  p3q3_hi : ℝ
  p2q2_hi : ℝ
  LP2_hi : ℝ

private def SecondOrderBoxCert.coreErr (B : SecondOrderBoxCert) (upperOnly : Bool := false) : ℝ :=
  let q_lo := 1 - B.p_hi
  let a1 := B.a1_num / B.s_lo
  let a3 := B.skew_hi / (3 * B.s_lo)
  let b2 := (B.p_hi ^ 2 + B.d_abs * B.skew_hi) / (2 * B.v_lo)
  let b4 := B.p3q3_hi / (4 * B.v_lo)
  let c3 := (B.d_abs * (1 - B.p_lo) ^ 3 + B.d1_abs * B.p_hi ^ 3) / (3 * B.s_lo * B.v_lo)
  let c5 := B.skew_hi * B.p2q2_hi / (5 * B.s_lo * B.v_lo)
  let K_z1 := B.s_hi / B.p_lo
  let K_z2 := B.s_hi / q_lo
  let r4 := (3 / 10 : ℝ) * (B.d_abs * K_z1 ^ 4 + B.d1_abs * K_z2 ^ 4)
  let r6 := ((B.p_hi + 1 / 500) * K_z1 ^ 6 + (1 - B.p_lo + 1 / 500) * K_z2 ^ 6) / 4
  let eps_u : ℝ := 1 / 14
  let S2 := b2 + eps_u * c3
  let S4 := b4 + eps_u * c5 + (1 / 85000 : ℝ) * r4 + eps_u ^ 2 * r6
  let Y1 := a1 + eps_u * S2
  let Y3 := a3 + eps_u * S4
  let int_y4 := (Y1 ^ 4 * (519/100) + 4 * Y1 ^ 3 * Y3 * (295/10) + 6 * Y1 ^ 2 * Y3 ^ 2 * 235 +
    4 * Y1 * Y3 ^ 3 * 2400 + Y3 ^ 4 * 30000) * (51 / 50 : ℝ) / 24
  let R6 := if upperOnly then 0 else r6
  let Q4 := if upperOnly then eps_u*c5 + (1/85000:ℝ)*r4 + eps_u^2*r6 else S4
  let int_Rtot := r4 * (377/100) + R6 * (1881/100)
  let W3R_3 := c3 + eps_u * r4
  let W3R_5 := c5 + eps_u * r6
  let int_w1_W3R := a1 * W3R_3 * (377/100) + (a1 * W3R_5 + a3 * W3R_3) * (1881/100) + a3 * W3R_5 * (1317/10)
  let int_S2_half := (1 / 2 : ℝ) * (S2 ^ 2 * (377/100) + 2 * S2 * S4 * (1881/100) + S4 ^ 2 * (1317/10))
  let int_w1sq_S := (1 / 2 : ℝ) * (a1 ^ 2 * S2 * (377/100) + (a1 ^ 2 * Q4 + 2 * a1 * a3 * S2) * (1881/100) +
    (2 * a1 * a3 * Q4 + a3 ^ 2 * S2) * (1317/10) + a3 ^ 2 * Q4 * 1185)
  let int_w1_S2_half := (1 / 1164 : ℝ) * (a1 * S2 ^ 2 * ((377/100) + (1881/100)) +
    (2 * a1 * S2 * S4 + a3 * S2 ^ 2) * ((1881/100) + (1317/10)) +
    (a1 * S4 ^ 2 + 2 * a3 * S2 * S4) * ((1317/10) + 1185) + a3 * S4 ^ 2 * (1185 + 13040))
  let int_S3_sixth := (1 / 510000 : ℝ) * (S2 ^ 3 * (1881/100) + 3 * S2 ^ 2 * S4 * (1317/10) +
    3 * S2 * S4 ^ 2 * 1185 + S4 ^ 3 * 13040)
  int_y4 + int_Rtot + int_w1_W3R + int_S2_half + int_w1sq_S + int_w1_S2_half + int_S3_sixth

private def SecondOrderBoxCert.scoreErr (B : SecondOrderBoxCert) : ℝ :=
  ((2 / 5 : ℝ) * B.coreErr +
    (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi +
    (1 / 2 : ℝ) * B.LP2_hi ^ 2 + (7 / 20 : ℝ) * B.LP2_hi + 1 / 2) / B.rho_lo

private def SecondOrderBoxCert.Valid (B : SecondOrderBoxCert) : Prop :=
  1 / 5 ≤ B.p_lo ∧ B.p_lo ≤ B.p_hi ∧ B.p_hi ≤ 4 / 5 ∧
  0 < B.v_lo ∧ 0 < B.s_lo ∧ B.s_lo ^ 2 ≤ B.v_lo ∧ 0 < B.rho_lo ∧
  B.d_abs ≤ 2 ∧ B.d1_abs ≤ 3 ∧ B.LP2_hi ≤ 20 ∧ B.coreErr ≤ 20000 ∧
  (∀ p ∈ Icc B.p_lo B.p_hi,
    B.v_lo ≤ p * (1 - p) ∧ p * (1 - p) ≤ B.s_hi ^ 2 ∧ B.rho_lo ≤ rhoB p ∧
      |1 - 2 * p| ≤ B.skew_hi ∧ p ^ 3 + (1 - p) ^ 3 ≤ B.p3q3_hi ∧
      p ^ 2 + (1 - p) ^ 2 ≤ B.p2q2_hi) ∧
  (∀ δ ∈ Icc B.d_lo B.d_hi, |δ| ≤ B.d_abs ∧ |1 + δ| ≤ B.d1_abs) ∧
  (∀ p ∈ Icc B.p_lo B.p_hi, ∀ δ ∈ Icc B.d_lo B.d_hi,
    |p + δ| ≤ B.a1_num ∧ |binomialPrefactorLP2 p δ| ≤ B.LP2_hi)

private theorem cross_poly_collect_deg12 (R4 R6 A1 A3 W3 W5 s2 s4 q4 U N : ℝ) :
    (R4 * U ^ 4 + R6 * U ^ 6) / N +
      ((A1 * U + A3 * U ^ 3) * (W3 * U ^ 3 + W5 * U ^ 5)) / N +
      ((1 / 2 : ℝ) * (s2 * U ^ 2 + s4 * U ^ 4) ^ 2) / N +
      ((1 / 2 : ℝ) * (A1 * U + A3 * U ^ 3) ^ 2 * (s2 * U ^ 2 + q4 * U ^ 4)) / N +
      ((1 / 1164 : ℝ) * (A1 * s2 ^ 2 * (U ^ 4 + U ^ 6) +
        (2 * A1 * s2 * s4 + A3 * s2 ^ 2) * (U ^ 6 + U ^ 8) +
        (A1 * s4 ^ 2 + 2 * A3 * s2 * s4) * (U ^ 8 + U ^ 10) +
        A3 * s4 ^ 2 * (U ^ 10 + U ^ 12))) / N +
      ((1 / 510000 : ℝ) * (s2 * U ^ 2 + s4 * U ^ 4) ^ 3) / N =
    ((R4 + A1 * W3 + (1 / 2 : ℝ) * s2 ^ 2 + (1 / 2 : ℝ) * (A1 ^ 2 * s2) +
        (1 / 1164 : ℝ) * (A1 * s2 ^ 2)) * U ^ 4 +
      (R6 + (A1 * W5 + A3 * W3) + s2 * s4 +
        (1 / 2 : ℝ) * (A1 ^ 2 * q4 + 2 * A1 * A3 * s2) +
        (1 / 1164 : ℝ) * (A1 * s2 ^ 2 + (2 * A1 * s2 * s4 + A3 * s2 ^ 2)) +
        (1 / 510000 : ℝ) * s2 ^ 3) * U ^ 6 +
      (A3 * W5 + (1 / 2 : ℝ) * s4 ^ 2 +
        (1 / 2 : ℝ) * (2 * A1 * A3 * q4 + A3 ^ 2 * s2) +
        (1 / 1164 : ℝ) * ((2 * A1 * s2 * s4 + A3 * s2 ^ 2) + (A1 * s4 ^ 2 + 2 * A3 * s2 * s4)) +
        (1 / 510000 : ℝ) * (3 * s2 ^ 2 * s4)) * U ^ 8 +
      ((1 / 2 : ℝ) * (A3 ^ 2 * q4) +
        (1 / 1164 : ℝ) * ((A1 * s4 ^ 2 + 2 * A3 * s2 * s4) + A3 * s4 ^ 2) +
        (1 / 510000 : ℝ) * (3 * s2 * s4 ^ 2)) * U ^ 10 +
      ((1 / 1164 : ℝ) * (A3 * s4 ^ 2) + (1 / 510000 : ℝ) * s4 ^ 3) * U ^ 12) / N := by
  ring

/-- For a comparison from above the negative logarithmic and quartic
remainders can be discarded with their signs intact. The same majorant
calculation also gives an absolute estimate when both signs are wanted. -/
private def remainderBound (upperOnly : Bool) (x : ℝ) := if upperOnly then x else |x|

private theorem remainderBound_le_abs (b : Bool) (x : ℝ) : remainderBound b x ≤ |x| := by
  cases b
  · exact le_rfl
  · exact le_abs_self x

private theorem remainderBound_add (b : Bool) (x y : ℝ) :
    remainderBound b (x+y) ≤ remainderBound b x + remainderBound b y := by
  cases b
  · exact abs_add_le _ _
  · exact le_rfl

private theorem remainderBound_mul (b : Bool) {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    remainderBound b (a*x) = a * remainderBound b x := by
  cases b <;> simp [remainderBound, abs_mul,abs_of_nonneg ha]

set_option maxHeartbeats 600000 in
private theorem binomialLaplaceIntegrand_model_integral_bound (upperOnly : Bool)
    (B : SecondOrderBoxCert) (hB : B.Valid) {p : ℝ} (hp : p ∈ Icc B.p_lo B.p_hi)
    {n j : ℕ} (hn : 85000 ≤ n) (hδ_mem : (j : ℝ) - (n : ℝ) * p ∈ Icc B.d_lo B.d_hi) :
    remainderBound upperOnly (∫ u in (0 : ℝ)..(5 * fourthSqrt n ^ 2),
        (binomialLaplaceIntegrand p n j u -
          Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n ((j : ℝ) - (n : ℝ) * p) u)) ≤
      B.coreErr upperOnly / (n : ℝ) ^ 2 := by
  obtain ⟨hp_lo, _, hp_hi, hv_lo_pos, hs_lo_pos, hs_lo_sq, _, hd_hi, hd1_hi, _, _, hp_props, hδ_props, hpδ_props⟩ := hB
  obtain ⟨hvp_lo, hvp_hi, _, hskew, hp3q3, hp2q2⟩ := hp_props p hp
  set δ : ℝ := (j : ℝ) - (n : ℝ) * p
  obtain ⟨hd, hd1⟩ := hδ_props δ hδ_mem
  obtain ⟨ha1_num, _⟩ := hpδ_props p hp δ hδ_mem
  have hp_15_45 : p ∈ Icc (1 / 5 : ℝ) (4 / 5) := ⟨hp_lo.trans hp.1, hp.2.trans hp_hi⟩
  have hδ_2 : |δ| ≤ 2 := hd.trans hd_hi
  obtain ⟨_, hcore_upper, _, _⟩ := binomialLaplaceIntegrand_core_and_tail_upper hp_15_45 hn hδ_2
  obtain ⟨hsqrt_ge, _, hs2_ge, _, hM_ratio, _, _⟩ := scale_bounds_from_85000 hn
  set M : ℝ := 5 * fourthSqrt n ^ 2
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hnR : (85000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsqrt_ge]
  have hp_pos : 0 < p := by linarith only [hp_15_45.1]
  have hq_pos : 0 < 1 - p := by linarith only [hp_15_45.2]
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)
  have hσ_sq : σ ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp_pos hq_pos).le
  have hs_lo_le : B.s_lo ≤ σ := by
    have : B.s_lo ^ 2 ≤ σ ^ 2 := by rw [hσ_sq]; exact hs_lo_sq.trans hvp_lo
    nlinarith only [this, hs_lo_pos, hσ_pos]
  have hσ4_le : σ ^ 4 ≤ B.s_hi ^ 4 := by
    calc σ ^ 4 = (σ ^ 2) ^ 2 := by ring
      _ ≤ (B.s_hi ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hσ_sq.trans_le hvp_hi) 2
      _ = B.s_hi ^ 4 := by ring
  have hσ6_le : σ ^ 6 ≤ B.s_hi ^ 6 := by
    calc σ ^ 6 = (σ ^ 2) ^ 3 := by ring
      _ ≤ (B.s_hi ^ 2) ^ 3 := pow_le_pow_left₀ (sq_nonneg _) (hσ_sq.trans_le hvp_hi) 3
      _ = B.s_hi ^ 6 := by ring
  set q_lo := 1 - B.p_hi
  have hp_lo_pos : 0 < B.p_lo := by linarith only [hp_lo]
  have hq_lo_pos : 0 < q_lo := by dsimp [q_lo]; linarith only [hp_hi]
  have hq_ge : q_lo ≤ 1 - p := by dsimp [q_lo]; linarith only [hp.2]
  set a1 := B.a1_num / B.s_lo
  set a3 := B.skew_hi / (3 * B.s_lo)
  set b2 := (B.p_hi ^ 2 + B.d_abs * B.skew_hi) / (2 * B.v_lo)
  set b4 := B.p3q3_hi / (4 * B.v_lo)
  set c3 := (B.d_abs * (1 - B.p_lo) ^ 3 + B.d1_abs * B.p_hi ^ 3) / (3 * B.s_lo * B.v_lo)
  set c5 := B.skew_hi * B.p2q2_hi / (5 * B.s_lo * B.v_lo)
  set K_z1 := B.s_hi / B.p_lo
  set K_z2 := B.s_hi / q_lo
  set r4 := (3 / 10 : ℝ) * (B.d_abs * K_z1 ^ 4 + B.d1_abs * K_z2 ^ 4)
  set r6 := ((B.p_hi + 1 / 500) * K_z1 ^ 6 + (1 - B.p_lo + 1 / 500) * K_z2 ^ 6) / 4
  set eps_u : ℝ := 1 / 14
  set S2 := b2 + eps_u * c3
  set S4 := b4 + eps_u * c5 + (1 / 85000 : ℝ) * r4 + eps_u ^ 2 * r6
  set Y1 := a1 + eps_u * S2
  set Y3 := a3 + eps_u * S4
  set W3R_3 := c3 + eps_u * r4
  set W3R_5 := c5 + eps_u * r6
  have ha1_nn : 0 ≤ a1 := div_nonneg ((abs_nonneg _).trans ha1_num) hs_lo_pos.le
  have ha3_nn : 0 ≤ a3 := div_nonneg ((abs_nonneg _).trans hskew) (by positivity)
  have hb2_nn : 0 ≤ b2 := div_nonneg (add_nonneg (sq_nonneg _)
    (mul_nonneg ((abs_nonneg _).trans hd) ((abs_nonneg _).trans hskew))) (by positivity)
  have hb4_nn : 0 ≤ b4 := div_nonneg ((by positivity : 0 ≤ p ^ 3 + (1 - p) ^ 3).trans hp3q3) (by positivity)
  have hc3_nn : 0 ≤ c3 := div_nonneg (add_nonneg
    (mul_nonneg ((abs_nonneg _).trans hd) (pow_nonneg (by linarith only [hp.1, hp.2, hp_hi]) 3))
    (mul_nonneg ((abs_nonneg _).trans hd1) (pow_nonneg (by linarith only [hp_lo, hp.1, hp.2]) 3))) (by positivity)
  have hc5_nn : 0 ≤ c5 := div_nonneg (mul_nonneg ((abs_nonneg _).trans hskew)
    ((by positivity : 0 ≤ p ^ 2 + (1 - p) ^ 2).trans hp2q2)) (by positivity)
  have hr4_nn : 0 ≤ r4 := mul_nonneg (by norm_num) (add_nonneg
    (mul_nonneg ((abs_nonneg _).trans hd) (by positivity))
    (mul_nonneg ((abs_nonneg _).trans hd1) (by positivity)))
  have hr6_nn : 0 ≤ r6 := div_nonneg (add_nonneg
    (mul_nonneg (by linarith only [hp_lo, hp.1, hp.2]) (by positivity))
    (mul_nonneg (by linarith only [hp.1, hp.2, hp_hi]) (by positivity))) (by norm_num)
  have hS2_nn : 0 ≤ S2 := by dsimp [S2, eps_u]; positivity
  have hS4_nn : 0 ≤ S4 := by dsimp [S4, eps_u]; positivity
  have hY1_nn : 0 ≤ Y1 := by dsimp [Y1, eps_u]; positivity
  have hY3_nn : 0 ≤ Y3 := by dsimp [Y3, eps_u]; positivity
  have hW3R3_nn : 0 ≤ W3R_3 := by dsimp [W3R_3, eps_u]; positivity
  have hW3R5_nn : 0 ≤ W3R_5 := by dsimp [W3R_5, eps_u]; positivity
  -- Define pointwise majorant function on [0, M]:
  let P44 : ℝ → ℝ := fun u =>
    ((Y1 ^ 4 * u ^ 4 + 4 * Y1 ^ 3 * Y3 * u ^ 6 + 6 * Y1 ^ 2 * Y3 ^ 2 * u ^ 8 +
      4 * Y1 * Y3 ^ 3 * u ^ 10 + Y3 ^ 4 * u ^ 12) * (51 / 50 : ℝ) / 24) *
      Real.exp (-(11 / 25 : ℝ) * u ^ 2) / (n : ℝ) ^ 2
  let R6 : ℝ := if upperOnly then 0 else r6
  let Q4 : ℝ := if upperOnly then eps_u*c5 + (1/85000:ℝ)*r4 + eps_u^2*r6 else S4
  have hR6 : 0 ≤ R6 := by cases upperOnly <;> simp [R6,hr6_nn]
  have hQ4 : 0 ≤ Q4 := by cases upperOnly <;> simp only [Q4,Bool.false_eq_true,ite_false,ite_true] <;> positivity
  let c50_4 := r4 + a1 * W3R_3 + (1 / 2 : ℝ) * S2 ^ 2 + (1 / 2 : ℝ) * (a1 ^ 2 * S2) +
    (1 / 1164 : ℝ) * (a1 * S2 ^ 2)
  let c50_6 := R6 + (a1 * W3R_5 + a3 * W3R_3) + S2 * S4 +
    (1 / 2 : ℝ) * (a1 ^ 2 * Q4 + 2 * a1 * a3 * S2) +
    (1 / 1164 : ℝ) * (a1 * S2 ^ 2 + (2 * a1 * S2 * S4 + a3 * S2 ^ 2)) +
    (1 / 510000 : ℝ) * S2 ^ 3
  let c50_8 := a3 * W3R_5 + (1 / 2 : ℝ) * S4 ^ 2 +
    (1 / 2 : ℝ) * (2 * a1 * a3 * Q4 + a3 ^ 2 * S2) +
    (1 / 1164 : ℝ) * ((2 * a1 * S2 * S4 + a3 * S2 ^ 2) + (a1 * S4 ^ 2 + 2 * a3 * S2 * S4)) +
    (1 / 510000 : ℝ) * (3 * S2 ^ 2 * S4)
  let c50_10 := (1 / 2 : ℝ) * (a3 ^ 2 * Q4) +
    (1 / 1164 : ℝ) * ((a1 * S4 ^ 2 + 2 * a3 * S2 * S4) + a3 * S4 ^ 2) +
    (1 / 510000 : ℝ) * (3 * S2 * S4 ^ 2)
  let c50_12 := (1 / 1164 : ℝ) * (a3 * S4 ^ 2) + (1 / 510000 : ℝ) * S4 ^ 3
  let P50 : ℝ → ℝ := fun u =>
    (c50_4 * u ^ 4 + c50_6 * u ^ 6 + c50_8 * u ^ 8 + c50_10 * u ^ 10 + c50_12 * u ^ 12) *
      Real.exp (-(1 / 2 : ℝ) * u ^ 2) / (n : ℝ) ^ 2
  have hpw : ∀ u ∈ Icc (0 : ℝ) M,
      remainderBound upperOnly (binomialLaplaceIntegrand p n j u -
          Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u) ≤ P44 u + P50 u := by
    intro u hu
    have hu_rat : u / Real.sqrt (n : ℝ) ≤ eps_u :=
      (div_le_div_of_nonneg_right hu.2 hn_sqrt_pos.le).trans (hM_ratio.trans (by norm_num [eps_u]))
    set m : ℕ := n - 1 - j
    have hδ_b := abs_le.mp hδ_2
    have hj_lt_n : j < n := (Nat.cast_lt (α := ℝ)).mp (by
      have hnp : (n : ℝ) * p ≤ (4 / 5 : ℝ) * (n : ℝ) := by
        calc (n : ℝ) * p ≤ (n : ℝ) * (4 / 5) := mul_le_mul_of_nonneg_left hp_15_45.2 hnR_pos.le
          _ = (4 / 5 : ℝ) * (n : ℝ) := by ring
      dsimp [δ] at hδ_b; linarith only [hnp, hnR, hδ_b.2])
    have hmR_eq : (m : ℝ) = (n : ℝ) * (1 - p) - (1 + δ) := by
      have : (m : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
        dsimp [m]; rw [Nat.cast_sub (by omega : j ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [this]; dsimp [δ]; ring
    set z₁ : ℝ := σ * u / (p * Real.sqrt (n : ℝ))
    set z₂ : ℝ := -(σ * u / ((1 - p) * Real.sqrt (n : ℝ)))
    have hσ_le_half : σ ≤ 1 / 2 := by
      have : σ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by rw [hσ_sq]; nlinarith only [sq_nonneg (p - 1 / 2)]
      nlinarith only [this, hσ_pos]
    have hz₁_nn : 0 ≤ z₁ := div_nonneg (mul_nonneg hσ_pos.le hu.1) (by positivity)
    have hz₂_np : z₂ ≤ 0 := neg_nonpos.mpr (div_nonneg (mul_nonneg hσ_pos.le hu.1) (by positivity))
    have hz₁_hi : z₁ ≤ 4 / 25 := by
      have hsp : σ / p ≤ 2 := by
        rw [div_le_iff₀ hp_pos]
        nlinarith only [hσ_sq, hp_pos, mul_nonneg hp_pos.le (show 0 ≤ 5*p-1 by linarith only [hp_15_45.1])]
      calc z₁ = (σ / p) * (u / Real.sqrt (n : ℝ)) := by dsimp [z₁]; rw [← div_mul_div_comm]
        _ ≤ (2 : ℝ) * (1 / 14) := mul_le_mul hsp hu_rat (div_nonneg hu.1 hn_sqrt_pos.le) (by norm_num)
        _ ≤ 4 / 25 := by norm_num
    have hz₂_lo : -(4 / 25 : ℝ) ≤ z₂ := by
      have hsq' : σ / (1 - p) ≤ 2 := by
        rw [div_le_iff₀ hq_pos]
        nlinarith only [hσ_sq, hq_pos, mul_nonneg hq_pos.le (show 0 ≤ 4-5*p by linarith only [hp_15_45.2])]
      have : -z₂ ≤ 4 / 25 := by
        calc -z₂ = (σ / (1 - p)) * (u / Real.sqrt (n : ℝ)) := by dsimp [z₂]; rw [neg_neg, ← div_mul_div_comm]
          _ ≤ (2 : ℝ) * (1 / 14) := mul_le_mul hsq' hu_rat (div_nonneg hu.1 hn_sqrt_pos.le) (by norm_num)
          _ ≤ 4 / 25 := by norm_num
      linarith only [this]
    have hr1 := abs_log_one_add_sub_quintic_le (z := z₁) ⟨by linarith only [hz₁_nn], by linarith only [hz₁_hi]⟩
    have hr2 := abs_log_one_add_sub_quintic_le (z := z₂) ⟨by linarith only [hz₂_lo], by linarith only [hz₂_np]⟩
    set rem1 := Real.log (1 + z₁) - (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3 - z₁ ^ 4 / 4 + z₁ ^ 5 / 5)
    set rem2 := Real.log (1 + z₂) - (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3 - z₂ ^ 4 / 4 + z₂ ^ 5 / 5)
    set w1 := ((p + δ) * u + (1 - 2 * p) / 3 * u ^ 3) / (σ * Real.sqrt (n : ℝ))
    set w2 := ((p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2 - (p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4) /
      ((n : ℝ) * p * (1 - p))
    set w3 := ((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 * u ^ 3 + ((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5) /
      ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p))
    set R5_poly := δ * (-z₁ ^ 4 / 4 + z₁ ^ 5 / 5) - (1 + δ) * (-z₂ ^ 4 / 4 + z₂ ^ 5 / 5)
    set R_tot := (j : ℝ) * rem1 + (m : ℝ) * rem2 + R5_poly
    have hlog_sum :
        (j : ℝ) * Real.log (1 + z₁) + (m : ℝ) * Real.log (1 + z₂) =
          -u ^ 2 / 2 + (w1 + (w2 + w3 + R_tot)) := by
      have hl1 : Real.log (1 + z₁) = rem1 + (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3 - z₁ ^ 4 / 4 + z₁ ^ 5 / 5) := by
        dsimp [rem1]; ring
      have hl2 : Real.log (1 + z₂) = rem2 + (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3 - z₂ ^ 4 / 4 + z₂ ^ 5 / 5) := by
        dsimp [rem2]; ring
      have hj_eq : (j : ℝ) = (n : ℝ) * p + δ := by dsimp [δ]; ring
      rw [hl1, hl2]
      suffices hpoly :
          (j : ℝ) * (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3 - z₁ ^ 4 / 4 + z₁ ^ 5 / 5) +
              (m : ℝ) * (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3 - z₂ ^ 4 / 4 + z₂ ^ 5 / 5) =
            -u ^ 2 / 2 + w1 + w2 + w3 + R5_poly by
        dsimp [R_tot]; linarith only [hpoly, show
          (j : ℝ) * (rem1 + (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3 - z₁ ^ 4 / 4 + z₁ ^ 5 / 5)) +
            (m : ℝ) * (rem2 + (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3 - z₂ ^ 4 / 4 + z₂ ^ 5 / 5)) =
            (j : ℝ) * rem1 + (m : ℝ) * rem2 +
              ((j : ℝ) * (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3 - z₁ ^ 4 / 4 + z₁ ^ 5 / 5) +
                (m : ℝ) * (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3 - z₂ ^ 4 / 4 + z₂ ^ 5 / 5)) by ring]
      rw [hj_eq, hmR_eq]
      have hsqn : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
      have hcun : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [show Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) by ring, hsqn]
      have h4n : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
        rw [show Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 by ring, hsqn]
      have h5n : Real.sqrt (n : ℝ) ^ 5 = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
        rw [show Real.sqrt (n : ℝ) ^ 5 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 * Real.sqrt (n : ℝ) by ring, hsqn]
      have hσ3 : σ ^ 3 = σ * (p * (1 - p)) := by
        rw [show σ ^ 3 = σ * σ ^ 2 by ring, hσ_sq]
      have hσ4 : σ ^ 4 = (p * (1 - p)) ^ 2 := by
        rw [show σ ^ 4 = (σ ^ 2) ^ 2 by ring, hσ_sq]
      have hσ5 : σ ^ 5 = σ * (p * (1 - p)) ^ 2 := by
        rw [show σ ^ 5 = σ * (σ ^ 2) ^ 2 by ring, hσ_sq]
      have hk1 : ((n : ℝ) * p + δ) * z₁ + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ =
          ((p + δ) * u) / (σ * Real.sqrt (n : ℝ)) := by
        dsimp [z₁, z₂]
        calc ((n : ℝ) * p + δ) * (σ * u / (p * Real.sqrt (n : ℝ))) +
              ((n : ℝ) * (1 - p) - (1 + δ)) * -(σ * u / ((1 - p) * Real.sqrt (n : ℝ)))
            = (σ * (p + δ) * u) / (p * (1 - p) * Real.sqrt (n : ℝ)) := by
              field_simp [hp_pos.ne', hq_pos.ne', hn_sqrt_pos.ne']; ring
          _ = (σ * (p + δ) * u) / (σ ^ 2 * Real.sqrt (n : ℝ)) := by rw [hσ_sq]
          _ = ((p + δ) * u) / (σ * Real.sqrt (n : ℝ)) := by
              field_simp [hσ_pos.ne', hn_sqrt_pos.ne']
      have hk2 : -(((n : ℝ) * p + δ) * z₁ ^ 2 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 2) / 2 =
          -u ^ 2 / 2 + ((p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2) / ((n : ℝ) * p * (1 - p)) := by
        dsimp [z₁, z₂]
        simp_rw [neg_sq, div_pow, mul_pow, hsqn, hσ_sq]
        field_simp [hp_pos.ne', hq_pos.ne', hnR_pos.ne']
        ring
      have hk3 : (((n : ℝ) * p + δ) * z₁ ^ 3 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 3) / 3 =
          ((1 - 2 * p) / 3 * u ^ 3) / (σ * Real.sqrt (n : ℝ)) +
            ((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 * u ^ 3) /
              ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) := by
        rw [← mul_left_inj' hσ_pos.ne']
        dsimp [z₁, z₂]
        simp_rw [(by decide : Odd 3).neg_pow, div_pow, mul_pow, hcun, hσ3]
        field_simp [hp_pos.ne', hq_pos.ne', hn_sqrt_pos.ne', hnR_pos.ne', hσ_pos.ne']
        simp_rw [hσ_sq]
        ring
      have hk4 : -(((n : ℝ) * p + δ) * z₁ ^ 4 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 4) / 4 =
          -((p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4) / ((n : ℝ) * p * (1 - p)) +
            (δ * (-z₁ ^ 4 / 4) - (1 + δ) * (-z₂ ^ 4 / 4)) := by
        suffices -(n : ℝ) * (p * z₁ ^ 4 + (1 - p) * z₂ ^ 4) / 4 =
            -((p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4) / ((n : ℝ) * p * (1 - p)) by
          linarith only [this, show -(((n : ℝ) * p + δ) * z₁ ^ 4 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 4) / 4 =
            -(n : ℝ) * (p * z₁ ^ 4 + (1 - p) * z₂ ^ 4) / 4 + (δ * (-z₁ ^ 4 / 4) - (1 + δ) * (-z₂ ^ 4 / 4)) by ring]
        dsimp [z₁, z₂]
        simp_rw [(by decide : Even 4).neg_pow, div_pow, mul_pow, h4n, hσ4]
        field_simp [hp_pos.ne', hq_pos.ne', hnR_pos.ne']
        ring
      have hk5 : (((n : ℝ) * p + δ) * z₁ ^ 5 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 5) / 5 =
          (((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) +
            (δ * (z₁ ^ 5 / 5) - (1 + δ) * (z₂ ^ 5 / 5)) := by
        suffices (n : ℝ) * (p * z₁ ^ 5 + (1 - p) * z₂ ^ 5) / 5 =
            (((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) by
          linarith only [this, show (((n : ℝ) * p + δ) * z₁ ^ 5 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 5) / 5 =
            (n : ℝ) * (p * z₁ ^ 5 + (1 - p) * z₂ ^ 5) / 5 + (δ * (z₁ ^ 5 / 5) - (1 + δ) * (z₂ ^ 5 / 5)) by ring]
        rw [← mul_left_inj' hσ_pos.ne']
        dsimp [z₁, z₂]
        simp_rw [(by decide : Odd 5).neg_pow, div_pow, mul_pow, h5n, hσ5]
        field_simp [hp_pos.ne', hq_pos.ne', hn_sqrt_pos.ne', hnR_pos.ne', hσ_pos.ne']
        simp_rw [hσ_sq]
        ring
      have hw_split : -u ^ 2 / 2 + w1 + w2 + w3 + R5_poly =
          -u ^ 2 / 2 +
          (((p + δ) * u) / (σ * Real.sqrt (n : ℝ)) + ((1 - 2 * p) / 3 * u ^ 3) / (σ * Real.sqrt (n : ℝ))) +
          (((p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2) / ((n : ℝ) * p * (1 - p)) -
            ((p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4) / ((n : ℝ) * p * (1 - p))) +
          (((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 * u ^ 3) / ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) +
            (((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p))) +
          ((δ * (-z₁ ^ 4 / 4) - (1 + δ) * (-z₂ ^ 4 / 4)) + (δ * (z₁ ^ 5 / 5) - (1 + δ) * (z₂ ^ 5 / 5))) := by
        dsimp [w1, w2, w3, R5_poly]; ring
      have hlhs_split :
          ((n : ℝ) * p + δ) * (z₁ - z₁ ^ 2 / 2 + z₁ ^ 3 / 3 - z₁ ^ 4 / 4 + z₁ ^ 5 / 5) +
            ((n : ℝ) * (1 - p) - (1 + δ)) * (z₂ - z₂ ^ 2 / 2 + z₂ ^ 3 / 3 - z₂ ^ 4 / 4 + z₂ ^ 5 / 5) =
          (((n : ℝ) * p + δ) * z₁ + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂) +
          (-(((n : ℝ) * p + δ) * z₁ ^ 2 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 2) / 2) +
          ((((n : ℝ) * p + δ) * z₁ ^ 3 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 3) / 3) +
          (-(((n : ℝ) * p + δ) * z₁ ^ 4 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 4) / 4) +
          ((((n : ℝ) * p + δ) * z₁ ^ 5 + ((n : ℝ) * (1 - p) - (1 + δ)) * z₂ ^ 5) / 5) := by ring
      rw [hlhs_split, hk1, hk2, hk3, hk4, hk5, hw_split]
      ring
    have hfeq : binomialLaplaceIntegrand p n j u =
        Real.exp (-u ^ 2 / 2 + (w1 + (w2 + w3 + R_tot))) := by
      unfold binomialLaplaceIntegrand
      have hsub : 1 - σ * u / ((1 - p) * Real.sqrt (n : ℝ)) = 1 + z₂ := by dsimp [z₂]; ring
      change (1 + z₁) ^ j * (1 - σ * u / ((1 - p) * Real.sqrt (n : ℝ))) ^ m = _
      rw [hsub, ← hlog_sum, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (by linarith only [hz₁_nn]), Real.exp_log (by linarith only [hz₂_lo])]
    -- Bounds on |w1|, |w2|, |w3|, |R_tot|:
    have hw1_le : |w1| ≤ (a1 * u + a3 * u ^ 3) / Real.sqrt (n : ℝ) := by
      dsimp [w1, a1, a3]
      have hden : 0 < σ * Real.sqrt (n : ℝ) := by positivity
      have hden' : 0 < B.s_lo * Real.sqrt (n : ℝ) := by positivity
      rw [abs_div, abs_of_pos hden]
      have ht := abs_add_le ((p + δ) * u) ((1 - 2 * p) / 3 * u ^ 3)
      rw [abs_mul, abs_of_nonneg hu.1, abs_mul, abs_of_nonneg (pow_nonneg hu.1 3), abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)] at ht
      have h1 : |p + δ| * u + |1 - 2 * p| / 3 * u ^ 3 ≤ B.a1_num * u + B.skew_hi / 3 * u ^ 3 :=
        add_le_add (mul_le_mul_of_nonneg_right ha1_num hu.1)
          (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hskew (by norm_num)) (pow_nonneg hu.1 3))
      calc
        |(p + δ) * u + (1 - 2 * p) / 3 * u ^ 3| / (σ * Real.sqrt (n : ℝ))
          ≤ (B.a1_num * u + B.skew_hi / 3 * u ^ 3) / (B.s_lo * Real.sqrt (n : ℝ)) :=
            div_le_div₀ ((abs_nonneg _).trans (ht.trans h1)) (ht.trans h1) hden'
              (mul_le_mul_of_nonneg_right hs_lo_le hn_sqrt_pos.le)
        _ = (B.a1_num / B.s_lo * u + B.skew_hi / (3 * B.s_lo) * u ^ 3) / Real.sqrt (n : ℝ) := by ring
    obtain ⟨hw2_le,hw2upper⟩ : |w2| ≤ (b2 * u ^ 2 + b4 * u ^ 4) / (n : ℝ) ∧
        w2 ≤ b2 * u^2 / (n:ℝ) := by
      dsimp [w2, b2, b4]
      have hden : 0 < (n : ℝ) * p * (1 - p) := by positivity
      have hden' : 0 < (n : ℝ) * B.v_lo := by positivity
      rw [abs_div, abs_of_pos hden]
      have ht := abs_sub ((p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2) ((p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4)
      have h1 : |(p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2| ≤ (B.p_hi ^ 2 + B.d_abs * B.skew_hi) / 2 * u ^ 2 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg u), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hp2_le : |p ^ 2| ≤ B.p_hi ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg p)]; exact pow_le_pow_left₀ hp_pos.le hp.2 2
        have hd_sk : |δ * (2 * p - 1)| ≤ B.d_abs * B.skew_hi := by
          rw [abs_mul, show |2 * p - 1| = |1 - 2 * p| by rw [← abs_neg]; congr 1; ring]
          exact mul_le_mul hd hskew (abs_nonneg _) ((abs_nonneg _).trans hd)
        have ha := (abs_add_le (p ^ 2) (δ * (2 * p - 1))).trans (add_le_add hp2_le hd_sk)
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (by norm_num)) (sq_nonneg u)
      have h2 : |(p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4| ≤ B.p3q3_hi / 4 * u ^ 4 := by
        have hp3_pos : 0 ≤ (p ^ 3 + (1 - p) ^ 3) / 4 := by positivity
        have hu4_nn : 0 ≤ u ^ 4 := by positivity
        rw [abs_mul, abs_of_nonneg hp3_pos, abs_of_nonneg hu4_nn]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp3q3 (by norm_num)) hu4_nn
      constructor
      · calc
          |(p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2 - (p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4| / ((n : ℝ) * p * (1 - p))
            ≤ ((B.p_hi ^ 2 + B.d_abs * B.skew_hi) / 2 * u ^ 2 + B.p3q3_hi / 4 * u ^ 4) / ((n : ℝ) * B.v_lo) :=
              div_le_div₀ ((abs_nonneg _).trans (ht.trans (add_le_add h1 h2)))
                (ht.trans (add_le_add h1 h2)) hden'
                (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hvp_lo hnR_pos.le)
          _ = ((B.p_hi ^ 2 + B.d_abs * B.skew_hi) / (2 * B.v_lo) * u ^ 2 +
                B.p3q3_hi / (4 * B.v_lo) * u ^ 4) / (n : ℝ) := by ring
      · apply le_trans (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hden.le)
        exact (div_le_div₀ ((abs_nonneg _).trans h1) ((le_abs_self _).trans h1) hden'
          (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hvp_lo hnR_pos.le)).trans_eq (by ring)
    have hw3_le : |w3| ≤ (c3 * u ^ 3 + c5 * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      dsimp [w3, c3, c5]
      have hden : 0 < (n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p) := by positivity
      have hden' : 0 < (n : ℝ) * Real.sqrt (n : ℝ) * (B.s_lo * B.v_lo) := by positivity
      rw [abs_div, abs_of_pos hden]
      have ht := abs_add_le ((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 * u ^ 3)
        (((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5)
      have h1 : |(δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 * u ^ 3| ≤
          (B.d_abs * (1 - B.p_lo) ^ 3 + B.d1_abs * B.p_hi ^ 3) / 3 * u ^ 3 := by
        rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1 3), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
        have ha := abs_add_le (δ * (1 - p) ^ 3) ((1 + δ) * p ^ 3)
        have hq3_nn : 0 ≤ (1 - p) ^ 3 := pow_nonneg hq_pos.le 3
        have hp3_nn : 0 ≤ p ^ 3 := pow_nonneg hp_pos.le 3
        rw [abs_mul, abs_of_nonneg hq3_nn, abs_mul, abs_of_nonneg hp3_nn] at ha
        have hb1 : |δ| * (1 - p) ^ 3 ≤ B.d_abs * (1 - B.p_lo) ^ 3 :=
          mul_le_mul hd (pow_le_pow_left₀ hq_pos.le (by linarith only [hp.1]) 3) hq3_nn ((abs_nonneg _).trans hd)
        have hb2 : |1 + δ| * p ^ 3 ≤ B.d1_abs * p ^ 3 :=
          mul_le_mul_of_nonneg_right hd1 hp3_nn
        have hb2' : |1 + δ| * p ^ 3 ≤ B.d1_abs * B.p_hi ^ 3 :=
          hb2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp_pos.le hp.2 3) ((abs_nonneg _).trans hd1))
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (ha.trans (add_le_add hb1 hb2')) (by norm_num))
          (pow_nonneg hu.1 3)
      have h2 : |((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5| ≤ B.skew_hi * B.p2q2_hi / 5 * u ^ 5 := by
        have hfac : (1 - p) ^ 4 - p ^ 4 = (1 - 2 * p) * (p ^ 2 + (1 - p) ^ 2) := by ring
        have hp2q2_nn : 0 ≤ p ^ 2 + (1 - p) ^ 2 := by positivity
        rw [hfac, abs_mul, abs_of_nonneg (pow_nonneg hu.1 5), abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 5),
          abs_mul, abs_of_nonneg hp2q2_nn]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul hskew hp2q2 hp2q2_nn ((abs_nonneg _).trans hskew)) (by norm_num))
          (pow_nonneg hu.1 5)
      calc
        |((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 * u ^ 3 + ((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5)| /
            ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p))
          ≤ ((B.d_abs * (1 - B.p_lo) ^ 3 + B.d1_abs * B.p_hi ^ 3) / 3 * u ^ 3 +
              B.skew_hi * B.p2q2_hi / 5 * u ^ 5) /
              ((n : ℝ) * Real.sqrt (n : ℝ) * (B.s_lo * B.v_lo)) :=
            div_le_div₀ ((abs_nonneg _).trans (ht.trans (add_le_add h1 h2)))
              (ht.trans (add_le_add h1 h2)) hden' (by
              rw [show (n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p) =
                (n : ℝ) * Real.sqrt (n : ℝ) * (σ * (p * (1 - p))) by ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hs_lo_le hvp_lo hv_lo_pos.le hσ_pos.le) (by positivity))
        _ = ((B.d_abs * (1 - B.p_lo) ^ 3 + B.d1_abs * B.p_hi ^ 3) / (3 * B.s_lo * B.v_lo) * u ^ 3 +
              B.skew_hi * B.p2q2_hi / (5 * B.s_lo * B.v_lo) * u ^ 5) /
              ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
    obtain ⟨hRtot_le,hRupper⟩ : |R_tot| ≤ (r4 * u ^ 4 + r6 * u ^ 6) / (n : ℝ) ^ 2 ∧
        R_tot ≤ r4 * u^4 / (n:ℝ)^2 := by
      have hz1_4 : z₁ ^ 4 ≤ K_z1 ^ 4 * u ^ 4 / (n : ℝ) ^ 2 := by
        dsimp [z₁, K_z1]
        have h1 : (σ * u / (p * Real.sqrt (n : ℝ))) ^ 4 = (σ ^ 4 / p ^ 4) * u ^ 4 / (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by ring
        have h2 : (B.s_hi / B.p_lo) ^ 4 * u ^ 4 / (n : ℝ) ^ 2 = (B.s_hi ^ 4 / B.p_lo ^ 4) * u ^ 4 / (n : ℝ) ^ 2 := by ring
        rw [h1, Real.sq_sqrt hnR_pos.le, h2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity) hσ4_le (by positivity) (pow_le_pow_left₀ hp_lo_pos.le hp.1 4))
            (by positivity))
          (by positivity)
      have hz2_4 : z₂ ^ 4 ≤ K_z2 ^ 4 * u ^ 4 / (n : ℝ) ^ 2 := by
        dsimp [z₂, K_z2]
        have h1 : (-(σ * u / ((1 - p) * Real.sqrt (n : ℝ)))) ^ 4 =
            (σ ^ 4 / (1 - p) ^ 4) * u ^ 4 / (Real.sqrt (n : ℝ) ^ 2) ^ 2 := by
          field_simp [hq_pos.ne', hn_sqrt_pos.ne']
        have h2 : (B.s_hi / q_lo) ^ 4 * u ^ 4 / (n : ℝ) ^ 2 = (B.s_hi ^ 4 / q_lo ^ 4) * u ^ 4 / (n : ℝ) ^ 2 := by
          rw [div_pow]
        rw [h1, Real.sq_sqrt hnR_pos.le, h2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity) hσ4_le (by positivity) (pow_le_pow_left₀ hq_lo_pos.le hq_ge 4))
            (by positivity))
          (by positivity)
      have hz1_6 : z₁ ^ 6 ≤ K_z1 ^ 6 * u ^ 6 / (n : ℝ) ^ 3 := by
        dsimp [z₁, K_z1]
        have h1 : (σ * u / (p * Real.sqrt (n : ℝ))) ^ 6 = (σ ^ 6 / p ^ 6) * u ^ 6 / (Real.sqrt (n : ℝ) ^ 2) ^ 3 := by
          field_simp [hp_pos.ne', hn_sqrt_pos.ne']
        have h2 : (B.s_hi / B.p_lo) ^ 6 * u ^ 6 / (n : ℝ) ^ 3 = (B.s_hi ^ 6 / B.p_lo ^ 6) * u ^ 6 / (n : ℝ) ^ 3 := by
          rw [div_pow]
        rw [h1, Real.sq_sqrt hnR_pos.le, h2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity) hσ6_le (by positivity) (pow_le_pow_left₀ hp_lo_pos.le hp.1 6))
            (by positivity))
          (by positivity)
      have hz2_6 : z₂ ^ 6 ≤ K_z2 ^ 6 * u ^ 6 / (n : ℝ) ^ 3 := by
        dsimp [z₂, K_z2]
        have h1 : (-(σ * u / ((1 - p) * Real.sqrt (n : ℝ)))) ^ 6 =
            (σ ^ 6 / (1 - p) ^ 6) * u ^ 6 / (Real.sqrt (n : ℝ) ^ 2) ^ 3 := by
          field_simp [hq_pos.ne', hn_sqrt_pos.ne']
        have h2 : (B.s_hi / q_lo) ^ 6 * u ^ 6 / (n : ℝ) ^ 3 = (B.s_hi ^ 6 / q_lo ^ 6) * u ^ 6 / (n : ℝ) ^ 3 := by
          rw [div_pow]
        rw [h1, Real.sq_sqrt hnR_pos.le, h2]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (div_le_div₀ (by positivity) hσ6_le (by positivity) (pow_le_pow_left₀ hq_lo_pos.le hq_ge 6))
            (by positivity))
          (by positivity)
      have hR5_le : |R5_poly| ≤ r4 * u ^ 4 / (n : ℝ) ^ 2 := by
        dsimp [R5_poly, r4]
        have ht := abs_sub (δ * (-z₁ ^ 4 / 4 + z₁ ^ 5 / 5)) ((1 + δ) * (-z₂ ^ 4 / 4 + z₂ ^ 5 / 5))
        rw [abs_mul, abs_mul] at ht
        have hp1 : |-z₁ ^ 4 / 4 + z₁ ^ 5 / 5| ≤ (3 / 10 : ℝ) * z₁ ^ 4 := by
          have hc : z₁ ^ 5 ≤ (4 / 25 : ℝ) * z₁ ^ 4 := by
            calc z₁ ^ 5 = z₁ * z₁ ^ 4 := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hz₁_hi (by positivity)
          exact abs_le.mpr ⟨by linarith only [hz₁_nn, pow_nonneg hz₁_nn 5, show 0 ≤ z₁ ^ 4 by positivity],
            by linarith only [hc, show 0 ≤ z₁ ^ 4 by positivity]⟩
        have hp2 : |-z₂ ^ 4 / 4 + z₂ ^ 5 / 5| ≤ (3 / 10 : ℝ) * z₂ ^ 4 := by
          have hc1 : z₂ ^ 5 ≤ 0 := by
            have : 0 ≤ z₂ ^ 4 := by positivity
            nlinarith only [hz₂_np, this]
          have hc2 : -(4 / 25 : ℝ) * z₂ ^ 4 ≤ z₂ ^ 5 := by
            have : 0 ≤ z₂ ^ 4 := by positivity
            calc -(4 / 25 : ℝ) * z₂ ^ 4 ≤ z₂ * z₂ ^ 4 := mul_le_mul_of_nonneg_right hz₂_lo this
              _ = z₂ ^ 5 := by ring
          exact abs_le.mpr ⟨by linarith only [hc2, show 0 ≤ z₂ ^ 4 by positivity],
            by linarith only [hc1, show 0 ≤ z₂ ^ 4 by positivity]⟩
        have hm1 : |δ| * |-z₁ ^ 4 / 4 + z₁ ^ 5 / 5| ≤ B.d_abs * ((3 / 10 : ℝ) * (K_z1 ^ 4 * u ^ 4 / (n : ℝ) ^ 2)) :=
          mul_le_mul hd (hp1.trans (mul_le_mul_of_nonneg_left hz1_4 (by norm_num)))
            (abs_nonneg _) ((abs_nonneg _).trans hd)
        have hm2 : |1 + δ| * |-z₂ ^ 4 / 4 + z₂ ^ 5 / 5| ≤ B.d1_abs * ((3 / 10 : ℝ) * (K_z2 ^ 4 * u ^ 4 / (n : ℝ) ^ 2)) :=
          mul_le_mul hd1 (hp2.trans (mul_le_mul_of_nonneg_left hz2_4 (by norm_num)))
            (abs_nonneg _) ((abs_nonneg _).trans hd1)
        linarith only [ht, hm1, hm2, show B.d_abs * ((3 / 10 : ℝ) * (K_z1 ^ 4 * u ^ 4 / (n : ℝ) ^ 2)) +
          B.d1_abs * ((3 / 10 : ℝ) * (K_z2 ^ 4 * u ^ 4 / (n : ℝ) ^ 2)) =
          (3 / 10 : ℝ) * (B.d_abs * K_z1 ^ 4 + B.d1_abs * K_z2 ^ 4) * u ^ 4 / (n : ℝ) ^ 2 by ring]
      have hj_hi : (j : ℝ) ≤ (n : ℝ) * (B.p_hi + 1 / 500) := by
        have : (j : ℝ) ≤ (n : ℝ) * B.p_hi + 2 := by
          have := mul_le_mul_of_nonneg_left hp.2 hnR_pos.le
          dsimp [δ] at hδ_b; linarith only [this, hδ_b.2]
        linarith only [this, hnR]
      have hm_hi : (m : ℝ) ≤ (n : ℝ) * (1 - B.p_lo + 1 / 500) := by
        have : (m : ℝ) ≤ (n : ℝ) * (1 - B.p_lo) + 1 := by
          have := mul_le_mul_of_nonneg_left (show 1 - p ≤ 1 - B.p_lo by linarith only [hp.1]) hnR_pos.le
          rw [hmR_eq]; linarith only [this, hδ_b.1]
        linarith only [this, hnR]
      have hrem_sum : |(j : ℝ) * rem1 + (m : ℝ) * rem2| ≤ r6 * u ^ 6 / (n : ℝ) ^ 2 := by
        have ht := abs_add_le ((j : ℝ) * rem1) ((m : ℝ) * rem2)
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        rw [abs_mul, abs_of_nonneg hj_nn, abs_mul, abs_of_nonneg hm_nn] at ht
        have hm1 : (j : ℝ) * |rem1| ≤ ((n : ℝ) * (B.p_hi + 1 / 500)) * ((K_z1 ^ 6 * u ^ 6 / (n : ℝ) ^ 3) / 4) :=
          mul_le_mul hj_hi (hr1.trans (div_le_div_of_nonneg_right hz1_6 (by norm_num)))
            (abs_nonneg _) (hj_nn.trans hj_hi)
        have hm2 : (m : ℝ) * |rem2| ≤ ((n : ℝ) * (1 - B.p_lo + 1 / 500)) * ((K_z2 ^ 6 * u ^ 6 / (n : ℝ) ^ 3) / 4) :=
          mul_le_mul hm_hi (hr2.trans (div_le_div_of_nonneg_right hz2_6 (by norm_num)))
            (abs_nonneg _) (hm_nn.trans hm_hi)
        have hrhs_eq :
            ((n : ℝ) * (B.p_hi + 1 / 500)) * ((K_z1 ^ 6 * u ^ 6 / (n : ℝ) ^ 3) / 4) +
              ((n : ℝ) * (1 - B.p_lo + 1 / 500)) * ((K_z2 ^ 6 * u ^ 6 / (n : ℝ) ^ 3) / 4) =
              r6 * u ^ 6 / (n : ℝ) ^ 2 := by
          dsimp [r6]; field_simp [hnR_pos.ne']
        exact (ht.trans (add_le_add hm1 hm2)).trans_eq hrhs_eq
      dsimp only [R_tot]
      constructor
      · exact ((abs_add_le ((j : ℝ) * rem1 + (m : ℝ) * rem2) R5_poly).trans
          (add_le_add hrem_sum hR5_le)).trans_eq (by ring)
      · have q1 : rem1 ≤ 0 := (log_one_add_quintic_bounds (z:=z₁) ⟨by linarith only [hz₁_nn],by linarith only [hz₁_hi]⟩).2
        have q2 : rem2 ≤ 0 := (log_one_add_quintic_bounds (z:=z₂) ⟨by linarith only [hz₂_lo],by linarith only [hz₂_np]⟩).2
        linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg j) q1,
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) q2, (le_abs_self _).trans hR5_le]
    -- Combine exp_sub_cubic_bounds + cross terms!
    set S := w2 + w3 + R_tot
    set y := w1 + S
    obtain ⟨hS_le,hSupper⟩ : |S| ≤ (S2 * u ^ 2 + S4 * u ^ 4) / (n : ℝ) ∧
        S ≤ (S2 * u^2 + (eps_u*c5 + (1/85000:ℝ)*r4 + eps_u^2*r6)*u^4)/(n:ℝ) := by
      have ht1 := abs_add_le (w2 + w3) R_tot
      have ht2 := abs_add_le w2 w3
      have hu3 : u ^ 3 / Real.sqrt (n : ℝ) ≤ eps_u * u ^ 2 := by
        calc u ^ 3 / Real.sqrt (n : ℝ) = (u / Real.sqrt (n : ℝ)) * u ^ 2 := by ring
          _ ≤ eps_u * u ^ 2 := mul_le_mul_of_nonneg_right hu_rat (sq_nonneg u)
      have hu5 : u ^ 5 / Real.sqrt (n : ℝ) ≤ eps_u * u ^ 4 := by
        calc u ^ 5 / Real.sqrt (n : ℝ) = (u / Real.sqrt (n : ℝ)) * u ^ 4 := by ring
          _ ≤ eps_u * u ^ 4 := mul_le_mul_of_nonneg_right hu_rat (by positivity)
      have hw3' : |w3| ≤ (eps_u * c3 * u ^ 2 + eps_u * c5 * u ^ 4) / (n : ℝ) := by
        refine hw3_le.trans ?_
        rw [show (c3 * u ^ 3 + c5 * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
          (c3 * (u ^ 3 / Real.sqrt (n : ℝ)) + c5 * (u ^ 5 / Real.sqrt (n : ℝ))) / (n : ℝ) by ring]
        apply div_le_div_of_nonneg_right _ hnR_pos.le
        have hm1 := mul_le_mul_of_nonneg_left hu3 hc3_nn
        have hm2 := mul_le_mul_of_nonneg_left hu5 hc5_nn
        exact (add_le_add hm1 hm2).trans_eq (by ring)
      have hR' : |R_tot| ≤ ((1 / 85000 : ℝ) * r4 * u ^ 4 + eps_u ^ 2 * r6 * u ^ 4) / (n : ℝ) := by
        refine hRtot_le.trans ?_
        have hr4_n : r4 * u ^ 4 / (n : ℝ) ^ 2 ≤ (1 / 85000 : ℝ) * r4 * u ^ 4 / (n : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) hnR_pos]
          have h1 := mul_le_mul_of_nonneg_left hnR
            (show 0 ≤ (1 / 85000 : ℝ) * r4 * u ^ 4 * (n : ℝ) by positivity)
          linarith only [h1,
            show ((1 / 85000 : ℝ) * r4 * u ^ 4 * (n : ℝ)) * 85000 = r4 * u ^ 4 * (n : ℝ) by ring,
            show ((1 / 85000 : ℝ) * r4 * u ^ 4 * (n : ℝ)) * (n : ℝ) =
              (1 / 85000 : ℝ) * r4 * u ^ 4 * (n : ℝ) ^ 2 by ring]
        have hr6_n : r6 * u ^ 6 / (n : ℝ) ^ 2 ≤ eps_u ^ 2 * r6 * u ^ 4 / (n : ℝ) := by
          have hu2_n : u ^ 2 / (n : ℝ) ≤ eps_u ^ 2 := by
            calc u ^ 2 / (n : ℝ) = (u / Real.sqrt (n : ℝ)) ^ 2 := by
                  rw [div_pow, Real.sq_sqrt hnR_pos.le]
              _ ≤ eps_u ^ 2 := pow_le_pow_left₀ (div_nonneg hu.1 hn_sqrt_pos.le) hu_rat 2
          calc r6 * u ^ 6 / (n : ℝ) ^ 2 = (u ^ 2 / (n : ℝ)) * (r6 * u ^ 4 / (n : ℝ)) := by ring
            _ ≤ eps_u ^ 2 * (r6 * u ^ 4 / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right hu2_n (by positivity)
            _ = eps_u ^ 2 * r6 * u ^ 4 / (n : ℝ) := by ring
        calc (r4 * u ^ 4 + r6 * u ^ 6) / (n : ℝ) ^ 2
            = r4 * u ^ 4 / (n : ℝ) ^ 2 + r6 * u ^ 6 / (n : ℝ) ^ 2 := by ring
          _ ≤ (1 / 85000 : ℝ) * r4 * u ^ 4 / (n : ℝ) + eps_u ^ 2 * r6 * u ^ 4 / (n : ℝ) :=
              add_le_add hr4_n hr6_n
          _ = ((1 / 85000 : ℝ) * r4 * u ^ 4 + eps_u ^ 2 * r6 * u ^ 4) / (n : ℝ) := by ring
      have hcomb_S :
          (b2 * u ^ 2 + b4 * u ^ 4) / (n : ℝ) +
            (eps_u * c3 * u ^ 2 + eps_u * c5 * u ^ 4) / (n : ℝ) +
            ((1 / 85000 : ℝ) * r4 * u ^ 4 + eps_u ^ 2 * r6 * u ^ 4) / (n : ℝ) =
            (S2 * u ^ 2 + S4 * u ^ 4) / (n : ℝ) := by
        have halg : ∀ B2 B4 C3 C5 R4 R6 E U N : ℝ,
            (B2 * U ^ 2 + B4 * U ^ 4) / N + (E * C3 * U ^ 2 + E * C5 * U ^ 4) / N +
              ((1 / 85000 : ℝ) * R4 * U ^ 4 + E ^ 2 * R6 * U ^ 4) / N =
              ((B2 + E * C3) * U ^ 2 + (B4 + E * C5 + (1 / 85000 : ℝ) * R4 + E ^ 2 * R6) * U ^ 4) / N := by
          intros; ring
        exact halg b2 b4 c3 c5 r4 r6 eps_u u (n : ℝ)
      constructor
      · exact ((ht1.trans (add_le_add ht2 le_rfl)).trans
          (add_le_add (add_le_add hw2_le hw3') hR')).trans_eq hcomb_S
      · have bound := add_le_add (add_le_add hw2upper ((le_abs_self _).trans hw3')) ((le_abs_self _).trans hR')
        exact bound.trans_eq (by dsimp [S2]; ring)
    have hy_le : |y| ≤ (Y1 * u + Y3 * u ^ 3) / Real.sqrt (n : ℝ) := by
      have ht := abs_add_le w1 S
      have hu2_s : u ^ 2 / Real.sqrt (n : ℝ) ≤ eps_u * u := by
        calc u ^ 2 / Real.sqrt (n : ℝ) = (u / Real.sqrt (n : ℝ)) * u := by ring
          _ ≤ eps_u * u := mul_le_mul_of_nonneg_right hu_rat hu.1
      have hu4_s : u ^ 4 / Real.sqrt (n : ℝ) ≤ eps_u * u ^ 3 := by
        calc u ^ 4 / Real.sqrt (n : ℝ) = (u / Real.sqrt (n : ℝ)) * u ^ 3 := by ring
          _ ≤ eps_u * u ^ 3 := mul_le_mul_of_nonneg_right hu_rat (pow_nonneg hu.1 3)
      have hS_s : |S| ≤ (eps_u * S2 * u + eps_u * S4 * u ^ 3) / Real.sqrt (n : ℝ) := by
        refine hS_le.trans ?_
        have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := (Real.mul_self_sqrt hnR_pos.le).symm
        have hrew_S : (S2 * u ^ 2 + S4 * u ^ 4) / (n : ℝ) =
            (S2 * (u ^ 2 / Real.sqrt (n : ℝ)) + S4 * (u ^ 4 / Real.sqrt (n : ℝ))) / Real.sqrt (n : ℝ) := by
          have halg : ∀ s2 s4 U sq : ℝ,
              (s2 * U ^ 2 + s4 * U ^ 4) / (sq * sq) = (s2 * (U ^ 2 / sq) + s4 * (U ^ 4 / sq)) / sq := by
            intros; ring
          nth_rw 1 [hn_eq]; exact halg S2 S4 u (Real.sqrt (n : ℝ))
        rw [hrew_S]
        apply div_le_div_of_nonneg_right _ hn_sqrt_pos.le
        have hm1 := mul_le_mul_of_nonneg_left hu2_s hS2_nn
        have hm2 := mul_le_mul_of_nonneg_left hu4_s hS4_nn
        have halg2 : ∀ s2 s4 E U : ℝ, s2 * (E * U) + s4 * (E * U ^ 3) = E * s2 * U + E * s4 * U ^ 3 := by
          intros; ring
        exact (add_le_add hm1 hm2).trans_eq (halg2 S2 S4 eps_u u)
      have hcomb_y :
          (a1 * u + a3 * u ^ 3) / Real.sqrt (n : ℝ) +
            (eps_u * S2 * u + eps_u * S4 * u ^ 3) / Real.sqrt (n : ℝ) =
            (Y1 * u + Y3 * u ^ 3) / Real.sqrt (n : ℝ) := by
        have halg : ∀ A1 A3 s2 s4 E U sq : ℝ,
            (A1 * U + A3 * U ^ 3) / sq + (E * s2 * U + E * s4 * U ^ 3) / sq =
              ((A1 + E * s2) * U + (A3 + E * s4) * U ^ 3) / sq := by intros; ring
        exact halg a1 a3 S2 S4 eps_u u (Real.sqrt (n : ℝ))
      exact (ht.trans (add_le_add hw1_le hS_s)).trans_eq hcomb_y
    -- Split integrand - exp(-u^2/2) * P_model into quartic exp error + cross polynomial error:
    have hsplit_main :
        binomialLaplaceIntegrand p n j u - Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u =
          Real.exp (-u ^ 2 / 2) * (Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)) +
            Real.exp (-u ^ 2 / 2) *
              (R_tot + w1 * (w3 + R_tot) + S ^ 2 / 2 + w1 ^ 2 * S / 2 + w1 * S ^ 2 / 2 + S ^ 3 / 6) := by
      have hexp_split : binomialLaplaceIntegrand p n j u = Real.exp (-u ^ 2 / 2) * Real.exp y := by
        rw [hfeq, ← Real.exp_add]
      have hmod : binomialModelPoly3 p n δ u =
          1 + w1 + (w2 + w1 ^ 2 / 2) + (w3 + w1 * w2 + w1 ^ 3 / 6) := rfl
      have halg : ∀ e ey a b c r : ℝ,
          e * ey - e * (1 + a + (b + a ^ 2 / 2) + (c + a * b + a ^ 3 / 6)) =
            e * (ey - (1 + (a + (b + c + r)) + (a + (b + c + r)) ^ 2 / 2 + (a + (b + c + r)) ^ 3 / 6)) +
              e * (r + a * (c + r) + (b + c + r) ^ 2 / 2 + a ^ 2 * (b + c + r) / 2 +
                a * (b + c + r) ^ 2 / 2 + (b + c + r) ^ 3 / 6) := by
        intros; ring
      rw [hexp_split, hmod]
      exact halg _ _ w1 w2 w3 R_tot
    rw [hsplit_main]
    have hexp_uy : Real.exp (-u ^ 2 / 2 + y) = binomialLaplaceIntegrand p n j u := hfeq.symm
    clear_value w1 w2 w3 R_tot S y
    have htri_main := remainderBound_add upperOnly
      (Real.exp (-u ^ 2 / 2) * (Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6)))
      (Real.exp (-u ^ 2 / 2) *
        (R_tot + w1 * (w3 + R_tot) + S ^ 2 / 2 + w1 ^ 2 * S / 2 + w1 * S ^ 2 / 2 + S ^ 3 / 6))
    -- Part 1: ≤ P44 u
    have hpart44 :
        |Real.exp (-u ^ 2 / 2) * (Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6))| ≤ P44 u := by
      obtain ⟨hlo_e, hhi_e⟩ := exp_sub_cubic_bounds y
      rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hlo_e]
      have hmax_exp :
          Real.exp (-u ^ 2 / 2) * max 1 (Real.exp y) ≤
            (51 / 50 : ℝ) * Real.exp (-(11 / 25 : ℝ) * u ^ 2) := by
        rcases le_total (Real.exp y) 1 with hle1 | hge1
        · rw [max_eq_left hle1, mul_one]
          calc Real.exp (-u ^ 2 / 2) ≤ Real.exp (-(11 / 25 : ℝ) * u ^ 2) :=
                Real.exp_le_exp.mpr (by nlinarith only [sq_nonneg u])
            _ ≤ (51 / 50 : ℝ) * Real.exp (-(11 / 25 : ℝ) * u ^ 2) :=
                le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num)
        · rw [max_eq_right hge1, ← Real.exp_add, hexp_uy]
          exact hcore_upper u hu
      have hy4_le : y ^ 4 ≤ (Y1 * u + Y3 * u ^ 3) ^ 4 / (n : ℝ) ^ 2 := by
        calc y ^ 4 = (y ^ 2) ^ 2 := by ring
          _ = (|y| ^ 2) ^ 2 := by rw [sq_abs]
          _ = |y| ^ 4 := by ring
          _ ≤ ((Y1 * u + Y3 * u ^ 3) / Real.sqrt (n : ℝ)) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hy_le 4
          _ = (Y1 * u + Y3 * u ^ 3) ^ 4 / (n : ℝ) ^ 2 := by
              rw [div_pow, show Real.sqrt (n : ℝ) ^ 4 = (Real.sqrt (n : ℝ) ^ 2) ^ 2 by ring,
                Real.sq_sqrt hnR_pos.le]
      calc
        Real.exp (-u ^ 2 / 2) * (Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6))
          ≤ Real.exp (-u ^ 2 / 2) * (y ^ 4 / 24 * max 1 (Real.exp y)) :=
            mul_le_mul_of_nonneg_left hhi_e (Real.exp_pos _).le
        _ = (y ^ 4 / 24) * (Real.exp (-u ^ 2 / 2) * max 1 (Real.exp y)) := by ring
        _ ≤ ((Y1 * u + Y3 * u ^ 3) ^ 4 / (n : ℝ) ^ 2 / 24) *
              ((51 / 50 : ℝ) * Real.exp (-(11 / 25 : ℝ) * u ^ 2)) :=
            mul_le_mul (div_le_div_of_nonneg_right hy4_le (by norm_num)) hmax_exp
              (by positivity) (div_nonneg (div_nonneg (pow_nonneg (add_nonneg
                (mul_nonneg hY1_nn hu.1) (mul_nonneg hY3_nn (pow_nonneg hu.1 3))) 4) (sq_nonneg _)) (by norm_num))
        _ = P44 u := by
            have halg : ∀ y1 y3 U E N : ℝ,
                ((y1 * U + y3 * U ^ 3) ^ 4 / N ^ 2 / 24) * ((51 / 50 : ℝ) * E) =
                  ((y1 ^ 4 * U ^ 4 + 4 * y1 ^ 3 * y3 * U ^ 6 + 6 * y1 ^ 2 * y3 ^ 2 * U ^ 8 +
                    4 * y1 * y3 ^ 3 * U ^ 10 + y3 ^ 4 * U ^ 12) * (51 / 50 : ℝ) / 24) * E / N ^ 2 := by
              intros; ring
            exact halg Y1 Y3 u (Real.exp (-(11 / 25 : ℝ) * u ^ 2)) (n : ℝ)
    -- Part 2: ≤ P50 u
    have hpart50 :
        remainderBound upperOnly (Real.exp (-u ^ 2 / 2) *
            (R_tot + w1 * (w3 + R_tot) + S ^ 2 / 2 + w1 ^ 2 * S / 2 + w1 * S ^ 2 / 2 + S ^ 3 / 6)) ≤
          P50 u := by
      rw [remainderBound_mul upperOnly (Real.exp_pos _).le]
      have hexp_eq : Real.exp (-u ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * u ^ 2) := by congr 1; ring
      rw [hexp_eq]
      suffices hcross :
          remainderBound upperOnly (R_tot + w1 * (w3 + R_tot) + S ^ 2 / 2 + w1 ^ 2 * S / 2 + w1 * S ^ 2 / 2 + S ^ 3 / 6) ≤
            (c50_4 * u ^ 4 + c50_6 * u ^ 6 + c50_8 * u ^ 8 + c50_10 * u ^ 10 + c50_12 * u ^ 12) /
              (n : ℝ) ^ 2 by
        calc
          Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
              remainderBound upperOnly (R_tot + w1 * (w3 + R_tot) + S ^ 2 / 2 + w1 ^ 2 * S / 2 + w1 * S ^ 2 / 2 + S ^ 3 / 6)
            ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2) *
                ((c50_4 * u ^ 4 + c50_6 * u ^ 6 + c50_8 * u ^ 8 + c50_10 * u ^ 10 + c50_12 * u ^ 12) /
                  (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hcross (Real.exp_pos _).le
          _ = P50 u := by
              have halg : ∀ E Q N : ℝ, E * (Q / N) = Q * E / N := by intros; ring
              exact halg _ _ _
      -- Bound each of the 6 cross pieces:
      have ha_u_nn : 0 ≤ a1 * u + a3 * u ^ 3 :=
        add_nonneg (mul_nonneg ha1_nn hu.1) (mul_nonneg ha3_nn (pow_nonneg hu.1 3))
      have hS_u_nn : 0 ≤ S2 * u ^ 2 + S4 * u ^ 4 :=
        add_nonneg (mul_nonneg hS2_nn (sq_nonneg u)) (mul_nonneg hS4_nn (pow_nonneg hu.1 4))
      have hn32_pos : 0 < (n : ℝ) * Real.sqrt (n : ℝ) := mul_pos hnR_pos hn_sqrt_pos
      have hn_sq_eq : (n : ℝ) ^ 2 = ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
        calc (n : ℝ) ^ 2 = (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
              rw [Real.mul_self_sqrt hnR_pos.le]; ring
          _ = _ := by ring
      have hw3R_le : |w3 + R_tot| ≤ (W3R_3 * u ^ 3 + W3R_5 * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
        have hu4_3 : u ^ 4 / (n : ℝ) ^ 2 ≤ eps_u * u ^ 3 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          calc u ^ 4 / (n : ℝ) ^ 2
              = ((u / Real.sqrt (n : ℝ)) * u ^ 3) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
                rw [hn_sq_eq]; ring
            _ ≤ (eps_u * u ^ 3) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu_rat (pow_nonneg hu.1 3)) hn32_pos.le
        have hu6_5 : u ^ 6 / (n : ℝ) ^ 2 ≤ eps_u * u ^ 5 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          calc u ^ 6 / (n : ℝ) ^ 2
              = ((u / Real.sqrt (n : ℝ)) * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
                rw [hn_sq_eq]; ring
            _ ≤ (eps_u * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu_rat (pow_nonneg hu.1 5)) hn32_pos.le
        have hm1 := mul_le_mul_of_nonneg_left hu4_3 hr4_nn
        have hm2 := mul_le_mul_of_nonneg_left hu6_5 hr6_nn
        have hR_32 : |R_tot| ≤ (eps_u * r4 * u ^ 3 + eps_u * r6 * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          have halg1 : ∀ R4 R6 U N : ℝ, (R4 * U ^ 4 + R6 * U ^ 6) / N = R4 * (U ^ 4 / N) + R6 * (U ^ 6 / N) := by
            intros; ring
          have halg2 : ∀ R4 R6 E U D : ℝ,
              R4 * (E * U ^ 3 / D) + R6 * (E * U ^ 5 / D) = (E * R4 * U ^ 3 + E * R6 * U ^ 5) / D := by
            intros; ring
          exact ((hRtot_le.trans_eq (halg1 r4 r6 u ((n : ℝ) ^ 2))).trans (add_le_add hm1 hm2)).trans_eq
            (halg2 r4 r6 eps_u u ((n : ℝ) * Real.sqrt (n : ℝ)))
        have halg3 : ∀ C3 C5 R4 R6 E U D : ℝ,
            (C3 * U ^ 3 + C5 * U ^ 5) / D + (E * R4 * U ^ 3 + E * R6 * U ^ 5) / D =
              ((C3 + E * R4) * U ^ 3 + (C5 + E * R6) * U ^ 5) / D := by intros; ring
        exact ((abs_add_le w3 R_tot).trans (add_le_add hw3_le hR_32)).trans_eq
          (halg3 c3 c5 r4 r6 eps_u u ((n : ℝ) * Real.sqrt (n : ℝ)))
      have hp_c2 : |w1 * (w3 + R_tot)| ≤
          ((a1 * u + a3 * u ^ 3) * (W3R_3 * u ^ 3 + W3R_5 * u ^ 5)) / (n : ℝ) ^ 2 := by
        rw [abs_mul]
        calc |w1| * |w3 + R_tot|
            ≤ ((a1 * u + a3 * u ^ 3) / Real.sqrt (n : ℝ)) *
                ((W3R_3 * u ^ 3 + W3R_5 * u ^ 5) / ((n : ℝ) * Real.sqrt (n : ℝ))) :=
              mul_le_mul hw1_le hw3R_le (abs_nonneg _) (div_nonneg ha_u_nn hn_sqrt_pos.le)
          _ = ((a1 * u + a3 * u ^ 3) * (W3R_3 * u ^ 3 + W3R_5 * u ^ 5)) / (n : ℝ) ^ 2 := by
              rw [div_mul_div_comm, show Real.sqrt (n : ℝ) * ((n : ℝ) * Real.sqrt (n : ℝ)) =
                (n : ℝ) ^ 2 by rw [hn_sq_eq]; ring]
      have hp_c3 : |S ^ 2 / 2| ≤ ((1 / 2 : ℝ) * (S2 * u ^ 2 + S4 * u ^ 4) ^ 2) / (n : ℝ) ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        have halg : ∀ X N : ℝ, (X / N) ^ 2 / 2 = ((1 / 2 : ℝ) * X ^ 2) / N ^ 2 := by intros; ring
        calc S ^ 2 / 2 = |S| ^ 2 / 2 := by rw [sq_abs]
          _ ≤ ((S2 * u ^ 2 + S4 * u ^ 4) / (n : ℝ)) ^ 2 / 2 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hS_le 2) (by norm_num)
          _ = ((1 / 2 : ℝ) * (S2 * u ^ 2 + S4 * u ^ 4) ^ 2) / (n : ℝ) ^ 2 :=
              halg (S2 * u ^ 2 + S4 * u ^ 4) (n : ℝ)
      have hp_c4 : remainderBound upperOnly (w1 ^ 2 * S / 2) ≤
          ((1 / 2 : ℝ) * (a1 * u + a3 * u ^ 3) ^ 2 * (S2 * u ^ 2 + Q4 * u ^ 4)) / (n : ℝ) ^ 2 := by
        have sq : w1 ^ 2 ≤ (a1 * u + a3 * u ^ 3) ^ 2 / (n : ℝ) := by
          simpa only [sq_abs,div_pow,Real.sq_sqrt hnR_pos.le] using pow_le_pow_left₀ (abs_nonneg _) hw1_le 2
        have hS : remainderBound upperOnly S ≤ (S2*u^2+Q4*u^4)/(n:ℝ) := by
          cases upperOnly
          · exact hS_le
          · exact hSupper
        rw [show w1^2*S/2 = (w1^2/2)*S by ring, remainderBound_mul _ (by positivity)]
        have b := mul_le_mul_of_nonneg_left hS (show 0 ≤ w1^2/2 by positivity)
        have c := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right sq (by norm_num : (0:ℝ) ≤ 2))
          (show 0 ≤ (S2*u^2+Q4*u^4)/(n:ℝ) by positivity)
        exact (b.trans c).trans_eq (by ring)
      have hp_c5 : |w1 * S ^ 2 / 2| ≤
          ((1 / 1164 : ℝ) * (a1 * S2 ^ 2 * (u ^ 4 + u ^ 6) +
            (2 * a1 * S2 * S4 + a3 * S2 ^ 2) * (u ^ 6 + u ^ 8) +
            (a1 * S4 ^ 2 + 2 * a3 * S2 * S4) * (u ^ 8 + u ^ 10) +
            a3 * S4 ^ 2 * (u ^ 10 + u ^ 12))) / (n : ℝ) ^ 2 := by
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg S), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hS2_le : S ^ 2 ≤ (S2 * u ^ 2 + S4 * u ^ 4) ^ 2 / (n : ℝ) ^ 2 := by
          calc S ^ 2 = |S| ^ 2 := (sq_abs S).symm
            _ ≤ ((S2 * u ^ 2 + S4 * u ^ 4) / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hS_le 2
            _ = _ := div_pow _ _ 2
        have hw1_scaled : |w1| ≤ (a1 * u + a3 * u ^ 3) / 291 :=
          hw1_le.trans (div_le_div_of_nonneg_left ha_u_nn (by norm_num) hsqrt_ge)
        have hodd_even :
            (a1 * u + a3 * u ^ 3) * (S2 * u ^ 2 + S4 * u ^ 4) ^ 2 ≤
              (1 / 2 : ℝ) * (a1 * S2 ^ 2 * (u ^ 4 + u ^ 6) +
                (2 * a1 * S2 * S4 + a3 * S2 ^ 2) * (u ^ 6 + u ^ 8) +
                (a1 * S4 ^ 2 + 2 * a3 * S2 * S4) * (u ^ 8 + u ^ 10) +
                a3 * S4 ^ 2 * (u ^ 10 + u ^ 12)) := by
          have hd5 : u ^ 5 ≤ (1 / 2 : ℝ) * (u ^ 4 + u ^ 6) := by
            nlinarith only [mul_nonneg (pow_nonneg hu.1 4) (sq_nonneg (u - 1))]
          have hd7 : u ^ 7 ≤ (1 / 2 : ℝ) * (u ^ 6 + u ^ 8) := by
            nlinarith only [mul_nonneg (pow_nonneg hu.1 6) (sq_nonneg (u - 1))]
          have hd9 : u ^ 9 ≤ (1 / 2 : ℝ) * (u ^ 8 + u ^ 10) := by
            nlinarith only [mul_nonneg (pow_nonneg hu.1 8) (sq_nonneg (u - 1))]
          have hd11 : u ^ 11 ≤ (1 / 2 : ℝ) * (u ^ 10 + u ^ 12) := by
            nlinarith only [mul_nonneg (pow_nonneg hu.1 10) (sq_nonneg (u - 1))]
          have halg_p : ∀ A1 A3 s2 s4 U : ℝ,
              (A1 * U + A3 * U ^ 3) * (s2 * U ^ 2 + s4 * U ^ 4) ^ 2 =
                A1 * s2 ^ 2 * U ^ 5 + (2 * A1 * s2 * s4 + A3 * s2 ^ 2) * U ^ 7 +
                  (A1 * s4 ^ 2 + 2 * A3 * s2 * s4) * U ^ 9 + A3 * s4 ^ 2 * U ^ 11 := by
            intros; ring
          rw [halg_p a1 a3 S2 S4 u]
          have hm1 := mul_le_mul_of_nonneg_left hd5 (mul_nonneg ha1_nn (sq_nonneg S2))
          have hm2 := mul_le_mul_of_nonneg_left hd7
            (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha1_nn) hS2_nn) hS4_nn)
              (mul_nonneg ha3_nn (sq_nonneg S2)))
          have hm3 := mul_le_mul_of_nonneg_left hd9
            (add_nonneg (mul_nonneg ha1_nn (sq_nonneg S4))
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ha3_nn) hS2_nn) hS4_nn))
          have hm4 := mul_le_mul_of_nonneg_left hd11 (mul_nonneg ha3_nn (sq_nonneg S4))
          have halg_sum : ∀ k1 k2 k3 k4 v1 v2 v3 v4 : ℝ,
              k1 * ((1 / 2 : ℝ) * v1) + k2 * ((1 / 2 : ℝ) * v2) + k3 * ((1 / 2 : ℝ) * v3) +
                k4 * ((1 / 2 : ℝ) * v4) = (1 / 2 : ℝ) * (k1 * v1 + k2 * v2 + k3 * v3 + k4 * v4) := by
            intros; ring
          exact ((add_le_add (add_le_add (add_le_add hm1 hm2) hm3) hm4)).trans_eq (halg_sum _ _ _ _ _ _ _ _)
        have halg_c5 : ∀ X Y N : ℝ, ((X / 291) * (Y / N)) / 2 = ((1 / 582 : ℝ) * (X * Y)) / N := by
          intros; ring
        have halg_c5' : ∀ Q : ℝ, (1 / 582 : ℝ) * ((1 / 2 : ℝ) * Q) = (1 / 1164 : ℝ) * Q := by intros; ring
        calc (|w1| * S ^ 2) / 2
            ≤ (((a1 * u + a3 * u ^ 3) / 291) * ((S2 * u ^ 2 + S4 * u ^ 4) ^ 2 / (n : ℝ) ^ 2)) / 2 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hw1_scaled hS2_le (sq_nonneg S) (div_nonneg ha_u_nn (by norm_num))) (by norm_num)
          _ = ((1 / 582 : ℝ) * ((a1 * u + a3 * u ^ 3) * (S2 * u ^ 2 + S4 * u ^ 4) ^ 2)) / (n : ℝ) ^ 2 :=
              halg_c5 (a1 * u + a3 * u ^ 3) ((S2 * u ^ 2 + S4 * u ^ 4) ^ 2) ((n : ℝ) ^ 2)
          _ ≤ _ := div_le_div_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hodd_even (by norm_num : (0 : ℝ) ≤ 1 / 582)).trans_eq (halg_c5' _))
              (sq_nonneg _)
      have hp_c6 : |S ^ 3 / 6| ≤ ((1 / 510000 : ℝ) * (S2 * u ^ 2 + S4 * u ^ 4) ^ 3) / (n : ℝ) ^ 2 := by
        rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have hS_scaled : |S| ≤ (S2 * u ^ 2 + S4 * u ^ 4) / 85000 :=
          hS_le.trans (div_le_div_of_nonneg_left hS_u_nn (by norm_num) hnR)
        have hS2_le : |S| ^ 2 ≤ (S2 * u ^ 2 + S4 * u ^ 4) ^ 2 / (n : ℝ) ^ 2 := by
          calc |S| ^ 2 ≤ ((S2 * u ^ 2 + S4 * u ^ 4) / (n : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hS_le 2
            _ = _ := div_pow _ _ 2
        have halg : ∀ X N : ℝ, ((X / 85000) * (X ^ 2 / N)) / 6 = ((1 / 510000 : ℝ) * X ^ 3) / N := by
          intros; ring
        calc |S| ^ 3 / 6 = (|S| * |S| ^ 2) / 6 := by ring
          _ ≤ (((S2 * u ^ 2 + S4 * u ^ 4) / 85000) * ((S2 * u ^ 2 + S4 * u ^ 4) ^ 2 / (n : ℝ) ^ 2)) / 6 :=
              div_le_div_of_nonneg_right
                (mul_le_mul hS_scaled hS2_le (sq_nonneg _) (div_nonneg hS_u_nn (by norm_num))) (by norm_num)
          _ = _ := halg (S2 * u ^ 2 + S4 * u ^ 4) ((n : ℝ) ^ 2)
      have hR : remainderBound upperOnly R_tot ≤ (r4*u^4+R6*u^6)/(n:ℝ)^2 := by
        cases upperOnly
        · exact hRtot_le
        · simpa only [remainderBound,R6,ite_true,zero_mul,add_zero] using hRupper
      have collect := cross_poly_collect_deg12 r4 R6 a1 a3 W3R_3 W3R_5 S2 S4 Q4 u ((n : ℝ)^2)
      apply le_trans _ collect.le
      repeat' apply (remainderBound_add _ _ _).trans (add_le_add _ _)
      all_goals first | exact hR | exact hp_c4 | apply (remainderBound_le_abs _ _).trans
      all_goals first | exact hp_c2 | exact hp_c3 | exact hp_c5 | exact hp_c6
    exact htri_main.trans (add_le_add ((remainderBound_le_abs _ _).trans hpart44) hpart50)
  -- Integrate |f| <= P44 + P50 on [0, M]:
  have hcont_diff : Continuous (fun u : ℝ =>
      binomialLaplaceIntegrand p n j u - Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u) := by
    unfold binomialLaplaceIntegrand binomialModelPoly3; fun_prop
  have hcont_P44 : Continuous P44 := by dsimp [P44]; fun_prop
  have hcont_P50 : Continuous P50 := by dsimp [P50]; fun_prop
  have hint_abs :
      remainderBound upperOnly (∫ u in (0 : ℝ)..M,
          (binomialLaplaceIntegrand p n j u - Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u)) ≤
        (∫ u in (0 : ℝ)..M, P44 u) + ∫ u in (0 : ℝ)..M, P50 u := by
    rw [← intervalIntegral.integral_add (hcont_P44.intervalIntegrable 0 M) (hcont_P50.intervalIntegrable 0 M)]
    cases upperOnly
    · exact (intervalIntegral.abs_integral_le_integral_abs hM_nn).trans (intervalIntegral.integral_mono_on hM_nn
        (hcont_diff.abs.intervalIntegrable 0 M) ((hcont_P44.add hcont_P50).intervalIntegrable 0 M) hpw)
    · exact intervalIntegral.integral_mono_on hM_nn (hcont_diff.intervalIntegrable 0 M)
        ((hcont_P44.add hcont_P50).intervalIntegrable 0 M) hpw
  -- Bound ∫ P44 and ∫ P50 via integral_even_pow_exp_neg_44_caps and _half_caps:
  obtain ⟨hc44_4, hc44_6, hc44_8, hc44_10, hc44_12⟩ := integral_even_pow_exp_neg_44_caps hM_nn
  obtain ⟨hc50_4, hc50_6, hc50_8, hc50_10, hc50_12⟩ := integral_even_pow_exp_neg_half_caps hM_nn
  have hcore_eq :
      ((Y1 ^ 4 * (519/100) + 4 * Y1 ^ 3 * Y3 * (295/10) + 6 * Y1 ^ 2 * Y3 ^ 2 * 235 +
        4 * Y1 * Y3 ^ 3 * 2400 + Y3 ^ 4 * 30000) * (51 / 50 : ℝ) / 24) / (n : ℝ) ^ 2 +
        (c50_4 * (377/100) + c50_6 * (1881/100) + c50_8 * (1317/10) + c50_10 * 1185 + c50_12 * 13040) / (n : ℝ) ^ 2 =
        B.coreErr upperOnly / (n : ℝ) ^ 2 := by
    have hB_def : B.coreErr upperOnly =
        (Y1 ^ 4 * (519/100) + 4 * Y1 ^ 3 * Y3 * (295/10) + 6 * Y1 ^ 2 * Y3 ^ 2 * 235 +
          4 * Y1 * Y3 ^ 3 * 2400 + Y3 ^ 4 * 30000) * (51 / 50 : ℝ) / 24 +
        (r4 * (377/100) + R6 * (1881/100)) +
        (a1 * W3R_3 * (377/100) + (a1 * W3R_5 + a3 * W3R_3) * (1881/100) + a3 * W3R_5 * (1317/10)) +
        (1 / 2 : ℝ) * (S2 ^ 2 * (377/100) + 2 * S2 * S4 * (1881/100) + S4 ^ 2 * (1317/10)) +
        (1 / 2 : ℝ) * (a1 ^ 2 * S2 * (377/100) + (a1 ^ 2 * Q4 + 2 * a1 * a3 * S2) * (1881/100) +
          (2 * a1 * a3 * Q4 + a3 ^ 2 * S2) * (1317/10) + a3 ^ 2 * Q4 * 1185) +
        (1 / 1164 : ℝ) * (a1 * S2 ^ 2 * ((377/100) + (1881/100)) +
          (2 * a1 * S2 * S4 + a3 * S2 ^ 2) * ((1881/100) + (1317/10)) +
          (a1 * S4 ^ 2 + 2 * a3 * S2 * S4) * ((1317/10) + 1185) + a3 * S4 ^ 2 * (1185 + 13040)) +
        (1 / 510000 : ℝ) * (S2 ^ 3 * (1881/100) + 3 * S2 ^ 2 * S4 * (1317/10) +
          3 * S2 * S4 ^ 2 * 1185 + S4 ^ 3 * 13040) := rfl
    rw [hB_def]
    dsimp only [c50_4, c50_6, c50_8, c50_10, c50_12]
    clear_value R6 Q4 a1 a3 b2 b4 c3 c5 K_z1 K_z2 r4 r6 S2 S4 Y1 Y3 W3R_3 W3R_5
    ring
  have hc50_4_nn : 0 ≤ c50_4 := by
    dsimp only [c50_4]; clear_value a1 a3 r4 S2 W3R_3; positivity
  have hc50_6_nn : 0 ≤ c50_6 := by
    dsimp only [c50_6]; clear_value R6 Q4 a1 a3 r6 S2 S4 W3R_3 W3R_5; positivity
  have hc50_8_nn : 0 ≤ c50_8 := by
    dsimp only [c50_8]; clear_value Q4 a1 a3 S2 S4 W3R_5; positivity
  have hc50_10_nn : 0 ≤ c50_10 := by
    dsimp only [c50_10]; clear_value Q4 a1 a3 S2 S4; positivity
  have hc50_12_nn : 0 ≤ c50_12 := by
    dsimp only [c50_12]; clear_value a3 S4; positivity
  have hint_P44 :
      (∫ u in (0 : ℝ)..M, P44 u) ≤
        ((Y1 ^ 4 * (519/100) + 4 * Y1 ^ 3 * Y3 * (295/10) + 6 * Y1 ^ 2 * Y3 ^ 2 * 235 +
          4 * Y1 * Y3 ^ 3 * 2400 + Y3 ^ 4 * 30000) * (51 / 50 : ℝ) / 24) / (n : ℝ) ^ 2 := by
    have hrew : P44 = fun u => ((51 / 50 : ℝ) / 24 / (n : ℝ) ^ 2) *
        (Y1 ^ 4 * (u ^ 4 * Real.exp (-(11 / 25 : ℝ) * u ^ 2)) +
          (4 * Y1 ^ 3 * Y3 * (u ^ 6 * Real.exp (-(11 / 25 : ℝ) * u ^ 2)) +
            (6 * Y1 ^ 2 * Y3 ^ 2 * (u ^ 8 * Real.exp (-(11 / 25 : ℝ) * u ^ 2)) +
              (4 * Y1 * Y3 ^ 3 * (u ^ 10 * Real.exp (-(11 / 25 : ℝ) * u ^ 2)) +
                Y3 ^ 4 * (u ^ 12 * Real.exp (-(11 / 25 : ℝ) * u ^ 2)))))) := by
      funext u; dsimp only [P44]; clear_value Y1 Y3; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    clear_value Y1 Y3
    have hi (k : ℕ) : IntervalIntegrable (fun u : ℝ => u ^ k * Real.exp (-(11 / 25 : ℝ) * u ^ 2)) volume 0 M :=
      Continuous.intervalIntegrable (by fun_prop) 0 M
    rw [intervalIntegral.integral_add ((hi 4).const_mul _)
        (((hi 6).const_mul _).add (((hi 8).const_mul _).add (((hi 10).const_mul _).add ((hi 12).const_mul _)))),
      intervalIntegral.integral_add ((hi 6).const_mul _)
        (((hi 8).const_mul _).add (((hi 10).const_mul _).add ((hi 12).const_mul _))),
      intervalIntegral.integral_add ((hi 8).const_mul _)
        (((hi 10).const_mul _).add ((hi 12).const_mul _)),
      intervalIntegral.integral_add ((hi 10).const_mul _) ((hi 12).const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
    have hm1 := mul_le_mul_of_nonneg_left hc44_4 (pow_nonneg hY1_nn 4)
    have hm2 := mul_le_mul_of_nonneg_left hc44_6 (by positivity : 0 ≤ 4 * Y1 ^ 3 * Y3)
    have hm3 := mul_le_mul_of_nonneg_left hc44_8 (by positivity : 0 ≤ 6 * Y1 ^ 2 * Y3 ^ 2)
    have hm4 := mul_le_mul_of_nonneg_left hc44_10 (by positivity : 0 ≤ 4 * Y1 * Y3 ^ 3)
    have hm5 := mul_le_mul_of_nonneg_left hc44_12 (pow_nonneg hY3_nn 4)
    calc
      ((51 / 50 : ℝ) / 24 / (n : ℝ) ^ 2) * _
        ≤ ((51 / 50 : ℝ) / 24 / (n : ℝ) ^ 2) *
            (Y1 ^ 4 * (519/100) + (4 * Y1 ^ 3 * Y3 * (295/10) + (6 * Y1 ^ 2 * Y3 ^ 2 * 235 +
              (4 * Y1 * Y3 ^ 3 * 2400 + Y3 ^ 4 * 30000)))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hm1, hm2, hm3, hm4, hm5]) (by positivity)
      _ = _ := by ring
  have hint_P50 :
      (∫ u in (0 : ℝ)..M, P50 u) ≤
        (c50_4 * (377/100) + c50_6 * (1881/100) + c50_8 * (1317/10) + c50_10 * 1185 + c50_12 * 13040) / (n : ℝ) ^ 2 := by
    have hrew : P50 = fun u => (1 / (n : ℝ) ^ 2) *
        (c50_4 * (u ^ 4 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) +
          (c50_6 * (u ^ 6 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) +
            (c50_8 * (u ^ 8 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) +
              (c50_10 * (u ^ 10 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) +
                c50_12 * (u ^ 12 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)))))) := by
      funext u; dsimp only [P50]
      clear_value R6 Q4 a1 a3 b2 b4 c3 c5 K_z1 K_z2 r4 r6 S2 S4 Y1 Y3 W3R_3 W3R_5
      ring
    rw [hrew, intervalIntegral.integral_const_mul]
    set d4 := c50_4; set d6 := c50_6; set d8 := c50_8; set d10 := c50_10; set d12 := c50_12
    clear_value d4 d6 d8 d10 d12
    have hi (k : ℕ) : IntervalIntegrable (fun u : ℝ => u ^ k * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume 0 M :=
      Continuous.intervalIntegrable (by fun_prop) 0 M
    rw [intervalIntegral.integral_add ((hi 4).const_mul _)
        (((hi 6).const_mul _).add (((hi 8).const_mul _).add (((hi 10).const_mul _).add ((hi 12).const_mul _)))),
      intervalIntegral.integral_add ((hi 6).const_mul _)
        (((hi 8).const_mul _).add (((hi 10).const_mul _).add ((hi 12).const_mul _))),
      intervalIntegral.integral_add ((hi 8).const_mul _)
        (((hi 10).const_mul _).add ((hi 12).const_mul _)),
      intervalIntegral.integral_add ((hi 10).const_mul _) ((hi 12).const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
    have hm1 := mul_le_mul_of_nonneg_left hc50_4 hc50_4_nn
    have hm2 := mul_le_mul_of_nonneg_left hc50_6 hc50_6_nn
    have hm3 := mul_le_mul_of_nonneg_left hc50_8 hc50_8_nn
    have hm4 := mul_le_mul_of_nonneg_left hc50_10 hc50_10_nn
    have hm5 := mul_le_mul_of_nonneg_left hc50_12 hc50_12_nn
    calc
      (1 / (n : ℝ) ^ 2) * _
        ≤ (1 / (n : ℝ) ^ 2) *
            (d4 * (377/100) + (d6 * (1881/100) + (d8 * (1317/10) + (d10 * 1185 + d12 * 13040)))) :=
          mul_le_mul_of_nonneg_left (by linarith only [hm1, hm2, hm3, hm4, hm5]) (by positivity)
      _ = _ := by ring
  exact hint_abs.trans ((add_le_add hint_P44 hint_P50).trans_eq hcore_eq)


private theorem abs_binomialLaplaceIntegrand_sub_modelPoly3_integral_le
    (B : SecondOrderBoxCert) (hB : B.Valid) {p : ℝ} (hp : p ∈ Icc B.p_lo B.p_hi)
    {n j : ℕ} (hn : 85000 ≤ n) (hδ_mem : (j : ℝ) - (n : ℝ) * p ∈ Icc B.d_lo B.d_hi) :
    |∫ u in (0 : ℝ)..(5 * fourthSqrt n ^ 2),
        (binomialLaplaceIntegrand p n j u -
          Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n ((j : ℝ) - (n : ℝ) * p) u)| ≤
      B.coreErr / (n : ℝ) ^ 2 :=
  binomialLaplaceIntegrand_model_integral_bound false B hB hp hn hδ_mem

private theorem binomialLaplaceIntegrand_sub_modelPoly3_integral_le_upper
    (B : SecondOrderBoxCert) (hB : B.Valid) {p : ℝ} (hp : p ∈ Icc B.p_lo B.p_hi)
    {n j : ℕ} (hn : 85000 ≤ n) (hδ_mem : (j : ℝ) - (n : ℝ) * p ∈ Icc B.d_lo B.d_hi) :
    (∫ u in (0 : ℝ)..(5 * fourthSqrt n ^ 2),
        (binomialLaplaceIntegrand p n j u -
          Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n ((j : ℝ) - (n : ℝ) * p) u)) ≤
      B.coreErr true / (n : ℝ) ^ 2 :=
  binomialLaplaceIntegrand_model_integral_bound true B hB hp hn hδ_mem

/-! ## 7. Exact model integration, `1 / n` cancellation, and `Proposition j:external:binomial` -/

private theorem abs_gaussianCDF_sub_cubic_le (y : ℝ) :
    |gaussianCDF y - (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (y - y ^ 3 / 6))| ≤
      (1 / Real.sqrt (2 * Real.pi)) * (|y| ^ 5 / 40) := by
  have h2pi_pos : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
  have hnn : ∀ z : ℝ, 0 ≤ z →
      |gaussianCDF z - (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (z - z ^ 3 / 6))| ≤
        (1 / Real.sqrt (2 * Real.pi)) * (|z| ^ 5 / 40) := by
    intro z hz
    have hsub := gaussianCDF_sub_eq_integral 0 z
    rw [gaussianCDF_zero_eq_half] at hsub
    have hpdf : (fun s : ℝ => gaussianPDFReal 0 1 s) =
        fun s : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-(s ^ 2 / 2)) := by
      funext s
      rw [gaussianPDFReal_std_eq, gaussianPDFReal_zero_eq]
      congr 2; ring
    rw [hpdf, intervalIntegral.integral_const_mul] at hsub
    have hlo := gaussHalfIntPoly_two_mul_le_integral 1 hz
    have hhi := integral_le_gaussHalfIntPoly_two_mul_add_one 1 hz
    have hp2 : gaussHalfIntPoly 2 z = z - z ^ 3 / 6 := by
      unfold gaussHalfIntPoly; simp [Finset.sum_range_succ, Nat.factorial]; ring
    have hp3 : gaussHalfIntPoly 3 z = z - z ^ 3 / 6 + z ^ 5 / 40 := by
      unfold gaussHalfIntPoly; simp [Finset.sum_range_succ, Nat.factorial]; ring
    rw [hp2] at hlo
    rw [hp3] at hhi
    set I_z := ∫ s in (0 : ℝ)..z, Real.exp (-(s ^ 2 / 2))
    have hdiff_eq :
        gaussianCDF z - (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (z - z ^ 3 / 6)) =
          (1 / Real.sqrt (2 * Real.pi)) * (I_z - (z - z ^ 3 / 6)) := by linarith
    rw [hdiff_eq, abs_mul, abs_of_pos h2pi_pos, abs_of_nonneg (by linarith only [hlo]),
      abs_of_nonneg hz]
    exact mul_le_mul_of_nonneg_left (by linarith only [hhi]) h2pi_pos.le
  rcases le_or_gt 0 y with hy | hy
  · exact hnn y hy
  · have hneg := hnn (-y) (by linarith only [hy])
    rw [gaussianCDF_neg, abs_neg] at hneg
    have heq :
        1 - gaussianCDF y - (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (-y - (-y) ^ 3 / 6)) =
          -(gaussianCDF y - (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (y - y ^ 3 / 6))) := by ring
    rw [heq, abs_neg] at hneg
    exact hneg

private theorem integral_zero_to_low_pow_mul_exp_neg_sq_div_two (s : ℝ) :
    (1 / Real.sqrt (2 * Real.pi)) * (∫ u in (0 : ℝ)..s, Real.exp (-u ^ 2 / 2)) =
        gaussianCDF s - 1 / 2 ∧
      (∫ u in (0 : ℝ)..s, u * Real.exp (-u ^ 2 / 2)) = 1 - Real.exp (-s ^ 2 / 2) ∧
      (∫ u in (0 : ℝ)..s, u ^ 3 * Real.exp (-u ^ 2 / 2)) =
        2 - (s ^ 2 + 2) * Real.exp (-s ^ 2 / 2) := by
  have hq : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -v ^ 2 / 2) (-t) t := fun t =>
    ((hasDerivAt_pow 2 t).neg.div_const 2).congr_deriv (by ring)
  refine ⟨?_, ?_, ?_⟩
  · have hsub := gaussianCDF_sub_eq_integral 0 s
    rw [gaussianCDF_zero_eq_half] at hsub
    have hpdf : (fun u : ℝ => gaussianPDFReal 0 1 u) =
        fun u : ℝ => (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2) := by
      funext u; rw [gaussianPDFReal_std_eq, gaussianPDFReal_zero_eq]
    rw [hpdf, intervalIntegral.integral_const_mul] at hsub
    linarith
  · have hd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -Real.exp (-v ^ 2 / 2))
        (t * Real.exp (-t ^ 2 / 2)) t := fun t => (hq t).exp.neg.congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
    simp; ring
  · have hd : ∀ t : ℝ, HasDerivAt (fun v : ℝ => -(v ^ 2 + 2) * Real.exp (-v ^ 2 / 2))
        (t ^ 3 * Real.exp (-t ^ 2 / 2)) t := fun t =>
      (((((hasDerivAt_pow 2 t).add_const 2).neg)).mul (hq t).exp).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 s)]
    simp; ring

private def binomialLaplaceJ1 (p δ : ℝ) : ℝ :=
  ((2 - p) / 3 + δ) / (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)))

private def binomialLaplaceJ3 (p δ : ℝ) : ℝ :=
  (-binomialSecondOrderDeficit p δ / (p * (1 - p)) -
    binomialPrefactorLP2 p δ * ((2 - p) / 3 + δ) -
    δ ^ 3 / (6 * p * (1 - p))) /
    (Real.sqrt (2 * Real.pi) * Real.sqrt (p * (1 - p)))

/-- The signed integral error before multiplication by the positive Gaussian and
beta prefactors. Keeping this quantity signed permits cancellation in the core. -/
private def binomialCoreDifference (p : ℝ) (n j : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..(5 * fourthSqrt n ^ 2),
    (binomialLaplaceIntegrand p n j u -
      Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n ((j : ℝ) - (n : ℝ) * p) u)

private def SecondOrderBoxCert.upperScoreErr (B : SecondOrderBoxCert) (C : ℝ) : ℝ :=
  ((2 / 5 : ℝ) * C + (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi +
    (7 / 20 : ℝ) * B.LP2_hi + 21 / 100) / B.rho_lo

private def binomialLaplaceMain (p : ℝ) (n j : ℕ) : ℝ :=
  let δ := (j : ℝ) - (n : ℝ) * p
  1 / 2 + binomialLaplaceJ1 p δ / Real.sqrt n - binomialPrefactorLP2 p δ / (2 * (n : ℝ)) +
    binomialLaplaceJ3 p δ / ((n : ℝ) * Real.sqrt n)

/-- Signed beta-integrand error on the finite Gaussian integration interval. -/
def binomialCoreAt (p : ℝ) (n j : ℕ) (M : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..M, (binomialLaplaceIntegrand p n j u -
    Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n ((j : ℝ) - (n : ℝ) * p) u)

set_option maxHeartbeats 600000 in
/-- Gaussian polynomial moments account for the whole integral apart from the
core error and the two truncation tails. The formula works with either cutoff. -/
private theorem binomialLaplace_model_transfer
    {p M : ℝ} {n j : ℕ} (hn : 421 ≤ n) (hp_15_45 : p ∈ Icc (1 / 5 : ℝ) (4 / 5))
    (hδ_2 : |(j : ℝ) - (n : ℝ) * p| ≤ 2)
    (hLP : |binomialPrefactorLP2 p ((j : ℝ) - (n : ℝ) * p)| ≤ 20)
    (hscale : 1000 ≤ n ∨ |binomialPrefactorLP2 p ((j:ℝ)-(n:ℝ)*p)| ≤ 1 ∧ |(j:ℝ)-(n:ℝ)*p| ≤ 1)
    (hM_ge : 9 ≤ M) (hexp_M : (M ^ 8 + 8*M^6 + 48*M^4 + 192*M^2 + 384) *
      Real.exp (-M^2/2) ≤ (1 / 1000 : ℝ) / (n : ℝ)^2)
    (htail_nn : 0 ≤ ∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u)
    (htail_le : (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤
      (1 / 10 : ℝ) / (n : ℝ)^2) :
    |binomialLaplaceIntegral p n j - binomialLaplaceMain p n j -
      (1/Real.sqrt (2*Real.pi))*binomialCoreAt p n j M| ≤ (1/20:ℝ)/(n:ℝ)^2 ∧
      |binomialLaplaceMain p n j| ≤ 598/1000 := by
  set δ := (j : ℝ) - (n : ℝ) * p
  have hδ_b := abs_le.mp hδ_2
  have hsqrt_ge : (20:ℝ) ≤ Real.sqrt (n:ℝ) :=
    Real.le_sqrt_of_sq_le (by
      have h : (421:ℝ) ≤ n := by exact_mod_cast hn
      linarith only [h])
  have hM_pos : 0 < M := by linarith only [hM_ge]
  have hnR : (421 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsqrt_ge]
  have hp_pos : 0 < p := by linarith only [hp_15_45.1]
  have hq_pos : 0 < 1 - p := by linarith only [hp_15_45.2]
  have hv_ge : (4 / 25 : ℝ) ≤ p * (1 - p) := by nlinarith only [hp_15_45.1, hp_15_45.2]
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσ_ge : (2 / 5 : ℝ) ≤ σ := by
    have : (2 / 5 : ℝ) ^ 2 ≤ p * (1 - p) := by linarith only [hv_ge]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)] using Real.sqrt_le_sqrt this
  have hσ_pos : 0 < σ := by linarith only [hσ_ge]
  have hσ_sq : σ ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp_pos hq_pos).le
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hphi0_lt : 1 / Real.sqrt (2 * Real.pi) < 2 / 5 := by
    rw [← gaussianPDFReal_zero_eq]
    exact lt_phi0RatHi.trans (by norm_num [phi0RatHi])
  have hinv_2pi_σ : 1 / (Real.sqrt (2 * Real.pi) * σ) ≤ 1 := by
    calc 1 / (Real.sqrt (2 * Real.pi) * σ) = (1 / Real.sqrt (2 * Real.pi)) * (1 / σ) := by ring
      _ ≤ (2 / 5) * (5 / 2) := mul_le_mul hphi0_lt.le
          (by rw [div_le_div_iff₀ hσ_pos (by norm_num)]; linarith only [hσ_ge])
          (by positivity) (by norm_num)
      _ = 1 := by norm_num
  -- Explicit coefficients of binomialModelPoly3 p n δ u:
  set c1 : ℝ := (p + δ) / (σ * Real.sqrt (n : ℝ)) with hc1_def
  set c2 : ℝ := ((p ^ 2 + δ * (2 * p - 1)) / 2 + (p + δ) ^ 2 / 2) / ((n : ℝ) * p * (1 - p)) with hc2_def
  set c3 : ℝ := (1 - 2 * p) / (3 * σ * Real.sqrt (n : ℝ)) +
    ((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 +
      (p + δ) * (p ^ 2 + δ * (2 * p - 1)) / 2 + (p + δ) ^ 3 / 6) /
      ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) with hc3_def
  set c4 : ℝ := (-(p ^ 3 + (1 - p) ^ 3) / 4 + (p + δ) * (1 - 2 * p) / 3) /
    ((n : ℝ) * p * (1 - p)) with hc4_def
  set c5 : ℝ := (((1 - p) ^ 4 - p ^ 4) / 5 - (p + δ) * (p ^ 3 + (1 - p) ^ 3) / 4 +
      (1 - 2 * p) / 6 * (p ^ 2 + δ * (2 * p - 1)) + (p + δ) ^ 2 * (1 - 2 * p) / 6) /
      ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) with hc5_def
  set c6 : ℝ := (1 - 2 * p) ^ 2 / (18 * (n : ℝ) * p * (1 - p)) with hc6_def
  set c7 : ℝ := (-(1 - 2 * p) * (p ^ 3 + (1 - p) ^ 3) / 12 + (p + δ) * (1 - 2 * p) ^ 2 / 18) /
    ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) with hc7_def
  set c9 : ℝ := (1 - 2 * p) ^ 3 / (162 * (n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) with hc9_def
  have hpoly_eq : ∀ u : ℝ, binomialModelPoly3 p n δ u =
      1 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3 + c4 * u ^ 4 + c5 * u ^ 5 +
        c6 * u ^ 6 + c7 * u ^ 7 + c9 * u ^ 9 := by
    intro u
    unfold binomialModelPoly3
    rw [hc1_def, hc2_def, hc3_def, hc4_def, hc5_def, hc6_def, hc7_def, hc9_def]
    change 1 + ((p + δ) * u + (1 - 2 * p) / 3 * u ^ 3) / (σ * Real.sqrt (n : ℝ)) +
      (((p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2 - (p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4) /
          ((n : ℝ) * p * (1 - p)) +
        (((p + δ) * u + (1 - 2 * p) / 3 * u ^ 3) / (σ * Real.sqrt (n : ℝ))) ^ 2 / 2) +
      ((((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 * u ^ 3 + ((1 - p) ^ 4 - p ^ 4) / 5 * u ^ 5) /
          ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p))) +
        (((p + δ) * u + (1 - 2 * p) / 3 * u ^ 3) / (σ * Real.sqrt (n : ℝ))) *
          (((p ^ 2 + δ * (2 * p - 1)) / 2 * u ^ 2 - (p ^ 3 + (1 - p) ^ 3) / 4 * u ^ 4) /
            ((n : ℝ) * p * (1 - p))) +
        (((p + δ) * u + (1 - 2 * p) / 3 * u ^ 3) / (σ * Real.sqrt (n : ℝ))) ^ 3 / 6) = _
    have hσ3 : σ ^ 3 = σ * (p * (1 - p)) := by calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ = _ := by rw [hσ_sq]
    have hn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
    have hn_cu : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) by ring, hn_sq]
    simp_rw [div_pow, mul_pow, hσ_sq, hσ3, hn_sq, hn_cu]
    field_simp [hσ_pos.ne', hn_sqrt_pos.ne', hnR_pos.ne', hp_pos.ne', hq_pos.ne']
    ring
  have heven_id : c2 + 3 * c4 + 15 * c6 = -binomialPrefactorLP2 p δ / (n : ℝ) := by
    rw [hc2_def, hc4_def, hc6_def]
    unfold binomialPrefactorLP2
    field_simp [hnR_pos.ne', hp_pos.ne', hq_pos.ne']
    ring
  have hodd_id :
      (1 / Real.sqrt (2 * Real.pi)) * (c1 + 2 * c3 + 8 * c5 + 48 * c7 + 384 * c9) =
        binomialLaplaceJ1 p δ / Real.sqrt (n : ℝ) +
          binomialLaplaceJ3 p δ / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [hc1_def, hc3_def, hc5_def, hc7_def, hc9_def]
    unfold binomialLaplaceJ1 binomialLaplaceJ3 binomialSecondOrderDeficit binomialPrefactorLP2
    change (1 / Real.sqrt (2 * Real.pi)) * _ =
      ((2 - p) / 3 + δ) / (Real.sqrt (2 * Real.pi) * σ) / Real.sqrt (n : ℝ) +
        (_ / (Real.sqrt (2 * Real.pi) * σ)) / ((n : ℝ) * Real.sqrt (n : ℝ))
    field_simp [h2pi_pos.ne', hσ_pos.ne', hn_sqrt_pos.ne', hnR_pos.ne', hp_pos.ne', hq_pos.ne']
    ring
  -- Coarse |c_k| <= 1 bounds from 421 summands:
  have hden_1 : 0 < σ * Real.sqrt (n : ℝ) := by positivity
  have hden_2 : 0 < (n : ℝ) * p * (1 - p) := by positivity
  have hden_32_pos : 0 < (n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p) := by positivity
  have hden_32 : (530 : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p) := by
    have h1 : (8420 : ℝ) ≤ (n : ℝ) * Real.sqrt (n : ℝ) := by nlinarith only [hnR, hsqrt_ge]
    have h2 : (8 / 125 : ℝ) ≤ σ * (p * (1 - p)) := by nlinarith only [hσ_ge, hv_ge]
    have h3 := mul_le_mul h1 h2 (by norm_num) (by positivity)
    linarith only [h3, show (n : ℝ) * Real.sqrt (n : ℝ) * (σ * (p * (1 - p))) =
      (n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p) by ring]
  have hc1_le : |c1| ≤ 1 := by
    rw [hc1_def, abs_div, abs_of_pos hden_1, div_le_one hden_1]
    have h1 : |p + δ| ≤ 3 := abs_le.mpr ⟨by linarith only [hp_15_45.1, hδ_b.1], by linarith only [hp_15_45.2, hδ_b.2]⟩
    have h2 : (8 : ℝ) ≤ σ * Real.sqrt (n : ℝ) := by nlinarith only [hσ_ge, hsqrt_ge]
    linarith only [h1, h2]
  have hc2_le : |c2| ≤ 1 := by
    rw [hc2_def, abs_div, abs_of_pos hden_2, div_le_one hden_2]
    have h1 : |(p ^ 2 + δ * (2 * p - 1)) / 2 + (p + δ) ^ 2 / 2| ≤ 10 := by
      have hp2 : p ^ 2 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2]
      have hpd : (p + δ) ^ 2 ≤ 9 := by nlinarith only [hp_15_45.1, hp_15_45.2, hδ_b.1, hδ_b.2]
      have h2p1 : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hp_15_45.1], by linarith only [hp_15_45.2]⟩
      have hdsk : |δ * (2 * p - 1)| ≤ 2 := by
        rw [abs_mul]; exact (mul_le_mul hδ_2 h2p1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hdsk_b := abs_le.mp hdsk
      exact abs_le.mpr ⟨by linarith only [sq_nonneg p, sq_nonneg (p + δ), hdsk_b.1],
        by linarith only [hp2, hpd, hdsk_b.2]⟩
    have h2 : (67 : ℝ) ≤ (n : ℝ) * p * (1 - p) := by
      rw [mul_assoc]; nlinarith only [hnR, hv_ge]
    linarith only [h1, h2]
  have hc3_le : |c3| ≤ 1 := by
    rw [hc3_def]
    have ht := abs_add_le ((1 - 2 * p) / (3 * σ * Real.sqrt (n : ℝ)))
      (((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 +
        (p + δ) * (p ^ 2 + δ * (2 * p - 1)) / 2 + (p + δ) ^ 3 / 6) /
        ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)))
    have ha : |(1 - 2 * p) / (3 * σ * Real.sqrt (n : ℝ))| ≤ 1 / 2 := by
      have h3den : 0 < 3 * σ * Real.sqrt (n : ℝ) := by positivity
      rw [abs_div, abs_of_pos h3den, div_le_iff₀ h3den]
      have h1 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith only [hp_15_45.2], by linarith only [hp_15_45.1]⟩
      have h2 : (24 : ℝ) ≤ 3 * σ * Real.sqrt (n : ℝ) := by nlinarith only [hσ_ge, hsqrt_ge]
      linarith only [h1, h2]
    have hb : |((δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 +
        (p + δ) * (p ^ 2 + δ * (2 * p - 1)) / 2 + (p + δ) ^ 3 / 6) /
        ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p))| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hden_32_pos, div_le_iff₀ hden_32_pos]
      have hp3 : p ^ 3 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2, sq_nonneg p]
      have hq3 : (1 - p) ^ 3 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2, sq_nonneg (1 - p)]
      have hpd_abs : |p + δ| ≤ 3 := abs_le.mpr ⟨by linarith only [hp_15_45.1, hδ_b.1], by linarith only [hp_15_45.2, hδ_b.2]⟩
      have hpd3 : |(p + δ) ^ 3| ≤ 27 := by rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hpd_abs 3).trans (by norm_num)
      have hmid : |(p + δ) * (p ^ 2 + δ * (2 * p - 1))| ≤ 9 := by
        rw [abs_mul]
        have : |p ^ 2 + δ * (2 * p - 1)| ≤ 3 := by
          have hp2 : p ^ 2 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2]
          have h2p1 : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hp_15_45.1], by linarith only [hp_15_45.2]⟩
          have hdsk : |δ * (2 * p - 1)| ≤ 2 := by
            rw [abs_mul]; exact (mul_le_mul hδ_2 h2p1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have htri := abs_add_le (p ^ 2) (δ * (2 * p - 1))
          rw [abs_of_nonneg (sq_nonneg p)] at htri
          linarith only [htri, hp2, hdsk]
        exact (mul_le_mul hpd_abs this (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hcub : |δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3| ≤ 5 := by
        have hq3_nn : 0 ≤ (1 - p) ^ 3 := pow_nonneg hq_pos.le 3
        have hp3_nn : 0 ≤ p ^ 3 := pow_nonneg hp_pos.le 3
        have h1 : |δ * (1 - p) ^ 3| ≤ 2 := by
          rw [abs_mul, abs_of_nonneg hq3_nn]; nlinarith only [hδ_2, hq3, hq3_nn]
        have h2 : |(1 + δ) * p ^ 3| ≤ 3 := by
          rw [abs_mul, abs_of_nonneg hp3_nn]
          have : |1 + δ| ≤ 3 := abs_le.mpr ⟨by linarith only [hδ_b.1], by linarith only [hδ_b.2]⟩
          nlinarith only [this, hp3, hp3_nn]
        exact (abs_add_le (δ * (1 - p) ^ 3) ((1 + δ) * p ^ 3)).trans (by linarith only [h1, h2])
      have hnum : |(δ * (1 - p) ^ 3 + (1 + δ) * p ^ 3) / 3 +
          (p + δ) * (p ^ 2 + δ * (2 * p - 1)) / 2 + (p + δ) ^ 3 / 6| ≤ 20 := by
        have b1 := abs_le.mp hcub; have b2 := abs_le.mp hmid; have b3 := abs_le.mp hpd3
        exact abs_le.mpr ⟨by linarith only [b1.1, b2.1, b3.1], by linarith only [b1.2, b2.2, b3.2]⟩
      linarith only [hnum, hden_32]
    linarith only [ht, ha, hb]
  have hc4_le : |c4| ≤ 1 := by
    have h4den : 0 < 4 * (n : ℝ) * p * (1 - p) := by positivity
    rw [hc4_def, abs_div, abs_of_pos hden_2, div_le_one hden_2]
    have hp3 : p ^ 3 + (1 - p) ^ 3 ≤ 1 := by
      have : p ^ 3 + (1 - p) ^ 3 = 1 - 3 * p * (1 - p) := by ring
      linarith only [this, hv_ge]
    have hpd_3 : |p + δ| ≤ 3 := abs_le.mpr ⟨by linarith only [hp_15_45.1, hδ_b.1], by linarith only [hp_15_45.2, hδ_b.2]⟩
    have hsk_1 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith only [hp_15_45.2], by linarith only [hp_15_45.1]⟩
    have hpd : |(p + δ) * (1 - 2 * p)| ≤ 3 := by
      rw [abs_mul]; exact (mul_le_mul hpd_3 hsk_1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have b := abs_le.mp hpd
    have hp3_nn : 0 ≤ p ^ 3 + (1 - p) ^ 3 := by positivity
    have hnum : |-(p ^ 3 + (1 - p) ^ 3) / 4 + (p + δ) * (1 - 2 * p) / 3| ≤ 2 :=
      abs_le.mpr ⟨by linarith only [hp3, b.1], by linarith only [hp3_nn, b.2]⟩
    have h2 : (67 : ℝ) ≤ (n : ℝ) * p * (1 - p) := by rw [mul_assoc]; nlinarith only [hnR, hv_ge]
    linarith only [hnum, h2]
  have hc5_le : |c5| ≤ 1 := by
    rw [hc5_def, abs_div, abs_of_pos hden_32_pos, div_le_one hden_32_pos]
    have hp3_id : p ^ 3 + (1 - p) ^ 3 = 1 - 3 * (p * (1 - p)) := by ring
    have hp3 : 0 ≤ p ^ 3 + (1 - p) ^ 3 ∧ p ^ 3 + (1 - p) ^ 3 ≤ 1 :=
      ⟨by positivity, by linarith only [hp3_id, hv_ge]⟩
    have hsk_1 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith only [hp_15_45.2], by linarith only [hp_15_45.1]⟩
    have hp2q2_1 : |1 - 2 * p * (1 - p)| ≤ 1 := by
      have hv_hi14 : p * (1 - p) ≤ 1 / 4 := by nlinarith only [sq_nonneg (p - 1 / 2)]
      exact abs_le.mpr ⟨by linarith only [hv_hi14], by linarith only [hv_ge]⟩
    have hq4p4 : |(1 - p) ^ 4 - p ^ 4| ≤ 1 := by
      have : (1 - p) ^ 4 - p ^ 4 = (1 - 2 * p) * (1 - 2 * p * (1 - p)) := by ring
      rw [this, abs_mul]
      exact (mul_le_mul hsk_1 hp2q2_1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hpd_b : -3 ≤ p + δ ∧ p + δ ≤ 3 := ⟨by linarith only [hp_15_45.1, hδ_b.1], by linarith only [hp_15_45.2, hδ_b.2]⟩
    have hpd2 : (p + δ) ^ 2 ≤ 9 := by nlinarith only [hpd_b.1, hpd_b.2]
    have hsk_b : -1 ≤ 1 - 2 * p ∧ 1 - 2 * p ≤ 1 := ⟨by linarith only [hp_15_45.2], by linarith only [hp_15_45.1]⟩
    have hm1 : -3 ≤ (p + δ) * (p ^ 3 + (1 - p) ^ 3) ∧ (p + δ) * (p ^ 3 + (1 - p) ^ 3) ≤ 3 :=
      ⟨by nlinarith only [hpd_b.1, hp3.1, hp3.2], by nlinarith only [hpd_b.2, hp3.1, hp3.2]⟩
    have hm2 : -3 ≤ (1 - 2 * p) * (p ^ 2 + δ * (2 * p - 1)) ∧ (1 - 2 * p) * (p ^ 2 + δ * (2 * p - 1)) ≤ 3 := by
      have h2p1 : |2 * p - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [hp_15_45.1], by linarith only [hp_15_45.2]⟩
      have hdsk : |δ * (2 * p - 1)| ≤ 2 := by
        rw [abs_mul]; exact (mul_le_mul hδ_2 h2p1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have bd := abs_le.mp hdsk
      have hp2_1 : p ^ 2 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2]
      have hmid : -3 ≤ p ^ 2 + δ * (2 * p - 1) ∧ p ^ 2 + δ * (2 * p - 1) ≤ 3 :=
        ⟨by linarith only [sq_nonneg p, bd.1], by linarith only [hp2_1, bd.2]⟩
      exact ⟨by nlinarith only [hsk_b.1, hsk_b.2, hmid.1, hmid.2],
             by nlinarith only [hsk_b.1, hsk_b.2, hmid.1, hmid.2]⟩
    have hm3 : -9 ≤ (p + δ) ^ 2 * (1 - 2 * p) ∧ (p + δ) ^ 2 * (1 - 2 * p) ≤ 9 :=
      ⟨by nlinarith only [sq_nonneg (p + δ), hpd2, hsk_b.1], by nlinarith only [sq_nonneg (p + δ), hpd2, hsk_b.2]⟩
    have bq := abs_le.mp hq4p4
    have hnum : |((1 - p) ^ 4 - p ^ 4) / 5 - (p + δ) * (p ^ 3 + (1 - p) ^ 3) / 4 +
        (1 - 2 * p) / 6 * (p ^ 2 + δ * (2 * p - 1)) + (p + δ) ^ 2 * (1 - 2 * p) / 6| ≤ 10 :=
      abs_le.mpr ⟨by linarith only [bq.1, hm1.2, hm2.1, hm3.1], by linarith only [bq.2, hm1.1, hm2.2, hm3.2]⟩
    linarith only [hnum, hden_32]
  have hc6_le : |c6| ≤ 1 := by
    have h18den : 0 < 18 * (n : ℝ) * p * (1 - p) := by positivity
    rw [hc6_def, abs_div, abs_of_nonneg (sq_nonneg _), abs_of_pos h18den, div_le_one h18den]
    have h1 : (1 - 2 * p) ^ 2 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2]
    have h2 : (67 : ℝ) ≤ (n : ℝ) * p * (1 - p) := by rw [mul_assoc]; nlinarith only [hnR, hv_ge]
    linarith only [h1, h2]
  have hc7_le : |c7| ≤ 1 := by
    rw [hc7_def, abs_div, abs_of_pos hden_32_pos, div_le_one hden_32_pos]
    have hp3_id : p ^ 3 + (1 - p) ^ 3 = 1 - 3 * (p * (1 - p)) := by ring
    have hp3 : 0 ≤ p ^ 3 + (1 - p) ^ 3 ∧ p ^ 3 + (1 - p) ^ 3 ≤ 1 :=
      ⟨by positivity, by linarith only [hp3_id, hv_ge]⟩
    have hsk_b : -1 ≤ 1 - 2 * p ∧ 1 - 2 * p ≤ 1 := ⟨by linarith only [hp_15_45.2], by linarith only [hp_15_45.1]⟩
    have hsk2 : (1 - 2 * p) ^ 2 ≤ 1 := by nlinarith only [hsk_b.1, hsk_b.2]
    have hm1 : -1 ≤ (1 - 2 * p) * (p ^ 3 + (1 - p) ^ 3) ∧ (1 - 2 * p) * (p ^ 3 + (1 - p) ^ 3) ≤ 1 :=
      ⟨by nlinarith only [hsk_b.1, hp3.1, hp3.2], by nlinarith only [hsk_b.2, hp3.1, hp3.2]⟩
    have hm2 : -3 ≤ (p + δ) * (1 - 2 * p) ^ 2 ∧ (p + δ) * (1 - 2 * p) ^ 2 ≤ 3 :=
      ⟨by nlinarith only [sq_nonneg (1 - 2 * p), hsk2, hp_15_45.1, hδ_b.1],
       by nlinarith only [sq_nonneg (1 - 2 * p), hsk2, hp_15_45.2, hδ_b.2]⟩
    have hnum : |-(1 - 2 * p) * (p ^ 3 + (1 - p) ^ 3) / 12 + (p + δ) * (1 - 2 * p) ^ 2 / 18| ≤ 2 :=
      abs_le.mpr ⟨by linarith only [hm1.2, hm2.1], by linarith only [hm1.1, hm2.2]⟩
    linarith only [hnum, hden_32]
  have hc9_le : |c9| ≤ 1 := by
    have h162den : 0 < 162 * (n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p) := by positivity
    rw [hc9_def, abs_div, abs_of_pos h162den, div_le_one h162den]
    have hsk_1 : |1 - 2 * p| ≤ 1 := abs_le.mpr ⟨by linarith only [hp_15_45.2], by linarith only [hp_15_45.1]⟩
    have : |(1 - 2 * p) ^ 3| ≤ 1 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg _) hsk_1 3).trans (by norm_num)
    have h162 : (1000 : ℝ) ≤ 162 * ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) := by linarith only [hden_32]
    linarith only [this, h162, show 162 * ((n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p)) =
      162 * (n : ℝ) * Real.sqrt (n : ℝ) * σ * p * (1 - p) by ring]
  clear_value c1 c2 c3 c4 c5 c6 c7 c9
  -- Evaluate ∫_{0..M} exp(-u^2/2) * binomialModelPoly3 p n δ u:
  obtain ⟨hI0, hI1, hI3⟩ := integral_zero_to_low_pow_mul_exp_neg_sq_div_two M
  obtain ⟨hI2, hI4, hI6⟩ := integral_zero_to_pow_mul_exp_neg_sq_div_two_even M
  obtain ⟨hI5, hI7, hI9⟩ := integral_zero_to_pow_mul_exp_neg_sq_div_two_odd M
  have hint_m :
      (1 / Real.sqrt (2 * Real.pi)) *
          (∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u) =
        (1 / 2 + binomialLaplaceJ1 p δ / Real.sqrt (n : ℝ) -
          binomialPrefactorLP2 p δ / (2 * (n : ℝ)) +
          binomialLaplaceJ3 p δ / ((n : ℝ) * Real.sqrt (n : ℝ))) -
        (1 - binomialPrefactorLP2 p δ / (n : ℝ)) * (1 - gaussianCDF M) -
        (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-M ^ 2 / 2) *
          (c1 + c2 * M + c3 * (M ^ 2 + 2) + c4 * (M ^ 3 + 3 * M) +
            c5 * (M ^ 4 + 4 * M ^ 2 + 8) + c6 * (M ^ 5 + 5 * M ^ 3 + 15 * M) +
            c7 * (M ^ 6 + 6 * M ^ 4 + 24 * M ^ 2 + 48) +
            c9 * (M ^ 8 + 8 * M ^ 6 + 48 * M ^ 4 + 192 * M ^ 2 + 384)) := by
    have hfun : (fun u : ℝ => Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u) =
        fun u : ℝ => Real.exp (-u ^ 2 / 2) +
          (c1 * (u * Real.exp (-u ^ 2 / 2)) +
            (c2 * (u ^ 2 * Real.exp (-u ^ 2 / 2)) +
              (c3 * (u ^ 3 * Real.exp (-u ^ 2 / 2)) +
                (c4 * (u ^ 4 * Real.exp (-u ^ 2 / 2)) +
                  (c5 * (u ^ 5 * Real.exp (-u ^ 2 / 2)) +
                    (c6 * (u ^ 6 * Real.exp (-u ^ 2 / 2)) +
                      (c7 * (u ^ 7 * Real.exp (-u ^ 2 / 2)) +
                        c9 * (u ^ 9 * Real.exp (-u ^ 2 / 2))))))))) := by
      funext u; rw [hpoly_eq u]; ring
    have hi0 : IntervalIntegrable (fun u : ℝ => Real.exp (-u ^ 2 / 2)) volume 0 M :=
      Continuous.intervalIntegrable (by fun_prop) 0 M
    have hi1 : IntervalIntegrable (fun u : ℝ => u * Real.exp (-u ^ 2 / 2)) volume 0 M :=
      Continuous.intervalIntegrable (by fun_prop) 0 M
    have hi (k : ℕ) : IntervalIntegrable (fun u : ℝ => u ^ k * Real.exp (-u ^ 2 / 2)) volume 0 M :=
      Continuous.intervalIntegrable (by fun_prop) 0 M
    rw [hfun,
      intervalIntegral.integral_add hi0 ((hi1.const_mul c1).add (( (hi 2).const_mul c2).add
        (((hi 3).const_mul c3).add (((hi 4).const_mul c4).add (((hi 5).const_mul c5).add
          (((hi 6).const_mul c6).add (((hi 7).const_mul c7).add ((hi 9).const_mul c9)))))))),
      intervalIntegral.integral_add (hi1.const_mul c1) (((hi 2).const_mul c2).add
        (((hi 3).const_mul c3).add (((hi 4).const_mul c4).add (((hi 5).const_mul c5).add
          (((hi 6).const_mul c6).add (((hi 7).const_mul c7).add ((hi 9).const_mul c9))))))),
      intervalIntegral.integral_add ((hi 2).const_mul c2)
        (((hi 3).const_mul c3).add (((hi 4).const_mul c4).add (((hi 5).const_mul c5).add
          (((hi 6).const_mul c6).add (((hi 7).const_mul c7).add ((hi 9).const_mul c9)))))),
      intervalIntegral.integral_add ((hi 3).const_mul c3)
        (((hi 4).const_mul c4).add (((hi 5).const_mul c5).add
          (((hi 6).const_mul c6).add (((hi 7).const_mul c7).add ((hi 9).const_mul c9))))),
      intervalIntegral.integral_add ((hi 4).const_mul c4)
        (((hi 5).const_mul c5).add (((hi 6).const_mul c6).add (((hi 7).const_mul c7).add ((hi 9).const_mul c9)))),
      intervalIntegral.integral_add ((hi 5).const_mul c5)
        (((hi 6).const_mul c6).add (((hi 7).const_mul c7).add ((hi 9).const_mul c9))),
      intervalIntegral.integral_add ((hi 6).const_mul c6) (((hi 7).const_mul c7).add ((hi 9).const_mul c9)),
      intervalIntegral.integral_add ((hi 7).const_mul c7) ((hi 9).const_mul c9)]
    simp only [intervalIntegral.integral_const_mul]
    rw [hI1, hI2, hI3, hI4, hI5, hI6, hI7, hI9]
    set I0 := ∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2 / 2)
    have hI0_eq : (1 / Real.sqrt (2 * Real.pi)) * I0 = 1 / 2 - (1 - gaussianCDF M) := by linarith only [hI0]
    linear_combination
      (1 + c2 + 3 * c4 + 15 * c6) * hI0_eq +
        (1 / 2 - (1 - gaussianCDF M)) * heven_id + hodd_id
  -- Bound the M-boundary and Mills terms by (1 / 100) / n^2:
  set PM : ℝ := M ^ 8 + 8 * M ^ 6 + 48 * M ^ 4 + 192 * M ^ 2 + 384
  have hPM_384 : (384 : ℝ) ≤ PM := by
    dsimp [PM]
    linarith only [pow_nonneg hM_pos.le 8, pow_nonneg hM_pos.le 6, pow_nonneg hM_pos.le 4, sq_nonneg M]
  have hPM_pos : 0 < PM := by linarith only [hPM_384]
  have h1_sub_Phi : |1 - gaussianCDF M| ≤ PM * Real.exp (-M ^ 2 / 2) := by
    have hnn : 0 ≤ 1 - gaussianCDF M := sub_nonneg.mpr measureReal_le_one
    rw [abs_of_nonneg hnn]
    have hm := one_sub_gaussianCDF_le_mills hM_pos
    rw [gaussianPDFReal_std_eq, gaussianPDFReal_zero_eq] at hm
    refine hm.trans ?_
    calc (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-M ^ 2 / 2) / M
        ≤ (2 / 5 : ℝ) * Real.exp (-M ^ 2 / 2) / 1 :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hphi0_lt.le (Real.exp_pos _).le)
            zero_lt_one (by linarith only [hM_ge])
      _ ≤ PM * Real.exp (-M ^ 2 / 2) := by
          rw [div_one]
          exact mul_le_mul_of_nonneg_right (by linarith only [hPM_384]) (Real.exp_pos _).le
  have hM_polys :
      1 ≤ PM ∧ M ≤ PM ∧ M ^ 2 + 2 ≤ PM ∧ M ^ 3 + 3 * M ≤ PM ∧
        M ^ 4 + 4 * M ^ 2 + 8 ≤ PM ∧ M ^ 5 + 5 * M ^ 3 + 15 * M ≤ PM ∧
        M ^ 6 + 6 * M ^ 4 + 24 * M ^ 2 + 48 ≤ PM := by
    have hM1 : 1 ≤ M := by linarith only [hM_ge]
    have hM34 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM1 (by norm_num)
    have hM56 : M ^ 5 ≤ M ^ 6 := pow_le_pow_right₀ hM1 (by norm_num)
    have hM12 : M ≤ M ^ 2 := by nlinarith only [hM1]
    have h2 : 0 ≤ M ^ 2 := sq_nonneg M
    have h4 : 0 ≤ M ^ 4 := pow_nonneg hM_pos.le 4
    have h6 : 0 ≤ M ^ 6 := pow_nonneg hM_pos.le 6
    have h8 : 0 ≤ M ^ 8 := pow_nonneg hM_pos.le 8
    dsimp [PM]
    exact ⟨by linarith only [h8, h6, h4, h2],
      by linarith only [h8, h6, h4, h2, hM12],
      by linarith only [h8, h6, h4, h2],
      by linarith only [h8, h6, h4, h2, hM34, hM12],
      by linarith only [h8, h6, h4, h2],
      by linarith only [h8, h6, h4, h2, hM56, hM34, hM12],
      by linarith only [h8, h6, h4, h2]⟩
  clear_value PM
  have hbd_sum :
      |c1 + c2 * M + c3 * (M ^ 2 + 2) + c4 * (M ^ 3 + 3 * M) +
          c5 * (M ^ 4 + 4 * M ^ 2 + 8) + c6 * (M ^ 5 + 5 * M ^ 3 + 15 * M) +
          c7 * (M ^ 6 + 6 * M ^ 4 + 24 * M ^ 2 + 48) + c9 * PM| ≤ 8 * PM := by
    obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6⟩ := hM_polys
    have hmul_pm : ∀ c x : ℝ, |c| ≤ 1 → 0 ≤ x → x ≤ PM → |c * x| ≤ PM := by
      intro c x hc hx0 hx
      rw [abs_mul, abs_of_nonneg hx0]
      exact (mul_le_mul hc hx hx0 zero_le_one).trans (one_mul PM).le
    have m1 : |c1| ≤ PM := hc1_le.trans hp0
    have m2 : |c2 * M| ≤ PM := hmul_pm c2 M hc2_le hM_pos.le hp1
    have m3 : |c3 * (M ^ 2 + 2)| ≤ PM := hmul_pm c3 _ hc3_le (by positivity) hp2
    have m4 : |c4 * (M ^ 3 + 3 * M)| ≤ PM := hmul_pm c4 _ hc4_le (by positivity) hp3
    have m5 : |c5 * (M ^ 4 + 4 * M ^ 2 + 8)| ≤ PM := hmul_pm c5 _ hc5_le (by positivity) hp4
    have m6 : |c6 * (M ^ 5 + 5 * M ^ 3 + 15 * M)| ≤ PM := hmul_pm c6 _ hc6_le (by positivity) hp5
    have m7 : |c7 * (M ^ 6 + 6 * M ^ 4 + 24 * M ^ 2 + 48)| ≤ PM :=
      hmul_pm c7 _ hc7_le (by positivity) hp6
    have m9 : |c9 * PM| ≤ PM := hmul_pm c9 PM hc9_le hPM_pos.le le_rfl
    have htri8 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 : ℝ,
        |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8| ≤
          |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| := by
      intro x1 x2 x3 x4 x5 x6 x7 x8
      have t1 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8
      have t2 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7
      have t3 := abs_add_le (x1 + x2 + x3 + x4 + x5) x6
      have t4 := abs_add_le (x1 + x2 + x3 + x4) x5
      have t5 := abs_add_le (x1 + x2 + x3) x4
      have t6 := abs_add_le (x1 + x2) x3
      have t7 := abs_add_le x1 x2
      linarith only [t1, t2, t3, t4, t5, t6, t7]
    exact (htri8 _ _ _ _ _ _ _ _).trans
      ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add m1 m2) m3) m4) m5) m6) m7) m9).trans_eq
        (by ring))
  have h1_LP2 : |1 - binomialPrefactorLP2 p δ / (n : ℝ)| ≤ 2 := by
    have hb : |binomialPrefactorLP2 p δ / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hnR_pos, div_le_one hnR_pos]
      linarith only [hLP, hnR]
    calc |1 - binomialPrefactorLP2 p δ / (n : ℝ)|
        ≤ |1| + |-(binomialPrefactorLP2 p δ / (n : ℝ))| := abs_add_le 1 _
      _ = 1 + |binomialPrefactorLP2 p δ / (n : ℝ)| := by rw [abs_one, abs_neg]
      _ ≤ 2 := by linarith only [hb]
  set J_main := 1 / 2 + binomialLaplaceJ1 p δ / Real.sqrt (n : ℝ) -
    binomialPrefactorLP2 p δ / (2 * (n : ℝ)) +
    binomialLaplaceJ3 p δ / ((n : ℝ) * Real.sqrt (n : ℝ))
  have hmod_err :
      |(1 / Real.sqrt (2 * Real.pi)) *
          (∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u) - J_main| ≤
        (1 / 100 : ℝ) / (n : ℝ) ^ 2 := by
    rw [hint_m]
    set B1 := (1 - binomialPrefactorLP2 p δ / (n : ℝ)) * (1 - gaussianCDF M)
    set B2 := (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-M ^ 2 / 2) *
      (c1 + c2 * M + c3 * (M ^ 2 + 2) + c4 * (M ^ 3 + 3 * M) +
        c5 * (M ^ 4 + 4 * M ^ 2 + 8) + c6 * (M ^ 5 + 5 * M ^ 3 + 15 * M) +
        c7 * (M ^ 6 + 6 * M ^ 4 + 24 * M ^ 2 + 48) + c9 * PM)
    have hrew : J_main - B1 - B2 - J_main = -(B1 + B2) := by ring
    rw [hrew, abs_neg]
    have hB1 : |B1| ≤ 2 * (PM * Real.exp (-M ^ 2 / 2)) := by
      dsimp [B1]; rw [abs_mul]; exact mul_le_mul h1_LP2 h1_sub_Phi (abs_nonneg _) (by norm_num)
    have hB2 : |B2| ≤ (16 / 5 : ℝ) * (PM * Real.exp (-M ^ 2 / 2)) := by
      dsimp [B2]; rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
      calc (1 / Real.sqrt (2 * Real.pi)) * Real.exp (-M ^ 2 / 2) * _
          ≤ (2 / 5 : ℝ) * Real.exp (-M ^ 2 / 2) * (8 * PM) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hphi0_lt.le (Real.exp_pos _).le)
              hbd_sum (abs_nonneg _) (by positivity)
        _ = (16 / 5 : ℝ) * (PM * Real.exp (-M ^ 2 / 2)) := by ring
    calc |B1 + B2|
        ≤ |B1| + |B2| := abs_add_le B1 B2
      _ ≤ 2 * (PM * Real.exp (-M ^ 2 / 2)) + (16 / 5 : ℝ) * (PM * Real.exp (-M ^ 2 / 2)) :=
          add_le_add hB1 hB2
      _ = (26 / 5 : ℝ) * (PM * Real.exp (-M ^ 2 / 2)) := by ring
      _ ≤ (26 / 5 : ℝ) * ((1 / 1000 : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hexp_M (by norm_num)
      _ = (13 / 2500 : ℝ) / (n : ℝ) ^ 2 := by ring
      _ ≤ (1 / 100 : ℝ) / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (by norm_num) (by positivity)
  -- Split binomialLaplaceIntegral into [0, M] + [M, U_n]:
  have hsplit_J :
      binomialLaplaceIntegral p n j - J_main =
        (1 / Real.sqrt (2 * Real.pi)) *
            (∫ u in (0 : ℝ)..M,
              (binomialLaplaceIntegrand p n j u -
                Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u)) +
          (((1 / Real.sqrt (2 * Real.pi)) *
              (∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u) - J_main) +
            (1 / Real.sqrt (2 * Real.pi)) *
              (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u)) := by
    unfold binomialLaplaceIntegral
    have hf1 : IntervalIntegrable (binomialLaplaceIntegrand p n j) volume 0 M := by
      unfold binomialLaplaceIntegrand; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hf2 : IntervalIntegrable (binomialLaplaceIntegrand p n j) volume M (binomialLaplaceUpper p n) := by
      unfold binomialLaplaceIntegrand; exact Continuous.intervalIntegrable (by fun_prop) _ _
    have hm1 : IntervalIntegrable (fun u : ℝ => Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u)
        volume 0 M := by unfold binomialModelPoly3; exact Continuous.intervalIntegrable (by fun_prop) _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hf1 hf2,
      intervalIntegral.integral_sub hf1 hm1]
    ring
  set T1 := (1 / Real.sqrt (2 * Real.pi)) *
    ∫ u in (0 : ℝ)..M, (binomialLaplaceIntegrand p n j u - Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u)
  set T2 := (1 / Real.sqrt (2 * Real.pi)) *
    (∫ u in (0 : ℝ)..M, Real.exp (-u ^ 2 / 2) * binomialModelPoly3 p n δ u) - J_main
  set T3 := (1 / Real.sqrt (2 * Real.pi)) *
    ∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u
  have hT3 : |T3| ≤ (1 / 25 : ℝ) / (n : ℝ) ^ 2 := by
    dsimp [T3]
    have hc : 0 < 1 / Real.sqrt (2 * Real.pi) := by positivity
    rw [abs_mul, abs_of_pos hc, abs_of_nonneg htail_nn]
    calc (1 / Real.sqrt (2 * Real.pi)) * _ ≤ (2 / 5 : ℝ) * ((1 / 10 : ℝ) / (n : ℝ) ^ 2) :=
          mul_le_mul hphi0_lt.le htail_le htail_nn (by norm_num)
      _ = (1 / 25 : ℝ) / (n : ℝ) ^ 2 := by ring
  constructor
  · change |binomialLaplaceIntegral p n j - J_main - T1| ≤ _
    rw [hsplit_J, show T1 + (T2 + T3) - T1 = T2 + T3 by ring]
    exact ((abs_add_le _ _).trans (add_le_add hmod_err hT3)).trans_eq (by ring)
  have hden_2pi_σ : 0 < 1 / (Real.sqrt (2 * Real.pi) * σ) := by positivity
  have hJ1_abs : |binomialLaplaceJ1 p δ| ≤ 13/5 := by
    unfold binomialLaplaceJ1
    change |((2 - p) / 3 + δ) / (Real.sqrt (2 * Real.pi) * σ)| ≤ 13/5
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos hden_2pi_σ]
    have hnum_1 : |(2 - p) / 3 + δ| ≤ 13/5 :=
      abs_le.mpr ⟨by linarith only [hp_15_45.2, hδ_b.1], by linarith only [hp_15_45.1, hδ_b.2]⟩
    exact (mul_le_mul hnum_1 hinv_2pi_σ hden_2pi_σ.le (by norm_num)).trans (by norm_num)
  have hJ3_abs : |binomialLaplaceJ3 p δ| ≤ 100 := by
    unfold binomialLaplaceJ3
    change |(-binomialSecondOrderDeficit p δ / (p * (1 - p)) -
        binomialPrefactorLP2 p δ * ((2 - p) / 3 + δ) - δ ^ 3 / (6 * p * (1 - p))) /
        (Real.sqrt (2 * Real.pi) * σ)| ≤ 100
    rw [div_eq_mul_one_div, abs_mul, abs_of_pos hden_2pi_σ]
    have hdef_le : |binomialSecondOrderDeficit p δ| ≤ 3 := by
      unfold binomialSecondOrderDeficit
      have hd2 : δ ^ 2 ≤ 4 := by nlinarith only [hδ_b.1, hδ_b.2]
      have hp2 : p ^ 2 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2]
      have hp3 : p ^ 3 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2, sq_nonneg p]
      have hlin_d : -8 ≤ (5 - 7 * p + p ^ 2) * δ ∧ (5 - 7 * p + p ^ 2) * δ ≤ 8 :=
        ⟨by nlinarith only [hp_15_45.1, hp_15_45.2, hp2, hδ_b.1, hδ_b.2],
         by nlinarith only [hp_15_45.1, hp_15_45.2, hp2, hδ_b.1, hδ_b.2]⟩
      exact abs_le.mpr ⟨by nlinarith only [hp_15_45.1, hp_15_45.2, sq_nonneg δ, hd2, hp2, hp3, hlin_d.1],
        by nlinarith only [hp_15_45.1, hp_15_45.2, sq_nonneg δ, hd2, hp2, hp3, hlin_d.2]⟩
    have hv_pos : 0 < p * (1 - p) := mul_pos hp_pos hq_pos
    have ht1 : |-binomialSecondOrderDeficit p δ / (p * (1 - p))| ≤ 19 := by
      rw [abs_div, abs_neg, abs_of_pos hv_pos, div_le_iff₀ hv_pos]
      linarith only [hdef_le, hv_ge]
    have ht2 : |binomialPrefactorLP2 p δ * ((2 - p) / 3 + δ)| ≤ 60 := by
      rw [abs_mul]
      have h2p_3 : |(2 - p) / 3 + δ| ≤ 3 :=
        abs_le.mpr ⟨by linarith only [hp_15_45.2, hδ_b.1], by linarith only [hp_15_45.1, hδ_b.2]⟩
      exact (mul_le_mul hLP h2p_3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h6v_pos : 0 < 6 * p * (1 - p) := by positivity
    have ht3 : |δ ^ 3 / (6 * p * (1 - p))| ≤ 9 := by
      rw [abs_div, abs_pow, abs_of_pos h6v_pos, div_le_iff₀ h6v_pos]
      have hd3 : |δ| ^ 3 ≤ 8 := (pow_le_pow_left₀ (abs_nonneg _) hδ_2 3).trans (by norm_num)
      linarith only [hd3, hv_ge]
    have hsum_le : |-binomialSecondOrderDeficit p δ / (p * (1 - p)) -
        binomialPrefactorLP2 p δ * ((2 - p) / 3 + δ) - δ ^ 3 / (6 * p * (1 - p))| ≤ 88 := by
      have b1 := abs_le.mp ht1; have b2 := abs_le.mp ht2; have b3 := abs_le.mp ht3
      exact abs_le.mpr ⟨by linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2],
        by linarith only [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]⟩
    exact (mul_le_mul hsum_le hinv_2pi_σ hden_2pi_σ.le (by norm_num)).trans (by norm_num)
  have main_bound (A D T J : ℝ) (jCap : |binomialLaplaceJ1 p δ| ≤ J) (a : A ≤ Real.sqrt (n:ℝ)) (apos : 0 < A)
      (d : |binomialPrefactorLP2 p δ| ≤ D*(2*(n:ℝ)))
      (z : 100 ≤ T*((n:ℝ)*Real.sqrt (n:ℝ))) (price : 1/2+J/A+D+T ≤ 598/1000) :
      |J_main| ≤ 598/1000 := by
    dsimp only [J_main]
    have h₁ := div_le_div₀ ((abs_nonneg _).trans jCap) jCap apos a
    have h₂ := (div_le_iff₀ (by positivity : (0:ℝ)<2*n)).2 d
    have h₃ := (div_le_iff₀ (by positivity : (0:ℝ)<n*Real.sqrt (n:ℝ))).2 (hJ3_abs.trans z)
    rw [←abs_of_pos hn_sqrt_pos,←abs_div] at h₁
    rw [←abs_of_pos (by positivity : (0:ℝ)<2*n),←abs_div] at h₂
    rw [←abs_of_pos (by positivity : (0:ℝ)<n*Real.sqrt (n:ℝ)),←abs_div] at h₃
    have b₁ := abs_le.mp h₁; have b₂ := abs_le.mp h₂; have b₃ := abs_le.mp h₃
    exact abs_le.mpr ⟨by linarith only [b₁.1,b₂.2,b₃.1,price],by linarith only [b₁.2,b₂.1,b₃.2,price]⟩
  rcases hscale with large|small
  · have N : (1000:ℝ) ≤ n := by exact_mod_cast large
    have root : (31:ℝ) ≤ Real.sqrt (n:ℝ) := Real.le_sqrt_of_sq_le (by linarith only [N])
    exact main_bound 31 (1/100) (1/310) (13/5) hJ1_abs root (by norm_num)
      (by linarith only [N,hLP]) (by nlinarith only [N,root]) (by norm_num)
  · obtain ⟨lp,d⟩ := small
    have d' : |δ| ≤ 1 := d
    have jCap : |binomialLaplaceJ1 p δ| ≤ 8/5 := by
      unfold binomialLaplaceJ1
      change |((2-p)/3+δ)/(Real.sqrt (2*Real.pi)*σ)| ≤ 8/5
      rw [div_eq_mul_one_div,abs_mul,abs_of_pos hden_2pi_σ]
      have a : |(2-p)/3+δ| ≤ 8/5 := abs_le.mpr
        ⟨by linarith only [hp_15_45.2,(abs_le.mp d').1],by linarith only [hp_15_45.1,(abs_le.mp d').2]⟩
      simpa only [mul_one] using mul_le_mul a hinv_2pi_σ hden_2pi_σ.le (by norm_num)
    exact main_bound 20 (1/842) (1/84) (8/5) jCap hsqrt_ge (by norm_num)
      (by change |binomialPrefactorLP2 p δ| ≤ 1 at lp; linarith only [lp,hnR])
      (by nlinarith only [hsqrt_ge,hnR]) (by norm_num)

set_option maxHeartbeats 600000 in
private theorem abs_binomialLaplaceIntegral_sub_thirdOrder_le
    (B : SecondOrderBoxCert) (hB : B.Valid) {p : ℝ} (hp : p ∈ Icc B.p_lo B.p_hi)
    {n j : ℕ} (hn : 85000 ≤ n) (hδ_mem : (j : ℝ) - (n : ℝ) * p ∈ Icc B.d_lo B.d_hi) :
    let δ := (j : ℝ) - (n : ℝ) * p
    let J_main := 1 / 2 + binomialLaplaceJ1 p δ / Real.sqrt (n : ℝ) -
      binomialPrefactorLP2 p δ / (2 * (n : ℝ)) +
      binomialLaplaceJ3 p δ / ((n : ℝ) * Real.sqrt (n : ℝ))
    |binomialLaplaceIntegral p n j - J_main| ≤
        ((1 / Real.sqrt (2 * Real.pi)) * B.coreErr + 1 / 20) / (n : ℝ) ^ 2 ∧
      (∀ C : ℝ, binomialCoreDifference p n j ≤ C / (n : ℝ) ^ 2 →
        binomialLaplaceIntegral p n j - J_main ≤ ((1 / Real.sqrt (2 * Real.pi)) * C + 1 / 20) / (n : ℝ) ^ 2) ∧
      |binomialLaplaceIntegral p n j| ≤ 3 / 5 := by
  dsimp only
  let M := 5 * fourthSqrt n ^ 2
  let φ := 1 / Real.sqrt (2 * Real.pi)
  let E := binomialLaplaceIntegral p n j - binomialLaplaceMain p n j
  have hcore := abs_binomialLaplaceIntegrand_sub_modelPoly3_integral_le B hB hp hn hδ_mem
  have hφ : 0 < φ := by dsimp [φ]; positivity
  have hφ₁ : φ ≤ 1 := by
    dsimp [φ]; rw [← gaussianPDFReal_zero_eq]; exact lt_phi0RatHi.le.trans (by norm_num [phi0RatHi])
  obtain ⟨pl, _,pu, _, _, _, _,d, _,l,c, _,ds,ps⟩ := hB
  have hδ := (ds _ hδ_mem).1.trans d
  have hLp := (ps _ hp _ hδ_mem).2.trans l
  have pbox : p ∈ Icc (1/5:ℝ) (4/5) := ⟨pl.trans hp.1,hp.2.trans pu⟩
  obtain ⟨_,_,tail₀,tail⟩ := binomialLaplaceIntegrand_core_and_tail_upper pbox hn hδ
  obtain ⟨_,_,s,_,_,_,g⟩ := scale_bounds_from_85000 hn
  obtain ⟨e,jmain⟩ := binomialLaplace_model_transfer (by omega : 421 ≤ n) pbox hδ hLp (Or.inl (by omega))
    (show 9 ≤ M by dsimp [M];linarith only [s]) g tail₀ tail
  change |E - φ*binomialCoreDifference p n j| ≤ _ at e
  have exactCore : |φ*binomialCoreDifference p n j| ≤ φ * (B.coreErr / (n:ℝ)^2) := by
    rw [abs_mul, abs_of_pos hφ]
    exact mul_le_mul_of_nonneg_left hcore hφ.le
  have ab : |E| ≤ (φ * B.coreErr + 1/20) / (n:ℝ)^2 := by
    calc |E| = |(E - φ*binomialCoreDifference p n j) + φ*binomialCoreDifference p n j| := by ring_nf
         _ ≤ _ := ((abs_add_le _ _).trans (add_le_add e exactCore)).trans_eq (by ring)
  refine ⟨ab, ?_, ?_⟩
  · intro C upper
    have h := add_le_add (abs_le.mp e).2 (mul_le_mul_of_nonneg_left upper hφ.le)
    change E ≤ _
    calc E = (E - φ*binomialCoreDifference p n j) + φ*binomialCoreDifference p n j := by ring
         _ ≤ _ := h.trans_eq (by ring)
  · have hN : (85000:ℝ) ≤ n := by exact_mod_cast hn
    have pos : (0:ℝ) < n := by linarith only [hN]
    have cs : φ*B.coreErr ≤ 20000 :=
      (mul_le_mul_of_nonneg_left c hφ.le).trans (by linarith only [hφ₁])
    have small : (φ * B.coreErr + 1/20) / (n:ℝ)^2 ≤ 1/1000 := by
      rw [div_le_iff₀ (sq_pos_of_pos pos)]
      nlinarith only [hN,cs]
    calc |binomialLaplaceIntegral p n j| = |E + binomialLaplaceMain p n j| := by dsimp [E];rw [sub_add_cancel]
         _ ≤ _ := ((abs_add_le _ _).trans (add_le_add (ab.trans small) jmain)).trans (by norm_num)

/-- Algebraic cancellation between the beta integral, its prefactor and the normal
CDF. The five remainders can be priced separately for either a symmetric or a
one-sided estimate. -/
private theorem binomial_score_error_identity {p : ℝ} (hp_ioo : p ∈ Ioo (0:ℝ) 1)
    {n j : ℕ} (hj_lt_n : j < n) :
    let δ := (j:ℝ)-(n:ℝ)*p
    let LP2 := binomialPrefactorLP2 p δ
    let J := binomialLaplaceIntegral p n j
    let x := bernoulliSumAtom p n j
    let rΦ := gaussianCDF x - (1/2 + (1 / Real.sqrt (2*Real.pi))*(x-x^3/6))
    Mixture.positiveCdfScore (standardizedBernoulli p hp_ioo) n x -
      (binomialFirstOrderCoeff p - binomialSecondOrderDeficit p δ /
        (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) / (n:ℝ)) =
      (Real.sqrt (n:ℝ)*((binomialBetaPrefactor p n j - (1+LP2/(n:ℝ)))*J) +
       Real.sqrt (n:ℝ)*((1+LP2/(n:ℝ))*(J-binomialLaplaceMain p n j)) -
       Real.sqrt (n:ℝ)*(LP2^2/(2*(n:ℝ)^2)) + LP2*binomialLaplaceJ3 p δ/(n:ℝ)^2 -
       Real.sqrt (n:ℝ)*rΦ)/rhoB p := by
  dsimp only
  let δ := (j:ℝ)-(n:ℝ)*p
  let σ := Real.sqrt (p*(1-p))
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0:ℝ)<n := Nat.cast_pos.mpr hn_pos
  have hn_sqrt_pos := Real.sqrt_pos.mpr hnR_pos
  have hp_pos := hp_ioo.1
  have hq_pos : 0 < 1-p := sub_pos.mpr hp_ioo.2
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp_pos hq_pos)
  have hσ_sq : σ^2 = _ := Real.sq_sqrt (mul_pos hp_pos hq_pos).le
  have h2pi_pos : 0 < Real.sqrt (2*Real.pi) := by positivity
  -- Express positiveCdfScore via prefactor * Laplace - gaussianCDF:
  have hscore_eq :
      Mixture.positiveCdfScore (standardizedBernoulli p hp_ioo) n (bernoulliSumAtom p n j) =
        Real.sqrt (n : ℝ) *
          (binomialBetaPrefactor p n j * binomialLaplaceIntegral p n j -
            gaussianCDF (bernoulliSumAtom p n j)) / rhoB p := by
    unfold Mixture.positiveCdfScore
    rw [closedCDF_standardizedBernoulli_sum p hp_ioo n hn_pos j hj_lt_n.le,
      sum_bernoulliSumMass_eq_prefactor_mul_laplace hp_ioo hj_lt_n,
      thirdAbsoluteMoment_standardizedBernoulli p hp_ioo]
    ring
  have htarget_eq :
      binomialFirstOrderCoeff p -
          binomialSecondOrderDeficit p δ /
            (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ) =
        ((2 - p) / (3 * Real.sqrt (2 * Real.pi) * σ) -
          binomialSecondOrderDeficit p δ /
            (Real.sqrt (2 * Real.pi) * σ * p * (1 - p)) / (n : ℝ)) / rhoB p := by
    rw [rhoB_eq_sq_add_sq_div_sqrt]
    unfold binomialFirstOrderCoeff
    change _ = (_ - _) / ((p ^ 2 + (1 - p) ^ 2) / σ)
    have hp2q2_pos : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith only [sq_nonneg (p - 1 / 2)]
    field_simp [h2pi_pos.ne', hσ_pos.ne', hp_pos.ne', hq_pos.ne', hp2q2_pos.ne', hnR_pos.ne']
  rw [hscore_eq, htarget_eq, ← sub_div]
  -- Algebraic decomposition of √n * (A_n * J_n - Φ(x_n)) - main_unnorm:
  set A_n := binomialBetaPrefactor p n j
  set J_n := binomialLaplaceIntegral p n j
  set LP2 := binomialPrefactorLP2 p δ
  set J1 := binomialLaplaceJ1 p δ
  set J3 := binomialLaplaceJ3 p δ
  set J_main := 1 / 2 + J1 / Real.sqrt (n : ℝ) - LP2 / (2 * (n : ℝ)) +
    J3 / ((n : ℝ) * Real.sqrt (n : ℝ))
  set x_n := bernoulliSumAtom p n j
  have hx_eq : x_n = δ / (Real.sqrt (n : ℝ) * σ) := by
    dsimp [x_n, δ, σ]; unfold bernoulliSumAtom
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  set r_Phi := gaussianCDF x_n - (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (x_n - x_n ^ 3 / 6))
  set r_A := A_n - (1 + LP2 / (n : ℝ))
  set r_J := J_n - J_main
  have hmain_cancel :
      Real.sqrt (n : ℝ) * (A_n * J_n - gaussianCDF x_n) -
          ((2 - p) / (3 * Real.sqrt (2 * Real.pi) * σ) -
            binomialSecondOrderDeficit p δ /
              (Real.sqrt (2 * Real.pi) * σ * p * (1 - p)) / (n : ℝ)) =
        Real.sqrt (n : ℝ) * (r_A * J_n) +
          Real.sqrt (n : ℝ) * ((1 + LP2 / (n : ℝ)) * r_J) -
          Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2)) +
          (LP2 * J3) / (n : ℝ) ^ 2 -
          Real.sqrt (n : ℝ) * r_Phi := by
    have hA_sub : A_n = (1 + LP2 / (n : ℝ)) + r_A := by dsimp [r_A]; ring
    have hJ_sub : J_n = J_main + r_J := by dsimp [r_J]; ring
    have hPhi_sub : gaussianCDF x_n = 1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (x_n - x_n ^ 3 / 6) + r_Phi := by
      dsimp [r_Phi]; ring
    rw [hA_sub, hJ_sub, hPhi_sub]
    dsimp [J_main]
    suffices hcore_alg :
        Real.sqrt (n : ℝ) * ((1 + LP2 / (n : ℝ)) *
            (1 / 2 + J1 / Real.sqrt (n : ℝ) - LP2 / (2 * (n : ℝ)) +
              J3 / ((n : ℝ) * Real.sqrt (n : ℝ))) -
            (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (x_n - x_n ^ 3 / 6))) -
          ((2 - p) / (3 * Real.sqrt (2 * Real.pi) * σ) -
            binomialSecondOrderDeficit p δ /
              (Real.sqrt (2 * Real.pi) * σ * p * (1 - p)) / (n : ℝ)) =
          -Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2)) + (LP2 * J3) / (n : ℝ) ^ 2 by
      linarith only [hcore_alg, show
        Real.sqrt (n : ℝ) * (((1 + LP2 / (n : ℝ)) + r_A) *
            ((1 / 2 + J1 / Real.sqrt (n : ℝ) - LP2 / (2 * (n : ℝ)) +
              J3 / ((n : ℝ) * Real.sqrt (n : ℝ))) + r_J) -
            (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (x_n - x_n ^ 3 / 6) + r_Phi)) =
          Real.sqrt (n : ℝ) * ((1 + LP2 / (n : ℝ)) *
            (1 / 2 + J1 / Real.sqrt (n : ℝ) - LP2 / (2 * (n : ℝ)) +
              J3 / ((n : ℝ) * Real.sqrt (n : ℝ))) -
            (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (x_n - x_n ^ 3 / 6))) +
          Real.sqrt (n : ℝ) * (r_A * J_n) +
          Real.sqrt (n : ℝ) * ((1 + LP2 / (n : ℝ)) * r_J) -
          Real.sqrt (n : ℝ) * r_Phi by rw [hJ_sub]; ring]
    rw [hx_eq]
    dsimp [J1, J3]
    unfold binomialLaplaceJ1 binomialLaplaceJ3
    change Real.sqrt (n : ℝ) * ((1 + LP2 / (n : ℝ)) *
        (1 / 2 + (((2 - p) / 3 + δ) / (Real.sqrt (2 * Real.pi) * σ)) / Real.sqrt (n : ℝ) -
          LP2 / (2 * (n : ℝ)) +
          ((-binomialSecondOrderDeficit p δ / (p * (1 - p)) - LP2 * ((2 - p) / 3 + δ) -
              δ ^ 3 / (6 * p * (1 - p))) / (Real.sqrt (2 * Real.pi) * σ)) /
            ((n : ℝ) * Real.sqrt (n : ℝ))) -
        (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) *
          (δ / (Real.sqrt (n : ℝ) * σ) - (δ / (Real.sqrt (n : ℝ) * σ)) ^ 3 / 6))) - _ = _
    have hσ3 : σ ^ 3 = σ * (p * (1 - p)) := by calc σ ^ 3 = σ * σ ^ 2 := by ring
      _ = _ := by rw [hσ_sq]
    have hn_sq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnR_pos.le
    have hn_cu : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [show Real.sqrt (n : ℝ) ^ 3 = Real.sqrt (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) by ring, hn_sq]
    simp_rw [div_pow, mul_pow, hσ3, hn_cu]
    field_simp [h2pi_pos.ne', hσ_pos.ne', hn_sqrt_pos.ne', hnR_pos.ne', hp_pos.ne', hq_pos.ne']
    ring
  exact congrArg (fun t : ℝ => t / rhoB p) hmain_cancel

/-- At a floor count both shifted factorial arguments are smaller than their
Laplace centers. Combine each logarithmic shift with Robbins' correction before
estimating it. The leading polynomial is a shifted third Bernoulli polynomial. -/
private theorem shifted_log_stirling_upper {W a : ℝ} (hW : 167 ≤ W) (side : 201 ≤ W ∨ -(1/2:ℝ) ≤ a)
    (ha : a ∈ Icc (-77/100 : ℝ) (-23/100)) :
    (-(W+a+1/2)*Real.log (1+a/W) + a + a*(a+1)/(2*W)) +
      (1/(12*W) - 1/(12*(W+a)+1/160)) ≤ (a*(a+1)*(2*a+1)/12 + 3/4000)/W^2 := by
  have pos : 0 < W := by linarith
  have hp : 0 < 12*(W+a)+1/160 := by linarith only [hW,ha.1]
  have hz : a/W ∈ Icc (-1/2:ℝ) (1/2) := by
    constructor
    · rw [le_div_iff₀ pos];linarith only [hW,ha.1]
    · rw [div_le_iff₀ pos];linarith only [hW,ha.2]
  have loglo := (log_one_add_cubic_bounds hz).1
  have loglb : a/W-(a/W)^2/2+(a/W)^3/3-(a/W)^4/2 ≤ Real.log (1+a/W) := by linarith only [loglo]
  have wpos : 0 ≤ W+a+1/2 := by linarith only [hW,ha.1]
  have mlog := neg_le_neg (mul_le_mul_of_nonneg_left loglb wpos)
  have aabs : |a| ≤ 77/100 := abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have aa : |a+1/2| ≤ 27/100 := abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have quart : a^4 ≤ 352/1000 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) aabs 4
    rw [←abs_pow,abs_of_nonneg (show 0≤a^4 by positivity)] at h
    linarith only [h]
  -- The cubic and quartic errors have the common factor (-a)^3.
  -- On the smaller factorial the shift has magnitude at most one half.
  have cx (r : ℝ) (h : -a ≤ r) :
      -(a+1/2)*a^3/3+a^4/2 ≤ r^3*(1+r)/6 := by
    have pos : 0 ≤ -a := by linarith only [ha.2]
    have bound := mul_le_mul (pow_le_pow_left₀ pos h 3) (add_le_add_right h 1)
      (by linarith only [pos]) (pow_nonneg (pos.trans h) 3)
    linarith only [bound]
  have dx : (a+1/2)*a^4/2 ≤ 1/20 := by
    have m := mul_le_mul (abs_le.mp aa).2 quart (show 0 ≤ a^4 by positivity) (by norm_num : (0:ℝ)≤27/100)
    linarith only [m]
  have geom :
      (-(W+a+1/2)*(a/W-(a/W)^2/2+(a/W)^3/3-(a/W)^4/2) + a + a*(a+1)/(2*W))*W^2 =
        a^2/4+a^3/6+(-(a+1/2)*a^3/3+a^4/2)/W+((a+1/2)*a^4/2)/W^2 := by
    field_simp [pos.ne']; ring
  have r₁ : (-(a+1/2)*a^3/3+a^4/2)/W ≤ 68/100000 := by
    rw [div_le_iff₀ pos]
    rcases side with large|small
    · linarith only [cx (77/100) (by linarith only [ha.1]),large]
    · linarith only [cx (1/2) (by linarith only [small]),hW]
  have r₂ : ((a+1/2)*a^4/2)/W^2 ≤ 2/1000000 := by rw [div_le_iff₀ (sq_pos_of_pos pos)];nlinarith only [dx,hW]
  have sdiff : (1/(12*W) - 1/(12*(W+a)+1/160))*W^2 ≤ (12*a+1/160)/144 := by
    have diff (e : ℝ) (h : 12*(W+a)+e ≠ 0) :
        (1/(12*W) - 1/(12*(W+a)+e))*W^2 = (12*a+e)*W/(12*(12*(W+a)+e)) := by
      field_simp [pos.ne',h]; ring
    rw [diff (1/160) hp.ne']
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [sq_nonneg (12*a+1/160)]
  rw [le_div_iff₀ (sq_pos_of_pos pos)]
  have hm := mul_le_mul_of_nonneg_right mlog (sq_nonneg W)
  linarith only [hm,geom,r₁,r₂,sdiff]

private theorem stationary_LP2_bounds {p d : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binomialPrefactorLP2 p d ∈ Icc (0:ℝ) (27/100) := by
  have v : 239/1000 ≤ p*(1-p) := by
    nlinarith only [hp.1, hp.2, mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  have V : p*(1-p) ≤ 1/4 := by nlinarith only [sq_nonneg (p-1/2)]
  have dsum : d*(d+1) ≤ -16/100 := by
    nlinarith only [hd.1,hd.2,mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]
  have dp : 0 < 12*p*(1-p) := by linarith only [v]
  unfold binomialPrefactorLP2
  constructor
  · apply div_nonneg _ dp.le
    linarith only [v,dsum]
  · rw [div_le_iff₀ dp]
    nlinarith only [v,V,sq_nonneg (d+1/2)]

private theorem stationary_binomial_prefactor_upper {p : ℝ} {n j : ℕ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) (hn : 421 ≤ n)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) :
    binomialBetaPrefactor p n j - (1 + binomialPrefactorLP2 p ((j:ℝ)-(n:ℝ)*p)/(n:ℝ)) ≤
      (9/200:ℝ)/(n:ℝ)^2 := by
  let δ := (j:ℝ)-(n:ℝ)*p
  let q := 1-p
  let m := n-1-j
  have N : (421:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith only [N]
  have pl : 0 < p := by linarith only [hp.1]
  have ql : 0 < q := by dsimp [q];linarith only [hp.2]
  have wp : 167 ≤ (n:ℝ)*p := by nlinarith only [N,hp.1]
  have wq : 201 ≤ (n:ℝ)*q := by
    dsimp [q]
    have mq := mul_le_mul_of_nonneg_left (show 56/100 ≤ 1-p by linarith only [hp.2]) np.le
    linarith only [mq,N]
  have jn : j+2 ≤ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    push_cast; dsimp [q] at wq; linarith only [wq,hd.2]
  have jp : 0 < j := Nat.cast_pos.mp (by linarith only [wp,hd.1] : (0:ℝ)<j)
  have mp : 0 < m := by dsimp [m]; omega
  have jm : (j:ℝ) = (n:ℝ)*p+δ := by dsimp [δ];ring
  have mm : (m:ℝ) = (n:ℝ)*q-(1+δ) := by
    dsimp [m,q,δ]
    rw [Nat.cast_sub (by omega : j ≤ n-1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have lp := stationary_LP2_bounds hp hd
  let L := binomialPrefactorLP2 p δ
  obtain ⟨split,first⟩ := log_binomialBetaPrefactor_split pl (by linarith only [hp.2]) jp jn
  have sl := stirlingLogRemainder_le (by omega : 0<n)
  have j160 : (160:ℝ) ≤ j := by linarith only [wp,hd.1]
  have m160 : (160:ℝ) ≤ m := by dsimp [δ] at mm; linarith only [wq,mm,hd.2]
  have sj := stirlingLogRemainder_ge_from_160 (n:=j) (by exact_mod_cast j160)
  have sm := stirlingLogRemainder_ge_from_160 (n:=m) (by exact_mod_cast m160)
  rw [jm] at sj
  rw [mm] at sm
  have P := shifted_log_stirling_upper wp (Or.inr (by linarith only [hd.1] : -(1/2:ℝ) ≤ δ)) (show δ ∈ Icc (-77/100:ℝ) (-23/100) from
    ⟨by linarith only [hd.1],by linarith only [hd.2]⟩)
  have Q := shifted_log_stirling_upper (by linarith only [wq]) (Or.inl wq) (show -(1+δ) ∈ Icc (-77/100:ℝ) (-23/100) from
    ⟨by change -77/100 ≤ -(1+((j:ℝ)-(n:ℝ)*p));linarith only [hd.2],
     by change -(1+((j:ℝ)-(n:ℝ)*p)) ≤ -23/100;linarith only [hd.1]⟩)
  -- The two shifted Bernoulli polynomials are opposites. The negative one has
  -- the smaller denominator because p < 1-p.
  let K := δ*(δ+1)*(2*δ+1)/12
  have Kneg : K ≤ 0 := by
    dsimp [K]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (show δ ≤ 0 by linarith only [hd.2])
        (show 0 ≤ δ+1 by linarith only [hd.1])) (by linarith only [hd.1])) (by norm_num)
  have flip : -(1+δ)*(-(1+δ)+1)*(2*(-(1+δ))+1)/12 = -K := by dsimp [K]; ring
  have sqorder : ((n:ℝ)*p)^2 ≤ ((n:ℝ)*q)^2 :=
    pow_le_pow_left₀ (mul_nonneg np.le pl.le)
      (mul_le_mul_of_nonneg_left (show p ≤ q by dsimp [q];linarith only [hp.2]) np.le) 2
  have cancel : K/((n:ℝ)*p)^2 ≤ K/((n:ℝ)*q)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonpos_left sqorder Kneg
  have scP : (3/4000:ℝ)/((n:ℝ)*p)^2 ≤ (48/10000:ℝ)/(n:ℝ)^2 := by
    rw [mul_pow,div_le_div_iff₀ (by positivity) (sq_pos_of_pos np)]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤398/1000) hp.1 2) (sq_nonneg (n:ℝ))]
  have scQ : (3/4000:ℝ)/((n:ℝ)*q)^2 ≤ (24/10000:ℝ)/(n:ℝ)^2 := by
    rw [mul_pow,div_le_div_iff₀ (by positivity) (sq_pos_of_pos np)]
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤56/100)
      (show 56/100 ≤ q by dsimp [q];linarith only [hp.2]) 2) (sq_nonneg (n:ℝ))]
  let z := L/(n:ℝ) + (72/10000:ℝ)/(n:ℝ)^2
  have logle : Real.log (binomialBetaPrefactor p n j) ≤ z := by
    change Real.log (binomialBetaPrefactor p n j) ≤ binomialPrefactorLP2 p δ/(n:ℝ) + _
    rw [split,first]
    rw [sub_eq_add_neg] at sm
    change 1/(12*((n:ℝ)*q + -(1+δ))+1/160) ≤ stirlingLogRemainder m at sm
    change _ ≤ (K+3/4000)/((n:ℝ)*p)^2 at P
    rw [flip,add_div] at Q
    rw [add_div] at P
    have S := add_le_add P Q
    have caps := add_le_add scP scQ
    rw [←add_div, show (48/10000:ℝ)+24/10000 = 72/10000 by norm_num] at caps
    have step := S.trans (by linear_combination cancel + caps :
      _ ≤ (72/10000:ℝ)/(n:ℝ)^2)
    dsimp only [m,q,δ] at sj sm step
    linear_combination sl + sj + sm + step
  have zpos : 0 ≤ z := by
    dsimp [z,L]
    exact add_nonneg (div_nonneg lp.1 np.le) (by positivity)
  have zcap : z ≤ (271/1000:ℝ)/(n:ℝ) := by
    dsimp [z]
    rw [div_add_div _ _ np.ne' (pow_ne_zero _ np.ne'), div_le_div_iff₀ (by positivity) np]
    nlinarith only [mul_le_mul_of_nonneg_right lp.2 (pow_nonneg np.le 3),
      mul_le_mul_of_nonneg_right N (sq_nonneg (n:ℝ))]
  have small : z ≤ 1/1000 := zcap.trans (by rw [div_le_iff₀ np]; linarith only [N])
  have exp := (abs_le.mp (abs_exp_sub_quad_le_cubic (show z ∈ Icc (-1/2:ℝ) (1/2) from
    ⟨by linarith only [zpos],by linarith only [small]⟩))).2
  rw [abs_of_nonneg zpos] at exp
  have cubic := mul_le_mul_of_nonneg_left small (sq_nonneg z)
  have exp₂ : Real.exp z - (1+z) ≤ (501/1000:ℝ)*z^2 := by nlinarith only [exp,cubic]
  have zp := pow_le_pow_left₀ zpos zcap 2
  rw [div_pow] at zp
  have ne : 0 < binomialBetaPrefactor p n j := by
    have ch : (0:ℝ) < (n-1).choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ n-1)
    have q₀ : 0 < 1-p := ql
    unfold binomialBetaPrefactor;positivity
  have eb := Real.exp_le_exp.mpr logle
  rw [Real.exp_log ne] at eb
  change _ - (1 + L/(n:ℝ)) ≤ _
  dsimp only [z] at exp₂
  have rest := mul_le_mul_of_nonneg_left zp (by norm_num : (0:ℝ) ≤ 501/1000)
  have c : (72/10000:ℝ)/(n:ℝ)^2 + (501/1000)*((271/1000:ℝ)^2/(n:ℝ)^2) ≤ (9/200:ℝ)/(n:ℝ)^2 := by
    rw [←mul_div_assoc,←add_div];exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  dsimp only [z] at eb rest
  linear_combination eb + exp₂ + rest + c

/-- In the stationary band the cubic integral coefficient is small enough that
its product with the prefactor only costs a term of order 1/n² in the score. -/
private theorem stationary_J3_le {p d : ℝ} (hp : p ∈ Icc (398/1000:ℝ) (440/1000))
    (hd : d ∈ Icc (-445/1000:ℝ) (-238/1000)) : binomialLaplaceJ3 p d ≤ 1 := by
  have v : 239/1000 ≤ p*(1-p) := by
    nlinarith only [hp.1,hp.2,mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  have vs : 0 < p*(1-p) := by linarith only [v]
  have den : 0 < Real.sqrt (2*Real.pi)*Real.sqrt (p*(1-p)) := by positivity
  have g : 2 ≤ Real.sqrt (2*Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith only [Real.pi_gt_three])
  have t : 48/100 ≤ Real.sqrt (p*(1-p)) := Real.le_sqrt_of_sq_le (by linarith only [v])
  have lb := mul_le_mul g t (by norm_num : (0:ℝ) ≤ 48/100) (Real.sqrt_nonneg _)
  have D := binomialSecondOrderDeficit_ge_three_thousandths
    (show p ∈ Icc (1/5:ℝ) (4/5) from ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) d
  have u := mul_nonneg (stationary_LP2_bounds hp hd).1
    (show 0 ≤ (2-p)/3+d by linarith only [hd.1,hp.2])
  have da : |d| ≤ 1 := abs_le.mpr ⟨by linarith only [hd.1], by linarith only [hd.2]⟩
  have dz : -1 ≤ d^3 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) da 3
    rw [←abs_pow] at h
    linarith only [(abs_le.mp h).1]
  have dt : -(d^3/(6*p*(1-p))) ≤ 7/10 := by
    rw [← neg_div,div_le_iff₀ (by linarith only [vs] : 0<6*p*(1-p))]
    linarith only [v,dz]
  unfold binomialLaplaceJ3
  rw [div_le_iff₀ den]
  have dpos : 0 ≤ binomialSecondOrderDeficit p d /(p*(1-p)) := div_nonneg (by linarith only [D]) vs.le
  rw [neg_div]
  linarith only [lb,dpos,dt,u]

/-- A one-sided core-integral certificate at the shorter cutoff implies a
one-sided bound on the standardized score. This estimate is only needed at the
stationary floor count, where both factorial shifts lie between -1 and 0. -/
private theorem stationary_score_of_truncation {p : ℝ} {n j : ℕ} {C : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) (hn : 421 ≤ n)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) (hC : 0 ≤ C) (hCmax : C ≤ 20)
    {M : ℝ} (hM : 9 ≤ M) (g : (M^8+8*M^6+48*M^4+192*M^2+384)*Real.exp (-M^2/2) ≤
      (1/1000:ℝ)/(n:ℝ)^2)
    (tail₀ : 0 ≤ ∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u)
    (tail : (∫ u in M..binomialLaplaceUpper p n, binomialLaplaceIntegrand p n j u) ≤ (1/10:ℝ)/(n:ℝ)^2)
    (core : binomialCoreAt p n j M ≤ C/(n:ℝ)^2) :
    Mixture.positiveCdfScore (standardizedBernoulli p
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p - binomialSecondOrderDeficit p ((j:ℝ)-(n:ℝ)*p) /
        (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) / (n:ℝ)) ≤
      ((2/5)*C+2/25)/((n:ℝ)*Real.sqrt n) := by
  let δ := (j:ℝ)-(n:ℝ)*p
  let L := binomialPrefactorLP2 p δ
  let φ := 1 / Real.sqrt (2*Real.pi)
  let s := Real.sqrt (n:ℝ)
  let A := binomialBetaPrefactor p n j
  let J := binomialLaplaceIntegral p n j
  let rJ := J - binomialLaplaceMain p n j
  let rA := A - (1+L/(n:ℝ))
  let x := bernoulliSumAtom p n j
  let rΦ := gaussianCDF x - (1/2 + φ*(x-x^3/6))
  have ip : p ∈ Ioo (0:ℝ) 1 := ⟨by linarith only [hp.1],by linarith only [hp.2]⟩
  have N : (421:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ)<n := by linarith only [N]
  have sj : j < n := (Nat.cast_lt (α:=ℝ)).mp (by
    have b := mul_le_mul_of_nonneg_left hp.2 np.le
    linarith only [N,b,hd.2])
  have phiPos : 0 < φ := by dsimp [φ];positivity
  have phiHi : φ ≤ 39895/100000 := by
    dsimp [φ]; rw [← gaussianPDFReal_zero_eq]; exact lt_phi0RatHi.le.trans (by norm_num [phi0RatHi])
  have l := stationary_LP2_bounds hp hd
  change L ∈ Icc (0:ℝ) (27/100) at l
  have s20 : 20 ≤ s := Real.le_sqrt_of_sq_le (by linarith only [N])
  have sp : 0 < s := by linarith only [s20]
  have ss : s^2 = (n:ℝ) := Real.sq_sqrt np.le
  obtain ⟨e,jm⟩ := binomialLaplace_model_transfer hn
    (show p ∈ Icc (1/5:ℝ) (4/5) from ⟨by linarith only [hp.1],by linarith only [hp.2]⟩)
    (show |(j:ℝ)-(n:ℝ)*p| ≤ 2 from abs_le.mpr ⟨by linarith only [hd.1],by linarith only [hd.2]⟩)
    (show |L| ≤ 20 by rw [abs_of_nonneg l.1]; linarith only [l.2])
    (Or.inr ⟨by change |L| ≤ 1; rw [abs_of_nonneg l.1];linarith only [l.2],
      abs_le.mpr ⟨by linarith only [hd.1],by linarith only [hd.2]⟩⟩) hM g tail₀ tail
  change |rJ - φ*binomialCoreAt p n j M| ≤ _ at e
  have int : rJ*(n:ℝ)^2 ≤ φ*C + 1/20 := by
    apply (le_div_iff₀ (sq_pos_of_pos np)).mp
    calc rJ = (rJ - φ*binomialCoreAt p n j M) + φ*binomialCoreAt p n j M := by ring
         _ ≤ _ := (add_le_add (abs_le.mp e).2 (mul_le_mul_of_nonneg_left core phiPos.le)).trans_eq (by ring)
  have rJhi : rJ ≤ 1/1000 := by
    have nr := (le_div_iff₀ (sq_pos_of_pos np)).mpr int
    have cap : φ*C ≤ 8 := (mul_le_mul phiHi hCmax hC (by norm_num)).trans (by norm_num)
    exact nr.trans (by rw [div_le_iff₀ (sq_pos_of_pos np)]; nlinarith only [cap,N])
  have jhi : J ≤ 3/5 := by
    dsimp only [rJ] at rJhi; linarith only [rJhi,(abs_le.mp jm).2]
  have jlo : 0 ≤ J := by
    have sgn : 0 ≤ ∑ k ∈ Finset.range (j+1), bernoulliSumMass p n k := by
      apply Finset.sum_nonneg
      intro k _; unfold bernoulliSumMass
      positivity [ip.1,show 0 < 1-p from sub_pos.mpr ip.2]
    rw [sum_bernoulliSumMass_eq_prefactor_mul_laplace ip sj] at sgn
    have a : 0 < binomialBetaPrefactor p n j := by
      have hc : (0:ℝ) < (n-1).choose j := by exact_mod_cast Nat.choose_pos (by omega : j ≤ n-1)
      unfold binomialBetaPrefactor; positivity [ip.1,show 0 < 1-p from sub_pos.mpr ip.2]
    exact nonneg_of_mul_nonneg_right sgn a
  have aerr := (le_div_iff₀ (sq_pos_of_pos np)).mp (stationary_binomial_prefactor_upper hp hn hd)
  change rA*(n:ℝ)^2 ≤ 9/200 at aerr
  have ea := (mul_le_mul_of_nonneg_right aerr jlo).trans
    (mul_le_mul_of_nonneg_left jhi (by norm_num))
  have fac₀ : 0 ≤ 1+L/(n:ℝ) := by positivity [l.1]
  have fac : 1+L/(n:ℝ) ≤ 1001/1000 := by
    have : L/(n:ℝ) ≤ 1/1000 := (div_le_iff₀ np).mpr (by linarith only [l.2,N])
    linarith
  have ei : (1+L/(n:ℝ))*(rJ*(n:ℝ)^2) ≤ (2/5)*C+51/1000 := by
    have weighted := mul_le_mul_of_nonneg_left int fac₀
    have upper := mul_le_mul_of_nonneg_right fac (by positivity [phiPos,hC] : 0 ≤ φ*C+1/20)
    exact (weighted.trans upper).trans (by linarith only [mul_le_mul_of_nonneg_right phiHi hC,hC])
  have j3 := stationary_J3_le hp hd
  -- The mixed third-order term shares its linear factor with the negative square.
  have ej : L*binomialLaplaceJ3 p δ /s - L^2/2 ≤ 1/800 := by
    have a : L*binomialLaplaceJ3 p δ ≤ L := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left j3 l.1
    have b : L*binomialLaplaceJ3 p δ / s ≤ L/20 :=
      (div_le_div_of_nonneg_right a sp.le).trans (div_le_div_of_nonneg_left l.1 (by norm_num) s20)
    nlinarith only [b,sq_nonneg (L-(1/20:ℝ))]
  have v : 239/1000 ≤ p*(1-p) := by
    nlinarith only [hp.1,hp.2,mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)]
  have sv : 48/100 ≤ Real.sqrt (p*(1-p)) := Real.le_sqrt_of_sq_le (by linarith only [v])
  have xd : x = δ/(s*Real.sqrt (p*(1-p))) := by
    dsimp [x,s,δ]; unfold bernoulliSumAtom; rw [Real.sqrt_mul np.le]
  have xcap : |x| ≤ 1/s := by
    rw [xd, abs_div, abs_of_pos (mul_pos sp (by linarith only [sv])), div_le_div_iff₀ (by positivity) sp]
    have dabs : |δ| ≤ Real.sqrt (p*(1-p)) := abs_le.mpr
      ⟨by dsimp [δ]; linarith only [hd.1,sv],by dsimp [δ];linarith only [hd.2,sv]⟩
    simpa [mul_comm] using mul_le_mul_of_nonneg_right dabs sp.le
  have normal := abs_gaussianCDF_sub_cubic_le x
  change |rΦ| ≤ φ*(|x|^5/40) at normal
  have en : -rΦ*(n:ℝ)^2 ≤ 1/2000 := by
    have rb := (neg_le_abs rΦ).trans (normal.trans (mul_le_mul phiHi
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) xcap 5) (by norm_num))
      (by positivity) (by norm_num)))
    have prod := mul_le_mul_of_nonneg_right rb (sq_nonneg (n:ℝ))
    apply prod.trans
    rw [← ss]
    field_simp [sp.ne']
    linarith only [s20]
  have rh : 1 ≤ rhoB p := by
    simpa only [thirdAbsoluteMoment_standardizedBernoulli p ip] using
      (standardizedBernoulli_standardized p ip).thirdAbsoluteMoment_ge_one
  have sMain := binomial_score_error_identity ip sj
  dsimp only at sMain
  rw [sMain]
  change (s*(rA*J)+s*((1+L/(n:ℝ))*rJ)-s*(L^2/(2*(n:ℝ)^2))+
    L*binomialLaplaceJ3 p δ/(n:ℝ)^2 - s*rΦ)/rhoB p ≤ _
  have combined : rA*(n:ℝ)^2*J + (1+L/(n:ℝ))*(rJ*(n:ℝ)^2) - L^2/2 +
      L*binomialLaplaceJ3 p δ/s - rΦ*(n:ℝ)^2 ≤ (2/5)*C+2/25 := by
    linarith only [ea,ei,ej,en]
  have eq :
      (s*(rA*J)+s*((1+L/(n:ℝ))*rJ)-s*(L^2/(2*(n:ℝ)^2))+
        L*binomialLaplaceJ3 p δ/(n:ℝ)^2-s*rΦ)*((n:ℝ)*s) =
        rA*(n:ℝ)^2*J+(1+L/(n:ℝ))*(rJ*(n:ℝ)^2)-L^2/2+
          L*binomialLaplaceJ3 p δ/s-rΦ*(n:ℝ)^2 := by
    rw [←ss]; field_simp [sp.ne']
  have major := (le_div_iff₀ (mul_pos np sp)).2 (eq.trans_le combined)
  exact (div_le_div_of_nonneg_right major (by linarith only [rh])).trans
    (div_le_self (by positivity [hC]) rh)

private theorem stationary_score_sub_secondOrder_le_from_4900 {p : ℝ} {n j : ℕ} {C : ℝ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 4900 ≤ n)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) (hC : 0 ≤ C) (hCmax : C ≤ 20)
    (core : binomialCoreAt p n j ((10/3:ℝ) * fourthSqrt n ^ 2) ≤ C/(n:ℝ)^2) :
    Mixture.positiveCdfScore (standardizedBernoulli p
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p - binomialSecondOrderDeficit p ((j:ℝ)-(n:ℝ)*p) /
        (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) / (n:ℝ)) ≤
      ((2/5)*C+3/25)/((n:ℝ)*Real.sqrt n) := by
  obtain ⟨_, _, tail₀, tail⟩ := binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_4900 hp hn hd
  obtain ⟨_, _, s, _, _, _, g⟩ := scale_bounds_from_4900 hn
  have b := stationary_score_of_truncation (p:=p) ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ (by omega : 421 ≤ n) hd hC hCmax
    (show 9 ≤ (10/3:ℝ) * fourthSqrt n ^ 2 by linarith only [s]) g tail₀ tail core
  exact b.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

private theorem stationary_score_sub_secondOrder_le_from_2500 {p : ℝ} {n j : ℕ} {C : ℝ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 2500 ≤ n) (htop : n ≤ 4900)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) (hC : 0 ≤ C) (hCmax : C ≤ 20)
    (core : binomialCoreAt p n j (19/2:ℝ) ≤ C/(n:ℝ)^2) :
    Mixture.positiveCdfScore (standardizedBernoulli p
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p - binomialSecondOrderDeficit p ((j:ℝ)-(n:ℝ)*p) /
        (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) / (n:ℝ)) ≤
      ((2/5)*C+3/25)/((n:ℝ)*Real.sqrt n) := by
  obtain ⟨_, _, tail₀, tail⟩ :=
    binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_2500 hp hn htop hd
  obtain ⟨_, _, _, g⟩ := stationary_scale_fixed_from_2500 hn htop
  have b := stationary_score_of_truncation (p:=p) ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ (by omega : 421 ≤ n) hd hC hCmax (M := 19/2) (by norm_num) g tail₀ tail core
  exact b.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- At the fixed cutoff, a verified one-sided core error bounds the full binomial
score, including the prefactor and both tails, from 421 through 2,916. -/
theorem stationary_score_sub_secondOrder_le_from_421 {p : ℝ} {n j : ℕ} {C : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) (hn : 421 ≤ n) (htop : n ≤ 2916)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) (hC : 0 ≤ C) (hCmax : C ≤ 20)
    (core : binomialCoreAt p n j (73/8:ℝ) ≤ C/(n:ℝ)^2) :
    Mixture.positiveCdfScore (standardizedBernoulli p
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p - binomialSecondOrderDeficit p ((j:ℝ)-(n:ℝ)*p) /
        (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) / (n:ℝ)) ≤
      ((2/5)*C+2/25)/((n:ℝ)*Real.sqrt n) := by
  obtain ⟨_, _, tail₀, tail⟩ := binomialLaplaceIntegrand_stationary_core_and_tail_upper_from_421
    (p:=p) (j:=j) ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ hn htop
    ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
  obtain ⟨_, _, _, g⟩ := stationary_scale_fixed_from_421 hn htop
  exact stationary_score_of_truncation hp hn hd hC hCmax (M := 73/8) (by norm_num) g tail₀ tail core

/-- The previously registered specialization from 625. -/
theorem stationary_score_sub_secondOrder_le_from_625 {p : ℝ} {n j : ℕ} {C : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) (hn : 625 ≤ n) (htop : n ≤ 2916)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) (hC : 0 ≤ C) (hCmax : C ≤ 20)
    (core : binomialCoreAt p n j (73/8:ℝ) ≤ C/(n:ℝ)^2) :
    Mixture.positiveCdfScore (standardizedBernoulli p
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p - binomialSecondOrderDeficit p ((j:ℝ)-(n:ℝ)*p) /
        (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) / (n:ℝ)) ≤
      ((2/5)*C+2/25)/((n:ℝ)*Real.sqrt n) :=
  stationary_score_sub_secondOrder_le_from_421 hp (by omega) htop hd hC hCmax core

private theorem stationary_score_sub_secondOrder_le_from_700 {p : ℝ} {n j : ℕ} {C : ℝ}
    (hp : p ∈ Icc (398/1000:ℝ) (440/1000)) (hn : 700 ≤ n) (htop : n ≤ 2916)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) (hC : 0 ≤ C) (hCmax : C ≤ 20)
    (core : binomialCoreAt p n j (73/8:ℝ) ≤ C/(n:ℝ)^2) :
    Mixture.positiveCdfScore (standardizedBernoulli p
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p - binomialSecondOrderDeficit p ((j:ℝ)-(n:ℝ)*p) /
        (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) / (n:ℝ)) ≤
      ((2/5)*C+2/25)/((n:ℝ)*Real.sqrt n) := by
  exact stationary_score_sub_secondOrder_le_from_625 hp (by omega) htop hd hC hCmax core

private theorem stationary_score_sub_secondOrder_le {p : ℝ} {n j : ℕ} {C : ℝ}
    (hp : p ∈ Icc (408/1000:ℝ) (430/1000)) (hn : 10000 ≤ n)
    (hd : (j:ℝ)-(n:ℝ)*p ∈ Icc (-445/1000:ℝ) (-238/1000)) (hC : 0 ≤ C) (hCmax : C ≤ 20)
    (core : binomialCoreAt p n j (3 * fourthSqrt n ^ 2) ≤ C/(n:ℝ)^2) :
    Mixture.positiveCdfScore (standardizedBernoulli p
      ⟨by linarith only [hp.1],by linarith only [hp.2]⟩) n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p - binomialSecondOrderDeficit p ((j:ℝ)-(n:ℝ)*p) /
        (Real.sqrt (2*Real.pi)*p*(1-p)*(p^2+(1-p)^2)) / (n:ℝ)) ≤
      ((2/5)*C+1/4)/((n:ℝ)*Real.sqrt n) := by
  obtain ⟨_, _, tail₀, tail⟩ := binomialLaplaceIntegrand_stationary_core_and_tail_upper hp hn hd
  obtain ⟨_, _, s, _, _, _, g⟩ := scale_bounds_from_10000 hn
  have b := stationary_score_of_truncation (p:=p) ⟨by linarith only [hp.1],by linarith only [hp.2]⟩ (by omega : 421 ≤ n) hd hC hCmax
    (show 9 ≤ 3 * fourthSqrt n ^ 2 by linarith only [s]) g tail₀ tail core
  exact b.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

private theorem binomialScore_box_bounds
    (B : SecondOrderBoxCert) (hB : B.Valid) {p : ℝ} (hp : p ∈ Icc B.p_lo B.p_hi)
    {n j : ℕ} (hn : 85000 ≤ n) (hδ_mem : (j : ℝ) - (n : ℝ) * p ∈ Icc B.d_lo B.d_hi) :
    |Mixture.positiveCdfScore
        (standardizedBernoulli p ⟨by linarith [hB.1, hp.1], by linarith [hB.2.2.1, hp.2]⟩)
        n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p -
        binomialSecondOrderDeficit p ((j : ℝ) - (n : ℝ) * p) /
          (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ))| ≤
      B.scoreErr / ((n : ℝ) * Real.sqrt (n : ℝ)) ∧
    ∀ C : ℝ, 0 ≤ C → binomialCoreDifference p n j ≤ C / (n : ℝ) ^ 2 →
    Mixture.positiveCdfScore
        (standardizedBernoulli p ⟨by linarith [hB.1, hp.1], by linarith [hB.2.2.1, hp.2]⟩)
        n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p -
        binomialSecondOrderDeficit p ((j : ℝ) - (n : ℝ) * p) /
          (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ)) ≤
      B.upperScoreErr C / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  obtain ⟨hJ_err, hJ_upper, hJ_le⟩ := abs_binomialLaplaceIntegral_sub_thirdOrder_le B hB hp hn hδ_mem
  have ⟨hp_lo, _, hp_hi, _, _, _, hrho_lo_pos, hd_hi, hd1_hi, hLP2_20, _, hp_props, hδ_props, hpδ_props⟩ := hB
  obtain ⟨_, _, hrho_ge, _, _, _⟩ := hp_props p hp
  set δ : ℝ := (j : ℝ) - (n : ℝ) * p
  obtain ⟨hd, hd1⟩ := hδ_props δ hδ_mem
  obtain ⟨_, hLP2_le⟩ := hpδ_props p hp δ hδ_mem
  have hA_err := abs_binomialBetaPrefactor_sub_one_add_LP2_le hp_lo hp_hi hp hn hd hd_hi hd1 hd1_hi hLP2_le hLP2_20
  have hp_15_45 : p ∈ Icc (1 / 5 : ℝ) (4 / 5) := ⟨hp_lo.trans hp.1, hp.2.trans hp_hi⟩
  have hp_ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp_15_45.1], by linarith [hp_15_45.2]⟩
  have hδ_2 : |δ| ≤ 2 := hd.trans hd_hi
  have hδ_b := abs_le.mp hδ_2
  have hn_pos : 0 < n := by omega
  have hnR : (85000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hsqrt_ge : (291 : ℝ) ≤ Real.sqrt (n : ℝ) := (scale_bounds_from_85000 hn).1
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsqrt_ge]
  have hp_pos : 0 < p := hp_ioo.1
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp_ioo.2
  have hv_ge : (4 / 25 : ℝ) ≤ p * (1 - p) := by nlinarith only [hp_15_45.1, hp_15_45.2]
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσ_ge : (2 / 5 : ℝ) ≤ σ := by
    have : (2 / 5 : ℝ) ^ 2 ≤ p * (1 - p) := by linarith only [hv_ge]
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 5)] using Real.sqrt_le_sqrt this
  have hσ_pos : 0 < σ := by linarith only [hσ_ge]
  have hσ_sq : σ ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_pos hp_pos hq_pos).le
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hphi0_hi : 1 / Real.sqrt (2 * Real.pi) < 39895 / 100000 := by
    rw [← gaussianPDFReal_zero_eq]
    exact lt_phi0RatHi.trans (by norm_num [phi0RatHi])
  have hj_lt_n : j < n := (Nat.cast_lt (α := ℝ)).mp (by
    have hnp : (n : ℝ) * p ≤ (4 / 5 : ℝ) * (n : ℝ) := by
      calc (n : ℝ) * p ≤ (n : ℝ) * (4 / 5) := mul_le_mul_of_nonneg_left hp_15_45.2 hnR_pos.le
        _ = _ := by ring
    dsimp [δ] at hδ_b; linarith only [hnp, hnR, hδ_b.2])
  set A_n := binomialBetaPrefactor p n j
  set J_n := binomialLaplaceIntegral p n j
  set LP2 := binomialPrefactorLP2 p δ
  set J1 := binomialLaplaceJ1 p δ
  set J3 := binomialLaplaceJ3 p δ
  set J_main := 1 / 2 + J1 / Real.sqrt (n : ℝ) - LP2 / (2 * (n : ℝ)) +
    J3 / ((n : ℝ) * Real.sqrt (n : ℝ))
  set x_n := bernoulliSumAtom p n j
  have hx_eq : x_n = δ / (Real.sqrt (n : ℝ) * σ) := by
    dsimp [x_n, δ, σ]; unfold bernoulliSumAtom
    rw [Real.sqrt_mul (Nat.cast_nonneg n)]
  set r_Phi := gaussianCDF x_n - (1 / 2 + (1 / Real.sqrt (2 * Real.pi)) * (x_n - x_n ^ 3 / 6))
  set r_A := A_n - (1 + LP2 / (n : ℝ))
  set r_J := J_n - J_main
  -- Bound each of the 5 remainder pieces:
  have hsqrt_div_n2 : Real.sqrt (n : ℝ) / (n : ℝ) ^ 2 = 1 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hn_eq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hnR_pos.le).symm
    field_simp [hnR_pos.ne', hn_sqrt_pos.ne']
    rw [← hn_eq]
  have hp1 : |Real.sqrt (n : ℝ) * (r_A * J_n)| ≤
      (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi /
        ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_pos hn_sqrt_pos]
    calc Real.sqrt (n : ℝ) * (|r_A| * |J_n|)
        ≤ Real.sqrt (n : ℝ) *
            ((prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi / (n : ℝ) ^ 2) * (3 / 5)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hA_err hJ_le (abs_nonneg _)
            ((abs_nonneg _).trans hA_err)) hn_sqrt_pos.le
      _ = (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi *
            (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) := by ring
      _ = _ := by rw [hsqrt_div_n2]; ring
  have h1_LP2_hi : |1 + LP2 / (n : ℝ)| ≤ 4251 / 4250 := by
    have : |LP2 / (n : ℝ)| ≤ 20 / 85000 := by
      rw [abs_div, abs_of_pos hnR_pos]; exact div_le_div₀ (by norm_num) (hLP2_le.trans hLP2_20) (by norm_num) hnR
    have b := abs_le.mp this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hp2 : |Real.sqrt (n : ℝ) * ((1 + LP2 / (n : ℝ)) * r_J)| ≤
      ((2 / 5 : ℝ) * B.coreErr + 1 / 10) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [abs_mul, abs_mul, abs_of_pos hn_sqrt_pos]
    have hc_nn : 0 ≤ B.coreErr := by
      have h1 := mul_le_mul_of_nonneg_right
        ((abs_nonneg _).trans (abs_binomialLaplaceIntegrand_sub_modelPoly3_integral_le B hB hp hn hδ_mem))
        (show 0 ≤ (n : ℝ) ^ 2 by positivity)
      rwa [zero_mul, div_mul_cancel₀ _ (by positivity)] at h1
    have hprod_err :
        (4251 / 4250 : ℝ) * ((1 / Real.sqrt (2 * Real.pi)) * B.coreErr + 1 / 20) ≤
          (2 / 5 : ℝ) * B.coreErr + 1 / 10 := by
      have hm := mul_le_mul_of_nonneg_right hphi0_hi.le hc_nn
      linarith only [hm, hc_nn]
    calc Real.sqrt (n : ℝ) * (|1 + LP2 / (n : ℝ)| * |r_J|)
        ≤ Real.sqrt (n : ℝ) * ((4251 / 4250 : ℝ) *
            (((1 / Real.sqrt (2 * Real.pi)) * B.coreErr + 1 / 20) / (n : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1_LP2_hi hJ_err (abs_nonneg _) (by norm_num)) hn_sqrt_pos.le
      _ ≤ Real.sqrt (n : ℝ) * (((2 / 5 : ℝ) * B.coreErr + 1 / 10) / (n : ℝ) ^ 2) := by
          rw [← mul_div_assoc]
          exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod_err (by positivity)) hn_sqrt_pos.le
      _ = ((2 / 5 : ℝ) * B.coreErr + 1 / 10) * (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) := by ring
      _ = _ := by rw [hsqrt_div_n2]; ring
  have hp3 : |Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2))| ≤
      ((1 / 2 : ℝ) * B.LP2_hi ^ 2) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [abs_mul, abs_of_pos hn_sqrt_pos, abs_of_nonneg (by positivity)]
    have hLP2_sq : LP2 ^ 2 ≤ B.LP2_hi ^ 2 := by
      rw [← sq_abs LP2]; exact pow_le_pow_left₀ (abs_nonneg _) hLP2_le 2
    calc Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2))
        = (1 / 2 : ℝ) * LP2 ^ 2 * (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * B.LP2_hi ^ 2 * (1 / ((n : ℝ) * Real.sqrt (n : ℝ))) := by
          rw [hsqrt_div_n2]; exact mul_le_mul_of_nonneg_right (by linarith only [hLP2_sq]) (by positivity)
      _ = _ := by ring
  have hp4 : |(LP2 * J3) / (n : ℝ) ^ 2| ≤
      ((7 / 20 : ℝ) * B.LP2_hi) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    have hJ3_100 : |J3| ≤ 100 := by
      dsimp [J3]; unfold binomialLaplaceJ3
      change |(-binomialSecondOrderDeficit p δ / (p * (1 - p)) -
          LP2 * ((2 - p) / 3 + δ) - δ ^ 3 / (6 * p * (1 - p))) /
          (Real.sqrt (2 * Real.pi) * σ)| ≤ 100
      have hinv_pos : 0 < 1 / (Real.sqrt (2 * Real.pi) * σ) := by positivity
      rw [div_eq_mul_one_div, abs_mul, abs_of_pos hinv_pos]
      have hinv : 1 / (Real.sqrt (2 * Real.pi) * σ) ≤ 1 := by
        calc 1 / (Real.sqrt (2 * Real.pi) * σ) = (1 / Real.sqrt (2 * Real.pi)) * (1 / σ) := by ring
          _ ≤ (2 / 5) * (5 / 2) := mul_le_mul (hphi0_hi.le.trans (by norm_num))
              (by rw [div_le_div_iff₀ hσ_pos (by norm_num)]; linarith only [hσ_ge])
              (by positivity) (by norm_num)
          _ = 1 := by norm_num
      have hdef_le : |binomialSecondOrderDeficit p δ| ≤ 3 := by
        unfold binomialSecondOrderDeficit
        have hd2 : δ ^ 2 ≤ 4 := by nlinarith only [hδ_b.1, hδ_b.2]
        have hp2' : p ^ 2 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2]
        have hp3' : p ^ 3 ≤ 1 := by nlinarith only [hp_15_45.1, hp_15_45.2, sq_nonneg p]
        have hpoly_p : 0 ≤ 5 - 7 * p + p ^ 2 ∧ 5 - 7 * p + p ^ 2 ≤ 4 :=
          ⟨by nlinarith only [hp_15_45.1, hp_15_45.2], by nlinarith only [hp_15_45.1, hp_15_45.2]⟩
        have hlin_d : -8 ≤ (5 - 7 * p + p ^ 2) * δ ∧ (5 - 7 * p + p ^ 2) * δ ≤ 8 :=
          ⟨by nlinarith only [hpoly_p.1, hpoly_p.2, hδ_b.1, hδ_b.2],
           by nlinarith only [hpoly_p.1, hpoly_p.2, hδ_b.1, hδ_b.2]⟩
        exact abs_le.mpr ⟨by nlinarith only [hp_15_45.1, hp_15_45.2, sq_nonneg δ, hd2, hp2', hp3', hlin_d.1],
          by nlinarith only [hp_15_45.1, hp_15_45.2, sq_nonneg δ, hd2, hp2', hp3', hlin_d.2]⟩
      have ht1 : |-binomialSecondOrderDeficit p δ / (p * (1 - p))| ≤ 19 := by
        have hvp_pos : 0 < p * (1 - p) := by positivity
        rw [abs_div, abs_neg, abs_of_pos hvp_pos, div_le_iff₀ hvp_pos]
        linarith only [hdef_le, hv_ge]
      have ht2 : |LP2 * ((2 - p) / 3 + δ)| ≤ 60 := by
        have h2p_3 : |(2 - p) / 3 + δ| ≤ 3 :=
          abs_le.mpr ⟨by linarith only [hp_15_45.2, hδ_b.1], by linarith only [hp_15_45.1, hδ_b.2]⟩
        rw [abs_mul]
        exact (mul_le_mul (hLP2_le.trans hLP2_20) h2p_3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have ht3 : |δ ^ 3 / (6 * p * (1 - p))| ≤ 9 := by
        have h6vp_pos : 0 < 6 * p * (1 - p) := by positivity
        rw [abs_div, abs_pow, abs_of_pos h6vp_pos, div_le_iff₀ h6vp_pos]
        have : |δ| ^ 3 ≤ 8 := (pow_le_pow_left₀ (abs_nonneg _) hδ_2 3).trans (by norm_num)
        linarith only [this, hv_ge]
      have b1 := abs_le.mp ht1; have b2 := abs_le.mp ht2; have b3 := abs_le.mp ht3
      have htot88 : |-binomialSecondOrderDeficit p δ / (p * (1 - p)) -
          LP2 * ((2 - p) / 3 + δ) - δ ^ 3 / (6 * p * (1 - p))| ≤ 88 :=
        abs_le.mpr ⟨by linarith only [b1.1, b2.2, b3.2], by linarith only [b1.2, b2.1, b3.1]⟩
      exact (mul_le_mul htot88 hinv hinv_pos.le (by norm_num)).trans (by norm_num)
    have hn2_pos : 0 < (n : ℝ) ^ 2 := by positivity
    rw [abs_div, abs_mul, abs_of_pos hn2_pos, div_le_div_iff₀ hn2_pos (by positivity)]
    have hn2_eq : (n : ℝ) ^ 2 = ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
      calc (n : ℝ) ^ 2 = (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [Real.mul_self_sqrt hnR_pos.le]; ring
        _ = _ := by ring
    have hLP2_nn : 0 ≤ B.LP2_hi := (abs_nonneg _).trans hLP2_le
    have hm1 : |LP2| * |J3| ≤ B.LP2_hi * 100 :=
      mul_le_mul hLP2_le hJ3_100 (abs_nonneg _) hLP2_nn
    have hm2 : B.LP2_hi * 100 ≤ (7 / 20 : ℝ) * B.LP2_hi * Real.sqrt (n : ℝ) := by
      nlinarith only [hLP2_nn, hsqrt_ge]
    calc (|LP2| * |J3|) * ((n : ℝ) * Real.sqrt (n : ℝ))
        ≤ ((7 / 20 : ℝ) * B.LP2_hi * Real.sqrt (n : ℝ)) * ((n : ℝ) * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (hm1.trans hm2) (by positivity)
      _ = (7 / 20 : ℝ) * B.LP2_hi * (n : ℝ) ^ 2 := by rw [hn2_eq]; ring
  have hp5 : |Real.sqrt (n : ℝ) * r_Phi| ≤ (11 / 100 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
    rw [abs_mul, abs_of_pos hn_sqrt_pos]
    have hphi_cub := abs_gaussianCDF_sub_cubic_le x_n
    have hx_le : |x_n| ≤ 5 / Real.sqrt (n : ℝ) := by
      rw [hx_eq, abs_div, abs_mul, abs_of_pos hn_sqrt_pos, abs_of_pos hσ_pos]
      rw [div_le_div_iff₀ (by positivity) hn_sqrt_pos]
      nlinarith only [hδ_2, hσ_ge, hn_sqrt_pos]
    have hx5_le : |x_n| ^ 5 ≤ 3125 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
      calc |x_n| ^ 5 ≤ (5 / Real.sqrt (n : ℝ)) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hx_le 5
        _ = 3125 / ((Real.sqrt (n : ℝ) ^ 2) ^ 2 * Real.sqrt (n : ℝ)) := by rw [div_pow]; ring
        _ = 3125 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by rw [Real.sq_sqrt hnR_pos.le]
    have hr_le : |r_Phi| ≤ (125 / 4 : ℝ) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
      dsimp [r_Phi]
      calc |gaussianCDF x_n - _| ≤ (1 / Real.sqrt (2 * Real.pi)) * (|x_n| ^ 5 / 40) := hphi_cub
        _ ≤ (2 / 5 : ℝ) * ((3125 / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) / 40) :=
            mul_le_mul (hphi0_hi.le.trans (by norm_num))
              (div_le_div_of_nonneg_right hx5_le (by norm_num)) (by positivity) (by norm_num)
        _ = (125 / 4 : ℝ) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by ring
    calc Real.sqrt (n : ℝ) * |r_Phi|
        ≤ Real.sqrt (n : ℝ) * ((125 / 4 : ℝ) / ((n : ℝ) ^ 2 * Real.sqrt (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hr_le hn_sqrt_pos.le
      _ = (125 / 4 : ℝ) / (n : ℝ) ^ 2 := by field_simp [hnR_pos.ne', hn_sqrt_pos.ne']
      _ ≤ (11 / 100 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have : 291 * ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (n : ℝ) ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hsqrt_ge (show 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) by positivity)
            rwa [show ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) =
              (n : ℝ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) by ring,
              Real.mul_self_sqrt hnR_pos.le, ← sq, mul_comm] at h1
          linarith only [this, show 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) by positivity]
  -- Combine all 5 bounds and divide by rhoB p >= B.rho_lo > 0:
  have hrho_pos : 0 < rhoB p := hrho_lo_pos.trans_le hrho_ge
  rw [binomial_score_error_identity hp_ioo hj_lt_n]
  set E1 := Real.sqrt (n : ℝ) * (r_A * J_n)
  set E2 := Real.sqrt (n : ℝ) * ((1 + LP2 / (n : ℝ)) * r_J)
  set E3 := -(Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2)))
  set E4 := (LP2 * J3) / (n : ℝ) ^ 2
  set E5 := -(Real.sqrt (n : ℝ) * r_Phi)
  have hsum_E : E1 + E2 - Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2)) + E4 -
      Real.sqrt (n : ℝ) * r_Phi = (((E1 + E2) + E3) + E4) + E5 := by dsimp [E3, E5]; ring
  change |(E1 + E2 - Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2)) + E4 - Real.sqrt (n : ℝ) * r_Phi) / rhoB p| ≤ B.scoreErr / ((n : ℝ) * Real.sqrt n) ∧
    ∀ C : ℝ, 0 ≤ C → binomialCoreDifference p n j ≤ C / (n : ℝ) ^ 2 →
      (E1 + E2 - Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2)) + E4 - Real.sqrt (n : ℝ) * r_Phi) / rhoB p ≤ B.upperScoreErr C / ((n : ℝ) * Real.sqrt n)
  rw [hsum_E]
  constructor
  · rw [abs_div,abs_of_pos hrho_pos]
    have ht1 := abs_add_le (((E1 + E2) + E3) + E4) E5
    have ht2 := abs_add_le ((E1 + E2) + E3) E4
    have ht3 := abs_add_le (E1 + E2) E3
    have ht4 := abs_add_le E1 E2
    have habs3 : |E3| = |Real.sqrt (n : ℝ) * (LP2 ^ 2 / (2 * (n : ℝ) ^ 2))| := abs_neg _
    have habs5 : |E5| = |Real.sqrt (n : ℝ) * r_Phi| := abs_neg _
    have hnum_tot :
        |(((E1 + E2) + E3) + E4) + E5| ≤
          ((2 / 5 : ℝ) * B.coreErr +
            (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi +
            (1 / 2 : ℝ) * B.LP2_hi ^ 2 + (7 / 20 : ℝ) * B.LP2_hi + 1 / 2) /
            ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      have hadd_div :
          (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi / ((n : ℝ) * Real.sqrt (n : ℝ)) +
            ((2 / 5 : ℝ) * B.coreErr + 1 / 10) / ((n : ℝ) * Real.sqrt (n : ℝ)) +
            ((1 / 2 : ℝ) * B.LP2_hi ^ 2) / ((n : ℝ) * Real.sqrt (n : ℝ)) +
            ((7 / 20 : ℝ) * B.LP2_hi) / ((n : ℝ) * Real.sqrt (n : ℝ)) +
            (11 / 100 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) =
          ((2 / 5 : ℝ) * B.coreErr +
            (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi +
            (1 / 2 : ℝ) * B.LP2_hi ^ 2 + (7 / 20 : ℝ) * B.LP2_hi + 21 / 100) /
            ((n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      have h15_12 :
          ((2 / 5 : ℝ) * B.coreErr +
            (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi +
            (1 / 2 : ℝ) * B.LP2_hi ^ 2 + (7 / 20 : ℝ) * B.LP2_hi + 21 / 100) /
            ((n : ℝ) * Real.sqrt (n : ℝ)) ≤
          ((2 / 5 : ℝ) * B.coreErr +
            (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi +
            (1 / 2 : ℝ) * B.LP2_hi ^ 2 + (7 / 20 : ℝ) * B.LP2_hi + 1 / 2) /
            ((n : ℝ) * Real.sqrt (n : ℝ)) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hsum_abs :
          |(((E1 + E2) + E3) + E4) + E5| ≤ |E1| + |E2| + |E3| + |E4| + |E5| :=
        calc |(((E1 + E2) + E3) + E4) + E5| ≤ |((E1 + E2) + E3) + E4| + |E5| := ht1
          _ ≤ (|(E1 + E2) + E3| + |E4|) + |E5| := add_le_add ht2 le_rfl
          _ ≤ ((|E1 + E2| + |E3|) + |E4|) + |E5| := add_le_add (add_le_add ht3 le_rfl) le_rfl
          _ ≤ (((|E1| + |E2|) + |E3|) + |E4|) + |E5| := add_le_add (add_le_add (add_le_add ht4 le_rfl) le_rfl) le_rfl
          _ = |E1| + |E2| + |E3| + |E4| + |E5| := by ring
      have hp3' : |E3| ≤ ((1 / 2 : ℝ) * B.LP2_hi ^ 2) / ((n : ℝ) * Real.sqrt (n : ℝ)) := habs3.trans_le hp3
      have hp5' : |E5| ≤ (11 / 100 : ℝ) / ((n : ℝ) * Real.sqrt (n : ℝ)) := habs5.trans_le hp5
      exact (hsum_abs.trans (add_le_add (add_le_add (add_le_add (add_le_add hp1 hp2) hp3') hp4) hp5')).trans
        (hadd_div.trans_le h15_12)
    calc |(((E1 + E2) + E3) + E4) + E5| / rhoB p
        ≤ (((2 / 5 : ℝ) * B.coreErr +
            (3 / 5 : ℝ) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi +
            (1 / 2 : ℝ) * B.LP2_hi ^ 2 + (7 / 20 : ℝ) * B.LP2_hi + 1 / 2) /
            ((n : ℝ) * Real.sqrt (n : ℝ))) / B.rho_lo :=
          div_le_div₀ ((abs_nonneg _).trans hnum_tot) hnum_tot hrho_lo_pos hrho_ge
      _ = B.scoreErr / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
          unfold SecondOrderBoxCert.scoreErr; ring
  · intro C hC bound
    -- The linear prefactor is positive. Only the upper integral error enters the score.
    have hJ : r_J ≤ ((1 / Real.sqrt (2 * Real.pi)) * C + 1 / 20) / (n : ℝ) ^ 2 := hJ_upper C bound
    have hfac : 0 ≤ 1 + LP2 / (n : ℝ) := by
      have hlow : -(20 : ℝ) ≤ LP2 := (neg_le_neg hLP2_20).trans (abs_le.mp hLP2_le).1
      have : -(1 : ℝ) ≤ LP2 / (n : ℝ) := (le_div_iff₀ hnR_pos).2 (by linarith only [hlow, hnR])
      linarith
    have hcoef : (4251 / 4250 : ℝ) * ((1 / Real.sqrt (2 * Real.pi)) * C + 1 / 20) ≤ (2 / 5) * C + 1 / 10 := by
      linarith only [mul_le_mul_of_nonneg_right hphi0_hi.le hC, hC]
    have weighted := mul_le_mul_of_nonneg_left hJ hfac
    have upper := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h1_LP2_hi)
      (show 0 ≤ ((1 / Real.sqrt (2 * Real.pi)) * C + 1 / 20) / (n : ℝ) ^ 2 by positivity)
    simp only [← mul_div_assoc] at upper weighted
    have hE2 : E2 ≤ ((2 / 5) * C + 1 / 10) / ((n : ℝ) * Real.sqrt n) := by
      have h := mul_le_mul_of_nonneg_left (weighted.trans (upper.trans
        (div_le_div_of_nonneg_right hcoef (sq_nonneg _)))) hn_sqrt_pos.le
      convert h using 1
      rw [show Real.sqrt (n : ℝ) * (((2 / 5) * C + 1 / 10) / (n : ℝ) ^ 2) =
        ((2 / 5) * C + 1 / 10) * (Real.sqrt (n : ℝ) / (n : ℝ) ^ 2) by ring, hsqrt_div_n2]
      ring
    -- The quadratic prefactor contribution has the favorable sign.
    have hE3 : E3 ≤ 0 := by dsimp [E3]; exact neg_nonpos.mpr (by positivity)
    have hE1 := (le_abs_self E1).trans hp1
    have hE4 := (le_abs_self E4).trans hp4
    have hE5 : E5 ≤ (11 / 100 : ℝ) / ((n : ℝ) * Real.sqrt n) := (neg_le_abs _).trans hp5
    let num := (2 / 5 : ℝ) * C + (3 / 5) * prefactorErrConst B.p_lo B.p_hi B.d_abs B.d1_abs B.LP2_hi +
      (7 / 20) * B.LP2_hi + 21 / 100
    have sum_b : E1 + E2 + E3 + E4 + E5 ≤ num / ((n : ℝ) * Real.sqrt n) := by
      exact (add_le_add (add_le_add (add_le_add (add_le_add hE1 hE2) hE3) hE4) hE5).trans_eq (by
        dsimp only [num]
        ring)
    have hnneg : 0 ≤ num := by
      have hpre := (div_nonneg_iff.mp ((abs_nonneg _).trans hA_err)).resolve_right
        (fun h => (sq_pos_of_pos hnR_pos).not_ge h.2)
      have hpre0 := hpre.1
      have hl := (abs_nonneg _).trans hLP2_le
      dsimp only [num]; positivity
    exact (div_le_div₀ (div_nonneg hnneg (by positivity)) sum_b hrho_lo_pos hrho_ge).trans_eq (by
      dsimp [SecondOrderBoxCert.upperScoreErr, num]; ring)

private theorem abs_positiveCdfScore_sub_secondOrder_of_box
    (B : SecondOrderBoxCert) (hB : B.Valid) {p : ℝ} (hp : p ∈ Icc B.p_lo B.p_hi)
    {n j : ℕ} (hn : 85000 ≤ n) (hδ_mem : (j : ℝ) - (n : ℝ) * p ∈ Icc B.d_lo B.d_hi) :
    |Mixture.positiveCdfScore
        (standardizedBernoulli p ⟨by linarith [hB.1, hp.1], by linarith [hB.2.2.1, hp.2]⟩)
        n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p -
        binomialSecondOrderDeficit p ((j : ℝ) - (n : ℝ) * p) /
          (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ))| ≤
      B.scoreErr / ((n : ℝ) * Real.sqrt (n : ℝ)) :=
  (binomialScore_box_bounds B hB hp hn hδ_mem).1

private theorem positiveCdfScore_sub_secondOrder_le_of_core
    (B : SecondOrderBoxCert) (hB : B.Valid) {p : ℝ} (hp : p ∈ Icc B.p_lo B.p_hi)
    {n j : ℕ} (hn : 85000 ≤ n) (hδ_mem : (j : ℝ) - (n : ℝ) * p ∈ Icc B.d_lo B.d_hi) {C : ℝ} (hc : 0 ≤ C)
    (hcore : binomialCoreDifference p n j ≤ C / (n : ℝ) ^ 2) :
    Mixture.positiveCdfScore
        (standardizedBernoulli p ⟨by linarith [hB.1, hp.1], by linarith [hB.2.2.1, hp.2]⟩)
        n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p -
        binomialSecondOrderDeficit p ((j : ℝ) - (n : ℝ) * p) /
          (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ)) ≤ B.upperScoreErr C / ((n : ℝ) * Real.sqrt n) :=
  (binomialScore_box_bounds B hB hp hn hδ_mem).2 C hc hcore

-- Concrete universal and critical-strip certificates:

private def outerBoxCert : SecondOrderBoxCert where
  p_lo := 1 / 5; p_hi := 4 / 5; d_lo := -2; d_hi := 2
  a1_num := 14 / 5; d_abs := 2; d1_abs := 3
  v_lo := 4 / 25; s_lo := 2 / 5; s_hi := 1 / 2; rho_lo := 1
  skew_hi := 3 / 5; p3q3_hi := 13 / 25; p2q2_hi := 17 / 25; LP2_hi := 20

private theorem outerBoxCert_valid : outerBoxCert.Valid := by
  refine ⟨by norm_num [outerBoxCert], by norm_num [outerBoxCert], by norm_num [outerBoxCert],
    by norm_num [outerBoxCert], by norm_num [outerBoxCert], by norm_num [outerBoxCert],
    by norm_num [outerBoxCert], by norm_num [outerBoxCert], by norm_num [outerBoxCert],
    by norm_num [outerBoxCert], by norm_num [outerBoxCert, SecondOrderBoxCert.coreErr],
    ?_, ?_, ?_⟩
  · intro p hp
    dsimp [outerBoxCert] at hp ⊢
    have hv_lo : (4 / 25 : ℝ) ≤ p * (1 - p) := by nlinarith [hp.1, hp.2]
    have hv_hi : p * (1 - p) ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
    have hrho : (1 : ℝ) ≤ rhoB p := by
      rw [rhoB_eq_sq_add_sq_div_sqrt, one_le_div (Real.sqrt_pos.mpr (by linarith))]
      have hsq : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt (by linarith)
      have hid : (p ^ 2 + (1 - p) ^ 2) ^ 2 - p * (1 - p) =
          (1 - 2 * p) ^ 2 * ((3 / 4 : ℝ) + (p - 1 / 2) ^ 2) := by ring
      have h1 : Real.sqrt (p * (1 - p)) ^ 2 ≤ (p ^ 2 + (1 - p) ^ 2) ^ 2 := by
        rw [hsq]; nlinarith [hid, sq_nonneg (1 - 2 * p), sq_nonneg (p - 1 / 2)]
      nlinarith [h1, Real.sqrt_nonneg (p * (1 - p)), sq_nonneg p, sq_nonneg (1 - p)]
    refine ⟨hv_lo, hv_hi, hrho, abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩,
      by nlinarith [hp.1, hp.2, mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2)],
      by nlinarith [hp.1, hp.2]⟩
  · intro δ hδ; dsimp [outerBoxCert] at hδ ⊢
    exact ⟨abs_le.mpr ⟨hδ.1, hδ.2⟩, abs_le.mpr ⟨by linarith [hδ.1], by linarith [hδ.2]⟩⟩
  · intro p hp δ hδ; dsimp [outerBoxCert] at hp hδ ⊢
    have hv_lo : (4 / 25 : ℝ) ≤ p * (1 - p) := by nlinarith [hp.1, hp.2]
    have hv_hi : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
    refine ⟨abs_le.mpr ⟨by linarith [hp.1, hδ.1], by linarith [hp.2, hδ.2]⟩, ?_⟩
    unfold binomialPrefactorLP2
    have h12v : 0 < 12 * p * (1 - p) := by linarith
    rw [abs_div, abs_neg, abs_of_pos h12v, div_le_iff₀ h12v]
    have hd_quad : -(3 / 2 : ℝ) ≤ 6 * δ * (δ + 1) ∧ 6 * δ * (δ + 1) ≤ 36 :=
      ⟨by nlinarith [sq_nonneg (δ + 1 / 2)], by nlinarith [mul_nonneg (sub_nonneg.mpr hδ.1) (sub_nonneg.mpr hδ.2)]⟩
    exact abs_le.mpr ⟨by linarith, by linarith⟩

@[reducible]
private def mkInnerBoxCert (d_lo d_hi a1_num d_abs d1_abs LP2_hi : ℝ) : SecondOrderBoxCert where
  p_lo := 83 / 200; p_hi := 423 / 1000
  d_lo := d_lo; d_hi := d_hi
  a1_num := a1_num; d_abs := d_abs; d1_abs := d1_abs
  v_lo := 2427 / 10000; s_lo := 4926 / 10000; s_hi := 4941 / 10000
  rho_lo := 1035 / 1000; skew_hi := 17 / 100; p3q3_hi := 272 / 1000; p2q2_hi := 515 / 1000
  LP2_hi := LP2_hi

private theorem inner_p_props :
    ∀ p ∈ Icc (83 / 200 : ℝ) (423 / 1000),
      2427 / 10000 ≤ p * (1 - p) ∧ p * (1 - p) ≤ (4941 / 10000) ^ 2 ∧
        1035 / 1000 ≤ rhoB p ∧ |1 - 2 * p| ≤ 17 / 100 ∧
        p ^ 3 + (1 - p) ^ 3 ≤ 272 / 1000 ∧ p ^ 2 + (1 - p) ^ 2 ≤ 515 / 1000 := by
  intro p hp
  have hv_lo : (2427 / 10000 : ℝ) ≤ p * (1 - p) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2), hp.1, hp.2]
  have hv_hi : p * (1 - p) ≤ (4941 / 10000) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp.1) (sub_nonneg.mpr hp.2), hp.1, hp.2]
  have hp2q2_lo : (5117 / 10000 : ℝ) ≤ p ^ 2 + (1 - p) ^ 2 := by
    have : p ^ 2 + (1 - p) ^ 2 = 1 - 2 * (p * (1 - p)) := by ring
    have hv_hi' : p * (1 - p) ≤ 24413481 / 100000000 := hv_hi.trans (by norm_num)
    linarith [this, hv_hi']
  have hrho : (1035 / 1000 : ℝ) ≤ rhoB p := by
    rw [rhoB_eq_sq_add_sq_div_sqrt, le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
    have hs_le : Real.sqrt (p * (1 - p)) ≤ 4941 / 10000 := by
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4941 / 10000)] using Real.sqrt_le_sqrt hv_hi
    linarith [hs_le, hp2q2_lo]
  have hp3q3 : p ^ 3 + (1 - p) ^ 3 ≤ 272 / 1000 := by
    have : p ^ 3 + (1 - p) ^ 3 = 1 - 3 * (p * (1 - p)) := by ring
    linarith [hv_lo]
  have hp2q2_hi : p ^ 2 + (1 - p) ^ 2 ≤ 515 / 1000 := by
    have : p ^ 2 + (1 - p) ^ 2 = 1 - 2 * (p * (1 - p)) := by ring
    linarith [hv_lo]
  exact ⟨hv_lo, hv_hi, hrho, abs_le.mpr ⟨by linarith [hp.2], by linarith [hp.1]⟩, hp3q3, hp2q2_hi⟩

private theorem mkInnerBoxCert_valid
    {d_lo d_hi a1_num d_abs d1_abs LP2_hi : ℝ}
    (hd_abs_2 : d_abs ≤ 2) (hd1_abs_3 : d1_abs ≤ 3) (hLP2_20 : LP2_hi ≤ 20)
    (hcore : (mkInnerBoxCert d_lo d_hi a1_num d_abs d1_abs LP2_hi).coreErr ≤ 20000)
    (hδ_p : ∀ δ ∈ Icc d_lo d_hi, |δ| ≤ d_abs ∧ |1 + δ| ≤ d1_abs)
    (ha1 : ∀ p ∈ Icc (83 / 200 : ℝ) (423 / 1000), ∀ δ ∈ Icc d_lo d_hi, |p + δ| ≤ a1_num)
    (hqd : ∀ δ ∈ Icc d_lo d_hi,
      -(12 * (2427 / 10000 : ℝ) * LP2_hi) - 1 + (4941 / 10000 : ℝ) ^ 2 ≤ 6 * δ * (δ + 1) ∧
        6 * δ * (δ + 1) + 1 - 2427 / 10000 ≤ 12 * (2427 / 10000 : ℝ) * LP2_hi) :
    (mkInnerBoxCert d_lo d_hi a1_num d_abs d1_abs LP2_hi).Valid := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, hd_abs_2, hd1_abs_3, hLP2_20, hcore,
    inner_p_props, hδ_p, fun p hp δ hδ => ⟨ha1 p hp δ hδ, ?_⟩⟩
  unfold binomialPrefactorLP2
  have hv_lo := (inner_p_props p hp).1
  have hv_hi := (inner_p_props p hp).2.1
  have h12v : 0 < 12 * p * (1 - p) := by linarith
  have hLP2_nn : 0 ≤ LP2_hi := by
    obtain ⟨hl, hu⟩ := hqd δ hδ
    nlinarith
  rw [abs_div, abs_neg, abs_of_pos h12v, div_le_iff₀ h12v]
  obtain ⟨hl, hu⟩ := hqd δ hδ
  have hmul_lo : 12 * (2427 / 10000 : ℝ) * LP2_hi ≤ 12 * p * (1 - p) * LP2_hi :=
    mul_le_mul_of_nonneg_right (by linarith) hLP2_nn
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem innerBox1_certs :
    let B := mkInnerBoxCert (-2) (-(4 / 5)) (1585 / 1000) 2 (6 / 5) 5
    B.Valid ∧ B.scoreErr / 1000 - (7 / 100 : ℝ) / (8 / 25) < -(1 / 500) := by
  refine ⟨mkInnerBoxCert_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [SecondOrderBoxCert.coreErr])
    (fun d hd => ⟨abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩, abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩)
    (fun p hp d hd => abs_le.mpr ⟨by linarith [hp.1, hd.1], by linarith [hp.2, hd.2]⟩)
    (fun d hd => ⟨by nlinarith [hd.2], by nlinarith [mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]⟩),
    by norm_num [SecondOrderBoxCert.scoreErr, SecondOrderBoxCert.coreErr, prefactorErrConst]⟩

private theorem innerBox2_certs :
    let B := mkInnerBoxCert (-(4 / 5)) (-(1 / 2)) (385 / 1000) (4 / 5) (1 / 2) 1
    B.Valid ∧ B.scoreErr / 1000 - (17 / 1000 : ℝ) / (8 / 25) < -(1 / 500) := by
  refine ⟨mkInnerBoxCert_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [SecondOrderBoxCert.coreErr])
    (fun d hd => ⟨abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩, abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩)
    (fun p hp d hd => abs_le.mpr ⟨by linarith [hp.1, hd.1], by linarith [hp.2, hd.2]⟩)
    (fun d hd => ⟨by nlinarith [sq_nonneg (d + 1 / 2)], by nlinarith [mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]⟩),
    by norm_num [SecondOrderBoxCert.scoreErr, SecondOrderBoxCert.coreErr, prefactorErrConst]⟩

private theorem innerBox3_certs :
    let B := mkInnerBoxCert (-(1 / 2)) (-(1 / 4)) (173 / 1000) (1 / 2) (3 / 4) 1
    B.Valid ∧ B.scoreErr / 1000 - (21 / 2500 : ℝ) / (8 / 25) < -(1 / 500) := by
  refine ⟨mkInnerBoxCert_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [SecondOrderBoxCert.coreErr])
    (fun d hd => ⟨abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩, abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩)
    (fun p hp d hd => abs_le.mpr ⟨by linarith [hp.1, hd.1], by linarith [hp.2, hd.2]⟩)
    (fun d hd => ⟨by nlinarith [sq_nonneg (d + 1 / 2)], by nlinarith [hd.1, hd.2]⟩),
    by norm_num [SecondOrderBoxCert.scoreErr, SecondOrderBoxCert.coreErr, prefactorErrConst]⟩

private theorem innerBox4_certs :
    let B := mkInnerBoxCert (-(1 / 4)) (1 / 20) (473 / 1000) (1 / 4) (21 / 20) 1
    B.Valid ∧ B.scoreErr / 1000 - (98 / 10000 : ℝ) / (8 / 25) < -(1 / 500) := by
  refine ⟨mkInnerBoxCert_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [SecondOrderBoxCert.coreErr])
    (fun d hd => ⟨abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩, abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩)
    (fun p hp d hd => abs_le.mpr ⟨by linarith [hp.1, hd.1], by linarith [hp.2, hd.2]⟩)
    (fun d hd => ⟨by nlinarith [sq_nonneg (d + 1 / 2)], by nlinarith [mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]⟩),
    by norm_num [SecondOrderBoxCert.scoreErr, SecondOrderBoxCert.coreErr, prefactorErrConst]⟩

private theorem innerBox5_certs :
    let B := mkInnerBoxCert (1 / 20) (4 / 5) (1223 / 1000) (4 / 5) (9 / 5) (7 / 2)
    B.Valid ∧ B.scoreErr / 1000 - (9 / 200 : ℝ) / (8 / 25) < -(1 / 500) := by
  refine ⟨mkInnerBoxCert_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [SecondOrderBoxCert.coreErr])
    (fun d hd => ⟨abs_le.mpr ⟨by linarith [hd.1], hd.2⟩, abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩)
    (fun p hp d hd => abs_le.mpr ⟨by linarith [hp.1, hd.1], by linarith [hp.2, hd.2]⟩)
    (fun d hd => ⟨by nlinarith [hd.1], by nlinarith [mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]⟩),
    by norm_num [SecondOrderBoxCert.scoreErr, SecondOrderBoxCert.coreErr, prefactorErrConst]⟩

private theorem innerBox6_certs :
    let B := mkInnerBoxCert (4 / 5) 2 (2423 / 1000) 2 3 13
    B.Valid ∧ B.scoreErr / 1000 - (7 / 20 : ℝ) / (8 / 25) < -(1 / 500) := by
  refine ⟨mkInnerBoxCert_valid (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [SecondOrderBoxCert.coreErr])
    (fun d hd => ⟨abs_le.mpr ⟨by linarith [hd.1], hd.2⟩, abs_le.mpr ⟨by linarith [hd.1], by linarith [hd.2]⟩⟩)
    (fun p hp d hd => abs_le.mpr ⟨by linarith [hp.1, hd.1], by linarith [hp.2, hd.2]⟩)
    (fun d hd => ⟨by nlinarith [hd.1], by nlinarith [mul_nonneg (sub_nonneg.mpr hd.1) (sub_nonneg.mpr hd.2)]⟩),
    by norm_num [SecondOrderBoxCert.scoreErr, SecondOrderBoxCert.coreErr, prefactorErrConst]⟩

private theorem inner_discriminant_ge {p : ℝ} (hp : p ∈ Icc (83 / 200 : ℝ) (423 / 1000)) :
    (107 / 5 : ℝ) ≤ -7 + 130 * p - 165 * p ^ 2 + 50 * p ^ 3 - 23 * p ^ 4 := by
  set t : ℝ := p - 419 / 1000
  have heq : -7 + 130 * p - 165 * p ^ 2 + 50 * p ^ 3 - 23 * p ^ 4 =
      (-7 + 130 * (419 / 1000) - 165 * (419 / 1000) ^ 2 + 50 * (419 / 1000) ^ 3 - 23 * (419 / 1000) ^ 4) +
        (130 - 330 * (419 / 1000) + 150 * (419 / 1000) ^ 2 - 92 * (419 / 1000) ^ 3) * t +
        (-165 + 150 * (419 / 1000) - 138 * (419 / 1000) ^ 2) * t ^ 2 +
        (50 - 92 * (419 / 1000)) * t ^ 3 - 23 * t ^ 4 := by dsimp [t]; ring
  rw [heq]
  have ht_lo : -(4 / 1000 : ℝ) ≤ t := by dsimp [t]; linarith [hp.1]
  have ht_hi : t ≤ 4 / 1000 := by dsimp [t]; linarith [hp.2]
  have ht2 : t ^ 2 ≤ 16 / 1000000 := by nlinarith
  have ht3 : -(64 / 1000000000 : ℝ) ≤ t ^ 3 := by nlinarith [sq_nonneg (t + 4 / 1000)]
  have ht4 : t ^ 4 ≤ 256 / 1000000000000 := by nlinarith [sq_nonneg t]
  linarith

/-- **Non-asymptotic second-order central binomial score expansion (`Proposition j:external:binomial`):**
For every `p ∈ [1 / 5, 4 / 5]`, `1,000,000 ≤ n`, and `|(j : ℝ) - n * p| ≤ 2`,
the normalized positive-CDF score at `bernoulliSumAtom p n j` agrees with
`binomialFirstOrderCoeff p - binomialSecondOrderDeficit p (j - n * p) / (√(2π) p (1 - p) (p^2 + (1 - p)^2) n)`
up to at most `8000 / (n * √n)`. -/
theorem positiveCdfScore_standardizedBernoulli_atom_sub_secondOrder_le
    {p : ℝ} (hp : p ∈ Icc (1 / 5 : ℝ) (4 / 5)) {n j : ℕ} (hn : 1000000 ≤ n)
    (hδ : |(j : ℝ) - (n : ℝ) * p| ≤ 2) :
    |Mixture.positiveCdfScore
        (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
        n (bernoulliSumAtom p n j) -
      (binomialFirstOrderCoeff p -
        binomialSecondOrderDeficit p ((j : ℝ) - (n : ℝ) * p) /
          (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ))| ≤
      8000 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
  have hδ_b := abs_le.mp hδ
  have hbox := abs_positiveCdfScore_sub_secondOrder_of_box outerBoxCert outerBoxCert_valid
    hp (by omega) ⟨hδ_b.1, hδ_b.2⟩
  refine hbox.trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  norm_num [outerBoxCert, SecondOrderBoxCert.scoreErr, SecondOrderBoxCert.coreErr, prefactorErrConst]

/-- **Second-order asymptotic limit at `⌊n p⌋` (`Proposition j:external:binomial`):**
For every `p ∈ [1 / 5, 4 / 5]`,
`n * (binomialFirstOrderCoeff p - positiveCdfScore (standardizedBernoulli p _) n (bernoulliSumAtom p n ⌊n p⌋))`
minus `binomialSecondOrderDeficit p (⌊n p⌋ - n p) / (√(2π) p (1 - p) (p^2 + (1 - p)^2))`
converges to `0` as `n → ∞`. -/
theorem tendsto_mul_firstOrder_sub_positiveCdfScore
    {p : ℝ} (hp : p ∈ Icc (1 / 5 : ℝ) (4 / 5)) :
    Tendsto
      (fun n : ℕ =>
        (n : ℝ) *
          (binomialFirstOrderCoeff p -
            Mixture.positiveCdfScore
              (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
              n (bernoulliSumAtom p n (Nat.floor ((n : ℝ) * p)))) -
          binomialSecondOrderDeficit p ((Nat.floor ((n : ℝ) * p) : ℝ) - (n : ℝ) * p) /
            (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)))
      atTop (𝓝 0) := by
  have hzero : Tendsto (fun n : ℕ => 8000 * (1 / fourthSqrt n) ^ 8) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => 1 / fourthSqrt n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_fourthSqrt_atTop
    have h := (hinv.pow 8).const_mul 8000
    rwa [zero_pow (by norm_num : 8 ≠ 0), mul_zero] at h
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_ge_atTop 1000000] with n hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR_pos
  set k := Nat.floor ((n : ℝ) * p)
  have hk_le : (k : ℝ) ≤ (n : ℝ) * p := Nat.floor_le (by linarith [hp.1, mul_nonneg hnR_pos.le (show 0 ≤ p by linarith [hp.1])])
  have hk_gt : (n : ℝ) * p < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hδ : |(k : ℝ) - (n : ℝ) * p| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hbd := positiveCdfScore_standardizedBernoulli_atom_sub_secondOrder_le hp hn hδ
  rw [Real.norm_eq_abs]
  set S := Mixture.positiveCdfScore
    (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩) n (bernoulliSumAtom p n k)
  set D := binomialSecondOrderDeficit p ((k : ℝ) - (n : ℝ) * p) /
    (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2))
  have hrew :
      (n : ℝ) * (binomialFirstOrderCoeff p - S) - D =
        -(n : ℝ) * (S - (binomialFirstOrderCoeff p - D / (n : ℝ))) := by
    field_simp [hnR_pos.ne']; ring
  rw [hrew, abs_mul, abs_neg, abs_of_pos hnR_pos]
  calc (n : ℝ) * |S - (binomialFirstOrderCoeff p - D / (n : ℝ))|
      ≤ (n : ℝ) * (8000 / ((n : ℝ) * Real.sqrt (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hbd hnR_pos.le
    _ = 8000 * (1 / fourthSqrt n) ^ 8 := by
        rw [div_pow, one_pow, fourthSqrt_pow_eight]
        field_simp [hnR_pos.ne', hn_sqrt_pos.ne']

/-- **Quantitative strict central binomial upper bound (`Proposition j:external:binomial` for `n ≥ 1,000,000`):**
For all `p ∈ [1 / 5, 4 / 5]`, `1,000,000 ≤ n`, and `|(j : ℝ) - n * p| ≤ 2`,
`Mixture.positiveCdfScore (standardizedBernoulli p _) n (bernoulliSumAtom p n j) < esseenConstant - (1 / 500) / n`. -/
theorem positiveCdfScore_standardizedBernoulli_atom_lt_esseenConstant_sub
    {p : ℝ} (hp : p ∈ Icc (1 / 5 : ℝ) (4 / 5)) {n j : ℕ} (hn : 1000000 ≤ n)
    (hδ : |(j : ℝ) - (n : ℝ) * p| ≤ 2) :
    Mixture.positiveCdfScore
      (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      n (bernoulliSumAtom p n j) <
      esseenConstant - (1 / 500 : ℝ) / (n : ℝ) := by
  have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith only [hnR]
  have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.le_sqrt_of_sq_le (by linarith only [hnR])
  have hn_sqrt_pos : 0 < Real.sqrt (n : ℝ) := by linarith only [hsqrt_ge]
  set δ : ℝ := (j : ℝ) - (n : ℝ) * p
  have hδ_b := abs_le.mp hδ
  by_cases hp_in : p ∈ Icc (83 / 200 : ℝ) (423 / 1000)
  · -- Critical strip p ∈ [83/200, 423/1000]: 6-box δ partition
    have hc0_le := binomialFirstOrderCoeff_le_esseenConstant p
    have h2pi_hi : Real.sqrt (2 * Real.pi) < 251 / 100 := by
      have hsq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
      have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
      nlinarith [Real.sqrt_nonneg (2 * Real.pi)]
    obtain ⟨hv_lo, hv_hi, _, _, _, hp2q2_hi⟩ := inner_p_props p hp_in
    have hden_pos : 0 < Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2) := by
      have : 0 < p := by linarith [hp_in.1]
      have : 0 < 1 - p := by linarith [hp_in.2]
      have : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
      positivity
    have hden_le : Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2) ≤ 8 / 25 := by
      have h1 : Real.sqrt (2 * Real.pi) * (p * (1 - p)) ≤ (251 / 100) * (4941 / 10000) ^ 2 :=
        mul_le_mul h2pi_hi.le hv_hi (by linarith [hv_lo]) (by norm_num)
      calc Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)
          = (Real.sqrt (2 * Real.pi) * (p * (1 - p))) * (p ^ 2 + (1 - p) ^ 2) := by ring
        _ ≤ ((251 / 100) * (4941 / 10000) ^ 2) * (515 / 1000) :=
            mul_le_mul h1 hp2q2_hi (by positivity) (by norm_num)
        _ ≤ 8 / 25 := by norm_num
    have hdisc := inner_discriminant_ge hp_in
    have hcs := one_sub_mul_binomialSecondOrderDeficit p δ
    have hq_hi : 1 - p ≤ 117 / 200 := by linarith [hp_in.1]
    have hq_pos : 0 < 1 - p := by linarith [hp_in.2]
    have hfinish : ∀ (B : SecondOrderBoxCert) (def_lo : ℝ),
        B.p_lo = 83 / 200 → B.p_hi = 423 / 1000 →
        (B.Valid ∧ B.scoreErr / 1000 - def_lo / (8 / 25) < -(1 / 500)) →
        δ ∈ Icc B.d_lo B.d_hi → 0 < def_lo →
        def_lo ≤ binomialSecondOrderDeficit p δ →
        Mixture.positiveCdfScore
          (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
          n (bernoulliSumAtom p n j) < esseenConstant - (1 / 500 : ℝ) / (n : ℝ) := by
      rintro B def_lo hplo hphi ⟨hBv, hmargin⟩ hδm hdef_pos hdef_le
      have hpB : p ∈ Icc B.p_lo B.p_hi := by rwa [hplo, hphi]
      have hbox_abs := abs_positiveCdfScore_sub_secondOrder_of_box B hBv hpB (by omega) hδm
      have hbox := (abs_le.mp hbox_abs).2
      have hdef_div :
          def_lo / (8 / 25) ≤
            binomialSecondOrderDeficit p δ /
              (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) :=
        div_le_div₀ (hdef_pos.le.trans hdef_le) hdef_le hden_pos hden_le
      have herr_n : B.scoreErr / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ (B.scoreErr / 1000) / (n : ℝ) := by
        have hse_nn : 0 ≤ B.scoreErr := by
          have h1 := mul_le_mul_of_nonneg_right ((abs_nonneg _).trans hbox_abs)
            (show 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) by positivity)
          rwa [zero_mul, div_mul_cancel₀ _ (by positivity)] at h1
        rw [div_div, mul_comm 1000]
        exact div_le_div_of_nonneg_left hse_nn (by positivity)
          (mul_le_mul_of_nonneg_left hsqrt_ge hnR_pos.le)
      have hstrict : (B.scoreErr / 1000 - def_lo / (8 / 25)) / (n : ℝ) < -((1 / 500 : ℝ) / (n : ℝ)) := by
        rw [← neg_div]; exact div_lt_div_of_pos_right hmargin hnR_pos
      have hsub_div :
          (B.scoreErr / 1000) / (n : ℝ) -
            (binomialSecondOrderDeficit p δ /
              (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2))) / (n : ℝ) ≤
            (B.scoreErr / 1000 - def_lo / (8 / 25)) / (n : ℝ) := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith only [hdef_div]) hnR_pos.le
      dsimp [δ] at hsub_div
      calc Mixture.positiveCdfScore (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
              n (bernoulliSumAtom p n j)
          ≤ (binomialFirstOrderCoeff p -
              binomialSecondOrderDeficit p ((j : ℝ) - (n : ℝ) * p) /
                (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ)) +
            B.scoreErr / ((n : ℝ) * Real.sqrt (n : ℝ)) := sub_le_iff_le_add'.mp hbox
        _ ≤ esseenConstant +
            ((B.scoreErr / 1000) / (n : ℝ) -
              binomialSecondOrderDeficit p ((j : ℝ) - (n : ℝ) * p) /
                (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ)) := by
            have := add_le_add hc0_le herr_n
            linarith only [this]
        _ ≤ esseenConstant + (B.scoreErr / 1000 - def_lo / (8 / 25)) / (n : ℝ) :=
            add_le_add le_rfl hsub_div
        _ < esseenConstant - (1 / 500 : ℝ) / (n : ℝ) := by
            rw [sub_eq_add_neg]; exact add_lt_add_of_le_of_lt le_rfl hstrict
    rcases le_total δ (-(4 / 5 : ℝ)) with h1 | h1
    · refine hfinish _ (7 / 100) rfl rfl innerBox1_certs ⟨hδ_b.1, h1⟩ (by norm_num) ?_
      have hL : (1 - p) * δ + (5 - 7 * p + p ^ 2) / 12 ≤ -(27 / 100 : ℝ) := by
        nlinarith only [hp_in.1, hp_in.2, h1]
      have hL2 : (729 / 20000 : ℝ) ≤ ((1 - p) * δ + (5 - 7 * p + p ^ 2) / 12) ^ 2 / 2 := by
        nlinarith only [hL]
      rw [← mul_le_mul_iff_right₀ hq_pos]; linarith only [hcs, hL2, hdisc, hq_hi]
    rcases le_total δ (-(1 / 2 : ℝ)) with h2 | h2
    · refine hfinish _ (17 / 1000) rfl rfl innerBox2_certs ⟨h1, h2⟩ (by norm_num) ?_
      have hL : (1 - p) * δ + (5 - 7 * p + p ^ 2) / 12 ≤ -(1 / 10 : ℝ) := by
        nlinarith only [hp_in.1, hp_in.2, h2]
      have hL2 : (1 / 200 : ℝ) ≤ ((1 - p) * δ + (5 - 7 * p + p ^ 2) / 12) ^ 2 / 2 := by
        nlinarith only [hL]
      rw [← mul_le_mul_iff_right₀ hq_pos]; linarith only [hcs, hL2, hdisc, hq_hi]
    rcases le_total δ (-(1 / 4 : ℝ)) with h3 | h3
    · refine hfinish _ (21 / 2500) rfl rfl innerBox3_certs ⟨h2, h3⟩ (by norm_num) ?_
      have hL2 : 0 ≤ ((1 - p) * δ + (5 - 7 * p + p ^ 2) / 12) ^ 2 / 2 := by positivity
      rw [← mul_le_mul_iff_right₀ hq_pos]; linarith only [hcs, hL2, hdisc, hq_hi]
    rcases le_total δ (1 / 20 : ℝ) with h4 | h4
    · refine hfinish _ (98 / 10000) rfl rfl innerBox4_certs ⟨h3, h4⟩ (by norm_num) ?_
      have hL : (1 / 25 : ℝ) ≤ (1 - p) * δ + (5 - 7 * p + p ^ 2) / 12 := by
        nlinarith only [hp_in.1, hp_in.2, h3]
      have hL2 : (1 / 1250 : ℝ) ≤ ((1 - p) * δ + (5 - 7 * p + p ^ 2) / 12) ^ 2 / 2 := by
        nlinarith only [hL]
      rw [← mul_le_mul_iff_right₀ hq_pos]; linarith only [hcs, hL2, hdisc, hq_hi]
    rcases le_total δ (4 / 5 : ℝ) with h5 | h5
    · refine hfinish _ (9 / 200) rfl rfl innerBox5_certs ⟨h4, h5⟩ (by norm_num) ?_
      have hL : (21 / 100 : ℝ) ≤ (1 - p) * δ + (5 - 7 * p + p ^ 2) / 12 := by
        nlinarith only [hp_in.1, hp_in.2, h4]
      have hL2 : (441 / 20000 : ℝ) ≤ ((1 - p) * δ + (5 - 7 * p + p ^ 2) / 12) ^ 2 / 2 := by
        nlinarith only [hL]
      rw [← mul_le_mul_iff_right₀ hq_pos]; linarith only [hcs, hL2, hdisc, hq_hi]
    · refine hfinish _ (7 / 20) rfl rfl innerBox6_certs ⟨h5, hδ_b.2⟩ (by norm_num) ?_
      have hL : (16 / 25 : ℝ) ≤ (1 - p) * δ + (5 - 7 * p + p ^ 2) / 12 := by
        nlinarith only [hp_in.1, hp_in.2, h5]
      have hL2 : (128 / 625 : ℝ) ≤ ((1 - p) * δ + (5 - 7 * p + p ^ 2) / 12) ^ 2 / 2 := by
        nlinarith only [hL]
      rw [← mul_le_mul_iff_right₀ hq_pos]; linarith only [hcs, hL2, hdisc, hq_hi]
  · -- Off-critical region p ∉ [83/200, 423/1000]:
    have hp_off : p ≤ 83 / 200 ∨ 423 / 1000 ≤ p := by
      rcases lt_or_ge p (83 / 200) with hlt | hge
      · exact Or.inl hlt.le
      · exact Or.inr (le_of_not_ge fun hle => hp_in ⟨hge, hle⟩)
    have hc0_off := binomialFirstOrderCoeff_le_esseenConstant_sub_off_critical hp hp_off
    have h17_n : (17 / (n : ℝ)) ≤ 17 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
    have hdef_nn :
        0 ≤ binomialSecondOrderDeficit p δ /
          (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ) := by
      have hd_pos := binomialSecondOrderDeficit_ge_three_thousandths hp δ
      have : 0 < p := by linarith [hp.1]
      have : 0 < 1 - p := by linarith [hp.2]
      have : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (p - 1 / 2)]
      exact div_nonneg (div_nonneg (by linarith) (by positivity)) hnR_pos.le
    have hbd := (abs_le.mp (positiveCdfScore_standardizedBernoulli_atom_sub_secondOrder_le hp hn hδ)).2
    have h8_n : 8000 / ((n : ℝ) * Real.sqrt (n : ℝ)) ≤ 8 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hnR_pos]
      nlinarith only [hnR_pos, hsqrt_ge]
    have h8_sub : 8 / (n : ℝ) < 17 / (n : ℝ) - (1 / 500 : ℝ) / (n : ℝ) := by
      rw [← sub_div]; exact div_lt_div_of_pos_right (by norm_num) hnR_pos
    dsimp [δ] at hdef_nn
    calc Mixture.positiveCdfScore (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
            n (bernoulliSumAtom p n j)
        ≤ (binomialFirstOrderCoeff p -
            binomialSecondOrderDeficit p ((j : ℝ) - (n : ℝ) * p) /
              (Real.sqrt (2 * Real.pi) * p * (1 - p) * (p ^ 2 + (1 - p) ^ 2)) / (n : ℝ)) +
          8000 / ((n : ℝ) * Real.sqrt (n : ℝ)) := sub_le_iff_le_add'.mp hbd
      _ ≤ binomialFirstOrderCoeff p + 8 / (n : ℝ) :=
          add_le_add (sub_le_self _ hdef_nn) h8_n
      _ ≤ (esseenConstant - 17 / 1000000) + 8 / (n : ℝ) := add_le_add hc0_off le_rfl
      _ ≤ (esseenConstant - 17 / (n : ℝ)) + 8 / (n : ℝ) :=
          add_le_add (sub_le_sub_left h17_n esseenConstant) le_rfl
      _ < (esseenConstant - 17 / (n : ℝ)) + (17 / (n : ℝ) - (1 / 500 : ℝ) / (n : ℝ)) :=
          add_lt_add_of_le_of_lt le_rfl h8_sub
      _ = esseenConstant - (1 / 500 : ℝ) / (n : ℝ) := by ring

/-- Strict inequality `Mixture.positiveCdfScore (standardizedBernoulli p _) n (bernoulliSumAtom p n j) < esseenConstant`
across all `p ∈ [1 / 5, 4 / 5]`, `1,000,000 ≤ n`, and `|(j : ℝ) - n * p| ≤ 2`. -/
theorem positiveCdfScore_standardizedBernoulli_atom_lt_esseenConstant
    {p : ℝ} (hp : p ∈ Icc (1 / 5 : ℝ) (4 / 5)) {n j : ℕ} (hn : 1000000 ≤ n)
    (hδ : |(j : ℝ) - (n : ℝ) * p| ≤ 2) :
    Mixture.positiveCdfScore
      (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      n (bernoulliSumAtom p n j) < esseenConstant := by
  have h := positiveCdfScore_standardizedBernoulli_atom_lt_esseenConstant_sub hp hn hδ
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hpos : 0 < (1 / 500 : ℝ) / (n : ℝ) := div_pos (by norm_num) hnR_pos
  linarith

/-- **Step-interval strict reserve (`Proposition j:external:binomial` on `[a_{n,j}, a_{n,j+1})`):**
For all `p ∈ [1 / 5, 4 / 5]`, `1,000,000 ≤ n`, `|(j : ℝ) - n * p| ≤ 2`, and
`x ∈ Ico (bernoulliSumAtom p n j) (bernoulliSumAtom p n (j + 1))`,
`Mixture.positiveCdfScore (standardizedBernoulli p _) n x < esseenConstant - (1 / 500) / n`. -/
theorem positiveCdfScore_standardizedBernoulli_lt_on_Ico
    {p : ℝ} (hp : p ∈ Icc (1 / 5 : ℝ) (4 / 5)) {n j : ℕ} (hn : 1000000 ≤ n)
    (hδ : |(j : ℝ) - (n : ℝ) * p| ≤ 2)
    {x : ℝ} (hx : x ∈ Ico (bernoulliSumAtom p n j) (bernoulliSumAtom p n (j + 1))) :
    Mixture.positiveCdfScore
      (standardizedBernoulli p ⟨by linarith [hp.1], by linarith [hp.2]⟩)
      n x < esseenConstant - (1 / 500 : ℝ) / (n : ℝ) := by
  have hj_lt_n : j < n := by
    have hnR : (1000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hb := abs_le.mp hδ
    have hnp : (n : ℝ) * p ≤ (4 / 5 : ℝ) * (n : ℝ) := by
      calc (n : ℝ) * p ≤ (n : ℝ) * (4 / 5) := mul_le_mul_of_nonneg_left hp.2 (by linarith)
        _ = _ := by ring
    exact (Nat.cast_lt (α := ℝ)).mp (by linarith)
  exact (positiveCdfScore_standardizedBernoulli_le_left_atom
    ⟨by linarith [hp.1], by linarith [hp.2]⟩ hj_lt_n hx).trans_lt
    (positiveCdfScore_standardizedBernoulli_atom_lt_esseenConstant_sub hp hn hδ)

end BerryEsseen
