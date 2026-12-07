module

public import BerryEsseen.Assembly.Manuscript
public import BerryEsseen.Probability.BernoulliSharpness

/-!
# Conditional Final Assembly of Sharpness, Optimality, and Convergence

Combining the **unconditional** fixed-Bernoulli lower limit proved in
`BerryEsseen.Probability.BernoulliSharpness` with an **explicit** `SharpUpperBound`
hypothesis yields the remaining selected conclusions of the manuscript
(`Theorem j:main` and `Proposition j:external:limit`):

1. `constantOptimality_of_sharpUpperBound`: `SharpUpperBound → ConstantOptimality`
   (`IsLUB {c | ∃ n > 0, c = optimalConstant n} esseenConstant`).
2. `optimalConstantLimit_of_sharpUpperBound`: `SharpUpperBound → OptimalConstantLimit`
   (`Tendsto optimalConstant atTop (nhds esseenConstant)`).
3. `fullManuscriptStatement_of_sharpUpperBound`:
   `SharpUpperBound → FullManuscriptStatement`.
4. `tendsto_normalizedScore_Pstar_of_sharpUpperBound`:
   `SharpUpperBound → Tendsto (fun n => normalizedScore Pstar n) atTop (nhds esseenConstant)`,
   deriving the full Kolmogorov-distance limit (`main.tex`, eq. 260) by squeezing
   between the unconditional signed-threshold limit and the upper bound.

## Scope note

The signed-threshold limit `tendsto_positiveCdfScore_Pstar_floor` and the
asymptotic lower bounds in `BernoulliSharpness.lean` are **unconditional**.
All assembly theorems in this file retain `SharpUpperBound` (or its explicit
induction premises `base` and `weakStep`) as an explicit hypothesis; the finite
base across `n = 4..42` and weak propagation from `43` remain open obligations
before `SharpUpperBound` is discharged unconditionally.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open BerryEsseen.Mixture

namespace BerryEsseen

/-- Pointwise fixed-index consequence of `SharpUpperBound`: `optimalConstant n ≤ esseenConstant`
for every positive sample size `n`. -/
theorem optimalConstant_le_esseenConstant_of_sharpUpperBound
    (hUpper : SharpUpperBound) {n : ℕ} (hn : 0 < n) :
    optimalConstant n ≤ esseenConstant :=
  (fixedIndexUpperBound_iff_optimalConstant_le n hn esseenConstant).mp (hUpper n hn)

/-- **Optimality of `esseenConstant` (`ConstantOptimality`)** from `SharpUpperBound`
and the unconditional fixed-Bernoulli lower witness. No interchange of a supremum
over laws with a limit is needed. -/
theorem constantOptimality_of_sharpUpperBound (hUpper : SharpUpperBound) :
    ConstantOptimality := by
  constructor
  · rintro c ⟨n, hn, rfl⟩
    exact optimalConstant_le_esseenConstant_of_sharpUpperBound hUpper hn
  · intro b hb
    by_contra hlt
    have hlt' : b < esseenConstant := lt_of_not_ge hlt
    have hev :=
      (eventually_lt_optimalConstant_of_lt_esseenConstant hlt').and (eventually_gt_atTop 0)
    obtain ⟨n, hn_gt, hn_pos⟩ := hev.exists
    have hn_le : optimalConstant n ≤ b := hb ⟨n, hn_pos, rfl⟩
    linarith

/-- **Convergence `optimalConstant n → esseenConstant` (`OptimalConstantLimit`)**
from `SharpUpperBound` and the unconditional fixed-Bernoulli lower bound, via
squeeze on `atTop`. -/
theorem optimalConstantLimit_of_sharpUpperBound (hUpper : SharpUpperBound) :
    OptimalConstantLimit := by
  unfold OptimalConstantLimit
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact eventually_lt_optimalConstant_of_lt_esseenConstant ha
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (optimalConstant_le_esseenConstant_of_sharpUpperBound hUpper hn).trans_lt hb

/-- **Conditional final assembly (`SharpUpperBound → FullManuscriptStatement`):**
once `SharpUpperBound` is supplied, all three selected targets of the manuscript
(`SharpUpperBound ∧ ConstantOptimality ∧ OptimalConstantLimit`) hold. -/
theorem fullManuscriptStatement_of_sharpUpperBound (hUpper : SharpUpperBound) :
    FullManuscriptStatement :=
  ⟨hUpper,
   constantOptimality_of_sharpUpperBound hUpper,
   optimalConstantLimit_of_sharpUpperBound hUpper⟩

/-- Direct bridge from the finite base (`1..42`) and two-predecessor weak step (`≥ 43`)
to `FullManuscriptStatement`, combining `sharpUpperBound_of_base_and_weak_step` with
`fullManuscriptStatement_of_sharpUpperBound`. Both premises remain explicit obligations. -/
theorem fullManuscriptStatement_of_base_and_weak_step
    (base : ∀ n, 1 ≤ n → n ≤ 42 → optimalConstant n ≤ esseenConstant)
    (weakStep : ∀ n, 43 ≤ n →
      optimalConstant (n - 1) ≤ esseenConstant →
      optimalConstant (n - 2) ≤ esseenConstant →
      optimalConstant n ≤ esseenConstant) :
    FullManuscriptStatement :=
  fullManuscriptStatement_of_sharpUpperBound
    (sharpUpperBound_of_base_and_weak_step base weakStep)

/-- Squeeze derivation of the full fixed-law normalized-score limit from any eventual
upper bound `normalizedScore Pstar n ≤ esseenConstant`. -/
theorem tendsto_normalizedScore_Pstar_of_eventually_le
    (h : ∀ᶠ n : ℕ in atTop, normalizedScore Pstar n ≤ esseenConstant) :
    Tendsto (fun n : ℕ => normalizedScore Pstar n) atTop (nhds esseenConstant) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact eventually_lt_normalizedScore_Pstar_of_lt_esseenConstant ha
  · intro b hb
    filter_upwards [h] with n hn
    exact hn.trans_lt hb

/-- **Full fixed-law distance limit (`Proposition j:external:limit`, `main.tex` eq. 260):**
under `SharpUpperBound`, squeezing `normalizedScore Pstar n` between
`positiveCdfScore Pstar n (bernoulliSumAtom pstar n ⌊n * pstar⌋)` and `esseenConstant`
yields `√n * kolmogorovDistance Pstar n / thirdAbsoluteMoment Pstar → esseenConstant`. -/
theorem tendsto_normalizedScore_Pstar_of_sharpUpperBound (hUpper : SharpUpperBound) :
    Tendsto (fun n : ℕ => normalizedScore Pstar n) atTop (nhds esseenConstant) := by
  apply tendsto_normalizedScore_Pstar_of_eventually_le
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (normalizedScore_le_optimalConstant Pstar_standardized n).trans
    (optimalConstant_le_esseenConstant_of_sharpUpperBound hUpper hn)

/-- Equivalent unnormalized Kolmogorov-distance squeeze form of `Proposition j:external:limit`:
under `SharpUpperBound`, `√n * kolmogorovDistance Pstar n → esseenConstant * thirdAbsoluteMoment Pstar`. -/
theorem tendsto_sqrt_mul_kolmogorovDistance_Pstar_of_sharpUpperBound
    (hUpper : SharpUpperBound) :
    Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ) * kolmogorovDistance Pstar n)
      atTop (nhds (esseenConstant * thirdAbsoluteMoment Pstar)) := by
  have hrho_ne : thirdAbsoluteMoment Pstar ≠ 0 :=
    Pstar_standardized.thirdAbsoluteMoment_pos.ne'
  have h := (tendsto_normalizedScore_Pstar_of_sharpUpperBound hUpper).mul_const
    (thirdAbsoluteMoment Pstar)
  refine h.congr fun n => ?_
  unfold normalizedScore
  exact div_mul_cancel₀ _ hrho_ne

/-- Explicit radical-ratio form of `Proposition j:external:limit` (`main.tex`, eq. 260):
under `SharpUpperBound`,
`√n * kolmogorovDistance Pstar n → (2 - pstar) / (3 * √(2 π pstar qstar))`. -/
theorem tendsto_sqrt_mul_kolmogorovDistance_Pstar_eq_ratio_of_sharpUpperBound
    (hUpper : SharpUpperBound) :
    Tendsto
      (fun n : ℕ => Real.sqrt (n : ℝ) * kolmogorovDistance Pstar n)
      atTop
      (nhds ((2 - pstar) / (3 * Real.sqrt (2 * Real.pi * (pstar * qstar))))) := by
  have hrho_ne : rhoB pstar ≠ 0 := (rhoB_pos_of_mem_Ioo pstar_mem_Ioo).ne'
  have heq :
      esseenConstant * thirdAbsoluteMoment Pstar =
        (2 - pstar) / (3 * Real.sqrt (2 * Real.pi * (pstar * qstar))) := by
    rw [thirdAbsoluteMoment_Pstar, ← pstar_asymptotic_div_rhoB_eq_esseenConstant,
      div_mul_cancel₀ _ hrho_ne]
    rfl
  rw [← heq]
  exact tendsto_sqrt_mul_kolmogorovDistance_Pstar_of_sharpUpperBound hUpper

end BerryEsseen
