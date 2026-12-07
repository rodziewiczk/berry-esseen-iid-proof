module

public import BerryEsseen.Probability.AcquisitionSignedGrid
public import BerryEsseen.Probability.HighMomentInitialization
public import BerryEsseen.Analysis.AcquisitionFourierCells
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Threshold localization via the Gaussian phase

For a fixed candidate threshold `T`, the cost
`n (1-exp(-T²/(2n)))` increases with the index. Thus a single check at
the lower endpoint of an index range excludes all thresholds of absolute
value at least `T`. The positive conservation identity pays for the phase
before any defect or contact charge is used. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

private theorem phaseCost_mono_index {N n : ℝ} (hN : 0 < N) (hn : N ≤ n) (T : ℝ) :
    N*(1-Real.exp (-(T^2/(2*N)))) ≤ n*(1-Real.exp (-(T^2/(2*n)))) := by
  have hn' := lt_of_lt_of_le hN hn
  let a := N/n
  have ha : 0 ≤ a := div_nonneg hN.le hn'.le
  have hb : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one hn').mpr hn)
  have h := convexOn_exp.2 (mem_univ (-(T^2/(2*N)))) (mem_univ (0:ℝ)) ha hb
    (by ring : a+(1-a)=1)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have hc : a*(-(T^2/(2*N))) = -(T^2/(2*n)) := by
    dsimp [a]
    field_simp
  rw [hc] at h
  have h' := mul_le_mul_of_nonneg_left h hn'.le
  dsimp [a] at h'
  have hmul : n*(N/n) = N := by field_simp
  linarith only [h',hmul,congrArg (fun z => z*Real.exp (-(T^2/(2*N)))) hmul]

/-- Conservation prices the phase at its actual index. Division by the
third absolute moment loses no constant, even at zero excess. -/
theorem optimizer_phase_cost_lt_of_relative_remainder
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n:ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n:ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) {B : ℝ}
    (hR : conservationRemainder P n H (optimalConstant n) < B*thirdAbsoluteMoment P) :
    (4097/10000)*((n:ℝ)*(1-Real.exp (-(H^2/(2*(n:ℝ)))))) < B := by
  have hn' := Nat.cast_pos (α := ℝ).mpr hn
  let e := Real.exp (-(H^2/(2*(n:ℝ))))
  have hphase : 0 ≤ 1-e := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))
  have hex : 0 ≤ (n:ℝ)*(optimalConstant n-esseenConstant)*thirdAbsoluteMoment P := by
    positivity [sub_nonneg.mpr hC,hP.thirdAbsoluteMoment_pos]
  have hD : 0 ≤ (n:ℝ)*gaussianPDFReal 0 1 0*e*supportGapDefect P/6 := by
    positivity [gaussianPDFReal_nonneg 0 1 0,Real.exp_pos (-(H^2/(2*(n:ℝ)))),hP.supportGapDefect_nonneg]
  have hL : 0 ≤ (n:ℝ)*Real.sqrt (n:ℝ)*contactGapL P n H := by
    positivity [hP.contactGapL_nonneg n H]
  rw [conservation_positive_identity_of_attains hP n hn H hmax] at hR
  change _ + (n:ℝ)*esseenConstant*thirdAbsoluteMoment P*(1-e) +
    (n:ℝ)*gaussianPDFReal 0 1 0*e*supportGapDefect P/6 + _ < _ at hR
  have hp : (esseenConstant*((n:ℝ)*(1-e)))*thirdAbsoluteMoment P < B*thirdAbsoluteMoment P := by
    linarith only [hR,hex,hD,hL]
  have hl := lt_of_mul_lt_mul_right hp hP.thirdAbsoluteMoment_pos.le
  exact (mul_le_mul_of_nonneg_right certConstCE_lower.le
    (mul_nonneg hn'.le hphase)).trans_lt hl

/-- A relative cap on the actual conservation remainder gives a threshold
bound by a single scalar Gaussian comparison at the lower index `N`. -/
theorem optimizer_abs_threshold_lt_of_relative_phase_price
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n:ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n:ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n) {B N T : ℝ}
    (hR : conservationRemainder P n H (optimalConstant n) < B*thirdAbsoluteMoment P)
    (hN : 0 < N) (hNn : N ≤ (n:ℝ)) (hT : 0 ≤ T)
    (hgate : B ≤ (4097/10000)*N*(1-Real.exp (-(T^2/(2*N))))) :
    |H| < T := by
  have hn' := Nat.cast_pos (α := ℝ).mpr hn
  let e := Real.exp (-(H^2/(2*(n:ℝ))))
  have hl' := optimizer_phase_cost_lt_of_relative_remainder hP n hn H hmax hC hR
  change (4097/10000)*((n:ℝ)*(1-e)) < B at hl'
  by_contra! hge
  have hsq := pow_le_pow_left₀ hT hge 2
  rw [sq_abs] at hsq
  have hcost := phaseCost_mono_index hN hNn T
  have he : e ≤ Real.exp (-(T^2/(2*(n:ℝ)))) :=
    Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right hsq (by positivity)))
  have hlarge := mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) hn'.le
  linarith only [hgate,hl',hlarge,hcost]

private theorem phaseGate_of_series {N T B : ℝ} (hN : 0 < N)
    (h : B ≤ (4097/10000)*N*(1-1/(∑ i ∈ Finset.range 6, (T^2/(2*N))^i / i.factorial))) :
    B ≤ (4097/10000)*N*(1-Real.exp (-(T^2/(2*N)))) := by
  let x := T^2/(2*N)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have ht := Real.sum_le_exp_of_nonneg hx 6
  have hs : 0 < ∑ i ∈ Finset.range 6, x^i / i.factorial := by
    apply Finset.sum_pos'
    · intro _ _; positivity
    · exact ⟨0, by decide, by simp⟩
  have he : Real.exp (-x) ≤ 1/(∑ i ∈ Finset.range 6, x^i / i.factorial) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le hs ht
  exact h.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) (by positivity))

private theorem phaseGates :
    (47/5:ℝ) ≤ (4097/10000)*43*(1-Real.exp (-((81/10)^2/(2*43)))) ∧
    (44/5:ℝ) ≤ (4097/10000)*100*(1-Real.exp (-(7^2/(2*100)))) ∧
    (44/5:ℝ) ≤ (4097/10000)*201*(1-Real.exp (-((27/4)^2/(2*201)))) := by
  refine ⟨phaseGate_of_series (by norm_num) ?_,
    phaseGate_of_series (by norm_num) ?_,phaseGate_of_series (by norm_num) ?_⟩ <;>
    norm_num [Finset.sum_range_succ,Nat.factorial]

/-- The signed grid and the two Fourier intercepts control the price per unit
third absolute moment. This retains the cancellation by ρ when paying for
the phase and is also a usable bound on conservation itself. -/
theorem initialOptimizer_acquisition_relative_budgets
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n:ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n:ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    conservationRemainder P n H (optimalConstant n) < (47/5)*thirdAbsoluteMoment P ∧
    (100 ≤ n → conservationRemainder P n H (optimalConstant n) < (44/5)*thirdAbsoluteMoment P) := by
  obtain ⟨hr,_,_,hM,_,_,hc,_⟩ := initial_optimizer_bounds hP n hn H hmax hpred hC
  have hS := (initial_ae_abs_lt_of_pred_sharp hP n hn H hmax hr.le hpred hC).mono
    (fun _ hx => hx.le)
  have hR := hS.mono (fun _ hx => hx.trans (by norm_num : (96/25:ℝ) ≤ 4))
  have hM6 := hM.trans (by norm_num : 303147/54250 ≤ (6:ℝ))
  have hprice (K : ℝ) := hP.acquisition_signed_remainder_relative (K := K) n H _ hS hr
    ⟨certConstCE_lower.le.trans hC,hc.le⟩
  have hslope : (2/9)*|H| ≤ (1/4)*|H| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg H)
  constructor
  · have he := hP.acquisition_fourier_le_three hn H hR hM6 hr.le
    have h := (hprice 3 (he.trans (add_le_add_right hslope 3))).1
    linarith only [h]
  · intro h100
    have he := hP.acquisition_fourier_le_two h100 H hR hM6 hr.le
    have h := (hprice 2 (he.trans (add_le_add_right hslope 2))).2
    linarith only [h]

/-- Uniform localization of the raw threshold at every index of weak
induction, with smaller intervals from indices 100 and 201. -/
theorem initialOptimizer_acquisition_abs_threshold
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n:ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n:ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    |H| < 81/10 ∧ (100 ≤ n → |H| < 7) ∧ (201 ≤ n → |H| < 27/4) := by
  have hb := initialOptimizer_acquisition_relative_budgets hP n hn H hmax hpred hC
  have hloc (B N T : ℝ) := optimizer_abs_threshold_lt_of_relative_phase_price (B := B) (N := N) (T := T) hP n (by omega) H hmax hC
  refine ⟨hloc _ _ _ hb.1 (by norm_num) (by exact_mod_cast hn) (by norm_num) phaseGates.1, ?_, ?_⟩
  · intro h100
    exact hloc _ _ _ (hb.2 h100) (by norm_num) (by exact_mod_cast h100) (by norm_num) phaseGates.2.1
  · intro h201
    exact hloc _ _ _ (hb.2 (by omega)) (by norm_num) (by exact_mod_cast h201) (by norm_num) phaseGates.2.2

/-- A lower density bound for signed phase curvature. The two formulas
retain the explicit index so the lower bound approaches the Gaussian peak
as the index increases. -/
theorem initialOptimizer_acquisition_density_lower
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 43 ≤ n) (H : ℝ)
    (hmax : Real.sqrt (n:ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n:ℝ))) = optimalConstant n)
    (hpred : optimalConstant (n-1) ≤ esseenConstant) (hC : esseenConstant ≤ optimalConstant n) :
    (997/2500)*(1-94000/(4097*(n:ℝ))) < gaussianPDFReal 0 1 (H/Real.sqrt n) ∧
    (100 ≤ n → (997/2500)*(1-88000/(4097*(n:ℝ))) < gaussianPDFReal 0 1 (H/Real.sqrt n)) := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn0
  let e := Real.exp (-(H^2/(2*(n:ℝ))))
  have hphi : 997/2500 ≤ gaussianPDFReal 0 1 0 := by linarith only [certConstPhi0_lower]
  have hbudget := initialOptimizer_acquisition_relative_budgets hP n hn H hmax hpred hC
  have h (B : ℝ) (hB : conservationRemainder P n H (optimalConstant n) < B*thirdAbsoluteMoment P) :
      (997/2500)*(1-(10000*B)/(4097*(n:ℝ))) < gaussianPDFReal 0 1 (H/Real.sqrt n) := by
    have hp := optimizer_phase_cost_lt_of_relative_remainder hP n hn0 H hmax hC hB
    change (4097/10000)*((n:ℝ)*(1-e)) < B at hp
    have ha : 1-e < 10000*B/(4097*(n:ℝ)) :=
      (lt_div_iff₀ (by positivity)).mpr (by linarith only [hp])
    have hcmp := mul_lt_mul_of_pos_left (by linarith only [ha] : 1-10000*B/(4097*(n:ℝ)) < e)
      (by norm_num : (0:ℝ) < 997/2500)
    rw [gaussianPDFReal_normalized_threshold n hn0 H]
    exact hcmp.trans_le (mul_le_mul_of_nonneg_right hphi (Real.exp_pos _).le)
  exact ⟨by simpa only [show (10000:ℝ)*(47/5) = 94000 by norm_num] using h _ hbudget.1,
    fun h100 => by simpa only [show (10000:ℝ)*(44/5) = 88000 by norm_num] using h _ (hbudget.2 h100)⟩

end BerryEsseen
