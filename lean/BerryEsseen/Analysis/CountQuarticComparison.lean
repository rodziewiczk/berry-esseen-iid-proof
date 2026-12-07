module

public import BerryEsseen.Probability.CountCoupling
public import BerryEsseen.Analysis.BoundedNoiseComparison

/-!
# From coupled counts to the quartic loss

The reference position is `X + b`, where `X` is the centered noise and `b` is
the deterministic offset. The raw threshold is `b + u`; the phase variable
and all quartic moments therefore concern `X` and `u`, not the raw position.

The conclusions bound a finite weighted sum of actual closed-event
probabilities. Identifying that weighted sum with the CDF of the manuscript's
original iid sum remains a separate conditioning/mixture obligation.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace BerryEsseen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem measurable_referenceNoise {Z X : Ω → ℝ} {b : ℝ}
    (hZ : Measurable Z) (hRef : ∀ ω, Z ω = X ω + b) : Measurable X := by
  have he : X = fun ω => Z ω - b := by
    funext ω
    rw [hRef]
    ring
  rw [he]
  exact hZ.sub_const b

/-- The integrated staircase is the closed reference probability minus one,
plus the incoming floor. This identity includes atoms at the reference phase. -/
theorem integral_countStaircase_eq_closedReference {X : Ω → ℝ}
    (hX : Measurable X) (hInt : Integrable X μ) {c : ℝ}
    (hc : 0 < c) (R u : ℝ) :
    (∫ ω, -(if 0 < X ω - u then (1 : ℝ) else 0) +
      incomingFloorReward c R (X ω - u) ∂μ) =
    μ.real {ω | X ω ≤ u} - 1 +
      ∫ ω, incomingFloorReward c R (X ω - u) ∂μ := by
  have hshift : Integrable (fun ω => X ω - u) μ := hInt.sub (integrable_const u)
  have hneg : Integrable (fun ω => -(if 0 < X ω - u then (1 : ℝ) else 0)) μ :=
    (integrable_strictOutgoing hX u).neg
  have hfloor : Integrable (fun ω => incomingFloorReward c R (X ω - u)) μ :=
    integrable_incomingFloorReward hshift hc R
  rw [integral_add hneg hfloor,
    integral_neg, integral_strictOutgoing hX u,
    closedProbability_eq_one_sub_strict hX u]
  ring

/-- Coupling to the actual reference noise, with the deterministic offset
removed. Only a first moment is needed for this intermediate comparison. -/
theorem weighted_closedProbability_sub_le_reference
    (n k : ℕ) (w : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (X : Ω → ℝ) (b c R u : ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hw : ∀ j, j ≤ n → 0 ≤ w j)
    (hwk : 0 < w k) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hZ : ∀ j, Measurable (Z j)) (hRef : ∀ ω, Z k ω = X ω + b)
    (hInt : Integrable X μ)
    (hstep : ∀ᵐ ω ∂μ, ∀ j, j < n → c ≤ Z (j + 1) ω - Z j ω) :
    ((∑ j ∈ Finset.range (n + 1), w j * μ.real {ω | Z j ω ≤ b + u}) -
      ∑ j ∈ Finset.range (k + 1), w j) / w k ≤
      μ.real {ω | X ω ≤ u} - 1 +
        ∫ ω, incomingFloorReward c R (X ω - u) ∂μ := by
  have hX := measurable_referenceNoise (hZ k) hRef
  have hRefInt : Integrable (Z k) μ := by
    have he : Z k = fun ω => X ω + b := funext hRef
    rw [he]
    exact hInt.add (integrable_const b)
  have hi := weighted_closedProbability_sub_le_staircase n k w Z c R (b + u)
    hkn hc hw hwk hR hratio hZ hRefInt hstep
  have hdiff (ω : Ω) : Z k ω - (b + u) = X ω - u := by
    rw [hRef]
    ring
  simp_rw [hdiff] at hi
  rw [integral_countStaircase_eq_closedReference hX hInt hc R u] at hi
  exact hi

/-- The count comparison and quartic expectation combine into the phase loss.
The centered-noise moments are explicit assumptions; no moment acquisition is
hidden in this theorem. The phase input is the scalar bound `a * u ≤ f`. -/
theorem weighted_closedProbability_sub_le_phase_sub_loss
    (n k : ℕ) (w : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (b a c R A t u f : ℝ)
    (hkn : k ≤ n) (ha : 0 < a) (hc : 0 < c) (hw : ∀ j, j ≤ n → 0 ≤ w j)
    (hwk : 0 < w k) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hZ : ∀ j, Measurable (Z j)) (hRef : ∀ ω, Z k ω = X ω + b)
    (hstep : ∀ᵐ ω ∂μ, ∀ j, j < n → c ≤ Z (j + 1) ω - Z j ω)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0) (hA : 0 ≤ A)
    (hsecond : (∫ ω, X ω ^ 2 ∂μ) = t)
    (hthird : |∫ ω, X ω ^ 3 ∂μ| ≤ A * t)
    (hfourth : (∫ ω, X ω ^ 4 ∂μ) ≤ A ^ 2 * t + 3 * t ^ 2)
    (hf : a * u ≤ f) :
    ((∑ j ∈ Finset.range (n + 1), w j * μ.real {ω | Z j ω ≤ b + u}) -
      ∑ j ∈ Finset.range (k + 1), w j) / w k ≤
      f - quarticTailLoss a c R A t u := by
  have hX := measurable_referenceNoise (hZ k) hRef
  have hInt : Integrable X μ := by
    simpa only [pow_one] using
      integrable_pow_of_abs_fourth hX.aestronglyMeasurable hX4 1 (by norm_num)
  have hcount := weighted_closedProbability_sub_le_reference n k w Z X b c R u
    hkn hc hw hwk hR hratio hZ hRef hInt hstep
  have hquartic := closedProbability_floor_le_phase_sub_loss hX hX4 hcentered
    ha hc hR A t u f hA hsecond hthird hfourth hf
  linarith only [hcount, hquartic]

/-- Derivative bounds supply the signed phase scale in the complete weighted
count comparison. The raw threshold remains `b + u` throughout. -/
theorem weighted_closedProbability_sub_le_of_deriv_bounds
    (n k : ℕ) (w : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (X : Ω → ℝ)
    (b c R aLow aHigh A t u r : ℝ) (f : ℝ → ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hw : ∀ j, j ≤ n → 0 ≤ w j)
    (hwk : 0 < w k) (hR : 0 ≤ R) (hLow : 0 < aLow) (hHigh : 0 < aHigh)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hZ : ∀ j, Measurable (Z j)) (hRef : ∀ ω, Z k ω = X ω + b)
    (hstep : ∀ᵐ ω ∂μ, ∀ j, j < n → c ≤ Z (j + 1) ω - Z j ω)
    (hX4 : Integrable (fun ω => |X ω| ^ 4) μ)
    (hcentered : (∫ ω, X ω ∂μ) = 0) (hA : 0 ≤ A)
    (hsecond : (∫ ω, X ω ^ 2 ∂μ) = t)
    (hthird : |∫ ω, X ω ^ 3 ∂μ| ≤ A * t)
    (hfourth : (∫ ω, X ω ^ 4 ∂μ) ≤ A ^ 2 * t + 3 * t ^ 2)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hf : ContinuousOn f (Set.Icc (-r) r))
    (hdf : DifferentiableOn ℝ f (Set.Ioo (-r) r))
    (hderiv : ∀ x ∈ Set.Ioo (-r) r, aLow ≤ deriv f x ∧ deriv f x ≤ aHigh)
    (hf0 : f 0 = 0) :
    ((∑ j ∈ Finset.range (n + 1), w j * μ.real {ω | Z j ω ≤ b + u}) -
      ∑ j ∈ Finset.range (k + 1), w j) / w k ≤
      f u - quarticTailLoss (phaseSlope aLow aHigh u) c R A t u :=
  weighted_closedProbability_sub_le_phase_sub_loss n k w Z X b
    (phaseSlope aLow aHigh u) c R A t u (f u) hkn (phaseSlope_pos hLow hHigh)
    hc hw hwk hR hratio hZ hRef hstep hX4 hcentered hA hsecond hthird hfourth
    (phaseSlope_mul_le hr hu hf hdf hderiv hf0)

/-- For an actual finite independent bounded centered noise sum, all moment
and integrability requirements follow from the summand hypotheses. Spacing,
the reference-position identity, weights and phase bounds remain explicit. -/
theorem weighted_boundedNoise_closedProbability_sub_le
    {ι : Type*} (U : ι → Ω → ℝ) (s : Finset ι)
    (hInd : iIndepFun U μ) (hMeas : ∀ i, Measurable (U i))
    (hMean : ∀ i, (∫ ω, U i ω ∂μ) = 0)
    {A : ℝ} (hA : 0 ≤ A) (hBound : ∀ i, ∀ᵐ ω ∂μ, |U i ω| ≤ A)
    (n k : ℕ) (w : ℕ → ℝ) (Z : ℕ → Ω → ℝ) (b c R aLow aHigh u r : ℝ)
    (f : ℝ → ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hw : ∀ j, j ≤ n → 0 ≤ w j)
    (hwk : 0 < w k) (hR : 0 ≤ R) (hLow : 0 < aLow) (hHigh : 0 < aHigh)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hZ : ∀ j, Measurable (Z j))
    (hRef : ∀ ω, Z k ω = (∑ i ∈ s, U i ω) + b)
    (hstep : ∀ᵐ ω ∂μ, ∀ j, j < n → c ≤ Z (j + 1) ω - Z j ω)
    (hr : 0 ≤ r) (hu : u ∈ Set.Icc (-r) r)
    (hf : ContinuousOn f (Set.Icc (-r) r))
    (hdf : DifferentiableOn ℝ f (Set.Ioo (-r) r))
    (hderiv : ∀ x ∈ Set.Ioo (-r) r, aLow ≤ deriv f x ∧ deriv f x ≤ aHigh)
    (hf0 : f 0 = 0) :
    let W := fun ω => ∑ i ∈ s, U i ω
    let t := ∫ ω, W ω ^ 2 ∂μ
    ((∑ j ∈ Finset.range (n + 1), w j * μ.real {ω | Z j ω ≤ b + u}) -
      ∑ j ∈ Finset.range (k + 1), w j) / w k ≤
      f u - quarticTailLoss (phaseSlope aLow aHigh u) c R A t u := by
  let W := fun ω => ∑ i ∈ s, U i ω
  have hInt : Integrable W μ := by
    obtain ⟨_, hPowers, _, _⟩ :=
      BoundedNoise.independent_sum_moments U s hInd hMeas hMean hA hBound
    simpa only [pow_one] using hPowers 1
  have hcount := weighted_closedProbability_sub_le_reference n k w Z W b c R u
    hkn hc hw hwk hR hratio hZ hRef hInt hstep
  have hquartic := boundedNoise_closedProbability_floor_le U s hInd hMeas hMean hA hBound
    hc hR hLow hHigh u r f hr hu hf hdf hderiv hf0
  change μ.real {ω | W ω ≤ u} + (∫ ω, incomingFloorReward c R (W ω - u) ∂μ) ≤
    1 + f u - quarticTailLoss (phaseSlope aLow aHigh u) c R A (∫ ω, W ω ^ 2 ∂μ) u at hquartic
  dsimp only
  linarith only [hcount, hquartic]

end BerryEsseen
