module

public import BerryEsseen.Probability.CountCoupling
public import BerryEsseen.Probability.CommonNoise

/-!
# Coupling every count using the same two noise arrays

The positions at all counts are constructed from the same actual finite
arrays: the first `j` entries use label one and the others label zero.
The inward support bounds imply positive successor gaps. At the reference
count `k`, subtracting the threshold `k + u` leaves exactly `W_k - u`.

This pathwise coupling and its integration do not require independence.
Independence matters when deriving moments of the selected sum or identifying
its conditional law. Identifying the weighted CDF mixture below with the
original iid CDF remains a separate obligation.
-/

public section

noncomputable section

open MeasureTheory

namespace BerryEsseen

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The manuscript's count-staircase inequality for actual paired noise
arrays, with spacing and floor integrability derived from coordinate inputs.
The support bounds need hold only almost surely for each coordinate. -/
theorem commonNoise_weighted_closedProbability_sub_le_staircase
    (n k : ℕ) (w : ℕ → ℝ) (U₀ U₁ : Fin n → Ω → ℝ)
    (a₀ a₁ d₀ c R u : ℝ)
    (hkn : k ≤ n) (hc : 0 < c) (hd : a₀ + a₁ ≤ d₀) (hgap : c ≤ 1 - d₀)
    (hw : ∀ j, j ≤ n → 0 ≤ w j) (hwk : 0 < w k) (hR : 0 ≤ R)
    (hratio : ∀ j, k < j → j ≤ n → w j ≤ R * w k)
    (hMeas₀ : ∀ i, Measurable (U₀ i)) (hMeas₁ : ∀ i, Measurable (U₁ i))
    (hInt₀ : ∀ i, Integrable (U₀ i) μ) (hInt₁ : ∀ i, Integrable (U₁ i) μ)
    (hBound₀ : ∀ i, ∀ᵐ ω ∂μ, U₀ i ω ≤ a₀)
    (hBound₁ : ∀ i, ∀ᵐ ω ∂μ, -a₁ ≤ U₁ i ω) :
    let Z := fun j ω => commonCountPosition n j (fun i => U₀ i ω) (fun i => U₁ i ω)
    let W := fun ω => commonNoiseSum n k (fun i => U₀ i ω) (fun i => U₁ i ω)
    ((∑ j ∈ Finset.range (n + 1), w j * μ.real {ω | Z j ω ≤ (k : ℝ) + u}) -
      ∑ j ∈ Finset.range (k + 1), w j) / w k ≤
    ∫ ω, -(if 0 < W ω - u then (1 : ℝ) else 0) +
      incomingFloorReward c R (W ω - u) ∂μ := by
  let Z := fun j ω => commonCountPosition n j (fun i => U₀ i ω) (fun i => U₁ i ω)
  let W := fun ω => commonNoiseSum n k (fun i => U₀ i ω) (fun i => U₁ i ω)
  have hZm : ∀ j, Measurable (Z j) := fun j =>
    measurable_commonCountPosition hMeas₀ hMeas₁ j
  have hZi : Integrable (Z k) μ :=
    (integrable_const (k : ℝ)).add (integrable_commonNoiseSum hInt₀ hInt₁ k)
  have hb₀ : ∀ᵐ ω ∂μ, ∀ i, U₀ i ω ≤ a₀ := ae_all_iff.mpr hBound₀
  have hb₁ : ∀ᵐ ω ∂μ, ∀ i, -a₁ ≤ U₁ i ω := ae_all_iff.mpr hBound₁
  have hs : ∀ᵐ ω ∂μ, ∀ j, j < n → c ≤ Z (j + 1) ω - Z j ω := by
    filter_upwards [hb₀, hb₁] with ω hω₀ hω₁
    exact commonCountPosition_gap n (fun i => U₀ i ω) (fun i => U₁ i ω)
      hω₀ hω₁ hd hgap
  have hi := weighted_closedProbability_sub_le_staircase n k w Z c R ((k : ℝ) + u)
    hkn hc hw hwk hR hratio hZm hZi hs
  have he (ω : Ω) : Z k ω - ((k : ℝ) + u) = W ω - u := by
    dsimp only [Z, W, commonCountPosition]
    ring
  simp_rw [he] at hi
  exact hi

end BerryEsseen
