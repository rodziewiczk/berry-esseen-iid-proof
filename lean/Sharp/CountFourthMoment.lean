module

public import BerryEsseen.Probability.CommonNoiseVariance
public import Sharp.IndependentAddMoments

/-! Exact fixed-count moments. Extracted from CountCellCertificate at 7be87bb.
The same finite-set induction gives both integrability and the moments. -/
@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory ProbabilityTheory Set Filter
namespace Sharp.IidCounts

/-- Exact moments up to order `4` of `commonNoiseSum n k` under `pairedNoiseLaw ν₀ ν₁ n`
when `ν₀, ν₁` are centered and almost surely bounded (`main.tex`, lines 2920, 2935). -/
theorem commonNoiseSum_moments_up_to_four
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {A : ℝ}
    (hB₀ : ∀ᵐ x ∂ν₀, |x| ≤ A) (hB₁ : ∀ᵐ x ∂ν₁, |x| ≤ A)
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0) (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    (n k : ℕ) (hk : k ≤ n) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    let W := fun ω : Fin n → ℝ × ℝ =>
      commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)
    let w₀ := ∫ x : ℝ, x ^ 2 ∂ν₀
    let w₁ := ∫ x : ℝ, x ^ 2 ∂ν₁
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂ν₀
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂ν₁
    let m₄₀ := ∫ x : ℝ, x ^ 4 ∂ν₀
    let m₄₁ := ∫ x : ℝ, x ^ 4 ∂ν₁
    let V_k := (n - k : ℕ) * w₀ + (k : ℝ) * w₁
    (∀ p : ℕ, Integrable (fun ω => W ω ^ p) μ) ∧
      (∫ ω, W ω ∂μ) = 0 ∧
      (∫ ω, W ω ^ 2 ∂μ) = V_k ∧
      (∫ ω, W ω ^ 3 ∂μ) = (n - k : ℕ) * μ₀ + (k : ℝ) * μ₁ ∧
      (∫ ω, W ω ^ 4 ∂μ) =
        (n - k : ℕ) * m₄₀ + (k : ℝ) * m₄₁ +
          3 * (V_k ^ 2 - (n - k : ℕ) * w₀ ^ 2 - (k : ℝ) * w₁ ^ 2) := by
  dsimp only
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  let U : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω =>
    if i.val < k then (ω i).2 else (ω i).1
  have hUm : ∀ i, Measurable (U i) := fun i => by
    dsimp [U]
    split
    · exact measurable_snd.comp (measurable_pi_apply i)
    · exact measurable_fst.comp (measurable_pi_apply i)
  have hUind : iIndepFun U μ :=
    independent_selectedNoise (Mixture.pairedNoiseLaw_independent ν₀ ν₁ n) k
  have hUbdd : ∀ i, ∀ᵐ ω ∂μ, |U i ω| ≤ A := fun i => by
    dsimp [U]
    split
    · exact Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i hB₁
    · exact Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i hB₀
  have hUi_pow : ∀ (i : Fin n) (p : ℕ),
      (∫ ω, U i ω ^ p ∂μ) =
        if i.val < k then ∫ x : ℝ, x ^ p ∂ν₁ else ∫ x : ℝ, x ^ p ∂ν₀ := by
    intro i p
    dsimp [U]
    split
    · have hp_m := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x ^ p) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi; exact hi.symm
    · have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x ^ p) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi; exact hi.symm
  have hU0 : ∀ i, (∫ ω, U i ω ∂μ) = 0 := fun i => by
    simpa [pow_one, hMean₀, hMean₁] using hUi_pow i 1
  -- Exact induction over subsets `s : Finset (Fin n)` for 2nd, 3rd, and 4th moments.
  have hsub : ∀ s : Finset (Fin n),
      (∀ᵐ ω ∂μ, |∑ i ∈ s, U i ω| ≤ (s.card : ℝ) * A) ∧
        (∫ ω, (∑ i ∈ s, U i ω) ∂μ) = 0 ∧
        (∫ ω, (∑ i ∈ s, U i ω) ^ 2 ∂μ) = ∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂μ ∧
        (∫ ω, (∑ i ∈ s, U i ω) ^ 3 ∂μ) = ∑ i ∈ s, ∫ ω, U i ω ^ 3 ∂μ ∧
        (∫ ω, (∑ i ∈ s, U i ω) ^ 4 ∂μ) =
          (∑ i ∈ s, ∫ ω, U i ω ^ 4 ∂μ) +
            3 * ((∑ i ∈ s, ∫ ω, U i ω ^ 2 ∂μ) ^ 2 -
              ∑ i ∈ s, (∫ ω, U i ω ^ 2 ∂μ) ^ 2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨hsb, hs1, hs2, hs3, hs4⟩ := ih
      have hind_is : IndepFun (U i) (fun ω => ∑ j ∈ s, U j ω) μ := by
        have hsum_fn : (fun ω => ∑ j ∈ s, U j ω) = ∑ j ∈ s, U j := by
          funext ω; simp [Finset.sum_apply]
        rw [hsum_fn]
        exact (hUind.indepFun_finsetSum_of_notMem hUm hi).symm
      have hSm : Measurable (fun ω => ∑ j ∈ s, U j ω) :=
        s.measurable_sum fun j _ => hUm j
      have hmom := BoundedNoise.independent_add_moments hind_is (hUm i) hSm
        (hUbdd i) hsb (hU0 i) hs1
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · filter_upwards [hUbdd i, hsb] with ω hωi hωs
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        calc
          |U i ω + ∑ j ∈ s, U j ω| ≤ |U i ω| + |∑ j ∈ s, U j ω| := abs_add_le _ _
          _ ≤ A + (s.card : ℝ) * A := add_le_add hωi hωs
          _ = ((s.card + 1 : ℕ) : ℝ) * A := by push_cast; ring
      · simp_rw [Finset.sum_insert hi]
        have hiU : Integrable (U i) μ := by
          refine (integrable_const A).mono' (hUm i).aestronglyMeasurable ?_
          filter_upwards [hUbdd i] with ω hω; simpa using hω
        have hiS : Integrable (fun ω => ∑ j ∈ s, U j ω) μ := by
          refine (integrable_const ((s.card : ℝ) * A)).mono' hSm.aestronglyMeasurable ?_
          filter_upwards [hsb] with ω hω; simpa using hω
        rw [integral_add hiU hiS, hU0 i, hs1, add_zero]
      · simp_rw [Finset.sum_insert hi]
        rw [hmom.1, hs2]
      · simp_rw [Finset.sum_insert hi]
        rw [hmom.2.1, hs3]
      · simp_rw [Finset.sum_insert hi]
        rw [hmom.2.2, hs4, hs2]
        ring
  obtain ⟨hbound, hW0, h2_u, h3_u, h4_u⟩ := hsub Finset.univ
  have hsum_2 : (∑ i : Fin n, ∫ ω, U i ω ^ 2 ∂μ) =
      (n - k : ℕ) * (∫ x : ℝ, x ^ 2 ∂ν₀) + (k : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₁) := by
    simp_rw [hUi_pow _ 2]
    exact Mixture.sum_count_values n k hk _ _
  have hsum_2sq : (∑ i : Fin n, (∫ ω, U i ω ^ 2 ∂μ) ^ 2) =
      (n - k : ℕ) * (∫ x : ℝ, x ^ 2 ∂ν₀) ^ 2 + (k : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₁) ^ 2 := by
    have hsq_ite : ∀ i : Fin n,
        (∫ ω, U i ω ^ 2 ∂μ) ^ 2 =
          if i.val < k then (∫ x : ℝ, x ^ 2 ∂ν₁) ^ 2 else (∫ x : ℝ, x ^ 2 ∂ν₀) ^ 2 := by
      intro i; rw [hUi_pow i 2]; split <;> rfl
    simp_rw [hsq_ite]
    exact Mixture.sum_count_values n k hk _ _
  have hsum_3 : (∑ i : Fin n, ∫ ω, U i ω ^ 3 ∂μ) =
      (n - k : ℕ) * (∫ x : ℝ, x ^ 3 ∂ν₀) + (k : ℝ) * (∫ x : ℝ, x ^ 3 ∂ν₁) := by
    simp_rw [hUi_pow _ 3]
    exact Mixture.sum_count_values n k hk _ _
  have hsum_4 : (∑ i : Fin n, ∫ ω, U i ω ^ 4 ∂μ) =
      (n - k : ℕ) * (∫ x : ℝ, x ^ 4 ∂ν₀) + (k : ℝ) * (∫ x : ℝ, x ^ 4 ∂ν₁) := by
    simp_rw [hUi_pow _ 4]
    exact Mixture.sum_count_values n k hk _ _
  have hWm : Measurable (fun ω => ∑ i : Fin n, U i ω) :=
    Finset.univ.measurable_sum fun i _ => hUm i
  refine ⟨BoundedNoise.integrable_pow_of_abs_le hWm hbound, hW0, ?_, ?_, ?_⟩
  · change (∫ ω, (∑ i : Fin n, U i ω) ^ 2 ∂μ) = _
    rw [h2_u, hsum_2]
  · change (∫ ω, (∑ i : Fin n, U i ω) ^ 3 ∂μ) = _
    rw [h3_u, hsum_3]
  · change (∫ ω, (∑ i : Fin n, U i ω) ^ 4 ∂μ) = _
    rw [h4_u, hsum_4, hsum_2, hsum_2sq]
    ring

end Sharp.IidCounts
