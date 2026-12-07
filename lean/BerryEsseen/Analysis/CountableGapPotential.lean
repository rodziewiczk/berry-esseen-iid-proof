module

public import BerryEsseen.Analysis.GapFamily

/-!
# Infinite gap-potential bounds

Every finite subfamily satisfies the previously proved gap-potential
inequality. A common integrable majorant therefore bounds all finite sums of
nonnegative charges, proving summability as well as the infinite inequality.
Signed charges use an absolute majorant. No convergence hypothesis is hidden
in the gap-family data.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

private theorem finite_tau_mul_eq {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (s : Finset ι) (F : ι → ℝ) :
    (∑ i : s, (G.toFinite s).tau i * F i) = ∑ i ∈ s, G.tau i * F i := by
  simp only [FiniteGapFamily.tau, GapFamily.toFinite, GapFamily.tau]
  exact Finset.sum_coe_sort s (fun i => zeroBiasDensity P (G.v i) * F i)

/-- An actual integrable nonnegative kernel controls both convergence and the
sum of nonnegative gap charges, for an arbitrary index type. -/
theorem GapFamily.summable_tau_mul_and_tsum_le_setIntegral
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {T : Set ℝ} (hT : MeasurableSet T)
    {g : ℝ → ℝ} {F : ι → ℝ}
    (hsub : ∀ i, Set.Ioo (G.u i) (G.v i) ⊆ T)
    (hg : ∀ t ∈ T, 0 ≤ g t)
    (hint : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * g t) T volume)
    (hF0 : ∀ i, 0 ≤ F i)
    (hF : ∀ i, F i ≤ ∫ t in G.u i..G.v i, g t) :
    Summable (fun i => G.tau i * F i) ∧
      (∑' i, G.tau i * F i) ≤ ∫ t in T, zeroBiasDensity P t * g t := by
  have hnonneg : ∀ i, 0 ≤ G.tau i * F i :=
    fun i => mul_nonneg (hP.zeroBiasDensity_nonneg _) (hF0 i)
  have hfinite (s : Finset ι) : (∑ i ∈ s, G.tau i * F i) ≤
      ∫ t in T, zeroBiasDensity P t * g t := by
    rw [← finite_tau_mul_eq G s F]
    exact (G.toFinite s).sum_tau_mul_le_setIntegral hP hT (fun i => hsub i)
      hg hint (fun i => hF i)
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

/-- Absolute domination gives convergence of signed gap charges and bounds
their absolute sum, including possible cancellation between gaps. -/
theorem GapFamily.summable_abs_tau_mul_and_tsum_le_setIntegral
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {T : Set ℝ} (hT : MeasurableSet T)
    {g : ℝ → ℝ} {F : ι → ℝ}
    (hsub : ∀ i, Set.Ioo (G.u i) (G.v i) ⊆ T)
    (hg : ∀ t ∈ T, 0 ≤ g t)
    (hint : IntegrableOn (fun t : ℝ => zeroBiasDensity P t * g t) T volume)
    (hF : ∀ i, |F i| ≤ ∫ t in G.u i..G.v i, g t) :
    Summable (fun i => |G.tau i * F i|) ∧
      (∑' i, |G.tau i * F i|) ≤ ∫ t in T, zeroBiasDensity P t * g t := by
  have h := G.summable_tau_mul_and_tsum_le_setIntegral hP hT hsub hg hint
    (fun i => abs_nonneg (F i)) hF
  have heq : (fun i => G.tau i * |F i|) = (fun i => |G.tau i * F i|) := by
    funext i
    rw [abs_mul, abs_of_nonneg (show 0 ≤ G.tau i from hP.zeroBiasDensity_nonneg (G.v i))]
  simpa only [heq] using h

/-- Global form of nonnegative kernel domination. -/
theorem GapFamily.summable_tau_mul_and_tsum_le_integral
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {g : ℝ → ℝ} {F : ι → ℝ}
    (hg : ∀ t, 0 ≤ g t)
    (hint : Integrable (fun t : ℝ => zeroBiasDensity P t * g t) volume)
    (hF0 : ∀ i, 0 ≤ F i)
    (hF : ∀ i, F i ≤ ∫ t in G.u i..G.v i, g t) :
    Summable (fun i => G.tau i * F i) ∧
      (∑' i, G.tau i * F i) ≤ ∫ t : ℝ, zeroBiasDensity P t * g t := by
  simpa only [setIntegral_univ] using
    G.summable_tau_mul_and_tsum_le_setIntegral hP MeasurableSet.univ
      (fun _ => Set.subset_univ _) (fun t _ => hg t) hint.integrableOn hF0 hF

/-- Positive-side potential domination, retaining the local derivative and
actual support hypotheses while deriving convergence. -/
theorem GapFamily.summable_tau_mul_and_tsum_le_pos_potential
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {b R : ℝ} (hb : 0 ≤ b) (hbR : b ≤ R)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ R)
    (hG : ∀ i, b ≤ G.u i ∧ G.v i ≤ R)
    {K K' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc b R, HasDerivAt K (K' t) t)
    (hK'_cont : ContinuousOn K' (Set.Icc b R))
    (hK'_nn : ∀ t ∈ Set.Icc b R, 0 ≤ K' t)
    {F : ι → ℝ} (hF0 : ∀ i, 0 ≤ F i)
    (hF : ∀ i, F i ≤ K (G.v i) - K (G.u i)) :
    Summable (fun i => G.tau i * F i) ∧
      (∑' i, G.tau i * F i) ≤
        ∫ x in Set.Ici b, x * (K x - K b) ∂(P : Measure ℝ) := by
  have hnonneg : ∀ i, 0 ≤ G.tau i * F i :=
    fun i => mul_nonneg (hP.zeroBiasDensity_nonneg _) (hF0 i)
  have hfinite (s : Finset ι) : (∑ i ∈ s, G.tau i * F i) ≤
      ∫ x in Set.Ici b, x * (K x - K b) ∂(P : Measure ℝ) := by
    rw [← finite_tau_mul_eq G s F]
    exact (G.toFinite s).sum_tau_mul_le_pos_potential hP hb hbR hR
      (fun i => hG i) hderiv hK'_cont hK'_nn (fun i => hF i)
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

/-- Signed positive-side charges are absolutely summable when their absolute
values are bounded by potential increments. -/
theorem GapFamily.summable_abs_tau_mul_and_tsum_le_pos_potential
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {b R : ℝ} (hb : 0 ≤ b) (hbR : b ≤ R)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → x ≤ R)
    (hG : ∀ i, b ≤ G.u i ∧ G.v i ≤ R)
    {K K' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc b R, HasDerivAt K (K' t) t)
    (hK'_cont : ContinuousOn K' (Set.Icc b R))
    (hK'_nn : ∀ t ∈ Set.Icc b R, 0 ≤ K' t)
    {F : ι → ℝ} (hF : ∀ i, |F i| ≤ K (G.v i) - K (G.u i)) :
    Summable (fun i => |G.tau i * F i|) ∧
      (∑' i, |G.tau i * F i|) ≤
        ∫ x in Set.Ici b, x * (K x - K b) ∂(P : Measure ℝ) := by
  have h := G.summable_tau_mul_and_tsum_le_pos_potential hP hb hbR hR hG
    hderiv hK'_cont hK'_nn (fun i => abs_nonneg (F i)) hF
  have heq : (fun i => G.tau i * |F i|) = (fun i => |G.tau i * F i|) := by
    funext i
    rw [abs_mul, abs_of_nonneg (show 0 ≤ G.tau i from hP.zeroBiasDensity_nonneg (G.v i))]
  simpa only [heq] using h

/-- Negative-side potential domination, with convergence derived from the
actual law and its one-sided support bound. -/
theorem GapFamily.summable_tau_mul_and_tsum_le_neg_potential
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -R ≤ x)
    (hG : ∀ i, -R ≤ G.u i ∧ G.v i ≤ -a)
    {K K' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a R, HasDerivAt K (K' t) t)
    (hK'_cont : ContinuousOn K' (Set.Icc a R))
    (hK'_nn : ∀ t ∈ Set.Icc a R, 0 ≤ K' t)
    {F : ι → ℝ} (hF0 : ∀ i, 0 ≤ F i)
    (hF : ∀ i, F i ≤ K (-G.u i) - K (-G.v i)) :
    Summable (fun i => G.tau i * F i) ∧
      (∑' i, G.tau i * F i) ≤
        ∫ x in Set.Iic (-a), (-x) * (K (-x) - K a) ∂(P : Measure ℝ) := by
  have hnonneg : ∀ i, 0 ≤ G.tau i * F i :=
    fun i => mul_nonneg (hP.zeroBiasDensity_nonneg _) (hF0 i)
  have hfinite (s : Finset ι) : (∑ i ∈ s, G.tau i * F i) ≤
      ∫ x in Set.Iic (-a), (-x) * (K (-x) - K a) ∂(P : Measure ℝ) := by
    rw [← finite_tau_mul_eq G s F]
    exact (G.toFinite s).sum_tau_mul_le_neg_potential hP ha haR hR
      (fun i => hG i) hderiv hK'_cont hK'_nn (fun i => hF i)
  exact ⟨summable_of_sum_le hnonneg hfinite, Real.tsum_le_of_sum_le hnonneg hfinite⟩

/-- Absolute domination by a reflected potential controls signed negative-side
charges without assuming convergence in advance. -/
theorem GapFamily.summable_abs_tau_mul_and_tsum_le_neg_potential
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {a R : ℝ} (ha : 0 ≤ a) (haR : a ≤ R)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), x < 0 → -R ≤ x)
    (hG : ∀ i, -R ≤ G.u i ∧ G.v i ≤ -a)
    {K K' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Set.Icc a R, HasDerivAt K (K' t) t)
    (hK'_cont : ContinuousOn K' (Set.Icc a R))
    (hK'_nn : ∀ t ∈ Set.Icc a R, 0 ≤ K' t)
    {F : ι → ℝ} (hF : ∀ i, |F i| ≤ K (-G.u i) - K (-G.v i)) :
    Summable (fun i => |G.tau i * F i|) ∧
      (∑' i, |G.tau i * F i|) ≤
        ∫ x in Set.Iic (-a), (-x) * (K (-x) - K a) ∂(P : Measure ℝ) := by
  have h := G.summable_tau_mul_and_tsum_le_neg_potential hP ha haR hR hG
    hderiv hK'_cont hK'_nn (fun i => abs_nonneg (F i)) hF
  have heq : (fun i => G.tau i * |F i|) = (fun i => |G.tau i * F i|) := by
    funext i
    rw [abs_mul, abs_of_nonneg (show 0 ≤ G.tau i from hP.zeroBiasDensity_nonneg (G.v i))]
  simpa only [heq] using h

/-- The outer-gap quadratic charges of arbitrary families satisfy the same
third-moment bounds as finite families. No fourth moment or support radius is
required, and each infinite sum is controlled through its finite subfamilies. -/
theorem StandardizedLaw.countable_outer_gapJ_bounds
    {P : ProbabilityMeasure ℝ} {ι_pos ι_neg : Type*}
    (hP : StandardizedLaw P) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0)
    (G_pos : GapFamily P ι_pos) (hG_pos : ∀ i, B ≤ G_pos.u i)
    (G_neg : GapFamily P ι_neg) (hG_neg : ∀ j, G_neg.v j ≤ -A) :
    G_pos.J ≤ centralTPos P B - 2 * B * centralRPos P B ∧
      G_neg.J ≤ centralTNeg P A - 2 * A * centralRNeg P A := by
  classical
  constructor
  · apply Real.tsum_le_of_sum_le
    · intro i
      exact mul_nonneg (hP.zeroBiasDensity_nonneg _) (sq_nonneg _)
    · intro s
      have h := (hP.outer_gapJ_bounds hA hB hgap (G_pos.toFinite s)
        (fun i => hG_pos i) (G_neg.toFinite ∅) (fun i => hG_neg i)).1
      change (∑ i : s, G_pos.charge i) ≤ _ at h
      rw [Finset.sum_coe_sort s G_pos.charge] at h
      exact h
  · apply Real.tsum_le_of_sum_le
    · intro i
      exact mul_nonneg (hP.zeroBiasDensity_nonneg _) (sq_nonneg _)
    · intro s
      have h := (hP.outer_gapJ_bounds hA hB hgap (G_pos.toFinite ∅)
        (fun i => hG_pos i) (G_neg.toFinite s) (fun i => hG_neg i)).2
      change (∑ i : s, G_neg.charge i) ≤ _ at h
      rw [Finset.sum_coe_sort s G_neg.charge] at h
      exact h

end BerryEsseen
