module

public import BerryEsseen.Probability.ConditionalThirdMoments
public import BerryEsseen.Probability.BoundedNoiseMoments
public import BerryEsseen.Probability.CantelliBound
public import BerryEsseen.Analysis.HankelAndCubicLoss
public import BerryEsseen.Analysis.SignMassAndInwardBounds
public import BerryEsseen.Analysis.ConditionalPricing

/-!
# Common count comparison and whole-cell count certificate (`j:finite:finite-counts`)

This file formalizes the complete analytic and probabilistic foundation of
Section `j:finite:finite-counts` (`main.tex`, lines 2905–3059) for actual standardized
Borel probability laws `P : ProbabilityMeasure ℝ` (retaining full atom generality at `0`
and at the sum threshold `H`):

1. **Exact conditioning, outgoing-strict / incoming-closed count bound, and common moments
   (`j:finite:count-identity`, `j:finite:count-bound`, `main.tex` lines 2908–2930):**
   - `rawSumCDF_eq_signCount_sum`: `rawSumCDF P n H = ∑_{j=0}^n b_j P(W_j ≤ k + u - j)`.
   - `rawSumCDF_le_signCount_outgoing_incoming`:
     `rawSumCDF P n H ≤ ∑_{j=0}^k b_j - b_k P(W_k > u) + ∑_{j=k+1}^n b_j P(W_j ≤ u - (j - k))`.
   - Common marginal moment identities for `ρ h^3`, `γ h^3`, `β h^2`, and `m = v / √(v + s)`.

2. **Centered bounded random variable moment inequalities (`j:finite:conditional-moments`,
   `main.tex` lines 2921–2925):**
   - `centered_bounded_moments`: for centered `T ∈ [-L, R]` a.e. (`0 ≤ L`, `0 ≤ R`),
     `w ≤ L R`, `(L = 0 → w = 0)`, `(0 < L → w^2 / L - L w ≤ E[T^3])`,
     `(R = 0 → w = 0)`, `(0 < R → E[T^3] ≤ R w - w^2 / R)`, and
     `E[T^4] ≤ (R - L) E[T^3] + L R w`.

3. **Outgoing lower bounds (`main.tex` lines 2932–2940):**
   - Global quartic `outgoingQuarticG a x = x (x + a)^2 (2 a - x) ≤ K a^4 1_{x > 0}`
     (`K = 9 / 4 + 3 √3 / 2`, `a > 0`), exact moments `E[W_k^3]`, `E[W_k^4]`, and
     `prob_gt_ge_outgoingQuartic`.
   - Single-event witness lower bound `prob_commonNoiseSum_gt_ge_single_event`.

4. **Incoming upper bounds (`main.tex` lines 2941–2956):**
   - Cantelli bound `prob_commonNoiseSum_le_cantelli`.
   - One-sided variance MGF bound `integral_exp_mul_le_oneSidedMgfM` (`j:finite:one-sided-mgf`),
     derivative/monotonicity/concavity tangent bound `oneSidedMgfM_mono_and_tangent`, and
     Chernoff product bound `prob_commonNoiseSum_le_chernoff_oneSidedMgfM`.
   - Convex secant cubic MGF bound `exp_le_cubic_secant` and weighted AM–GM pivot bound
     `weighted_pow_amgm_pivots`.

5. **Fractional vertex bound, binomial endpoint minimum, root-covering gate, and
   Proposition `j:finite:count-cell` (`main.tex` lines 2958–2995):**
   - `div_le_sup_vertices_of_convex_comb` (`j:finite:normalized-vertex`),
   - `binomial_term_ge_min_endpoints`,
   - `exists_count_and_phase_of_gates`,
   - `whole_cell_count_certificate` (**Proposition `j:finite:count-cell`**).

6. **Necessary count-domain filters (`j:finite:filters`, `main.tex` lines 2997–3059):**
   - `physical_defect_halfplane` (`j:finite:defect-halfplane`, including `σ ≤ √10` monotonicity),
   - `physical_defect_sharp_scalar` (`j:finite:defect-sharp`) and vertex minimum of
     `inwardConcaveF`,
   - `common_inward_rho_lower_bound` (`j:finite:common-inward`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators NNReal ENNReal

namespace BerryEsseen

private theorem integrable_add_pt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ :=
  (hf.add hg).congr (Eventually.of_forall fun _ => rfl)

private theorem integral_add_pt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, (f x + g x) ∂μ) = (∫ x, f x ∂μ) + (∫ x, g x ∂μ) :=
  integral_add hf hg

private theorem integral_lin3_cc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (c₁ c₂ c₃ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
  have h12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    integrable_add_pt (h₁.const_mul c₁) (h₂.const_mul c₂)
  rw [integral_add_pt h12 (h₃.const_mul c₃),
    integral_add_pt (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul, integral_const_mul]

private theorem integral_lin4_cc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (c₁ c₂ c₃ c₄ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) +
        c₃ * (∫ x, f₃ x ∂μ) + c₄ * (∫ x, f₄ x ∂μ) := by
  have h12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    integrable_add_pt (h₁.const_mul c₁) (h₂.const_mul c₂)
  have h123 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) μ :=
    integrable_add_pt h12 (h₃.const_mul c₃)
  rw [integral_add_pt h123 (h₄.const_mul c₄), integral_lin3_cc h₁ h₂ h₃, integral_const_mul]

private theorem sq_cube_zero_of_ae_zero_cc {ν : Measure ℝ} (hz : ∀ᵐ u ∂ν, u = 0) :
    (∫ u : ℝ, u ^ 2 ∂ν) = 0 ∧ (∫ u : ℝ, u ^ 3 ∂ν) = 0 := by
  have h2 : (fun u : ℝ => u ^ 2) =ᵐ[ν] (fun _ => (0 : ℝ)) :=
    hz.mono fun u hu => by simp [hu]
  have h3 : (fun u : ℝ => u ^ 3) =ᵐ[ν] (fun _ => (0 : ℝ)) :=
    hz.mono fun u hu => by simp [hu]
  exact ⟨by rw [integral_congr_ae h2, integral_zero],
    by rw [integral_congr_ae h3, integral_zero]⟩

private theorem ae_ball_finset_cc {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {P : ι → Ω → Prop} (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, P i ω) :
    ∀ᵐ ω ∂μ, ∀ i ∈ s, P i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)] with ω hωa hωs i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact hωa
    · exact hωs i his

private theorem prod_nonneg_cc {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_nonneg (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem prod_le_prod_nonneg_cc {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs_nn : 0 ≤ ∏ i ∈ s, f i :=
      prod_nonneg_cc s fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    exact mul_le_mul hfga
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      hs_nn (hfa.trans hfga)

/-! ## 1. Sign Scale `h`, Exact Conditioning, Count Inequality, and Common Moments -/

/-- Inverse sign-gap scale `h = 1 / ℓ = 1 / signGap P` (`main.tex`, line 2908). -/
def signScaleH (P : ProbabilityMeasure ℝ) : ℝ :=
  1 / Mixture.signGap P

/-- Binomial count weight `b_j(p) = C(n, j) p^j (1 - p)^{n - j}` (`main.tex`, line 2912). -/
def signBinomWeight (n : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  (Nat.choose n j : ℝ) * p ^ j * (1 - p) ^ (n - j)

theorem signBinomWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : ℕ) :
    0 ≤ signBinomWeight n p j := by
  unfold signBinomWeight
  have h1mp : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

theorem signScaleH_pos {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    0 < signScaleH P :=
  one_div_pos.mpr (Mixture.signGap_pos hP)

theorem signScaleH_mul_signGap {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    signScaleH P * Mixture.signGap P = 1 :=
  one_div_mul_cancel (Mixture.signGap_pos hP).ne'

theorem signScaleH_eq_sqrt_totalVariance {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    signScaleH P = Real.sqrt (Mixture.signTotalVariance P) := by
  unfold signScaleH
  rw [Mixture.signGap_eq_inv_sqrt hP, one_div, inv_inv]

theorem signScaleH_sq_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    (signScaleH P) ^ 2 = Mixture.signTotalVariance P := by
  rw [signScaleH_eq_sqrt_totalVariance hP]
  unfold Mixture.signTotalVariance
  exact Real.sq_sqrt (Mixture.signTotalVariance_pos hP).le

/-- Exact relation `halfAbsMean P = p (1 - p) * signGap P = p (1 - p) / signScaleH P`
(`h = p q / m`, `main.tex`, line 2908). -/
theorem halfAbsMean_eq_pq_div_signScaleH {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    halfAbsMean P = p * (1 - p) / signScaleH P ∧
      signScaleH P = p * (1 - p) / halfAbsMean P := by
  dsimp only
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  have hq : (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p := by linarith
  have hpos_int :
      halfAbsMean P =
        p * ∫ x : ℝ, x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ) := by
    unfold halfAbsMean
    rw [← Mixture.mass_smul_partitionComponent P (Ioi 0),
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hmean1 :
      (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) =
        Mixture.signGap P * (1 - p) := by
    have hc :
        (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) =
          Mixture.signCenter P + Mixture.signGap P := by
      unfold Mixture.signGap; ring
    rw [hc, Mixture.signCenter_eq_neg_gap_mul_prob hP]; ring
  have hm_eq : halfAbsMean P = p * (1 - p) / signScaleH P := by
    rw [hpos_int, hmean1]
    unfold signScaleH
    have hd := (Mixture.signGap_pos hP).ne'
    field_simp [hd]
  refine ⟨hm_eq, ?_⟩
  have hh_pos := (signScaleH_pos hP).ne'
  have hm_pos := hP.halfAbsMean_pos.ne'
  rw [eq_div_iff hm_pos]
  have := (eq_div_iff hh_pos).mp hm_eq
  linarith

/-- **Exact sign-count conditioning identity (`j:finite:count-identity`, `main.tex` line 2915):**
for every `StandardizedLaw P`, sample size `n`, and threshold `H`, with
`p = (P (Ioi 0) : ℝ)`, `h = signScaleH P`, and `z = n p + h H`,
`rawSumCDF P n H = ∑_{j=0}^n b_j P(W_j ≤ z - j)`, retaining all atoms of `P` and `S_n`. -/
theorem rawSumCDF_eq_signCount_sum {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (H : ℝ) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let z := (n : ℝ) * p + signScaleH P * H
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
    rawSumCDF P n H =
      ∑ j ∈ Finset.range (n + 1),
        signBinomWeight n p j *
          μ_pair.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ z - (j : ℝ)} := by
  dsimp only
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  have hq : (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - p := by linarith
  have hd_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  have hmix := Mixture.original_iid_closedProbability_commonNoise
    P (Ioi (0 : ℝ)) measurableSet_Ioi (Mixture.signCenter P) (Mixture.signGap P) hd_pos n H
  dsimp only at hmix
  have hnu₀ :
      Mixture.partitionNoise P (Ioi (0 : ℝ))ᶜ (Mixture.signCenter P) (Mixture.signGap P) =
        Mixture.negativeSignNoise P := rfl
  have hnu₁ :
      Mixture.partitionNoise P (Ioi (0 : ℝ)) (Mixture.signCenter P + Mixture.signGap P)
          (Mixture.signGap P) =
        Mixture.positiveSignNoise P := rfl
  rw [hnu₀, hnu₁] at hmix
  unfold rawSumCDF
  rw [hmix]
  have hthr : (H - (n : ℝ) * Mixture.signCenter P) / Mixture.signGap P =
      (n : ℝ) * p + signScaleH P * H := by
    rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
    unfold signScaleH
    field_simp [hd_pos.ne']
    ring
  refine Finset.sum_congr rfl fun j _ => ?_
  have hbw : (Mixture.binomialWeight n (P (Ioi (0 : ℝ))ᶜ) (P (Ioi (0 : ℝ))) j : ℝ) =
      signBinomWeight n p j := by
    unfold Mixture.binomialWeight signBinomWeight
    push_cast
    rw [hq]
  rw [hbw, hthr]
  congr 1
  congr 1
  ext ω
  simp only [mem_ofPred_eq, commonCountPosition]
  constructor <;> intro hle <;> linarith

/-- **Outgoing-strict / incoming-closed count inequality (`j:finite:count-bound`, `main.tex` line 2916):**
for every `StandardizedLaw P`, `k ≤ n`, and `H, u : ℝ` with `n p + h H = k + u`,
`rawSumCDF P n H ≤ ∑_{j=0}^k b_j - b_k P(W_k > u) + ∑_{j=k+1}^n b_j P(W_j ≤ u - (j - k))`,
retaining arbitrary atoms at `0` and at the threshold `u`. -/
theorem rawSumCDF_le_signCount_outgoing_incoming {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {n k : ℕ} (hk : k ≤ n) {H u : ℝ}
    (hku : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
    rawSumCDF P n H ≤
      (∑ j ∈ Finset.range (k + 1), signBinomWeight n p j) -
        signBinomWeight n p k *
          μ_pair.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} +
        ∑ j ∈ Finset.Ico (k + 1) (n + 1),
          signBinomWeight n p j *
            μ_pair.real
              {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
                u - ((j : ℝ) - (k : ℝ))} := by
  dsimp only
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  let W : ℕ → (Fin n → ℝ × ℝ) → ℝ := fun j ω =>
    commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : (P (Ioi (0 : ℝ)) : ℝ) = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hbw_nn : ∀ j, 0 ≤ signBinomWeight n p j :=
    fun j => signBinomWeight_nonneg hp_ioo.1.le hp_ioo.2.le j
  rw [rawSumCDF_eq_signCount_sum hP n H]
  rw [hku, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_succ hk)]
  have hinc_eq :
      (∑ j ∈ Finset.Ico (k + 1) (n + 1),
          signBinomWeight n p j * μ_pair.real {ω | W j ω ≤ (k : ℝ) + u - (j : ℝ)}) =
        ∑ j ∈ Finset.Ico (k + 1) (n + 1),
          signBinomWeight n p j * μ_pair.real {ω | W j ω ≤ u - ((j : ℝ) - (k : ℝ))} := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub : (k : ℝ) + u - (j : ℝ) = u - ((j : ℝ) - (k : ℝ)) := by ring
    rw [hsub]
  rw [hinc_eq]
  refine add_le_add_left ?_ _
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow_le :
      (∑ j ∈ Finset.range k,
          signBinomWeight n p j * μ_pair.real {ω | W j ω ≤ (k : ℝ) + u - (j : ℝ)}) ≤
        ∑ j ∈ Finset.range k, signBinomWeight n p j := by
    refine Finset.sum_le_sum fun j _ => ?_
    calc
      signBinomWeight n p j * μ_pair.real {ω | W j ω ≤ (k : ℝ) + u - (j : ℝ)}
        ≤ signBinomWeight n p j * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (hbw_nn j)
      _ = signBinomWeight n p j := mul_one _
  have hk_eq :
      μ_pair.real {ω | W k ω ≤ (k : ℝ) + u - (k : ℝ)} =
        1 - μ_pair.real {ω | u < W k ω} := by
    have hsub : (k : ℝ) + u - (k : ℝ) = u := by ring
    rw [hsub]
    have hWm : Measurable (W k) :=
      measurable_commonNoiseSum
        (fun i => measurable_fst.comp (measurable_pi_apply i))
        (fun i => measurable_snd.comp (measurable_pi_apply i)) k
    exact closedProbability_eq_one_sub_strict hWm u
  rw [hk_eq]
  linarith

/-- Common third absolute moment identity (`main.tex`, line 2927):
`ρ h^3 = v (1 - 2 v) + 3 v (s_0 + s_1) - q μ_0 + p μ_1`. -/
theorem rho_mul_signScaleH_cube_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let v := p * q
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    thirdAbsoluteMoment P * (signScaleH P) ^ 3 =
      v * (1 - 2 * v) + 3 * v * (s₀ + s₁) - q * μ₀ + p * μ₁ := by
  dsimp only
  have h := Mixture.thirdAbsoluteMoment_div_signGap_cube hP
  dsimp only at h
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hq : (P (Ioi (0 : ℝ))ᶜ : ℝ) = 1 - (P (Ioi (0 : ℝ)) : ℝ) := by linarith
  rw [hq] at h
  unfold signScaleH
  have hlhs :
      thirdAbsoluteMoment P * (1 / Mixture.signGap P) ^ 3 =
        thirdAbsoluteMoment P / Mixture.signGap P ^ 3 := by ring
  rw [hlhs, h]
  ring

/-- Unnormalized positive and negative second and third moments in sign-noise coordinates. -/
theorem signwise_moments_eq_signNoise {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let h := signScaleH P
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    posSecondMoment P * h ^ 2 = p * (q ^ 2 + s₁) ∧
      negSecondMoment P * h ^ 2 = q * (p ^ 2 + s₀) ∧
      posThirdMoment P * h ^ 3 = p * (q ^ 3 + 3 * q * s₁ + μ₁) ∧
      negThirdMoment P * h ^ 3 = q * (p ^ 3 + 3 * p * s₀ - μ₀) := by
  dsimp only
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set d : ℝ := Mixture.signGap P
  have hd : 0 < d := Mixture.signGap_pos hP
  have hh_mul : d * signScaleH P = 1 := by
    dsimp [d]; rw [mul_comm]; exact signScaleH_mul_signGap hP
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q]; linarith
  obtain ⟨hp_ne, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  have hc0 : Mixture.signCenter P = -d * p := Mixture.signCenter_eq_neg_gap_mul_prob hP
  have hc1 : Mixture.signCenter P + d = d * q := by rw [hc0]; dsimp [q]; ring
  have hm1 : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) =
      Mixture.signCenter P + d := by dsimp [d]; unfold Mixture.signGap; ring
  -- Second moments via `partitionNoise_second_moment`.
  have hs0 := Mixture.partitionNoise_second_moment P (Ioi 0)ᶜ hq_ne
    hP.integrable_id hP.integrable_sq (Mixture.signCenter P) d hd.ne'
  have hs1 := Mixture.partitionNoise_second_moment P (Ioi 0) hp_ne
    hP.integrable_id hP.integrable_sq (Mixture.signCenter P + d) d hd.ne'
  change d ^ 2 * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
    (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Ioi 0)ᶜ : Measure ℝ)) -
      2 * Mixture.signCenter P * Mixture.signCenter P + Mixture.signCenter P ^ 2 at hs0
  change d ^ 2 * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
    (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) -
      2 * (Mixture.signCenter P + d) *
        (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) +
        (Mixture.signCenter P + d) ^ 2 at hs1
  rw [hm1] at hs1
  have hpos2_int :
      posSecondMoment P = p * ∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ) := by
    unfold posSecondMoment
    rw [← Mixture.mass_smul_partitionComponent P (Ioi 0),
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hneg2_int :
      negSecondMoment P = q * ∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Ioi 0)ᶜ : Measure ℝ) := by
    unfold negSecondMoment
    rw [← setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num),
      ← Mixture.mass_smul_partitionComponent P (Ioi 0)ᶜ,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hqc]
  have hp2 : posSecondMoment P * (signScaleH P) ^ 2 =
      p * (q ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) := by
    have he1 : (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ)) =
        d ^ 2 * (q ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) := by
      have : (Mixture.signCenter P + d) ^ 2 = d ^ 2 * q ^ 2 := by rw [hc1]; ring
      linarith [hs1]
    rw [hpos2_int, he1]
    calc
      p * (d ^ 2 * (q ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P)) * (signScaleH P) ^ 2
        = p * (q ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) *
            (d * signScaleH P) ^ 2 := by ring
      _ = p * (q ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) := by rw [hh_mul]; ring
  have hn2 : negSecondMoment P * (signScaleH P) ^ 2 =
      q * (p ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) := by
    have he0 : (∫ x : ℝ, x ^ 2 ∂(Mixture.partitionComponent P (Ioi 0)ᶜ : Measure ℝ)) =
        d ^ 2 * (p ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) := by
      have : Mixture.signCenter P ^ 2 = d ^ 2 * p ^ 2 := by rw [hc0]; ring
      linarith [hs0]
    rw [hneg2_int, he0]
    calc
      q * (d ^ 2 * (p ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P)) * (signScaleH P) ^ 2
        = q * (p ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) *
            (d * signScaleH P) ^ 2 := by ring
      _ = q * (p ^ 2 + ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) := by rw [hh_mul]; ring
  -- Third moments via `partitionNoise_reconstruct_abs_cube`.
  have he3_1 := Mixture.partitionNoise_reconstruct_abs_cube P (Ioi 0)
    (Mixture.signCenter P + d) d hd.ne'
  change (∫ u : ℝ, |(Mixture.signCenter P + d) + d * u| ^ 3 ∂Mixture.positiveSignNoise P) =
    ∫ x : ℝ, |x| ^ 3 ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ) at he3_1
  have hae1 : (fun u : ℝ => |(Mixture.signCenter P + d) + d * u| ^ 3) =ᵐ[Mixture.positiveSignNoise P]
      fun u : ℝ => d ^ 3 * (q + u) ^ 3 := by
    filter_upwards [Mixture.positiveSignNoise_ge_neg_compl_prob hP] with u hu
    rw [hqc] at hu
    rw [hc1, show d * q + d * u = d * (q + u) by ring,
      abs_mul, abs_of_pos hd, abs_of_nonneg (by linarith), mul_pow]
  rw [integral_congr_ae hae1, integral_const_mul,
    Mixture.integral_add_cube_of_centered _ (Mixture.signNoises_integrable hP).2
      (Mixture.signNoises_integrable_sq hP).2 (Mixture.signNoises_integrable_cube hP).2
      (Mixture.signNoises_centered hP).2] at he3_1
  have he3_0 := Mixture.partitionNoise_reconstruct_abs_cube P (Ioi 0)ᶜ
    (Mixture.signCenter P) d hd.ne'
  change (∫ u : ℝ, |Mixture.signCenter P + d * u| ^ 3 ∂Mixture.negativeSignNoise P) =
    ∫ x : ℝ, |x| ^ 3 ∂(Mixture.partitionComponent P (Ioi 0)ᶜ : Measure ℝ) at he3_0
  have hae0 : (fun u : ℝ => |Mixture.signCenter P + d * u| ^ 3) =ᵐ[Mixture.negativeSignNoise P]
      fun u : ℝ => d ^ 3 * (p - u) ^ 3 := by
    filter_upwards [Mixture.negativeSignNoise_le_prob hP] with u hu
    rw [hc0, show -d * p + d * u = -(d * (p - u)) by ring,
      abs_neg, abs_mul, abs_of_pos hd, abs_of_nonneg (sub_nonneg.mpr hu), mul_pow]
  rw [integral_congr_ae hae0, integral_const_mul,
    Mixture.integral_sub_cube_of_centered _ (Mixture.signNoises_integrable hP).1
      (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable_cube hP).1
      (Mixture.signNoises_centered hP).1] at he3_0
  have hpos3_int :
      posThirdMoment P = p * ∫ x : ℝ, |x| ^ 3 ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ) := by
    unfold posThirdMoment
    rw [← Mixture.mass_smul_partitionComponent P (Ioi 0),
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have hneg3_int :
      negThirdMoment P = q * ∫ x : ℝ, |x| ^ 3 ∂(Mixture.partitionComponent P (Ioi 0)ᶜ : Measure ℝ) := by
    unfold negThirdMoment
    rw [← setIntegral_compl_Ioi_eq_Iio_of_zero (by norm_num),
      ← Mixture.mass_smul_partitionComponent P (Ioi 0)ᶜ,
      integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, hqc]
  have hp3 : posThirdMoment P * (signScaleH P) ^ 3 =
      p * (q ^ 3 + 3 * q * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) +
        ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P) := by
    rw [hpos3_int, ← he3_1]
    set C₁ := q ^ 3 + 3 * q * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) +
      ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    calc
      p * (d ^ 3 * C₁) * (signScaleH P) ^ 3 = p * C₁ * (d * signScaleH P) ^ 3 := by ring
      _ = p * C₁ := by rw [hh_mul]; ring
  have hn3 : negThirdMoment P * (signScaleH P) ^ 3 =
      q * (p ^ 3 + 3 * p * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) -
        ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P) := by
    rw [hneg3_int, ← he3_0]
    set C₀ := p ^ 3 + 3 * p * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) -
      ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    calc
      q * (d ^ 3 * C₀) * (signScaleH P) ^ 3 = q * C₀ * (d * signScaleH P) ^ 3 := by ring
      _ = q * C₀ := by rw [hh_mul]; ring
  exact ⟨hp2, hn2, hp3, hn3⟩

/-- Common signed third moment identity (`main.tex`, line 2928):
`γ h^3 = v (1 - 2 p) + 3 v (s_1 - s_0) + q μ_0 + p μ_1`. -/
theorem gamma_mul_signScaleH_cube_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let v := p * q
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    thirdSignedMoment P * (signScaleH P) ^ 3 =
      v * (1 - 2 * p) + 3 * v * (s₁ - s₀) + q * μ₀ + p * μ₁ := by
  dsimp only
  obtain ⟨_, _, hp3, hn3⟩ := signwise_moments_eq_signNoise hP
  have hsub := posThirdMoment_sub_negThirdMoment hP
  rw [← hsub]
  calc
    (posThirdMoment P - negThirdMoment P) * (signScaleH P) ^ 3
      = posThirdMoment P * (signScaleH P) ^ 3 - negThirdMoment P * (signScaleH P) ^ 3 := by ring
    _ = _ := by rw [hp3, hn3]; ring

/-- Common signed second moment identities (`main.tex`, lines 2929 & 3044, `j:finite:beta-noise`):
`β h^2 = v (1 - 2 p) + p s_1 - q s_0`, and under `p s_1 = α s`, `q s_0 = (1 - α) s`,
`β = (v (1 - 2 p) + s (2 α - 1)) / (v + s)` and `m = v / √(v + s)`. -/
theorem beta_and_halfAbsMean_signNoise_eq {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let v := p * q
    let s := Mixture.signNoiseBudget P
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    signedSecondMoment P * (signScaleH P) ^ 2 = v * (1 - 2 * p) + (p * s₁ - q * s₀) ∧
      signedSecondMoment P = (v * (1 - 2 * p) + (p * s₁ - q * s₀)) / (v + s) ∧
      halfAbsMean P = v / Real.sqrt (v + s) := by
  dsimp only
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set v : ℝ := p * q
  set s : ℝ := Mixture.signNoiseBudget P
  obtain ⟨hp2, hn2, _, _⟩ := signwise_moments_eq_signNoise hP
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q]; linarith
  have hvs_eq : v + s = Mixture.signTotalVariance P := by
    unfold Mixture.signTotalVariance; dsimp [v, s, q]; rw [hqc]
  have hh2 : (signScaleH P) ^ 2 = v + s := by rw [signScaleH_sq_eq hP, hvs_eq]
  have hvs_pos : 0 < v + s := by rw [hvs_eq]; exact Mixture.signTotalVariance_pos hP
  have hβh2 :
      signedSecondMoment P * (signScaleH P) ^ 2 =
        v * (1 - 2 * p) +
          (p * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) -
            q * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P)) := by
    rw [← posSecondMoment_sub_negSecondMoment hP]
    calc
      (posSecondMoment P - negSecondMoment P) * (signScaleH P) ^ 2
        = posSecondMoment P * (signScaleH P) ^ 2 - negSecondMoment P * (signScaleH P) ^ 2 := by ring
      _ = _ := by rw [hp2, hn2]; dsimp [v, q]; ring
  refine ⟨hβh2, ?_, ?_⟩
  · rw [eq_div_iff hvs_pos.ne', ← hh2]
    exact hβh2
  · rw [(halfAbsMean_eq_pq_div_signScaleH hP).1, signScaleH_eq_sqrt_totalVariance hP, ← hvs_eq]

/-! ## 2. Centered Bounded Variable Moment Inequalities (`j:finite:conditional-moments`) -/

/-- **Centered bounded random variable moment inequalities (`j:finite:conditional-moments`,
`main.tex` lines 2921–2925):**
for any measurable centered `T : Ω → ℝ` on a probability space with `-L ≤ T ≤ R` a.e.
(`0 ≤ L`, `0 ≤ R`) and `w = E[T^2]`, all natural powers of `T` are integrable and:
1. `w ≤ L * R`;
2. `L = 0 → w = 0`, and `0 < L → w^2 / L - L * w ≤ E[T^3]`;
3. `R = 0 → w = 0`, and `0 < R → E[T^3] ≤ R * w - w^2 / R`;
4. `E[T^4] ≤ (R - L) * E[T^3] + L * R * w`. -/
theorem centered_bounded_moments {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℝ} (hT : Measurable T)
    (hmean : (∫ ω, T ω ∂μ) = 0) {L R : ℝ} (_hL : 0 ≤ L) (_hR : 0 ≤ R)
    (hbdd : ∀ᵐ ω ∂μ, -L ≤ T ω ∧ T ω ≤ R) :
    let w := ∫ ω, T ω ^ 2 ∂μ
    (∀ p : ℕ, Integrable (fun ω => T ω ^ p) μ) ∧
      w ≤ L * R ∧
      (L = 0 → w = 0) ∧
      (0 < L → w ^ 2 / L - L * w ≤ ∫ ω, T ω ^ 3 ∂μ) ∧
      (R = 0 → w = 0) ∧
      (0 < R → (∫ ω, T ω ^ 3 ∂μ) ≤ R * w - w ^ 2 / R) ∧
      (∫ ω, T ω ^ 4 ∂μ) ≤ (R - L) * (∫ ω, T ω ^ 3 ∂μ) + L * R * w := by
  dsimp only
  set M : ℝ := max L R
  have habs : ∀ᵐ ω ∂μ, |T ω| ≤ M := by
    filter_upwards [hbdd] with ω hω
    exact abs_le.mpr ⟨by linarith [le_max_left L R, hω.1], hω.2.trans (le_max_right L R)⟩
  have hp_int : ∀ p : ℕ, Integrable (fun ω => T ω ^ p) μ := fun p => by
    refine (integrable_const (M ^ p)).mono' (hT.pow_const p).aestronglyMeasurable ?_
    filter_upwards [habs] with ω hω
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω p
  set w : ℝ := ∫ ω, T ω ^ 2 ∂μ
  set μ₃ : ℝ := ∫ ω, T ω ^ 3 ∂μ
  set μ₄ : ℝ := ∫ ω, T ω ^ 4 ∂μ
  have hT1 : Integrable T μ := (hp_int 1).congr (Eventually.of_forall fun ω => pow_one (T ω))
  have hw_le_LR : w ≤ L * R := by
    have hae : ∀ᵐ ω ∂μ, 0 ≤ (T ω + L) * (R - T ω) := by
      filter_upwards [hbdd] with ω hω
      exact mul_nonneg (by linarith [hω.1]) (by linarith [hω.2])
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun ω => (T ω + L) * (R - T ω)) =
        fun ω => (-1) * T ω ^ 2 + (R - L) * T ω + (L * R) * (1 : ℝ) := by funext ω; ring
    rw [hexp, integral_lin3_cc (hp_int 2) hT1 (integrable_const 1),
      hmean, integral_const, probReal_univ, one_smul] at hnn
    change 0 ≤ (-1) * w + (R - L) * 0 + L * R * 1 at hnn
    linarith
  have hw_nn : 0 ≤ w := integral_nonneg fun ω => sq_nonneg (T ω)
  have hL0 : L = 0 → w = 0 := fun h0 => by rw [h0, zero_mul] at hw_le_LR; linarith
  have hR0 : R = 0 → w = 0 := fun h0 => by rw [h0, mul_zero] at hw_le_LR; linarith
  have hcub_lo : 0 < L → w ^ 2 / L - L * w ≤ μ₃ := fun hL_pos => by
    set c : ℝ := w / L
    have hae : ∀ᵐ ω ∂μ, 0 ≤ (T ω + L) * (T ω - c) ^ 2 := by
      filter_upwards [hbdd] with ω hω
      exact mul_nonneg (by linarith [hω.1]) (sq_nonneg _)
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun ω => (T ω + L) * (T ω - c) ^ 2) =
        fun ω => 1 * T ω ^ 3 + (L - 2 * c) * T ω ^ 2 + (c ^ 2 - 2 * L * c) * T ω +
          (L * c ^ 2) * (1 : ℝ) := by funext ω; ring
    rw [hexp, integral_lin4_cc (hp_int 3) (hp_int 2) hT1 (integrable_const 1),
      hmean, integral_const, probReal_univ, one_smul] at hnn
    change 0 ≤ 1 * μ₃ + (L - 2 * c) * w + (c ^ 2 - 2 * L * c) * 0 + L * c ^ 2 * 1 at hnn
    have halg : (L - 2 * c) * w + L * c ^ 2 = L * w - w ^ 2 / L := by
      dsimp [c]; field_simp [hL_pos.ne']; ring
    linarith
  have hcub_hi : 0 < R → μ₃ ≤ R * w - w ^ 2 / R := fun hR_pos => by
    set c : ℝ := w / R
    have hae : ∀ᵐ ω ∂μ, 0 ≤ (R - T ω) * (T ω + c) ^ 2 := by
      filter_upwards [hbdd] with ω hω
      exact mul_nonneg (by linarith [hω.2]) (sq_nonneg _)
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun ω => (R - T ω) * (T ω + c) ^ 2) =
        fun ω => (-1) * T ω ^ 3 + (R - 2 * c) * T ω ^ 2 + (2 * R * c - c ^ 2) * T ω +
          (R * c ^ 2) * (1 : ℝ) := by funext ω; ring
    rw [hexp, integral_lin4_cc (hp_int 3) (hp_int 2) hT1 (integrable_const 1),
      hmean, integral_const, probReal_univ, one_smul] at hnn
    change 0 ≤ (-1) * μ₃ + (R - 2 * c) * w + (2 * R * c - c ^ 2) * 0 + R * c ^ 2 * 1 at hnn
    have halg : (R - 2 * c) * w + R * c ^ 2 = R * w - w ^ 2 / R := by
      dsimp [c]; field_simp [hR_pos.ne']; ring
    linarith
  have hquart_hi : μ₄ ≤ (R - L) * μ₃ + L * R * w := by
    have hae : ∀ᵐ ω ∂μ, 0 ≤ T ω ^ 2 * (T ω + L) * (R - T ω) := by
      filter_upwards [hbdd] with ω hω
      exact mul_nonneg (mul_nonneg (sq_nonneg _) (by linarith [hω.1])) (by linarith [hω.2])
    have hnn := integral_nonneg_of_ae hae
    have hexp : (fun ω => T ω ^ 2 * (T ω + L) * (R - T ω)) =
        fun ω => (-1) * T ω ^ 4 + (R - L) * T ω ^ 3 + (L * R) * T ω ^ 2 := by funext ω; ring
    rw [hexp, integral_lin3_cc (hp_int 4) (hp_int 3) (hp_int 2)] at hnn
    change 0 ≤ (-1) * μ₄ + (R - L) * μ₃ + L * R * w at hnn
    linarith
  exact ⟨hp_int, hw_le_LR, hL0, hcub_lo, hR0, hcub_hi, hquart_hi⟩

/-! ## 3. Outgoing Lower Bounds (`main.tex`, lines 2932–2940) -/

/-- Exact sharp constant `K = 9 / 4 + 3 √3 / 2` in the global outgoing quartic minorant
(`main.tex`, line 2933). -/
def outgoingQuarticK : ℝ :=
  9 / 4 + 3 * Real.sqrt 3 / 2

/-- Global outgoing quartic `G_a(x) = x (x + a)^2 (2 a - x)` (`main.tex`, line 2933). -/
def outgoingQuarticG (a x : ℝ) : ℝ :=
  x * (x + a) ^ 2 * (2 * a - x)

theorem outgoingQuarticK_pos : 0 < outgoingQuarticK := by
  unfold outgoingQuarticK
  positivity

/-- Exact sum-of-squares certificate for `K a^4 - G_a(x)` attained at `x = (1 + √3) a / 2`. -/
theorem outgoingQuartic_sos_identity (a x : ℝ) :
    let s := Real.sqrt 3
    outgoingQuarticK * a ^ 4 - outgoingQuarticG a x =
      (x - (1 + s) / 2 * a) ^ 2 * ((x + (1 + s) / 2 * a) ^ 2 + (s - 1) * a ^ 2) := by
  dsimp only
  unfold outgoingQuarticK outgoingQuarticG
  set s := Real.sqrt 3
  have hs2 : s ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination
    (-(s ^ 2 + 8 * s + 13) / 16 * a ^ 4 + 1 / 2 * a ^ 2 * x ^ 2 + a ^ 3 * x) * hs2

/-- Pointwise indicator inequality `G_a(x) ≤ K a^4 1_{x > 0}` (`main.tex`, line 2933). -/
theorem outgoingQuarticG_le_indicator {a : ℝ} (ha : 0 < a) (x : ℝ) :
    outgoingQuarticG a x ≤ outgoingQuarticK * a ^ 4 * (if 0 < x then 1 else 0) := by
  split_ifs with hx
  · rw [mul_one]
    have hs1 : 1 < Real.sqrt 3 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiff_nn : 0 ≤ outgoingQuarticK * a ^ 4 - outgoingQuarticG a x := by
      rw [outgoingQuartic_sos_identity a x]
      exact mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (by positivity))
    linarith
  · rw [mul_zero]
    have hx0 : x ≤ 0 := not_lt.mp hx
    unfold outgoingQuarticG
    have h2a : 0 ≤ 2 * a - x := by linarith
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx0 (sq_nonneg _)) h2a

/-- **Global quartic outgoing probability lower bound (`main.tex`, lines 2932–2934):**
for any measurable `W : Ω → ℝ` with integrable powers up to `4`, threshold `u : ℝ`, and `0 < a`,
`E[G_a(W - u)] / (K a^4) ≤ μ.real {ω | u < W ω}`. -/
theorem prob_gt_ge_outgoingQuartic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℝ} (hW : Measurable W)
    (hp_int : ∀ p : ℕ, p ≤ 4 → Integrable (fun ω => W ω ^ p) μ)
    (u : ℝ) {a : ℝ} (ha : 0 < a) :
    (∫ ω, outgoingQuarticG a (W ω - u) ∂μ) / (outgoingQuarticK * a ^ 4) ≤
      μ.real {ω | u < W ω} := by
  have hKa_pos : 0 < outgoingQuarticK * a ^ 4 := mul_pos outgoingQuarticK_pos (pow_pos ha 4)
  rw [div_le_iff₀ hKa_pos]
  have hG_int : Integrable (fun ω => outgoingQuarticG a (W ω - u)) μ := by
    have hexp : (fun ω => outgoingQuarticG a (W ω - u)) =
        fun ω =>
          (((-1 : ℝ) * W ω ^ 4 + (4 * u) * W ω ^ 3) +
            (-6 * u ^ 2 + 3 * a ^ 2) * W ω ^ 2) +
          ((4 * u ^ 3 - 6 * a ^ 2 * u + 2 * a ^ 3) * W ω +
            (-u ^ 4 + 3 * a ^ 2 * u ^ 2 - 2 * a ^ 3 * u)) := by
      funext ω; unfold outgoingQuarticG; ring
    have hW1 : Integrable W μ :=
      (hp_int 1 (by decide)).congr (Eventually.of_forall fun ω => pow_one (W ω))
    rw [hexp]
    exact integrable_add_pt
      (integrable_add_pt
        (integrable_add_pt ((hp_int 4 le_rfl).const_mul (-1 : ℝ))
          ((hp_int 3 (by decide)).const_mul (4 * u)))
        ((hp_int 2 (by decide)).const_mul (-6 * u ^ 2 + 3 * a ^ 2)))
      (integrable_add_pt (hW1.const_mul (4 * u ^ 3 - 6 * a ^ 2 * u + 2 * a ^ 3))
        (integrable_const (-u ^ 4 + 3 * a ^ 2 * u ^ 2 - 2 * a ^ 3 * u)))
  have hind_int : Integrable
      (fun ω => outgoingQuarticK * a ^ 4 * (if 0 < W ω - u then (1 : ℝ) else 0)) μ :=
    (integrable_strictOutgoing hW u).const_mul _
  have hm := integral_mono hG_int hind_int fun ω => outgoingQuarticG_le_indicator ha (W ω - u)
  rw [integral_const_mul, integral_strictOutgoing hW u] at hm
  linarith [hm]

/-- Exact moments up to order `4` of `commonNoiseSum n k` under `pairedNoiseLaw ν₀ ν₁ n`
when `ν₀, ν₁` are centered and almost surely bounded (`main.tex`, lines 2920, 2935). -/
theorem commonNoiseSum_moments_up_to_four
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    {A : ℝ} (hA : 0 ≤ A)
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
  obtain ⟨hW0, hW_int, _, _⟩ :=
    BoundedNoise.independent_sum_moments U Finset.univ hUind hUm hU0 hA hUbdd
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
  obtain ⟨_, _, h2_u, h3_u, h4_u⟩ := hsub Finset.univ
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
  refine ⟨hW_int, hW0, ?_, ?_, ?_⟩
  · change (∫ ω, (∑ i : Fin n, U i ω) ^ 2 ∂μ) = _
    rw [h2_u, hsum_2]
  · change (∫ ω, (∑ i : Fin n, U i ω) ^ 3 ∂μ) = _
    rw [h3_u, hsum_3]
  · change (∫ ω, (∑ i : Fin n, U i ω) ^ 4 ∂μ) = _
    rw [h4_u, hsum_4, hsum_2, hsum_2sq]
    ring

/-- Single-copy strict tail lower bound (`main.tex`, lines 2937–2938):
for centered `Y` with `-a₁ ≤ Y ≤ O₁` a.e. (`0 ≤ a₁`, `0 ≤ O₁`), `w₁ = E[Y^2]`:
- if `b < -a₁`, then `P(Y > b) = 1`;
- if `-a₁ ≤ b` and `b < O₁`, then `max 0 ((w₁ - a₁ * b) / ((O₁ + a₁) * (O₁ - b))) ≤ P(Y > b)`. -/
theorem single_copy_prob_gt_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hmean : (∫ ω, Y ω ∂μ) = 0) {a₁ O₁ : ℝ} (ha₁ : 0 ≤ a₁) (hO₁ : 0 ≤ O₁)
    (hbdd : ∀ᵐ ω ∂μ, -a₁ ≤ Y ω ∧ Y ω ≤ O₁) :
    let w₁ := ∫ ω, Y ω ^ 2 ∂μ
    (∀ {b : ℝ}, b < -a₁ → μ.real {ω | b < Y ω} = 1) ∧
      (∀ {b : ℝ}, -a₁ ≤ b → b < O₁ →
        max 0 ((w₁ - a₁ * b) / ((O₁ + a₁) * (O₁ - b))) ≤ μ.real {ω | b < Y ω}) := by
  dsimp only
  obtain ⟨hp_int, _, _, _, _, _, _⟩ := centered_bounded_moments hY hmean ha₁ hO₁ hbdd
  have hY1 : Integrable Y μ := (hp_int 1).congr (Eventually.of_forall fun ω => pow_one (Y ω))
  refine ⟨?_, ?_⟩
  · intro b hb
    have hae_gt : ∀ᵐ ω ∂μ, ω ∈ {ω | b < Y ω} := by
      filter_upwards [hbdd] with ω hω
      exact lt_of_lt_of_le hb hω.1
    have hm_univ : μ {ω | b < Y ω} = μ univ := measure_congr (ae_eq_univ.mpr hae_gt)
    rw [measureReal_def, hm_univ, measure_univ, ENNReal.toReal_one]
  · intro b hba hbO
    refine max_le (measureReal_nonneg) ?_
    have hOa_pos : 0 < O₁ + a₁ := by linarith
    have hOb_pos : 0 < O₁ - b := by linarith
    have hden_pos : 0 < (O₁ + a₁) * (O₁ - b) := mul_pos hOa_pos hOb_pos
    rw [div_le_iff₀ hden_pos]
    have hae_le : ∀ᵐ ω ∂μ,
        (Y ω + a₁) * (Y ω - b) ≤
          (O₁ + a₁) * (O₁ - b) * (if 0 < Y ω - b then (1 : ℝ) else 0) := by
      filter_upwards [hbdd] with ω hω
      split_ifs with hgt
      · rw [mul_one]
        exact mul_le_mul (by linarith [hω.2]) (by linarith [hω.2])
          (le_of_lt hgt) hOa_pos.le
      · rw [mul_zero]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hω.1]) (not_lt.mp hgt)
    have hquad_int : Integrable (fun ω => (Y ω + a₁) * (Y ω - b)) μ := by
      have hexp : (fun ω => (Y ω + a₁) * (Y ω - b)) =
          fun ω => 1 * Y ω ^ 2 + (a₁ - b) * Y ω + (-a₁ * b) * (1 : ℝ) := by funext ω; ring
      rw [hexp]
      exact integrable_add_pt
        (integrable_add_pt ((hp_int 2).const_mul (1 : ℝ)) (hY1.const_mul (a₁ - b)))
        ((integrable_const (1 : ℝ)).const_mul (-a₁ * b))
    have hind_int : Integrable
        (fun ω => (O₁ + a₁) * (O₁ - b) * (if 0 < Y ω - b then (1 : ℝ) else 0)) μ :=
      (integrable_strictOutgoing hY b).const_mul _
    have hm := integral_mono_ae hquad_int hind_int hae_le
    have hlhs :
        (∫ ω, (Y ω + a₁) * (Y ω - b) ∂μ) = (∫ ω, Y ω ^ 2 ∂μ) - a₁ * b := by
      have hexp : (fun ω => (Y ω + a₁) * (Y ω - b)) =
          fun ω => 1 * Y ω ^ 2 + (a₁ - b) * Y ω + (-a₁ * b) * (1 : ℝ) := by funext ω; ring
      rw [hexp, integral_lin3_cc (hp_int 2) hY1 (integrable_const 1),
        hmean, integral_const, probReal_univ, one_smul]
      ring
    rw [hlhs, integral_const_mul, integral_strictOutgoing hY b] at hm
    linarith

/-- Lower bound on `P(S₀ ≥ -B)` for a centered random variable `S₀ ≤ M` a.e. (`0 ≤ M`) with
`E[S₀^2] ≤ V₀` (`0 ≤ V₀`) and `0 < B` (`main.tex`, lines 2939–2940):
`max (B^2 / (V₀ + B^2)) (B / (B + M)) ≤ P(S₀ ≥ -B)`. -/
theorem prob_ge_neg_ge_max_cantelli_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S₀ : Ω → ℝ} (hS₀ : Measurable S₀)
    (hS1 : Integrable S₀ μ) (hS2 : Integrable (fun ω => S₀ ω ^ 2) μ)
    (hmean : (∫ ω, S₀ ω ∂μ) = 0)
    {V₀ M B : ℝ} (hV₀ : 0 ≤ V₀) (hvar : (∫ ω, S₀ ω ^ 2 ∂μ) ≤ V₀)
    (hM : 0 ≤ M) (hbdd : ∀ᵐ ω ∂μ, S₀ ω ≤ M) (hB : 0 < B) :
    max (B ^ 2 / (V₀ + B ^ 2)) (B / (B + M)) ≤ μ.real {ω | -B ≤ S₀ ω} := by
  refine max_le ?_ ?_
  · -- Cantelli branch via `{ω | -B ≤ S₀ ω}ᶜ = {ω | S₀ ω < -B} ⊆ {ω | S₀ ω ≤ -B}`.
    let ν : Measure ℝ := μ.map S₀
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.map_apply hS₀ MeasurableSet.univ, preimage_univ, measure_univ]⟩
    have hν1 : Integrable (fun y : ℝ => y) ν :=
      (integrable_map_measure (by fun_prop) hS₀.aemeasurable).mpr hS1
    have hν2 : Integrable (fun y : ℝ => y ^ 2) ν :=
      (integrable_map_measure (by fun_prop) hS₀.aemeasurable).mpr hS2
    have hν_mean : (∫ y : ℝ, y ∂ν) = 0 := by
      rw [integral_map hS₀.aemeasurable (by fun_prop)]; exact hmean
    have hν_var : (∫ y : ℝ, y ^ 2 ∂ν) ≤ V₀ := by
      rw [integral_map hS₀.aemeasurable (by fun_prop)]; exact hvar
    have hcant := closedCDF_le_cantelli_of_var ν hν1 hν2 hν_mean hV₀ hB.le
      (by positivity) hν_var
    have hlt_le : μ.real {ω | S₀ ω < -B} ≤ closedCDF ν (-B) := by
      unfold closedCDF ν
      rw [map_measureReal_apply hS₀ measurableSet_Iic]
      exact measureReal_mono fun ω hω => le_of_lt hω
    have hcompl : μ.real {ω | -B ≤ S₀ ω} + μ.real {ω | S₀ ω < -B} = 1 := by
      have hc : ({ω | -B ≤ S₀ ω})ᶜ = {ω | S₀ ω < -B} := by
        ext ω; simp [not_le]
      rw [← hc, measureReal_compl (measurableSet_le measurable_const hS₀), probReal_univ]
      ring
    have h1 : 1 - V₀ / (V₀ + B ^ 2) = B ^ 2 / (V₀ + B ^ 2) := by
      field_simp [(by positivity : 0 < V₀ + B ^ 2).ne']; ring
    linarith [hlt_le.trans hcant]
  · -- Markov/Paley branch from `S₀ + B ≤ (B + M) * 1_{-B ≤ S₀}`.
    have hBM_pos : 0 < B + M := by positivity
    rw [div_le_iff₀ hBM_pos]
    let E : Set Ω := {ω | -B ≤ S₀ ω}
    have hE_meas : MeasurableSet E := measurableSet_le measurable_const hS₀
    have hae_le : ∀ᵐ ω ∂μ, S₀ ω + B ≤ E.indicator (fun _ => B + M) ω := by
      filter_upwards [hbdd] with ω hω
      by_cases hmem : ω ∈ E
      · rw [indicator_of_mem hmem]; linarith
      · rw [indicator_of_notMem hmem]
        have : S₀ ω < -B := not_le.mp hmem
        linarith
    have hm := integral_mono_ae (hS1.add (integrable_const B))
      ((integrable_const (B + M)).indicator hE_meas) hae_le
    have hadd_eq := integral_add hS1 (integrable_const B)
    simp only [Pi.add_apply] at hm hadd_eq
    rw [hadd_eq, hmean, zero_add,
      integral_const, probReal_univ, one_smul,
      integral_indicator hE_meas, integral_const, Measure.real, Measure.restrict_apply_univ,
      smul_eq_mul] at hm
    change B ≤ μ.real E * (B + M) at hm
    linarith

/-- **Single-event witness outgoing lower bound (`main.tex`, lines 2936–2940):**
under `pairedNoiseLaw ν₀ ν₁ n`, if `ν₀` is centered with `U₀ ≤ a₀` a.e. (`0 ≤ a₀`) and
`E[U₀^2] ≤ w₀` (`0 ≤ w₀`), `ν₁` is centered with `-a₁ ≤ U₁` a.e. (`0 ≤ a₁`) and
`r ≤ ν₁.real {x | u + B + (k - 1) a₁ < x}` (`0 ≤ r ≤ 1`), `k ≤ n`, and `0 < B`, then
`(1 - (1 - r)^k) * max (B^2 / ((n - k) w₀ + B^2)) (B / (B + (n - k) a₀)) ≤ P(W_k > u)`. -/
theorem prob_commonNoiseSum_gt_ge_single_event
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hInt₀_sq : Integrable (fun x : ℝ => x ^ 2) ν₀)
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0)
    {a₀ a₁ w₀ r u B : ℝ} (ha₀ : 0 ≤ a₀) (_ha₁ : 0 ≤ a₁) (hw₀ : 0 ≤ w₀)
    (hvar₀ : (∫ x : ℝ, x ^ 2 ∂ν₀) ≤ w₀)
    (hBound₀ : ∀ᵐ x ∂ν₀, x ≤ a₀) (hBound₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {n k : ℕ} (hk : k ≤ n) (hB : 0 < B)
    (hr_tail : r ≤ ν₁.real {x | u + B + ((k : ℝ) - 1) * a₁ < x}) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    (1 - (1 - r) ^ k) *
        max (B ^ 2 / ((n - k : ℕ) * w₀ + B ^ 2)) (B / (B + (n - k : ℕ) * a₀)) ≤
      μ.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
  dsimp only
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  set b : ℝ := u + B + ((k : ℝ) - 1) * a₁
  let S_hi : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.val < k
  let S_lo : Finset (Fin n) := Finset.univ.filter fun i : Fin n => ¬ i.val < k
  have hdisj : Disjoint S_hi S_lo :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hunion : S_hi ∪ S_lo = Finset.univ := by
    ext i
    simp only [S_hi, S_lo, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact em _
  have hcard_hi : S_hi.card = k := by
    have he : S_hi.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range k := by
      ext m
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, Finset.mem_range, S_hi]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hk⟩, hm, rfl⟩
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, he, Finset.card_range]
  have hcard_lo : S_lo.card = n - k := by
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_hi] at hc
    omega
  -- Split `W_k = S₁ + S₀` across `S_hi` and `S_lo`.
  let S₁ : (Fin n → ℝ × ℝ) → ℝ := fun ω => ∑ i ∈ S_hi, (ω i).2
  let S₀ : (Fin n → ℝ × ℝ) → ℝ := fun ω => ∑ i ∈ S_lo, (ω i).1
  have hW_eq : ∀ ω, commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2) = S₁ ω + S₀ ω := by
    intro ω
    unfold commonNoiseSum
    rw [← hunion, Finset.sum_union hdisj]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i.val < k := (Finset.mem_filter.mp hi).2
      simp [hik]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hnik : ¬ i.val < k := (Finset.mem_filter.mp hi).2
      simp [hnik]
  -- Independence of `S₁` and `S₀` because `S_hi` and `S_lo` are disjoint index sets.
  have hind_pair := Mixture.pairedNoiseLaw_independent ν₀ ν₁ n
  have hU_ind : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ × ℝ) =>
      if i.val < k then (ω i).2 else (ω i).1) μ :=
    independent_selectedNoise hind_pair k
  let X_sel : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω =>
    if i.val < k then (ω i).2 else (ω i).1
  have hX_meas : ∀ i, Measurable (X_sel i) := fun i => by
    dsimp [X_sel]
    split
    · exact measurable_snd.comp (measurable_pi_apply i)
    · exact measurable_fst.comp (measurable_pi_apply i)
  have hS1_eq_sel : S₁ = ∑ i ∈ S_hi, X_sel i := by
    funext ω; simp only [S₁, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [X_sel, (Finset.mem_filter.mp hi).2]
  have hS0_eq_sel : S₀ = ∑ i ∈ S_lo, X_sel i := by
    funext ω; simp only [S₀, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [X_sel, (Finset.mem_filter.mp hi).2]
  -- Use independence of products over disjoint finsets via `IndepFun.finsetSum` / pi projections.
  have hind_S1_S0 : IndepFun S₁ S₀ μ := by
    have hind_sets :
        IndepFun (fun ω (i : S_hi) => X_sel i.val ω) (fun ω (i : S_lo) => X_sel i.val ω) μ :=
      hU_ind.indepFun_finset S_hi S_lo hdisj hX_meas
    have h1_comp : S₁ = (fun f : S_hi → ℝ => ∑ i : S_hi, f i) ∘
        (fun ω (i : S_hi) => X_sel i.val ω) := by
      funext ω
      rw [hS1_eq_sel]
      dsimp only [Function.comp_def]
      rw [Finset.sum_apply, Finset.univ_eq_attach]
      exact (Finset.sum_attach S_hi fun c => X_sel c ω).symm
    have h0_comp : S₀ = (fun f : S_lo → ℝ => ∑ i : S_lo, f i) ∘
        (fun ω (i : S_lo) => X_sel i.val ω) := by
      funext ω
      rw [hS0_eq_sel]
      dsimp only [Function.comp_def]
      rw [Finset.sum_apply, Finset.univ_eq_attach]
      exact (Finset.sum_attach S_lo fun c => X_sel c ω).symm
    rw [h1_comp, h0_comp]
    exact hind_sets.comp
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
      (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
  -- Bound `P(S₁ > u + B) ≥ 1 - (1 - r)^k`.
  have hS1_prob : 1 - (1 - r) ^ k ≤ μ.real {ω | u + B < S₁ ω} := by
    let E_all_le : Set (Fin n → ℝ × ℝ) := ⋂ i ∈ S_hi, {ω | (ω i).2 ≤ b}
    have hE_all_meas : MeasurableSet E_all_le :=
      S_hi.measurableSet_biInter fun i _ =>
        measurableSet_le (measurable_snd.comp (measurable_pi_apply i)) measurable_const
    have hind_snd : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ × ℝ) => (ω i).2) μ :=
      hind_pair.comp (fun _ => Prod.snd) (fun _ => measurable_snd)
    have hprod_le :
        μ E_all_le = ∏ i ∈ S_hi, μ {ω | (ω i).2 ≤ b} :=
      hind_snd.measure_inter_preimage_eq_mul S_hi (fun _ _ => measurableSet_Iic)
    have hsingle_le : ∀ i ∈ S_hi, μ.real {ω | (ω i).2 ≤ b} ≤ 1 - r := by
      intro i _
      have hp_m := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
      have hm_snd : Measurable (fun ω : Fin n → ℝ × ℝ => (ω i).2) :=
        measurable_snd.comp (measurable_pi_apply i)
      have hpre : {ω : Fin n → ℝ × ℝ | (ω i).2 ≤ b} = (fun ω => (ω i).2) ⁻¹' Iic b := rfl
      have hmap_eq : μ.real {ω | (ω i).2 ≤ b} = ν₁.real (Iic b) := by
        rw [hpre, ← map_measureReal_apply hm_snd measurableSet_Iic, hp_m.map_eq]
      have hcompl : ν₁.real (Iic b) + ν₁.real {x | b < x} = 1 := by
        have hc : (Iic b)ᶜ = {x : ℝ | b < x} := compl_Iic
        rw [← hc, measureReal_compl measurableSet_Iic, probReal_univ]
        ring
      linarith [hmap_eq, hcompl, hr_tail]
    have hE_all_real_le : μ.real E_all_le ≤ (1 - r) ^ k := by
      rw [measureReal_def, hprod_le, ENNReal.toReal_prod]
      have hpow : (∏ i ∈ S_hi, (μ {ω | (ω i).2 ≤ b}).toReal) ≤ ∏ _i ∈ S_hi, (1 - r) :=
        prod_le_prod_nonneg_cc S_hi (fun _ _ => ENNReal.toReal_nonneg) hsingle_le
      rwa [Finset.prod_const, hcard_hi] at hpow
    have hae_ge_neg : ∀ᵐ ω ∂μ, ∀ i ∈ S_hi, -a₁ ≤ (ω i).2 :=
      ae_ball_finset_cc S_hi fun i _ => Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i hBound₁
    have hsub_ae : E_all_leᶜ ≤ᵐ[μ] {ω | u + B < S₁ ω} := by
      filter_upwards [hae_ge_neg] with ω hω hnot
      have hnot_all : ¬ ∀ i ∈ S_hi, (ω i).2 ≤ b := by
        intro hall
        exact hnot (mem_biInter hall)
      have hexists : ∃ i ∈ S_hi, b < (ω i).2 := by
        by_contra hno
        apply hnot_all
        intro i hi
        exact not_lt.mp fun hgt => hno ⟨i, hi, hgt⟩
      obtain ⟨i₀, hi₀, hgt⟩ := hexists
      have hsplit_sum : S₁ ω = (ω i₀).2 + ∑ i ∈ S_hi.erase i₀, (ω i).2 := by
        dsimp [S₁]; rw [← Finset.add_sum_erase _ _ hi₀]
      have hrest_ge : -(((k - 1 : ℕ) : ℝ) * a₁) ≤ ∑ i ∈ S_hi.erase i₀, (ω i).2 := by
        have hle := Finset.sum_le_sum fun i (hi : i ∈ S_hi.erase i₀) =>
          hω i (Finset.mem_of_mem_erase hi)
        rw [Finset.sum_const, Finset.card_erase_of_mem hi₀, hcard_hi, nsmul_eq_mul] at hle
        linarith
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub hk_pos
      rw [hk1] at hrest_ge
      change u + B < S₁ ω
      rw [hsplit_sum]
      dsimp [b] at hgt
      linarith
    have hcompl_prob : μ.real E_all_leᶜ = 1 - μ.real E_all_le := by
      rw [measureReal_compl hE_all_meas, probReal_univ]
    have hmono : μ.real E_all_leᶜ ≤ μ.real {ω | u + B < S₁ ω} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub_ae)
    linarith
  -- Bound `P(S₀ ≥ -B)` via `prob_ge_neg_ge_max_cantelli_markov`.
  have hS0_meas : Measurable S₀ :=
    S_lo.measurable_sum fun i _ => measurable_fst.comp (measurable_pi_apply i)
  have hInt₀_1 : Integrable (fun x : ℝ => x) ν₀ := integrable_id_of_integrable_sq hInt₀_sq
  have hS0_1 : Integrable S₀ μ :=
    integrable_finsetSum S_lo fun i _ =>
      Mixture.integrable_pairedNoiseLaw_fst ν₀ ν₁ n i hInt₀_1
  have hS0_lp : MemLp S₀ 2 μ := by
    refine memLp_finsetSum S_lo fun i _ => ?_
    refine (memLp_two_iff_integrable_sq
      (measurable_fst.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr ?_
    exact (Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₀_sq
  have hS0_2 : Integrable (fun ω => S₀ ω ^ 2) μ := hS0_lp.integrable_sq
  have hS0_mean : (∫ ω, S₀ ω ∂μ) = 0 := by
    dsimp [S₀]
    rw [integral_finsetSum S_lo fun i _ =>
      Mixture.integrable_pairedNoiseLaw_fst ν₀ ν₁ n i hInt₀_1]
    have h0 : ∀ i ∈ S_lo, (∫ ω, (ω i).1 ∂μ) = 0 := fun i _ => by
      have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi; exact hi.symm.trans hMean₀
    exact Finset.sum_eq_zero h0
  have hS0_var : (∫ ω, S₀ ω ^ 2 ∂μ) ≤ (n - k : ℕ) * w₀ := by
    have hind_fst : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ × ℝ) => (ω i).1) μ :=
      hind_pair.comp (fun _ => Prod.fst) (fun _ => measurable_fst)
    have hlp_i : ∀ i ∈ S_lo, MemLp (fun ω : Fin n → ℝ × ℝ => (ω i).1) 2 μ := fun i _ =>
      (memLp_two_iff_integrable_sq
        (measurable_fst.comp (measurable_pi_apply i)).aestronglyMeasurable).mpr
        ((Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₀_sq)
    have hv := IndepFun.variance_sum (s := S_lo) hlp_i
      (fun i _ j _ hij => hind_fst.indepFun hij)
    have hfun : (∑ i ∈ S_lo, fun ω : Fin n → ℝ × ℝ => (ω i).1) = S₀ := by
      funext ω; simp [S₀, Finset.sum_apply]
    rw [hfun, variance_eq_integral hS0_meas.aemeasurable, hS0_mean] at hv
    simp only [sub_zero] at hv
    rw [hv]
    have hterm : ∀ i ∈ S_lo,
        variance (fun ω : Fin n → ℝ × ℝ => (ω i).1) μ ≤ w₀ := fun i _ => by
      have hm_fst_i : Measurable (fun ω : Fin n → ℝ × ℝ => (ω i).1) :=
        measurable_fst.comp (measurable_pi_apply i)
      have hm_i : (∫ ω, (ω i).1 ∂μ) = 0 := by
        have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
        have hi := integral_map (f := fun x : ℝ => x) hp_m.aemeasurable (by fun_prop)
        rw [hp_m.map_eq] at hi; exact hi.symm.trans hMean₀
      rw [variance_eq_integral hm_fst_i.aemeasurable, hm_i]
      simp only [sub_zero]
      have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => x ^ 2) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi
      exact hi.symm.trans_le hvar₀
    have hsum_le := Finset.sum_le_sum hterm
    rwa [Finset.sum_const, hcard_lo, nsmul_eq_mul] at hsum_le
  have hS0_bdd : ∀ᵐ ω ∂μ, S₀ ω ≤ (n - k : ℕ) * a₀ := by
    have hae_all : ∀ᵐ ω ∂μ, ∀ i ∈ S_lo, (ω i).1 ≤ a₀ :=
      ae_ball_finset_cc S_lo fun i _ => Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i hBound₀
    filter_upwards [hae_all] with ω hω
    have hle := Finset.sum_le_sum hω
    rwa [Finset.sum_const, hcard_lo, nsmul_eq_mul] at hle
  have hS0_prob := prob_ge_neg_ge_max_cantelli_markov hS0_meas hS0_1 hS0_2 hS0_mean
    (by positivity) hS0_var (by positivity) hS0_bdd hB
  -- Combine independent events `{u + B < S₁}` and `{-B ≤ S₀}` inside `{u < W_k}`.
  have hS1_meas : Measurable S₁ :=
    S_hi.measurable_sum fun i _ => measurable_snd.comp (measurable_pi_apply i)
  have hind_ev :
      μ ({ω | u + B < S₁ ω} ∩ {ω | -B ≤ S₀ ω}) =
        μ {ω | u + B < S₁ ω} * μ {ω | -B ≤ S₀ ω} := by
    exact hind_S1_S0.measure_inter_preimage_eq_mul (Ioi (u + B)) (Ici (-B))
      measurableSet_Ioi measurableSet_Ici
  have hind_real :
      μ.real ({ω | u + B < S₁ ω} ∩ {ω | -B ≤ S₀ ω}) =
        μ.real {ω | u + B < S₁ ω} * μ.real {ω | -B ≤ S₀ ω} := by
    rw [measureReal_def, measureReal_def, measureReal_def, hind_ev, ENNReal.toReal_mul]
  have hsub_W :
      ({ω | u + B < S₁ ω} ∩ {ω | -B ≤ S₀ ω}) ⊆
        {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
    rintro ω ⟨h1, h0⟩
    simp only [mem_ofPred_eq] at h1 h0 ⊢
    rw [hW_eq ω]
    linarith
  have h1m_nn : 0 ≤ 1 - (1 - r) ^ k :=
    sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith))
  have hmax_nn :
      0 ≤ max (B ^ 2 / ((n - k : ℕ) * w₀ + B ^ 2)) (B / (B + (n - k : ℕ) * a₀)) :=
    le_max_of_le_left (by positivity)
  calc
    (1 - (1 - r) ^ k) *
        max (B ^ 2 / ((n - k : ℕ) * w₀ + B ^ 2)) (B / (B + (n - k : ℕ) * a₀))
      ≤ μ.real {ω | u + B < S₁ ω} * μ.real {ω | -B ≤ S₀ ω} :=
        mul_le_mul hS1_prob hS0_prob hmax_nn measureReal_nonneg
    _ = μ.real ({ω | u + B < S₁ ω} ∩ {ω | -B ≤ S₀ ω}) := hind_real.symm
    _ ≤ μ.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} :=
        measureReal_mono hsub_W

/-! ## 4. Incoming Upper Bounds (`main.tex`, lines 2941–2956) -/

/-- **Incoming Cantelli bound (`main.tex`, lines 2941–2942):**
for centered `ν₀, ν₁` with finite second moments, `j ≤ n`, `0 ≤ V_j`,
`signCountVariance ≤ V_j`, and `0 < d`,
`P(W_j ≤ -d) ≤ V_j / (V_j + d^2)`. -/
theorem prob_commonNoiseSum_le_cantelli
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hInt₀ : Integrable (fun x : ℝ => x ^ 2) ν₀)
    (hInt₁ : Integrable (fun x : ℝ => x ^ 2) ν₁)
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0) (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    {n j : ℕ} (hj : j ≤ n) {V_j d : ℝ} (hV : 0 ≤ V_j)
    (hvar : (n - j : ℕ) * (∫ x : ℝ, x ^ 2 ∂ν₀) + (j : ℝ) * (∫ x : ℝ, x ^ 2 ∂ν₁) ≤ V_j)
    (hd : 0 < d) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
      V_j / (V_j + d ^ 2) := by
  dsimp only
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  let W : (Fin n → ℝ × ℝ) → ℝ := fun ω =>
    commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)
  have hWm : Measurable W :=
    measurable_commonNoiseSum
      (fun i => measurable_fst.comp (measurable_pi_apply i))
      (fun i => measurable_snd.comp (measurable_pi_apply i)) j
  let ν_W : Measure ℝ := μ.map W
  have : IsProbabilityMeasure ν_W :=
    ⟨by rw [Measure.map_apply hWm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hW_lp : MemLp W 2 μ := by
    dsimp [W, commonNoiseSum]
    refine memLp_finsetSum (Finset.univ : Finset (Fin n)) fun i _ => ?_
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · split
      · exact (measurable_snd.comp (measurable_pi_apply i)).aestronglyMeasurable
      · exact (measurable_fst.comp (measurable_pi_apply i)).aestronglyMeasurable
    · split
      · exact (Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₁
      · exact (Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i).integrable_comp_of_integrable hInt₀
  have hW_2 : Integrable (fun y : ℝ => y ^ 2) ν_W :=
    (integrable_map_measure (by fun_prop) hWm.aemeasurable).mpr hW_lp.integrable_sq
  have hW_1 : Integrable (fun y : ℝ => y) ν_W := integrable_id_of_integrable_sq hW_2
  have hW_mean : (∫ y : ℝ, y ∂ν_W) = 0 := by
    rw [integral_map hWm.aemeasurable (by fun_prop)]
    dsimp [W, commonNoiseSum]
    rw [integral_finsetSum Finset.univ fun i _ => by
      split
      · exact Mixture.integrable_pairedNoiseLaw_snd ν₀ ν₁ n i
          (integrable_id_of_integrable_sq hInt₁)
      · exact Mixture.integrable_pairedNoiseLaw_fst ν₀ ν₁ n i
          (integrable_id_of_integrable_sq hInt₀)]
    have h0 : ∀ i : Fin n,
        (∫ ω : Fin n → ℝ × ℝ, (if i.val < j then (ω i).2 else (ω i).1) ∂μ) = 0 := by
      intro i
      split
      · have hp_m := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
        have hi := integral_map (f := fun x : ℝ => x) hp_m.aemeasurable (by fun_prop)
        rw [hp_m.map_eq] at hi; exact hi.symm.trans hMean₁
      · have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
        have hi := integral_map (f := fun x : ℝ => x) hp_m.aemeasurable (by fun_prop)
        rw [hp_m.map_eq] at hi; exact hi.symm.trans hMean₀
    simp [h0]
  have hW_var : (∫ y : ℝ, y ^ 2 ∂ν_W) ≤ V_j := by
    rw [integral_map hWm.aemeasurable (by fun_prop)]
    exact (Mixture.commonNoiseSum_second_moment ν₀ ν₁ hInt₀ hInt₁ hMean₀ hMean₁ n j hj).le.trans hvar
  have hcant := closedCDF_le_cantelli_of_var ν_W hW_1 hW_2 hW_mean hV hd.le (by positivity) hW_var
  unfold closedCDF ν_W at hcant
  rwa [map_measureReal_apply hWm measurableSet_Iic] at hcant

/-- Smooth integral remainder `ψ(s) = ∫_{0..1} (1 - u) exp(s u) du`, which satisfies
`exp(s) - 1 - s = s^2 * ψ(s)` for every `s : ℝ` (`ψ(0) = 1 / 2`) and is nonnegative,
nondecreasing, and convex on `ℝ`. -/
def expQuadRemainder (s : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, (1 - u) * Real.exp (s * u)

/-- Exact identity `exp(s) - 1 - s = s^2 * expQuadRemainder s` for every `s : ℝ`. -/
theorem exp_sub_one_sub_eq_sq_mul_expQuadRemainder (s : ℝ) :
    Real.exp s - 1 - s = s ^ 2 * expQuadRemainder s := by
  unfold expQuadRemainder
  rw [← intervalIntegral.integral_const_mul]
  have hd : ∀ u : ℝ,
      HasDerivAt (fun v : ℝ => (s + 1 - s * v) * Real.exp (s * v))
        (s ^ 2 * ((1 - u) * Real.exp (s * u))) u := fun u => by
    have h1 : HasDerivAt (fun v : ℝ => s + 1 - s * v) (-s) u := by
      simpa using ((hasDerivAt_id u).const_mul s).const_sub (s + 1)
    have h2 : HasDerivAt (fun v : ℝ => Real.exp (s * v)) (s * Real.exp (s * u)) u :=
      (((hasDerivAt_id u).const_mul s).exp).congr_deriv (by dsimp only [id_eq]; ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun u : ℝ => s ^ 2 * ((1 - u) * Real.exp (s * u)))
      volume 0 1 :=
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hint]
  simp only [mul_zero, sub_zero, mul_one, Real.exp_zero]
  ring

theorem expQuadRemainder_nonneg (s : ℝ) : 0 ≤ expQuadRemainder s := by
  unfold expQuadRemainder
  refine intervalIntegral.integral_nonneg (zero_le_one' ℝ) fun u hu => ?_
  exact mul_nonneg (sub_nonneg.mpr hu.2) (Real.exp_nonneg _)

theorem expQuadRemainder_mono : Monotone expQuadRemainder := by
  intro s₁ s₂ hs
  unfold expQuadRemainder
  refine intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun u hu => ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hs hu.1))
    (sub_nonneg.mpr hu.2)

theorem expQuadRemainder_convex : ConvexOn ℝ univ expQuadRemainder := by
  refine ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  unfold expQuadRemainder
  have hc1 : Continuous (fun u : ℝ => (1 - u) * Real.exp (s₁ * u)) := by fun_prop
  have hc2 : Continuous (fun u : ℝ => (1 - u) * Real.exp (s₂ * u)) := by fun_prop
  have hcab : Continuous (fun u : ℝ => (1 - u) * Real.exp ((a * s₁ + b * s₂) * u)) := by fun_prop
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hc1.const_mul a |>.intervalIntegrable 0 1)
      (hc2.const_mul b |>.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_mono_on (zero_le_one' ℝ)
    (hcab.intervalIntegrable 0 1)
    (((hc1.const_mul a).add (hc2.const_mul b)).intervalIntegrable 0 1) fun u hu => ?_
  have hexp_conv := convexOn_exp.2 (mem_univ (s₁ * u)) (mem_univ (s₂ * u)) ha hb hab
  simp only [smul_eq_mul] at hexp_conv
  have harg : a * (s₁ * u) + b * (s₂ * u) = (a * s₁ + b * s₂) * u := by ring
  rw [harg] at hexp_conv
  calc
    (1 - u) * Real.exp ((a * s₁ + b * s₂) * u)
      ≤ (1 - u) * (a * Real.exp (s₁ * u) + b * Real.exp (s₂ * u)) :=
        mul_le_mul_of_nonneg_left hexp_conv (sub_nonneg.mpr hu.2)
    _ = a * ((1 - u) * Real.exp (s₁ * u)) + b * ((1 - u) * Real.exp (s₂ * u)) := by ring

/-- One-sided variance-only MGF majorant `M(w; B, t) = (B^2 exp(-t w / B) + w exp(t B)) / (B^2 + w)`
(`j:finite:one-sided-mgf`, `main.tex` line 2945). -/
def oneSidedMgfM (B t w : ℝ) : ℝ :=
  (B ^ 2 * Real.exp (-t * w / B) + w * Real.exp (t * B)) / (B ^ 2 + w)

/-- Derivative formula for `w ↦ oneSidedMgfM B t w`:
`∂_w M(w; B, t) = t^2 * exp(-t w / B) * expQuadRemainder (t (B + w / B))`
(`≥ 0` and antitone in `w` on `[0, ∞)` when `B > 0` and `t ≥ 0`). -/
def oneSidedMgfMDeriv (B t w : ℝ) : ℝ :=
  t ^ 2 * Real.exp (-t * w / B) * expQuadRemainder (t * (B + w / B))

theorem hasDerivAt_oneSidedMgfM {B : ℝ} (hB : 0 < B) (t w : ℝ) (hw : -B ^ 2 < w) :
    HasDerivAt (oneSidedMgfM B t) (oneSidedMgfMDeriv B t w) w := by
  have hden_pos : 0 < B ^ 2 + w := by linarith
  have heq_nhds : oneSidedMgfM B t =ᶠ[nhds w]
      fun v : ℝ => Real.exp (t * B) + B ^ 2 * (Real.exp (-t * v / B) - Real.exp (t * B)) / (B ^ 2 + v) := by
    filter_upwards [isOpen_Ioi.mem_nhds hw] with v hv
    have hv_pos : 0 < B ^ 2 + v := by linarith [mem_Ioi.mp hv]
    unfold oneSidedMgfM
    field_simp [hv_pos.ne']
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq_nhds
  have hd_exp : HasDerivAt (fun v : ℝ => Real.exp (-t * v / B))
      ((-t / B) * Real.exp (-t * w / B)) w := by
    have hl : HasDerivAt (fun v : ℝ => -t * v / B) (-t / B) w :=
      (((hasDerivAt_id w).const_mul (-t)).div_const B).congr_deriv (by ring)
    exact hl.exp.congr_deriv (by ring)
  have hd_num : HasDerivAt (fun v : ℝ => B ^ 2 * (Real.exp (-t * v / B) - Real.exp (t * B)))
      (B ^ 2 * ((-t / B) * Real.exp (-t * w / B))) w :=
    (hd_exp.sub_const _).const_mul (B ^ 2)
  have hd_den : HasDerivAt (fun v : ℝ => B ^ 2 + v) 1 w :=
    (hasDerivAt_id w).const_add (B ^ 2)
  have hd_quot := (hd_num.div hd_den hden_pos.ne').const_add (Real.exp (t * B))
  refine hd_quot.congr_deriv ?_
  unfold oneSidedMgfMDeriv
  set S : ℝ := t * (B + w / B)
  have hS_exp : Real.exp (t * B) = Real.exp (-t * w / B) * Real.exp S := by
    rw [← Real.exp_add]
    congr 1
    dsimp [S]
    field_simp [hB.ne']
    ring
  have hrem := exp_sub_one_sub_eq_sq_mul_expQuadRemainder S
  have hS_sq : S ^ 2 = t ^ 2 * (B ^ 2 + w) ^ 2 / B ^ 2 := by
    dsimp [S]; field_simp [hB.ne']
  have hnum_alg :
      B ^ 2 * (-t / B * Real.exp (-t * w / B)) * (B ^ 2 + w) -
          B ^ 2 * (Real.exp (-t * w / B) - Real.exp (t * B)) * 1 =
        B ^ 2 * Real.exp (-t * w / B) * (Real.exp S - 1 - S) := by
    rw [hS_exp]
    dsimp [S]
    field_simp [hB.ne']
    ring
  rw [hnum_alg, hrem, hS_sq]
  field_simp [hB.ne', hden_pos.ne']

/-- Integral formula showing `oneSidedMgfMDeriv B t` is nonnegative and antitone on `[0, ∞)`,
plus monotonicity and tangent-line upper bound (concavity) of `oneSidedMgfM B t` on `[0, ∞)`
(`main.tex`, lines 2946–2948). -/
theorem oneSidedMgfM_mono_and_tangent {B t : ℝ} (hB : 0 < B) (ht : 0 ≤ t) :
    (∀ w ≥ 0, 0 ≤ oneSidedMgfMDeriv B t w) ∧
      AntitoneOn (oneSidedMgfMDeriv B t) (Ici 0) ∧
      MonotoneOn (oneSidedMgfM B t) (Ici 0) ∧
      (∀ {w₀ w : ℝ}, 0 ≤ w₀ → 0 ≤ w →
        oneSidedMgfM B t w ≤
          oneSidedMgfM B t w₀ + oneSidedMgfMDeriv B t w₀ * (w - w₀)) := by
  have hderiv_int : ∀ w : ℝ,
      oneSidedMgfMDeriv B t w =
        t ^ 2 *
          ∫ u in (0 : ℝ)..1,
            (1 - u) * Real.exp (t * B * u) * Real.exp (-t * (1 - u) * w / B) := by
    intro w
    unfold oneSidedMgfMDeriv expQuadRemainder
    rw [mul_assoc (t ^ 2), ← intervalIntegral.integral_const_mul]
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hexp :
        Real.exp (-t * w / B) * ((1 - u) * Real.exp (t * (B + w / B) * u)) =
          (1 - u) * Real.exp (t * B * u) * Real.exp (-t * (1 - u) * w / B) := by
      calc
        Real.exp (-t * w / B) * ((1 - u) * Real.exp (t * (B + w / B) * u))
          = (1 - u) * (Real.exp (-t * w / B) * Real.exp (t * (B + w / B) * u)) := by ring
        _ = (1 - u) * (Real.exp (t * B * u) * Real.exp (-t * (1 - u) * w / B)) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 2
            field_simp [hB.ne']
            ring
        _ = _ := by ring
    exact hexp
  have hd_nn : ∀ w ≥ 0, 0 ≤ oneSidedMgfMDeriv B t w := fun w _ => by
    unfold oneSidedMgfMDeriv
    exact mul_nonneg (by positivity) (expQuadRemainder_nonneg _)
  have hd_anti : AntitoneOn (oneSidedMgfMDeriv B t) (Ici 0) := by
    intro w₁ _ w₂ _ hw12
    rw [hderiv_int w₁, hderiv_int w₂]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine intervalIntegral.integral_mono_on (zero_le_one' ℝ)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1) fun u hu => ?_
    have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
    have hexp_le : Real.exp (-t * (1 - u) * w₂ / B) ≤ Real.exp (-t * (1 - u) * w₁ / B) := by
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ hB.le
      have : t * (1 - u) * w₁ ≤ t * (1 - u) * w₂ :=
        mul_le_mul_of_nonneg_left hw12 (mul_nonneg ht hu1)
      linarith
    exact mul_le_mul_of_nonneg_left hexp_le (mul_nonneg hu1 (Real.exp_nonneg _))
  have hm_mono : MonotoneOn (oneSidedMgfM B t) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := oneSidedMgfMDeriv B t)
      (convex_Ici 0) ?_ ?_ ?_
    · intro w hw
      exact (hasDerivAt_oneSidedMgfM hB t w (by linarith [mem_Ici.mp hw, sq_pos_of_pos hB])).continuousAt.continuousWithinAt
    · intro w hw
      exact (hasDerivAt_oneSidedMgfM hB t w
        (by linarith [mem_Ici.mp (interior_subset hw), sq_pos_of_pos hB])).hasDerivWithinAt
    · intro w hw
      exact hd_nn w (mem_Ici.mp (interior_subset hw))
  have htangent : ∀ {w₀ w : ℝ}, 0 ≤ w₀ → 0 ≤ w →
      oneSidedMgfM B t w ≤ oneSidedMgfM B t w₀ + oneSidedMgfMDeriv B t w₀ * (w - w₀) := by
    intro w₀ w hw₀ hw
    rcases lt_trichotomy w₀ w with hlt | rfl | hgt
    · have hcont : ContinuousOn (oneSidedMgfM B t) (Icc w₀ w) := fun z hz =>
        (hasDerivAt_oneSidedMgfM hB t z (by linarith [hz.1, sq_pos_of_pos hB])).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Ioo w₀ w, HasDerivAt (oneSidedMgfM B t) (oneSidedMgfMDeriv B t z) z :=
        fun z hz => hasDerivAt_oneSidedMgfM hB t z (by linarith [hz.1, sq_pos_of_pos hB])
      obtain ⟨c, hc, hmvc⟩ := exists_hasDerivAt_eq_slope (oneSidedMgfM B t) (oneSidedMgfMDeriv B t)
        hlt hcont hdiff
      have hslope : oneSidedMgfM B t w - oneSidedMgfM B t w₀ =
          oneSidedMgfMDeriv B t c * (w - w₀) :=
        ((eq_div_iff (sub_pos.mpr hlt).ne').mp hmvc).symm
      have hle_c : oneSidedMgfMDeriv B t c ≤ oneSidedMgfMDeriv B t w₀ :=
        hd_anti hw₀ (hw₀.trans hc.1.le) hc.1.le
      have hm := mul_le_mul_of_nonneg_right hle_c (sub_pos.mpr hlt).le
      linarith
    · simp
    · have hcont : ContinuousOn (oneSidedMgfM B t) (Icc w w₀) := fun z hz =>
        (hasDerivAt_oneSidedMgfM hB t z (by linarith [hz.1, sq_pos_of_pos hB])).continuousAt.continuousWithinAt
      have hdiff : ∀ z ∈ Ioo w w₀, HasDerivAt (oneSidedMgfM B t) (oneSidedMgfMDeriv B t z) z :=
        fun z hz => hasDerivAt_oneSidedMgfM hB t z (by linarith [hz.1, sq_pos_of_pos hB])
      obtain ⟨c, hc, hmvc⟩ := exists_hasDerivAt_eq_slope (oneSidedMgfM B t) (oneSidedMgfMDeriv B t)
        hgt hcont hdiff
      have hslope : oneSidedMgfM B t w₀ - oneSidedMgfM B t w =
          oneSidedMgfMDeriv B t c * (w₀ - w) :=
        ((eq_div_iff (sub_pos.mpr hgt).ne').mp hmvc).symm
      have hge_c : oneSidedMgfMDeriv B t w₀ ≤ oneSidedMgfMDeriv B t c :=
        hd_anti (hw.trans hc.1.le) hw₀ hc.2.le
      have hm := mul_le_mul_of_nonneg_right hge_c (sub_pos.mpr hgt).le
      linarith
  exact ⟨hd_nn, hd_anti, hm_mono, htangent⟩

/-- **One-sided variance MGF bound (`j:finite:one-sided-mgf`, `main.tex` line 2945):**
for any measurable centered `Y : Ω → ℝ` on a probability space with `Y ≤ B` a.e. (`0 < B`),
`E[Y^2] ≤ w` (`0 ≤ w`), and `0 ≤ t`, `exp(t Y)` is integrable and
`E[exp(t Y)] ≤ oneSidedMgfM B t w`. -/
theorem integral_exp_mul_le_oneSidedMgfM {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY1 : Integrable Y μ) (hY2 : Integrable (fun ω => Y ω ^ 2) μ)
    (hmean : (∫ ω, Y ω ∂μ) = 0)
    {B t w : ℝ} (hB : 0 < B) (ht : 0 ≤ t) (hbdd : ∀ᵐ ω ∂μ, Y ω ≤ B)
    (hvar : (∫ ω, Y ω ^ 2 ∂μ) ≤ w) :
    Integrable (fun ω => Real.exp (t * Y ω)) μ ∧
      (∫ ω, Real.exp (t * Y ω) ∂μ) ≤ oneSidedMgfM B t w := by
  have hexp_int : Integrable (fun ω => Real.exp (t * Y ω)) μ := by
    refine (integrable_const (Real.exp (t * B))).mono'
      (by fun_prop : Measurable (fun ω => Real.exp (t * Y ω))).aestronglyMeasurable ?_
    filter_upwards [hbdd] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
  refine ⟨hexp_int, ?_⟩
  set v : ℝ := ∫ ω, Y ω ^ 2 ∂μ
  have hv_nn : 0 ≤ v := integral_nonneg fun ω => sq_nonneg (Y ω)
  have hw_nn : 0 ≤ w := hv_nn.trans hvar
  -- Prove at exact variance `v` first, then apply `MonotoneOn (oneSidedMgfM B t) (Ici 0)`.
  suffices hv_le : (∫ ω, Real.exp (t * Y ω) ∂μ) ≤ oneSidedMgfM B t v from
    hv_le.trans ((oneSidedMgfM_mono_and_tangent hB ht).2.2.1 hv_nn hw_nn hvar)
  set a : ℝ := v / B
  have ha_nn : 0 ≤ a := div_nonneg hv_nn hB.le
  set D : ℝ := B + a
  have hD_pos : 0 < D := by dsimp [D]; positivity
  -- Pointwise Hermite bound via `expQuadRemainder_mono`.
  have hpt : ∀ᵐ ω ∂μ,
      Real.exp (t * Y ω) ≤
        Real.exp (-t * a) *
          (1 + t * (Y ω + a) + t ^ 2 * expQuadRemainder (t * D) * (Y ω + a) ^ 2) := by
    filter_upwards [hbdd] with ω hω
    have hs_eq : Real.exp (t * Y ω) = Real.exp (-t * a) * Real.exp (t * (Y ω + a)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hs_eq]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hrem := exp_sub_one_sub_eq_sq_mul_expQuadRemainder (t * (Y ω + a))
    have hmono : expQuadRemainder (t * (Y ω + a)) ≤ expQuadRemainder (t * D) := by
      apply expQuadRemainder_mono
      dsimp [D]
      exact mul_le_mul_of_nonneg_left (by linarith) ht
    have hsq_le :
        (t * (Y ω + a)) ^ 2 * expQuadRemainder (t * (Y ω + a)) ≤
          t ^ 2 * expQuadRemainder (t * D) * (Y ω + a) ^ 2 := by
      have : (t * (Y ω + a)) ^ 2 = t ^ 2 * (Y ω + a) ^ 2 := by ring
      rw [this]
      have hm := mul_le_mul_of_nonneg_left hmono (sq_nonneg (t * (Y ω + a)))
      linarith [show (t * (Y ω + a)) ^ 2 * expQuadRemainder (t * D) =
        t ^ 2 * expQuadRemainder (t * D) * (Y ω + a) ^ 2 by ring]
    linarith
  have hquad_int : Integrable
      (fun ω => Real.exp (-t * a) *
        (1 + t * (Y ω + a) + t ^ 2 * expQuadRemainder (t * D) * (Y ω + a) ^ 2)) μ := by
    have hinner_int : Integrable
        (fun ω => 1 + t * (Y ω + a) + t ^ 2 * expQuadRemainder (t * D) * (Y ω + a) ^ 2) μ := by
      have hexp_poly :
          (fun ω => 1 + t * (Y ω + a) + t ^ 2 * expQuadRemainder (t * D) * (Y ω + a) ^ 2) =
          fun ω =>
            (t ^ 2 * expQuadRemainder (t * D)) * Y ω ^ 2 +
              (t + 2 * a * t ^ 2 * expQuadRemainder (t * D)) * Y ω +
              (1 + t * a + a ^ 2 * t ^ 2 * expQuadRemainder (t * D)) * (1 : ℝ) := by funext ω; ring
      rw [hexp_poly]
      exact integrable_add_pt
        (integrable_add_pt (hY2.const_mul (t ^ 2 * expQuadRemainder (t * D)))
          (hY1.const_mul (t + 2 * a * t ^ 2 * expQuadRemainder (t * D))))
        ((integrable_const (1 : ℝ)).const_mul
          (1 + t * a + a ^ 2 * t ^ 2 * expQuadRemainder (t * D)))
    exact hinner_int.const_mul _
  have hm := integral_mono_ae hexp_int hquad_int hpt
  refine hm.trans_eq ?_
  rw [integral_const_mul]
  have hint_inner :
      (∫ ω, (1 + t * (Y ω + a) + t ^ 2 * expQuadRemainder (t * D) * (Y ω + a) ^ 2) ∂μ) =
        1 + t * a + t ^ 2 * expQuadRemainder (t * D) * (v + a ^ 2) := by
    have hexp_poly :
        (fun ω => 1 + t * (Y ω + a) + t ^ 2 * expQuadRemainder (t * D) * (Y ω + a) ^ 2) =
        fun ω =>
          (t ^ 2 * expQuadRemainder (t * D)) * Y ω ^ 2 +
            (t + 2 * a * t ^ 2 * expQuadRemainder (t * D)) * Y ω +
            (1 + t * a + a ^ 2 * t ^ 2 * expQuadRemainder (t * D)) * (1 : ℝ) := by funext ω; ring
    rw [hexp_poly, integral_lin3_cc hY2 hY1 (integrable_const 1),
      hmean, integral_const, probReal_univ, one_smul]
    change t ^ 2 * expQuadRemainder (t * D) * v +
        (t + 2 * a * t ^ 2 * expQuadRemainder (t * D)) * 0 +
        (1 + t * a + a ^ 2 * t ^ 2 * expQuadRemainder (t * D)) * 1 = _
    ring
  rw [hint_inner]
  unfold oneSidedMgfM
  have htD_rem := exp_sub_one_sub_eq_sq_mul_expQuadRemainder (t * D)
  have ht2_eq :
      t ^ 2 * expQuadRemainder (t * D) * D ^ 2 = Real.exp (t * D) - 1 - t * D := by
    have : (t * D) ^ 2 * expQuadRemainder (t * D) =
        t ^ 2 * expQuadRemainder (t * D) * D ^ 2 := by ring
    linarith [htD_rem]
  have hva_eq : v + a ^ 2 = v * D ^ 2 / (B ^ 2 + v) := by
    dsimp [a, D]
    field_simp [hB.ne', (by positivity : 0 < B ^ 2 + v).ne']
  have hrem_prod :
      t ^ 2 * expQuadRemainder (t * D) * (v + a ^ 2) =
        v / (B ^ 2 + v) * (Real.exp (t * D) - 1 - t * D) := by
    rw [hva_eq]
    calc
      t ^ 2 * expQuadRemainder (t * D) * (v * D ^ 2 / (B ^ 2 + v))
        = (t ^ 2 * expQuadRemainder (t * D) * D ^ 2) * (v / (B ^ 2 + v)) := by ring
      _ = v / (B ^ 2 + v) * (Real.exp (t * D) - 1 - t * D) := by rw [ht2_eq]; ring
  rw [hrem_prod]
  have hexp_split : Real.exp (-t * a) * Real.exp (t * D) = Real.exp (t * B) := by
    rw [← Real.exp_add]; congr 1; dsimp [D]; ring
  have ha_def : -t * a = -t * v / B := by dsimp [a]; ring
  have hden_ne : B ^ 2 + v ≠ 0 := (by positivity : 0 < B ^ 2 + v).ne'
  rw [eq_div_iff hden_ne]
  calc
    Real.exp (-t * a) * (1 + t * a + v / (B ^ 2 + v) * (Real.exp (t * D) - 1 - t * D)) * (B ^ 2 + v)
      = Real.exp (-t * a) * ((1 + t * a) * (B ^ 2 + v) - v * (1 + t * D)) +
          v * (Real.exp (-t * a) * Real.exp (t * D)) := by
          field_simp [hden_ne]; ring
    _ = B ^ 2 * Real.exp (-t * v / B) + v * Real.exp (t * B) := by
          rw [hexp_split]
          have hcoef : (1 + t * a) * (B ^ 2 + v) - v * (1 + t * D) = B ^ 2 := by
            dsimp [a, D]; field_simp [hB.ne']; ring
          rw [hcoef, ha_def]
          ring

/-- **Incoming Chernoff + one-sided MGF product bound (`main.tex`, lines 2945–2948):**
if `ν₀` is centered with `-O₀ ≤ U₀` a.e. (`0 < O₀`), `E[U₀^2] ≤ w₀`, and `ν₁` is centered
with `-a₁ ≤ U₁` a.e. (`0 < a₁`), `E[U₁^2] ≤ w₁`, then for every `j ≤ n`, `d : ℝ`, and `0 ≤ t`,
`P(W_j ≤ -d) ≤ exp(-t d) * (oneSidedMgfM O₀ t w₀)^{n - j} * (oneSidedMgfM a₁ t w₁)^j`. -/
theorem prob_commonNoiseSum_le_chernoff_oneSidedMgfM
    (ν₀ ν₁ : Measure ℝ) [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hInt₀ : Integrable (fun x : ℝ => x ^ 2) ν₀)
    (hInt₁ : Integrable (fun x : ℝ => x ^ 2) ν₁)
    (hMean₀ : (∫ x : ℝ, x ∂ν₀) = 0) (hMean₁ : (∫ x : ℝ, x ∂ν₁) = 0)
    {O₀ a₁ w₀ w₁ t d : ℝ} (hO₀ : 0 < O₀) (ha₁ : 0 < a₁) (ht : 0 ≤ t)
    (hLo₀ : ∀ᵐ x ∂ν₀, -O₀ ≤ x) (hLo₁ : ∀ᵐ x ∂ν₁, -a₁ ≤ x)
    (hvar₀ : (∫ x : ℝ, x ^ 2 ∂ν₀) ≤ w₀) (hvar₁ : (∫ x : ℝ, x ^ 2 ∂ν₁) ≤ w₁)
    {n j : ℕ} (hj : j ≤ n) :
    let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
    μ.real {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d} ≤
      Real.exp (-t * d) *
        (oneSidedMgfM O₀ t w₀) ^ (n - j) * (oneSidedMgfM a₁ t w₁) ^ j := by
  dsimp only
  let μ := Mixture.pairedNoiseLaw ν₀ ν₁ n
  -- Single-factor MGF bounds for `-U₀ ≤ O₀` and `-U₁ ≤ a₁`.
  have hneg0 :
      Integrable (fun x : ℝ => Real.exp (t * (-x))) ν₀ ∧
        (∫ x : ℝ, Real.exp (t * (-x)) ∂ν₀) ≤ oneSidedMgfM O₀ t w₀ := by
    refine integral_exp_mul_le_oneSidedMgfM measurable_neg
      (integrable_id_of_integrable_sq hInt₀).neg
      (hInt₀.congr (Eventually.of_forall fun x => by simp))
      (by rw [integral_neg, hMean₀, neg_zero]) hO₀ ht
      (by filter_upwards [hLo₀] with x hx; linarith)
      (by simpa using hvar₀)
  have hneg1 :
      Integrable (fun x : ℝ => Real.exp (t * (-x))) ν₁ ∧
        (∫ x : ℝ, Real.exp (t * (-x)) ∂ν₁) ≤ oneSidedMgfM a₁ t w₁ := by
    refine integral_exp_mul_le_oneSidedMgfM measurable_neg
      (integrable_id_of_integrable_sq hInt₁).neg
      (hInt₁.congr (Eventually.of_forall fun x => by simp))
      (by rw [integral_neg, hMean₁, neg_zero]) ha₁ ht
      (by filter_upwards [hLo₁] with x hx; linarith)
      (by simpa using hvar₁)
  -- Coordinate factors `F i ω = exp(-t * U_sel i ω)` are mutually independent and bounded.
  let U : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω =>
    if i.val < j then (ω i).2 else (ω i).1
  have hUm : ∀ i, Measurable (U i) := fun i => by
    dsimp [U]
    split
    · exact measurable_snd.comp (measurable_pi_apply i)
    · exact measurable_fst.comp (measurable_pi_apply i)
  have hUind : iIndepFun U μ :=
    independent_selectedNoise (Mixture.pairedNoiseLaw_independent ν₀ ν₁ n) j
  let F : Fin n → (Fin n → ℝ × ℝ) → ℝ := fun i ω => Real.exp (t * (-U i ω))
  have hFm : ∀ i, Measurable (F i) := fun i => by dsimp [F]; have := hUm i; fun_prop
  have hFind : iIndepFun F μ :=
    hUind.comp (fun _ x => Real.exp (t * (-x))) (fun _ => by fun_prop)
  have hFbdd : ∀ i, ∀ᵐ ω ∂μ, |F i ω| ≤ max (Real.exp (t * O₀)) (Real.exp (t * a₁)) := fun i => by
    dsimp [F, U]
    split
    · filter_upwards [Mixture.ae_pairedNoiseLaw_snd ν₀ ν₁ n i hLo₁] with ω hω
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)).trans (le_max_right _ _)
    · filter_upwards [Mixture.ae_pairedNoiseLaw_fst ν₀ ν₁ n i hLo₀] with ω hω
      rw [abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht)).trans (le_max_left _ _)
  -- Induction on finsets `s` to factor `∫ ∏_{i ∈ s} F i = ∏_{i ∈ s} ∫ F i`.
  set C_max : ℝ := max (Real.exp (t * O₀)) (Real.exp (t * a₁))
  have hprod_fact : ∀ s : Finset (Fin n),
      (∀ᵐ ω ∂μ, |∏ i ∈ s, F i ω| ≤ C_max ^ s.card) ∧
        Integrable (fun ω => ∏ i ∈ s, F i ω) μ ∧
        (∫ ω, (∏ i ∈ s, F i ω) ∂μ) = ∏ i ∈ s, ∫ ω, F i ω ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨by simp, integrable_const 1, ?_⟩
      simp [probReal_univ]
    | @insert i s hi ih =>
      obtain ⟨hsb, _, hs_eq⟩ := ih
      have hb_ins : ∀ᵐ ω ∂μ, |∏ k ∈ insert i s, F k ω| ≤ C_max ^ (insert i s).card := by
        filter_upwards [hFbdd i, hsb] with ω hωi hωs
        rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ', abs_mul]
        exact mul_le_mul hωi hωs (abs_nonneg _) (le_max_of_le_left (Real.exp_pos _).le)
      have hint_ins : Integrable (fun ω => ∏ k ∈ insert i s, F k ω) μ := by
        refine (integrable_const (C_max ^ (insert i s).card)).mono'
          ((insert i s).measurable_prod fun k _ => hFm k).aestronglyMeasurable ?_
        filter_upwards [hb_ins] with ω hω
        rw [Real.norm_eq_abs]; exact hω
      refine ⟨hb_ins, hint_ins, ?_⟩
      simp_rw [Finset.prod_insert hi]
      have hind_is : IndepFun (F i) (fun ω => ∏ k ∈ s, F k ω) μ := by
        have hdis : Disjoint ({i} : Finset (Fin n)) s := Finset.disjoint_singleton_left.mpr hi
        have hind_f := hFind.indepFun_finset ({i} : Finset (Fin n)) s hdis hFm
        have hf1 : F i = (fun g : ({i} : Finset (Fin n)) → ℝ => g ⟨i, Finset.mem_singleton_self i⟩) ∘
            (fun ω (k : ({i} : Finset (Fin n))) => F k.val ω) := rfl
        have hf2 : (fun ω => ∏ k ∈ s, F k ω) =
            (fun g : s → ℝ => ∏ k : s, g k) ∘ (fun ω (k : s) => F k.val ω) := by
          funext ω
          dsimp only [Function.comp_def]
          rw [Finset.univ_eq_attach]
          exact (Finset.prod_attach s fun k => F k ω).symm
        rw [hf1, hf2]
        exact hind_f.comp (measurable_pi_apply _)
          (Finset.measurable_prod Finset.univ fun k _ => measurable_pi_apply k)
      have hmul := hind_is.integral_fun_comp_mul_comp (hFm i).aemeasurable
        (s.measurable_prod fun k _ => hFm k).aemeasurable
        measurable_id.aestronglyMeasurable measurable_id.aestronglyMeasurable
      dsimp only [id_eq] at hmul
      rw [hmul, hs_eq]
  obtain ⟨_, hprod_int, hprod_eq⟩ := hprod_fact Finset.univ
  have hexp_W_eq : ∀ ω, Real.exp (-t * commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2)) =
      ∏ i : Fin n, F i ω := by
    intro ω
    rw [← Real.exp_sum]
    congr 1
    unfold commonNoiseSum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [F, U]; ring
  -- Chernoff Markov step: `1_{W_j ≤ -d} ≤ exp(-t d) * exp(-t W_j)`.
  let E : Set (Fin n → ℝ × ℝ) :=
    {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ -d}
  have hE_meas : MeasurableSet E :=
    measurableSet_le
      (measurable_commonNoiseSum
        (fun i => measurable_fst.comp (measurable_pi_apply i))
        (fun i => measurable_snd.comp (measurable_pi_apply i)) j)
      measurable_const
  have hmarkov_pt : ∀ ω,
      E.indicator (fun _ => (1 : ℝ)) ω ≤ Real.exp (-t * d) * ∏ i : Fin n, F i ω := by
    intro ω
    rw [← hexp_W_eq ω, ← Real.exp_add]
    by_cases hmem : ω ∈ E
    · rw [indicator_of_mem hmem]
      have hle : d + commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤ 0 := by
        simp only [E, mem_ofPred_eq] at hmem; linarith
      have hexp0 : (0 : ℝ) ≤ -t * d + -t * commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) := by
        have := mul_nonpos_of_nonneg_of_nonpos ht hle
        linarith
      exact Real.one_le_exp hexp0
    · rw [indicator_of_notMem hmem]
      exact (Real.exp_pos _).le
  have hm := integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas)
    (hprod_int.const_mul _) hmarkov_pt
  rw [integral_indicator hE_meas, integral_const, Measure.real, Measure.restrict_apply_univ,
    smul_eq_mul, mul_one, integral_const_mul, hprod_eq] at hm
  change μ.real E ≤ Real.exp (-t * d) * ∏ i : Fin n, ∫ ω, F i ω ∂μ at hm
  refine hm.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  -- Bound each factor `∫ F i ≤ if i < j then M_1 else M_0`.
  have hFi_le : ∀ i : Fin n,
      (∫ ω, F i ω ∂μ) ≤
        if i.val < j then oneSidedMgfM a₁ t w₁ else oneSidedMgfM O₀ t w₀ := by
    intro i
    dsimp [F, U]
    split_ifs with hij
    · have hp_m := Mixture.pairedNoiseLaw_snd_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => Real.exp (t * (-x))) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi
      exact hi.symm.trans_le hneg1.2
    · have hp_m := Mixture.pairedNoiseLaw_fst_preserving ν₀ ν₁ n i
      have hi := integral_map (f := fun x : ℝ => Real.exp (t * (-x))) hp_m.aemeasurable (by fun_prop)
      rw [hp_m.map_eq] at hi
      exact hi.symm.trans_le hneg0.2
  have hprod_bound :
      (∏ i : Fin n, ∫ ω, F i ω ∂μ) ≤
        ∏ i : Fin n, (if i.val < j then oneSidedMgfM a₁ t w₁ else oneSidedMgfM O₀ t w₀) :=
    prod_le_prod_nonneg_cc Finset.univ
      (fun i _ => integral_nonneg fun ω => (Real.exp_pos _).le)
      (fun i _ => hFi_le i)
  refine hprod_bound.trans_eq ?_
  rw [Fin.prod_univ_eq_prod_range
    (fun i : ℕ => if i < j then oneSidedMgfM a₁ t w₁ else oneSidedMgfM O₀ t w₀) n]
  have hn_eq : n = j + (n - j) := by omega
  rw [hn_eq, Finset.prod_range_add]
  have hfirst :
      (∏ i ∈ Finset.range j,
          if i < j then oneSidedMgfM a₁ t w₁ else oneSidedMgfM O₀ t w₀) =
        (oneSidedMgfM a₁ t w₁) ^ j := by
    have hc : ∀ i ∈ Finset.range j,
        (if i < j then oneSidedMgfM a₁ t w₁ else oneSidedMgfM O₀ t w₀) =
          oneSidedMgfM a₁ t w₁ := fun i hi => by simp [Finset.mem_range.mp hi]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_range]
  have hlast :
      (∏ i ∈ Finset.range (n - j),
          if j + i < j then oneSidedMgfM a₁ t w₁ else oneSidedMgfM O₀ t w₀) =
        (oneSidedMgfM O₀ t w₀) ^ (n - j) := by
    have hc : ∀ i ∈ Finset.range (n - j),
        (if j + i < j then oneSidedMgfM a₁ t w₁ else oneSidedMgfM O₀ t w₀) =
          oneSidedMgfM O₀ t w₀ := fun i _ => by simp [show ¬ (j + i < j) by omega]
    rw [Finset.prod_congr rfl hc, Finset.prod_const, Finset.card_range]
  rw [hfirst, hlast]
  have hsub_eq : j + (n - j) - j = n - j := by omega
  rw [hsub_eq, mul_comm]

/-- **Cubic-moment secant MGF upper bound (`main.tex`, lines 2948–2950):**
for `A < B`, any `s : ℝ`, and `x ∈ [A, B]`, convexity of `expQuadRemainder` gives
`exp(s x) ≤ 1 + s x + c₂ x^2 + c₃ x^3` with
`c₂ = s^2 * (B * ψ(s A) - A * ψ(s B)) / (B - A)` (`≥ 0` when `A ≤ 0 ≤ B`) and
`c₃ = s^2 * (ψ(s B) - ψ(s A)) / (B - A)` (`≥ 0` when `0 ≤ s`, `≤ 0` when `s ≤ 0`). -/
theorem exp_le_cubic_secant {A B : ℝ} (hAB : A < B) (s : ℝ) :
    let c₂ := s ^ 2 * (B * expQuadRemainder (s * A) - A * expQuadRemainder (s * B)) / (B - A)
    let c₃ := s ^ 2 * (expQuadRemainder (s * B) - expQuadRemainder (s * A)) / (B - A)
    (A ≤ 0 → 0 ≤ B → 0 ≤ c₂) ∧
      (0 ≤ s → 0 ≤ c₃) ∧
      (s ≤ 0 → c₃ ≤ 0) ∧
      (∀ x ∈ Icc A B, Real.exp (s * x) ≤ 1 + s * x + c₂ * x ^ 2 + c₃ * x ^ 3) := by
  dsimp only
  have hBA : 0 < B - A := sub_pos.mpr hAB
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hA0 hB0
    have h1 : 0 ≤ expQuadRemainder (s * A) := expQuadRemainder_nonneg _
    have h2 : 0 ≤ expQuadRemainder (s * B) := expQuadRemainder_nonneg _
    have hnum : 0 ≤ B * expQuadRemainder (s * A) - A * expQuadRemainder (s * B) := by nlinarith
    exact div_nonneg (mul_nonneg (sq_nonneg s) hnum) hBA.le
  · intro hs0
    have hm : expQuadRemainder (s * A) ≤ expQuadRemainder (s * B) :=
      expQuadRemainder_mono (mul_le_mul_of_nonneg_left hAB.le hs0)
    exact div_nonneg (mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hm)) hBA.le
  · intro hs0
    have hm : expQuadRemainder (s * B) ≤ expQuadRemainder (s * A) :=
      expQuadRemainder_mono (mul_le_mul_of_nonpos_left hAB.le hs0)
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) (sub_nonpos.mpr hm)) hBA.le
  · intro x hx
    set wA : ℝ := (B - x) / (B - A)
    set wB : ℝ := (x - A) / (B - A)
    have hwA : 0 ≤ wA := div_nonneg (sub_nonneg.mpr hx.2) hBA.le
    have hwB : 0 ≤ wB := div_nonneg (sub_nonneg.mpr hx.1) hBA.le
    have hw_sum : wA + wB = 1 := by dsimp [wA, wB]; field_simp [hBA.ne']; ring
    have hx_comb : wA * (s * A) + wB * (s * B) = s * x := by
      dsimp [wA, wB]; field_simp [hBA.ne']; ring
    have hconv := expQuadRemainder_convex.2 (mem_univ (s * A)) (mem_univ (s * B)) hwA hwB hw_sum
    simp only [smul_eq_mul] at hconv
    rw [hx_comb] at hconv
    have hrem := exp_sub_one_sub_eq_sq_mul_expQuadRemainder (s * x)
    have hmul := mul_le_mul_of_nonneg_left hconv (sq_nonneg (s * x))
    have hsec_alg :
        (s * x) ^ 2 * (wA * expQuadRemainder (s * A) + wB * expQuadRemainder (s * B)) =
          (s ^ 2 * (B * expQuadRemainder (s * A) - A * expQuadRemainder (s * B)) / (B - A)) *
              x ^ 2 +
            (s ^ 2 * (expQuadRemainder (s * B) - expQuadRemainder (s * A)) / (B - A)) *
              x ^ 3 := by
      dsimp [wA, wB]; field_simp [hBA.ne']; ring
    linarith

/-- **Weighted AM–GM with positive pivots (`main.tex`, lines 2952–2954):**
for `0 ≤ Q₀`, `0 ≤ Q₁`, `0 < P₀`, `0 < P₁`, `0 < n`, and `j ≤ n`,
`Q₀^{n - j} * Q₁^j ≤ P₀^{n - j} * P₁^j * (((n - j)/n) * (Q₀ / P₀) + (j / n) * (Q₁ / P₁))^n`. -/
theorem weighted_pow_amgm_pivots {Q₀ Q₁ P₀ P₁ : ℝ}
    (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    {n j : ℕ} (hn : 0 < n) (hj : j ≤ n) :
    Q₀ ^ (n - j) * Q₁ ^ j ≤
      P₀ ^ (n - j) * P₁ ^ j *
        (((n - j : ℕ) : ℝ) / (n : ℝ) * (Q₀ / P₀) + (j : ℝ) / (n : ℝ) * (Q₁ / P₁)) ^ n := by
  set u₀ : ℝ := Q₀ / P₀
  set u₁ : ℝ := Q₁ / P₁
  have hu₀ : 0 ≤ u₀ := div_nonneg hQ₀ hP₀.le
  have hu₁ : 0 ≤ u₁ := div_nonneg hQ₁ hP₁.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set M : ℝ := ((n - j : ℕ) : ℝ) / (n : ℝ) * u₀ + (j : ℝ) / (n : ℝ) * u₁
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hQ0_eq : Q₀ = P₀ * u₀ := by dsimp [u₀]; field_simp [hP₀.ne']
  have hQ1_eq : Q₁ = P₁ * u₁ := by dsimp [u₁]; field_simp [hP₁.ne']
  rw [hQ0_eq, hQ1_eq, mul_pow, mul_pow]
  have hlhs_eq :
      (P₀ ^ (n - j) * u₀ ^ (n - j)) * (P₁ ^ j * u₁ ^ j) =
        P₀ ^ (n - j) * P₁ ^ j * (u₀ ^ (n - j) * u₁ ^ j) := by ring
  rw [hlhs_eq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
  · -- Degenerate `M = 0` case: at least one active factor vanishes.
    rw [← hM0, zero_pow hn.ne']
    rcases Nat.eq_zero_or_pos j with rfl | hj_pos
    · have : u₀ = 0 := by
        dsimp [M] at hM0
        rw [div_self hn_pos.ne', one_mul, Nat.cast_zero, zero_div, zero_mul,
          add_zero] at hM0
        exact hM0.symm
      rw [this, Nat.sub_zero, zero_pow hn.ne', zero_mul]
    · have hu1_0 : u₁ = 0 := by
        have h1 : 0 ≤ ((n - j : ℕ) : ℝ) / (n : ℝ) * u₀ := by positivity
        have h2 : (j : ℝ) / (n : ℝ) * u₁ ≤ 0 := by dsimp [M] at hM0; linarith
        have hj_div_pos : 0 < (j : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hj_pos) hn_pos
        exact le_antisymm (nonpos_of_mul_nonpos_right h2 hj_div_pos) hu₁
      rw [hu1_0, zero_pow hj_pos.ne', mul_zero]
  · -- Positive `M > 0`: apply `x ≤ exp(x - 1)` to `u₀ / M` and `u₁ / M`.
    have he0 : u₀ / M ≤ Real.exp (u₀ / M - 1) := by
      linarith [Real.add_one_le_exp (u₀ / M - 1)]
    have he1 : u₁ / M ≤ Real.exp (u₁ / M - 1) := by
      linarith [Real.add_one_le_exp (u₁ / M - 1)]
    have hp0 := pow_le_pow_left₀ (div_nonneg hu₀ hM_pos.le) he0 (n - j)
    have hp1 := pow_le_pow_left₀ (div_nonneg hu₁ hM_pos.le) he1 j
    have hprod_le :
        (u₀ / M) ^ (n - j) * (u₁ / M) ^ j ≤
          Real.exp (u₀ / M - 1) ^ (n - j) * Real.exp (u₁ / M - 1) ^ j :=
      mul_le_mul hp0 hp1 (by positivity) (by positivity)
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add] at hprod_le
    have hexp_zero :
        ((n - j : ℕ) : ℝ) * (u₀ / M - 1) + (j : ℝ) * (u₁ / M - 1) = 0 := by
      have hsub_n : ((n - j : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hj
      have hM_mul : ((n - j : ℕ) : ℝ) * u₀ + (j : ℝ) * u₁ = (n : ℝ) * M := by
        dsimp [M]; field_simp [hn_pos.ne']
      calc
        ((n - j : ℕ) : ℝ) * (u₀ / M - 1) + (j : ℝ) * (u₁ / M - 1)
          = (((n - j : ℕ) : ℝ) * u₀ + (j : ℝ) * u₁) / M - (((n - j : ℕ) : ℝ) + (j : ℝ)) := by ring
        _ = (n : ℝ) * M / M - (n : ℝ) := by rw [hM_mul, hsub_n]
        _ = 0 := by rw [mul_div_cancel_right₀ _ hM_pos.ne', sub_self]
    rw [hexp_zero, Real.exp_zero, div_pow u₀ M, div_pow u₁ M] at hprod_le
    have hM_pow : M ^ (n - j) * M ^ j = M ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hj]
    have hdiv_eq :
        u₀ ^ (n - j) / M ^ (n - j) * (u₁ ^ j / M ^ j) =
          (u₀ ^ (n - j) * u₁ ^ j) / M ^ n := by
      rw [div_mul_div_comm, hM_pow]
    rw [hdiv_eq, div_le_iff₀ (pow_pos hM_pos n), one_mul] at hprod_le
    exact hprod_le

/-! ## 5. Fractional Vertex Bound, Binomial Endpoint Minimum, Gate, and Proposition `j:finite:count-cell` -/

/-- **Fractional convex-over-affine vertex maximum (`j:finite:normalized-vertex`,
`main.tex` lines 2958–2962):**
if `F(x) ≤ ∑_{v ∈ V} w(v) F(v)` and `L(x) = ∑_{v ∈ V} w(v) L(v)` for nonnegative weights `w`
summing to `1` on a nonempty `V`, and `0 < L(v)` for every `v ∈ V`, then `0 < L(x)` and
`F(x) / L(x) ≤ V.sup' hV (fun v => F v / L v)`. -/
theorem div_le_sup_vertices_of_convex_comb {ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (F L w : ι → ℝ) {x_F x_L : ℝ}
    (hw_nn : ∀ v ∈ V, 0 ≤ w v) (hw_sum : (∑ v ∈ V, w v) = 1)
    (hF_le : x_F ≤ ∑ v ∈ V, w v * F v)
    (hL_eq : x_L = ∑ v ∈ V, w v * L v)
    (hL_pos : ∀ v ∈ V, 0 < L v) :
    0 < x_L ∧ x_F / x_L ≤ V.sup' hV (fun v => F v / L v) := by
  classical
  have hxL_pos : 0 < x_L := by
    obtain ⟨v₀, hv₀, hw_pos⟩ : ∃ v ∈ V, 0 < w v := by
      by_contra hall
      have hall' : ∀ v ∈ V, w v ≤ 0 := fun v hv => not_lt.mp fun hpos => hall ⟨v, hv, hpos⟩
      have h0 : (∑ v ∈ V, w v) = 0 :=
        Finset.sum_eq_zero fun v hv => le_antisymm (hall' v hv) (hw_nn v hv)
      linarith
    rw [hL_eq, ← Finset.add_sum_erase _ _ hv₀]
    have hrest : 0 ≤ ∑ v ∈ V.erase v₀, w v * L v :=
      Finset.sum_nonneg fun v hv =>
        mul_nonneg (hw_nn v (Finset.mem_of_mem_erase hv))
          (hL_pos v (Finset.mem_of_mem_erase hv)).le
    exact add_pos_of_pos_of_nonneg (mul_pos hw_pos (hL_pos v₀ hv₀)) hrest
  refine ⟨hxL_pos, ?_⟩
  set M : ℝ := V.sup' hV (fun v => F v / L v)
  rw [div_le_iff₀ hxL_pos]
  calc
    x_F ≤ ∑ v ∈ V, w v * F v := hF_le
    _ ≤ ∑ v ∈ V, w v * (M * L v) := by
        refine Finset.sum_le_sum fun v hv => ?_
        have hv_le : F v / L v ≤ M := Finset.le_sup' (fun u => F u / L u) hv
        exact mul_le_mul_of_nonneg_left ((div_le_iff₀ (hL_pos v hv)).mp hv_le) (hw_nn v hv)
    _ = M * ∑ v ∈ V, w v * L v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ = M * x_L := by rw [← hL_eq]

/-- **Binomial weight endpoint minimum (`main.tex`, lines 2985–2989):**
on any `[p_l, p_u] ⊆ [0, 1]` and `k ≤ n`, unimodality of `p ↦ C(n, k) p^k (1 - p)^{n - k}` gives
`min (signBinomWeight n p_l k) (signBinomWeight n p_u k) ≤ signBinomWeight n p k`. -/
theorem binomial_term_ge_min_endpoints {n k : ℕ} (hk : k ≤ n)
    {p_l p_u p : ℝ} (hpl : 0 ≤ p_l) (hpu : p_u ≤ 1) (hp : p ∈ Icc p_l p_u) :
    min (signBinomWeight n p_l k) (signBinomWeight n p_u k) ≤ signBinomWeight n p k := by
  let g : ℝ → ℝ := fun x => x ^ k * (1 - x) ^ (n - k)
  suffices hg : min (g p_l) (g p_u) ≤ g p by
    unfold signBinomWeight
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

/-- **Count/phase root-covering gate (`main.tex`, lines 2992–2993):**
if `n p_l - H_- h_u > -1 / 2` and `n p_u + H_+ h_u < n + 1 / 2` (`0 ≤ H_-`, `0 ≤ H_+`), then for
every `p ∈ [p_l, p_u]`, `h ∈ [0, h_u]`, and `H ∈ [-H_-, H_+]`, there exist `k ≤ n` and
`u ∈ [-1 / 2, 1 / 2]` such that `n p + h H = k + u`. -/
theorem exists_count_and_phase_of_gates (n : ℕ)
    {p_l p_u h_u H_minus H_plus p h H : ℝ}
    (hHm : 0 ≤ H_minus) (hHp : 0 ≤ H_plus)
    (hgate_lo : -(1 / 2 : ℝ) < (n : ℝ) * p_l - H_minus * h_u)
    (hgate_hi : (n : ℝ) * p_u + H_plus * h_u < (n : ℝ) + 1 / 2)
    (hp : p ∈ Icc p_l p_u) (hh : h ∈ Icc (0 : ℝ) h_u)
    (hH : H ∈ Icc (-H_minus) H_plus) :
    ∃ k ≤ n, ∃ u ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), (n : ℝ) * p + h * H = (k : ℝ) + u := by
  set z : ℝ := (n : ℝ) * p + h * H
  have hnp_lo : (n : ℝ) * p_l ≤ (n : ℝ) * p :=
    mul_le_mul_of_nonneg_left hp.1 (Nat.cast_nonneg n)
  have hnp_hi : (n : ℝ) * p ≤ (n : ℝ) * p_u :=
    mul_le_mul_of_nonneg_left hp.2 (Nat.cast_nonneg n)
  have hhH_lo : -H_minus * h_u ≤ h * H := by
    have h1 : (-H_minus) * h ≤ h * H := by
      have := mul_le_mul_of_nonneg_left hH.1 hh.1
      linarith
    have h2 : -H_minus * h_u ≤ (-H_minus) * h := by
      have := mul_le_mul_of_nonneg_left hh.2 hHm
      linarith
    linarith
  have hhH_hi : h * H ≤ H_plus * h_u := by
    have h1 : h * H ≤ h * H_plus := mul_le_mul_of_nonneg_left hH.2 hh.1
    have h2 : h * H_plus ≤ h_u * H_plus := mul_le_mul_of_nonneg_right hh.2 hHp
    linarith
  have hz_lo : 0 < z + 1 / 2 := by dsimp [z]; linarith
  have hz_hi : z + 1 / 2 < ((n + 1 : ℕ) : ℝ) := by dsimp [z]; push_cast; linarith
  set m : ℤ := ⌊z + 1 / 2⌋
  have hm_nonneg : 0 ≤ m := Int.floor_nonneg.mpr hz_lo.le
  have hm_lt : m < (n + 1 : ℤ) := by
    have hle : (m : ℝ) ≤ z + 1 / 2 := Int.floor_le (z + 1 / 2)
    have hlt_cast : (m : ℝ) < ((n + 1 : ℤ) : ℝ) := by exact_mod_cast hle.trans_lt hz_hi
    exact Int.cast_lt.mp hlt_cast
  let k : ℕ := m.toNat
  have hk_cast : (k : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  have hk_le : k ≤ n := by omega
  have hkm_real : (k : ℝ) = (m : ℝ) := by exact_mod_cast hk_cast
  have hfl_le : (k : ℝ) ≤ z + 1 / 2 := by rw [hkm_real]; exact Int.floor_le _
  have hlt_fl : z + 1 / 2 < (k : ℝ) + 1 := by rw [hkm_real]; exact Int.lt_floor_add_one _
  refine ⟨k, hk_le, z - (k : ℝ), ⟨by linarith, by linarith⟩, by ring⟩

/-- **Proposition `j:finite:count-cell` (`Whole-cell count certificate`, `main.tex` lines 2965–2984):**
given a standardized law `P`, `0 < n`, `k ≤ n`, `H, u : ℝ` with `n p + h H = k + u`, probability
enclosures `B_k ≥ ∑_{j=0}^k b_j`, `0 ≤ b_k^- ≤ b_k`, `b_j^+ ≥ b_j`, `L_k ≤ P(W_k > u)`
(allowing `L_k < 0`), `A_j ≥ P(W_j ≤ u - (j - k))`, `N ≤ Φ((k + u - n p) / (√n h))`, convex
vertex combination `(μ₀, μ₁)` on `V` bounding `B_k - b_k^- L_k + ∑_{j>k} b_j^+ A_j - N ≤ F(μ₀, μ₁)`
(`F(μ₀, μ₁) ≤ ∑_{v ∈ V} w(v) F(v)`), affine lower bound `r` (`0 < r(v)` on `V`,
`r(μ₀, μ₁) ≤ thirdAbsoluteMoment P`), and `√n ≤ n_+`, the normalized positive score satisfies
`√n / ρ * (rawSumCDF P n H - Φ(H / √n)) ≤ n_+ * max_{v ∈ V} (max 0 (F v) / r v)`. -/
theorem whole_cell_count_certificate {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {H u : ℝ}
    (hku : (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ) + signScaleH P * H = (k : ℝ) + u)
    {B_k b_k_lo L_k N n_plus : ℝ} {b_hi A_inc : ℕ → ℝ}
    (hB_k : (∑ j ∈ Finset.range (k + 1), signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j) ≤ B_k)
    (hbk_nn : 0 ≤ b_k_lo)
    (hbk_lo : b_k_lo ≤ signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) k)
    (hb_hi : ∀ j ∈ Finset.Ico (k + 1) (n + 1),
      signBinomWeight n (P (Ioi (0 : ℝ)) : ℝ) j ≤ b_hi j)
    (hL_k : L_k ≤
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)})
    (hA_inc : ∀ j ∈ Finset.Ico (k + 1) (n + 1),
      (Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n).real
        {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
          u - ((j : ℝ) - (k : ℝ))} ≤ A_inc j)
    (hN : N ≤ gaussianCDF (((k : ℝ) + u - (n : ℝ) * (P (Ioi (0 : ℝ)) : ℝ)) /
      (Real.sqrt (n : ℝ) * signScaleH P)))
    {ι : Type*} (V : Finset ι) (hV : V.Nonempty) (F r w : ι → ℝ) {F_mu r_mu : ℝ}
    (hctrl :
      B_k - b_k_lo * L_k +
          (∑ j ∈ Finset.Ico (k + 1) (n + 1), b_hi j * A_inc j) - N ≤
        F_mu)
    (hw_nn : ∀ v ∈ V, 0 ≤ w v) (hw_sum : (∑ v ∈ V, w v) = 1)
    (hF_conv : F_mu ≤ ∑ v ∈ V, w v * F v)
    (hr_aff : r_mu = ∑ v ∈ V, w v * r v)
    (hr_pos : ∀ v ∈ V, 0 < r v)
    (hr_rho : r_mu ≤ thirdAbsoluteMoment P)
    (hn_plus : Real.sqrt (n : ℝ) ≤ n_plus) :
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) ≤
      n_plus * V.sup' hV (fun v => max 0 (F v) / r v) := by
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  let μ_pair := Mixture.pairedNoiseLaw (Mixture.negativeSignNoise P) (Mixture.positiveSignNoise P) n
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hh_pos : 0 < signScaleH P := signScaleH_pos hP
  have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hρ_pos : 0 < thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_pos
  -- Outgoing term: `b_k * P(W_k > u) ≥ b_k_lo * P(W_k > u) ≥ b_k_lo * L_k` even if `L_k < 0`.
  have hout_ge :
      b_k_lo * L_k ≤
        signBinomWeight n p k *
          μ_pair.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} := by
    calc
      b_k_lo * L_k
        ≤ b_k_lo *
            μ_pair.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} :=
          mul_le_mul_of_nonneg_left hL_k hbk_nn
      _ ≤ signBinomWeight n p k *
            μ_pair.real {ω | u < commonNoiseSum n k (fun i => (ω i).1) (fun i => (ω i).2)} :=
          mul_le_mul_of_nonneg_right hbk_lo measureReal_nonneg
  -- Incoming terms: `0 ≤ P(W_j ≤ ...) ≤ A_inc j` and `0 ≤ b_j ≤ b_hi j`.
  have hinc_le :
      (∑ j ∈ Finset.Ico (k + 1) (n + 1),
          signBinomWeight n p j *
            μ_pair.real
              {ω | commonNoiseSum n j (fun i => (ω i).1) (fun i => (ω i).2) ≤
                u - ((j : ℝ) - (k : ℝ))}) ≤
        ∑ j ∈ Finset.Ico (k + 1) (n + 1), b_hi j * A_inc j := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hbw_nn := signBinomWeight_nonneg (n := n) hp_ioo.1.le hp_ioo.2.le j
    have hAj_nn : 0 ≤ A_inc j := measureReal_nonneg.trans (hA_inc j hj)
    exact mul_le_mul (hb_hi j hj) (hA_inc j hj) measureReal_nonneg (hbw_nn.trans (hb_hi j hj))
  -- Gaussian argument matches `H / √n`.
  have hg_arg :
      ((k : ℝ) + u - (n : ℝ) * p) / (Real.sqrt (n : ℝ) * signScaleH P) =
        H / Real.sqrt (n : ℝ) := by
    have hnum : (k : ℝ) + u - (n : ℝ) * p = signScaleH P * H := by linarith [hku]
    rw [hnum]
    field_simp [hsqrt_pos.ne', hh_pos.ne']
  rw [hg_arg] at hN
  have hcount := rawSumCDF_le_signCount_outgoing_incoming hP hk hku
  dsimp only at hcount
  have hdiff_le : rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)) ≤ max 0 F_mu := by
    have h1 : rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)) ≤ F_mu := by
      linarith [hcount, hB_k, hout_ge, hinc_le, hN, hctrl]
    exact h1.trans (le_max_right 0 F_mu)
  -- Convexity of `max 0 ·` over `V` and fractional vertex bound.
  have hmax_conv : max 0 F_mu ≤ ∑ v ∈ V, w v * max 0 (F v) := by
    have h0 : (0 : ℝ) ≤ ∑ v ∈ V, w v * max 0 (F v) :=
      Finset.sum_nonneg fun v hv => mul_nonneg (hw_nn v hv) (le_max_left 0 (F v))
    have hF : F_mu ≤ ∑ v ∈ V, w v * max 0 (F v) :=
      hF_conv.trans (Finset.sum_le_sum fun v hv =>
        mul_le_mul_of_nonneg_left (le_max_right 0 (F v)) (hw_nn v hv))
    exact max_le h0 hF
  obtain ⟨hrmu_pos, hfrac_sup⟩ :=
    div_le_sup_vertices_of_convex_comb V hV (fun v => max 0 (F v)) r w
      hw_nn hw_sum hmax_conv hr_aff hr_pos
  have hsup_nn : 0 ≤ V.sup' hV (fun v => max 0 (F v) / r v) := by
    obtain ⟨v₀, hv₀⟩ := hV
    exact (div_nonneg (le_max_left 0 (F v₀)) (hr_pos v₀ hv₀).le).trans
      (Finset.le_sup' (fun v => max 0 (F v) / r v) hv₀)
  calc
    Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
        (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ)))
      ≤ Real.sqrt (n : ℝ) / thirdAbsoluteMoment P * max 0 F_mu :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ = Real.sqrt (n : ℝ) * (max 0 F_mu / thirdAbsoluteMoment P) := by ring
    _ ≤ Real.sqrt (n : ℝ) * (max 0 F_mu / r_mu) := by
        refine mul_le_mul_of_nonneg_left ?_ hsqrt_pos.le
        exact div_le_div_of_nonneg_left (le_max_left 0 F_mu) hrmu_pos hr_rho
    _ ≤ Real.sqrt (n : ℝ) * V.sup' hV (fun v => max 0 (F v) / r v) :=
        mul_le_mul_of_nonneg_left hfrac_sup hsqrt_pos.le
    _ ≤ n_plus * V.sup' hV (fun v => max 0 (F v) / r v) :=
        mul_le_mul_of_nonneg_right hn_plus hsup_nn

/-! ## 6. Necessary Count-Domain Filters (`j:finite:filters`, `main.tex` lines 2997–3059) -/

/-- Bernoulli defect square `B_σ(p) = v {(σ - 1) + 2 p - (2 σ + 6) v}` (`v = p (1 - p)`,
`main.tex` line 3001). -/
def bernoulliDefectSq (σ p : ℝ) : ℝ :=
  let v := p * (1 - p)
  v * ((σ - 1) + 2 * p - (2 * σ + 6) * v)

/-- Concave inward-width polynomial `F(a₀, a₁) = a₀ + a₁ - a₀^2 - a₁^2 - a₀ a₁`
(`main.tex`, line 3002). -/
def inwardConcaveF (a₀ a₁ : ℝ) : ℝ :=
  a₀ + a₁ - a₀ ^ 2 - a₁ ^ 2 - a₀ * a₁

/-- Nonnegativity of `inwardConcaveF` on `0 ≤ a₀`, `0 ≤ a₁`, `a₀ + a₁ ≤ 1` (`main.tex`, line 3026). -/
theorem inwardConcaveF_nonneg {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hsum : a₀ + a₁ ≤ 1) :
    0 ≤ inwardConcaveF a₀ a₁ := by
  have hid : inwardConcaveF a₀ a₁ = (a₀ + a₁) * (1 - (a₀ + a₁)) + a₀ * a₁ := by
    unfold inwardConcaveF; ring
  rw [hid]
  exact add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg ha₀ ha₁)

/-- Concavity of `inwardConcaveF` and vertex attainment of its minimum over any finite convex
combination (`main.tex`, lines 3025–3029). -/
theorem inwardConcaveF_ge_inf_vertices {ι : Type*} (V : Finset ι) (hV : V.Nonempty)
    (a₀_v a₁_v w : ι → ℝ)
    (hw_nn : ∀ v ∈ V, 0 ≤ w v) (hw_sum : (∑ v ∈ V, w v) = 1) :
    V.inf' hV (fun v => inwardConcaveF (a₀_v v) (a₁_v v)) ≤
      inwardConcaveF (∑ v ∈ V, w v * a₀_v v) (∑ v ∈ V, w v * a₁_v v) := by
  -- Note `inwardConcaveF x y = x + y - ((x + y / 2)^2 + (3 / 4) y^2)`; Jensen on the two squares!
  set X : ℝ := ∑ v ∈ V, w v * a₀_v v
  set Y : ℝ := ∑ v ∈ V, w v * a₁_v v
  have hjensen_sq : ∀ f : ι → ℝ,
      (∑ v ∈ V, w v * f v) ^ 2 ≤ ∑ v ∈ V, w v * (f v) ^ 2 := by
    intro f
    set μ_f : ℝ := ∑ v ∈ V, w v * f v
    have hnn : 0 ≤ ∑ v ∈ V, w v * (f v - μ_f) ^ 2 :=
      Finset.sum_nonneg fun v hv => mul_nonneg (hw_nn v hv) (sq_nonneg _)
    have hexp :
        (∑ v ∈ V, w v * (f v - μ_f) ^ 2) =
          (∑ v ∈ V, w v * (f v) ^ 2) - 2 * μ_f * (∑ v ∈ V, w v * f v) +
            μ_f ^ 2 * (∑ v ∈ V, w v) := by
      have : ∀ v, w v * (f v - μ_f) ^ 2 =
          w v * (f v) ^ 2 - 2 * μ_f * (w v * f v) + μ_f ^ 2 * w v := fun v => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hw_sum] at hnn
    dsimp [μ_f] at hnn
    linarith
  have h1 := hjensen_sq (fun v => a₀_v v + a₁_v v / 2)
  have h2 := hjensen_sq a₁_v
  have hcomb1 : (∑ v ∈ V, w v * (a₀_v v + a₁_v v / 2)) = X + Y / 2 := by
    dsimp [X, Y]
    have : ∀ v, w v * (a₀_v v + a₁_v v / 2) = w v * a₀_v v + (w v * a₁_v v) / 2 :=
      fun v => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [hcomb1] at h1
  have hF_jensen :
      (∑ v ∈ V, w v * inwardConcaveF (a₀_v v) (a₁_v v)) ≤ inwardConcaveF X Y := by
    have hpt : ∀ v, inwardConcaveF (a₀_v v) (a₁_v v) =
        a₀_v v + a₁_v v - ((a₀_v v + a₁_v v / 2) ^ 2 + (3 / 4 : ℝ) * (a₁_v v) ^ 2) :=
      fun v => by unfold inwardConcaveF; ring
    have hXY : inwardConcaveF X Y = X + Y - ((X + Y / 2) ^ 2 + (3 / 4 : ℝ) * Y ^ 2) := by
      unfold inwardConcaveF; ring
    have hsum_F :
        (∑ v ∈ V, w v * inwardConcaveF (a₀_v v) (a₁_v v)) =
          X + Y - ((∑ v ∈ V, w v * (a₀_v v + a₁_v v / 2) ^ 2) +
            (3 / 4 : ℝ) * (∑ v ∈ V, w v * (a₁_v v) ^ 2)) := by
      dsimp [X, Y]
      have : ∀ v, w v * inwardConcaveF (a₀_v v) (a₁_v v) =
          w v * a₀_v v + w v * a₁_v v -
            (w v * (a₀_v v + a₁_v v / 2) ^ 2 + (3 / 4 : ℝ) * (w v * (a₁_v v) ^ 2)) :=
        fun v => by unfold inwardConcaveF; ring
      simp_rw [this, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_F, hXY]
    linarith [h1, h2]
  set M_lo : ℝ := V.inf' hV (fun v => inwardConcaveF (a₀_v v) (a₁_v v))
  have hmin_le : M_lo ≤ ∑ v ∈ V, w v * inwardConcaveF (a₀_v v) (a₁_v v) := by
    calc
      M_lo = M_lo * ∑ v ∈ V, w v := by rw [hw_sum, mul_one]
      _ = ∑ v ∈ V, w v * M_lo := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => mul_comm _ _
      _ ≤ ∑ v ∈ V, w v * inwardConcaveF (a₀_v v) (a₁_v v) :=
          Finset.sum_le_sum fun v hv =>
            mul_le_mul_of_nonneg_left
              (Finset.inf'_le (fun u => inwardConcaveF (a₀_v u) (a₁_v u)) hv) (hw_nn v hv)
  exact hmin_le.trans hF_jensen

/-- Inward sign-noise bounds `U₀ ≤ a₀`, `-a₁ ≤ U₁` a.e. imply the central support gap
`x ≤ -(p - a₀) / h ∨ (q - a₁) / h ≤ x` a.e. under `P`. -/
theorem ae_central_gap_of_signNoise_inward {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {a₀ a₁ : ℝ}
    (hBound₀ : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hBound₁ : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let h := signScaleH P
    ∀ᵐ x ∂(P : Measure ℝ), x ≤ -((p - a₀) / h) ∨ (q - a₁) / h ≤ x := by
  dsimp only
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set h : ℝ := signScaleH P
  set d : ℝ := Mixture.signGap P
  have hd : 0 < d := Mixture.signGap_pos hP
  have hh : 0 < h := signScaleH_pos hP
  have hhd : h * d = 1 := signScaleH_mul_signGap hP
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q]; linarith
  obtain ⟨hp_ne, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  -- Pull back `hBound₀` to `(P : Measure ℝ).restrict (Ioi 0)ᶜ`.
  have hb0_comp : ∀ᵐ x ∂(Mixture.partitionComponent P (Ioi 0)ᶜ : Measure ℝ),
      x ≤ -((p - a₀) / h) := by
    unfold Mixture.negativeSignNoise Mixture.partitionNoise at hBound₀
    have hm := (ae_map_iff (by fun_prop) measurableSet_Iic).mp hBound₀
    filter_upwards [hm] with x hx
    change (x - Mixture.signCenter P) / d ≤ a₀ at hx
    rw [div_le_iff₀ hd, Mixture.signCenter_eq_neg_gap_mul_prob hP] at hx
    have hthr : -((p - a₀) / h) = d * (a₀ - p) := by
      dsimp [h]; unfold signScaleH; field_simp [hd.ne']; ring
    rw [hthr]
    dsimp [d, p] at hx ⊢
    linarith
  have hb1_comp : ∀ᵐ x ∂(Mixture.partitionComponent P (Ioi 0) : Measure ℝ),
      (q - a₁) / h ≤ x := by
    unfold Mixture.positiveSignNoise Mixture.partitionNoise at hBound₁
    have hm := (ae_map_iff (by fun_prop) measurableSet_Ici).mp hBound₁
    filter_upwards [hm] with x hx
    change -a₁ ≤ (x - (Mixture.signCenter P + d)) / d at hx
    rw [le_div_iff₀ hd, Mixture.signCenter_eq_neg_gap_mul_prob hP] at hx
    have hthr : (q - a₁) / h = d * (q - a₁) := by
      dsimp [h, d]; unfold signScaleH; field_simp [hd.ne']
    rw [hthr]
    dsimp [q, d, p] at hx ⊢
    linarith
  -- Combine on `(P : Measure ℝ) = P(Ioi 0)ᶜ • comp₀ + P(Ioi 0) • comp₁`.
  let E : Set ℝ := {x : ℝ | x ≤ -((p - a₀) / h) ∨ (q - a₁) / h ≤ x}
  have h0_null : (Mixture.partitionComponent P (Ioi 0)ᶜ : Measure ℝ) Eᶜ = 0 := by
    apply ae_iff.mp
    filter_upwards [hb0_comp] with x hx
    exact Or.inl hx
  have h1_null : (Mixture.partitionComponent P (Ioi 0) : Measure ℝ) Eᶜ = 0 := by
    apply ae_iff.mp
    filter_upwards [hb1_comp] with x hx
    exact Or.inr hx
  apply ae_iff.mpr
  change (P : Measure ℝ) Eᶜ = 0
  have hdecomp : (P : Measure ℝ) =
      (P : Measure ℝ).restrict (Ioi 0)ᶜ + (P : Measure ℝ).restrict (Ioi 0) :=
    (Measure.restrict_add_restrict_compl measurableSet_Ioi).symm.trans (add_comm _ _)
  rw [hdecomp, Measure.add_apply, ← Mixture.mass_smul_partitionComponent P (Ioi 0)ᶜ,
    ← Mixture.mass_smul_partitionComponent P (Ioi 0),
    Measure.smul_apply, Measure.smul_apply, h0_null, h1_null, smul_zero, smul_zero, add_zero]

/-- **Physical defect half-plane (`j:finite:defect-halfplane`, `main.tex` lines 3000–3012):**
for any `StandardizedLaw P` with inward bounds `U₀ ≤ a₀`, `-a₁ ≤ U₁` a.e. (`a₀ ≤ p`, `a₁ ≤ q`),
`A = (p - a₀) / h`, `B = (q - a₁) / h`, outer-gap bound
`J_o ≤ (centralTPos P B - 2 * B * centralRPos P B) + (centralTNeg P A - 2 * A * centralRNeg P A)`,
physical defect `D = (3 + √10) ρ - γ - 3 (m (A + B)^2 + J_o)`, and ANY `σ ≤ √10`:
`B_σ(p) + 6 v F(a₀, a₁) + q s₀ (3 p (σ + 3) - 6 a₀) + p s₁ (3 q (σ + 1) - 6 a₁) - (σ + 1) q μ₀ + (σ - 1) p μ₁ ≤ D h^3`. -/
theorem physical_defect_halfplane {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {a₀ a₁ J_o σ : ℝ}
    (ha₀_le : a₀ ≤ (P (Ioi (0 : ℝ)) : ℝ))
    (ha₁_le : a₁ ≤ 1 - (P (Ioi (0 : ℝ)) : ℝ))
    (hBound₀ : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hBound₁ : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u)
    (hJo :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let h := signScaleH P
      let A := (p - a₀) / h
      let B := (1 - p - a₁) / h
      J_o ≤ (centralTPos P B - 2 * B * centralRPos P B) +
        (centralTNeg P A - 2 * A * centralRNeg P A))
    (hσ : σ ≤ Real.sqrt 10) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let v := p * q
    let h := signScaleH P
    let A := (p - a₀) / h
    let B := (q - a₁) / h
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let μ₀ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
    let μ₁ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
    let D := (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
      3 * (halfAbsMean P * (A + B) ^ 2 + J_o)
    bernoulliDefectSq σ p + 6 * v * inwardConcaveF a₀ a₁ +
        q * s₀ * (3 * p * (σ + 3) - 6 * a₀) +
        p * s₁ * (3 * q * (σ + 1) - 6 * a₁) -
        (σ + 1) * q * μ₀ + (σ - 1) * p * μ₁ ≤
      D * h ^ 3 := by
  dsimp only
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set v : ℝ := p * q
  set h : ℝ := signScaleH P
  set A : ℝ := (p - a₀) / h
  set B : ℝ := (q - a₁) / h
  set σ₀ : ℝ := Real.sqrt 10
  have hh : 0 < h := signScaleH_pos hP
  have hA_nn : 0 ≤ A := div_nonneg (by linarith) hh.le
  have hB_nn : 0 ≤ B := div_nonneg (by dsimp [q]; linarith) hh.le
  have hgap := ae_central_gap_of_signNoise_inward hP hBound₀ hBound₁
  dsimp only at hgap hJo
  have hdec := hP.central_gap_defect_decomposition A B J_o
  dsimp only at hdec
  set D : ℝ := (3 + σ₀) * thirdAbsoluteMoment P - thirdSignedMoment P -
    3 * (halfAbsMean P * (A + B) ^ 2 + J_o)
  have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have houter : 2 * B * centralRPos P B + 2 * A * centralRNeg P A ≤
      centralTPos P B + centralTNeg P A - J_o := by linarith
  have hsq_nn : 0 ≤ halfAbsMean P * (Real.sqrt (σ₀ + 1) * A - Real.sqrt (σ₀ - 1) * B) ^ 2 :=
    mul_nonneg hm_pos.le (sq_nonneg _)
  -- Expand `(σ₀ + 1) A^2 - 6 A B + (σ₀ - 1) B^2 = (√(σ₀ + 1) A - √(σ₀ - 1) B)^2`?
  -- Wait: in `hdec`, `m * (√(σ₀ + 1) A - √(σ₀ - 1) B)^2` IS KEPT inside `B_{σ₀}(p) + 6 v F`!!
  have hσ0_2 : σ₀ ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hσ0_gt3 : 3 < σ₀ := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_exp :
      (Real.sqrt (σ₀ + 1) * A - Real.sqrt (σ₀ - 1) * B) ^ 2 =
        (σ₀ + 1) * A ^ 2 - 6 * A * B + (σ₀ - 1) * B ^ 2 := by
    have hsp1 : (Real.sqrt (σ₀ + 1)) ^ 2 = σ₀ + 1 := Real.sq_sqrt (by linarith)
    have hsm1 : (Real.sqrt (σ₀ - 1)) ^ 2 = σ₀ - 1 := Real.sq_sqrt (by linarith)
    have hprod : Real.sqrt (σ₀ + 1) * Real.sqrt (σ₀ - 1) = 3 := by
      rw [← Real.sqrt_mul (by linarith)]
      have h9 : (σ₀ + 1) * (σ₀ - 1) = 9 := by nlinarith [hσ0_2]
      rw [h9, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    calc
      (Real.sqrt (σ₀ + 1) * A - Real.sqrt (σ₀ - 1) * B) ^ 2
        = (Real.sqrt (σ₀ + 1)) ^ 2 * A ^ 2 -
            2 * (Real.sqrt (σ₀ + 1) * Real.sqrt (σ₀ - 1)) * A * B +
            (Real.sqrt (σ₀ - 1)) ^ 2 * B ^ 2 := by ring
      _ = (σ₀ + 1) * A ^ 2 - 6 * A * B + (σ₀ - 1) * B ^ 2 := by rw [hsp1, hsm1, hprod]; ring
  have hD_ge_raw :
      halfAbsMean P * ((σ₀ + 1) * A ^ 2 - 6 * A * B + (σ₀ - 1) * B ^ 2) +
          (σ₀ - 1) * centralTPos P B + (σ₀ + 1) * centralTNeg P A +
          6 * B * centralRPos P B + 6 * A * centralRNeg P A ≤ D := by
    rw [← hsq_exp]
    linarith [hdec, houter]
  have hD_ge_unnorm :
      (σ₀ - 1) * posThirdMoment P + (σ₀ + 1) * negThirdMoment P +
          6 * posSecondMoment P * B + 6 * negSecondMoment P * A -
          6 * halfAbsMean P * (A ^ 2 + A * B + B ^ 2) ≤ D := by
    have hid :
        halfAbsMean P * ((σ₀ + 1) * A ^ 2 - 6 * A * B + (σ₀ - 1) * B ^ 2) +
            (σ₀ - 1) * centralTPos P B + (σ₀ + 1) * centralTNeg P A +
            6 * B * centralRPos P B + 6 * A * centralRNeg P A =
          (σ₀ - 1) * posThirdMoment P + (σ₀ + 1) * negThirdMoment P +
            6 * posSecondMoment P * B + 6 * negSecondMoment P * A -
            6 * halfAbsMean P * (A ^ 2 + A * B + B ^ 2) := by
      unfold centralTPos centralTNeg centralRPos centralRNeg
      ring
    linarith
  obtain ⟨hp2, hn2, hp3, hn3⟩ := signwise_moments_eq_signNoise hP
  have hm_eq := (halfAbsMean_eq_pq_div_signScaleH hP).1
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  -- Multiply `hD_ge_unnorm` by `h^3 > 0` and identify with RHS at `σ₀ = √10`.
  have hmul_h3 := mul_le_mul_of_nonneg_right hD_ge_unnorm (pow_nonneg hh.le 3)
  have hlhs_σ0 :
      ((σ₀ - 1) * posThirdMoment P + (σ₀ + 1) * negThirdMoment P +
          6 * posSecondMoment P * B + 6 * negSecondMoment P * A -
          6 * halfAbsMean P * (A ^ 2 + A * B + B ^ 2)) * h ^ 3 =
        bernoulliDefectSq σ₀ p + 6 * v * inwardConcaveF a₀ a₁ +
          q * s₀ * (3 * p * (σ₀ + 3) - 6 * a₀) +
          p * s₁ * (3 * q * (σ₀ + 1) - 6 * a₁) -
          (σ₀ + 1) * q * μ₀ + (σ₀ - 1) * p * μ₁ := by
    have hBh : B * h = q - a₁ := div_mul_cancel₀ _ hh.ne'
    have hAh : A * h = p - a₀ := div_mul_cancel₀ _ hh.ne'
    have hmh : halfAbsMean P * h = v := by
      rw [hm_eq]; dsimp [v, q, p, h]; exact div_mul_cancel₀ _ (signScaleH_pos hP).ne'
    have ht1 : posSecondMoment P * B * h ^ 3 = (posSecondMoment P * h ^ 2) * (B * h) := by ring
    have ht2 : negSecondMoment P * A * h ^ 3 = (negSecondMoment P * h ^ 2) * (A * h) := by ring
    have ht3 : halfAbsMean P * (A ^ 2 + A * B + B ^ 2) * h ^ 3 =
        (halfAbsMean P * h) * ((A * h) ^ 2 + (A * h) * (B * h) + (B * h) ^ 2) := by ring
    calc
      ((σ₀ - 1) * posThirdMoment P + (σ₀ + 1) * negThirdMoment P +
          6 * posSecondMoment P * B + 6 * negSecondMoment P * A -
          6 * halfAbsMean P * (A ^ 2 + A * B + B ^ 2)) * h ^ 3
        = (σ₀ - 1) * (posThirdMoment P * h ^ 3) +
            (σ₀ + 1) * (negThirdMoment P * h ^ 3) +
            6 * (posSecondMoment P * B * h ^ 3) +
            6 * (negSecondMoment P * A * h ^ 3) -
            6 * (halfAbsMean P * (A ^ 2 + A * B + B ^ 2) * h ^ 3) := by ring
      _ = _ := by
          rw [ht1, ht2, ht3, hp3, hn3, hp2, hn2, hBh, hAh, hmh]
          unfold bernoulliDefectSq inwardConcaveF
          dsimp [v, q]
          ring
  rw [hlhs_σ0] at hmul_h3
  -- Monotonicity in `σ ≤ σ₀`: exact `σ`-slope is `ρ h^3 ≥ 0` (`main.tex`, lines 3009–3012).
  have hrho_h3 := rho_mul_signScaleH_cube_eq hP
  have hdiff_σ :
      (bernoulliDefectSq σ₀ p + 6 * v * inwardConcaveF a₀ a₁ +
          q * s₀ * (3 * p * (σ₀ + 3) - 6 * a₀) +
          p * s₁ * (3 * q * (σ₀ + 1) - 6 * a₁) -
          (σ₀ + 1) * q * μ₀ + (σ₀ - 1) * p * μ₁) -
        (bernoulliDefectSq σ p + 6 * v * inwardConcaveF a₀ a₁ +
          q * s₀ * (3 * p * (σ + 3) - 6 * a₀) +
          p * s₁ * (3 * q * (σ + 1) - 6 * a₁) -
          (σ + 1) * q * μ₀ + (σ - 1) * p * μ₁) =
        (σ₀ - σ) * (thirdAbsoluteMoment P * h ^ 3) := by
    dsimp [h]
    rw [hrho_h3]
    unfold bernoulliDefectSq
    dsimp [v, q]
    ring
  have hnn_diff : 0 ≤ (σ₀ - σ) * (thirdAbsoluteMoment P * h ^ 3) :=
    mul_nonneg (sub_nonneg.mpr hσ) (mul_nonneg hP.thirdAbsoluteMoment_pos.le (pow_nonneg hh.le 3))
  linarith

/-- **Scalar physical defect lower bound (`j:finite:defect-sharp`, `main.tex` lines 3016–3023):**
substituting `μ₀ ≤ a₀ s₀ - s₀^2 / a₀` and `μ₁ ≥ s₁^2 / a₁ - a₁ s₁` into
`physical_defect_halfplane` (with `1 ≤ σ ≤ √10` and `0 / 0 = 0` when `a_i = 0`, where `s_i = 0`
automatically) yields `(j:finite:defect-sharp)`. -/
theorem physical_defect_sharp_scalar {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {a₀ a₁ J_o σ : ℝ}
    (ha₀_le : a₀ ≤ (P (Ioi (0 : ℝ)) : ℝ))
    (ha₁_le : a₁ ≤ 1 - (P (Ioi (0 : ℝ)) : ℝ))
    (hBound₀ : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hBound₁ : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u)
    (hJo :
      let p := (P (Ioi (0 : ℝ)) : ℝ)
      let h := signScaleH P
      let A := (p - a₀) / h
      let B := (1 - p - a₁) / h
      J_o ≤ (centralTPos P B - 2 * B * centralRPos P B) +
        (centralTNeg P A - 2 * A * centralRNeg P A))
    (hσ1 : 1 ≤ σ) (hσ : σ ≤ Real.sqrt 10) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let v := p * q
    let h := signScaleH P
    let A := (p - a₀) / h
    let B := (q - a₁) / h
    let s₀ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
    let s₁ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
    let D := (3 + Real.sqrt 10) * thirdAbsoluteMoment P - thirdSignedMoment P -
      3 * (halfAbsMean P * (A + B) ^ 2 + J_o)
    bernoulliDefectSq σ p + 6 * v * inwardConcaveF a₀ a₁ +
        q * ((3 * p * (σ + 3) - (σ + 7) * a₀) * s₀ + (σ + 1) * s₀ ^ 2 / a₀) +
        p * ((3 * q * (σ + 1) - (σ + 5) * a₁) * s₁ + (σ - 1) * s₁ ^ 2 / a₁) ≤
      D * h ^ 3 := by
  have hhp := physical_defect_halfplane hP ha₀_le ha₁_le hBound₀ hBound₁ hJo hσ
  dsimp only at hhp ⊢
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hp_pos : 0 < p := hp_ioo.1
  have hq_pos : 0 < q := sub_pos.mpr hp_ioo.2
  -- `0 ≤ a₀` and `μ₀ ≤ a₀ * s₀ - s₀^2 / a₀` (including `a₀ = 0`, where `s₀ = 0` and `μ₀ = 0`).
  have ha₀_nn : 0 ≤ a₀ := by
    have hm := integral_mono_ae (Mixture.signNoises_integrable hP).1 (integrable_const a₀) hBound₀
    rw [(Mixture.signNoises_centered hP).1, integral_const, probReal_univ, one_smul] at hm
    exact hm
  have ha₁_nn : 0 ≤ a₁ := by
    have hm := integral_mono_ae (integrable_const (-a₁)) (Mixture.signNoises_integrable hP).2 hBound₁
    rw [(Mixture.signNoises_centered hP).2, integral_const, probReal_univ, one_smul] at hm
    linarith
  have hmu0_hi : μ₀ ≤ a₀ * s₀ - s₀ ^ 2 / a₀ := by
    rcases eq_or_lt_of_le ha₀_nn with rfl | ha₀_pos
    · -- `a₀ = 0`: `u ≤ 0` a.e. and `∫ u = 0` imply `u = 0` a.e., so `s₀ = 0` and `μ₀ = 0`.
      have hnonneg : ∀ᵐ u ∂Mixture.negativeSignNoise P, 0 ≤ -u := by
        filter_upwards [hBound₀] with u hu; linarith
      have hi0 : (∫ u : ℝ, -u ∂Mixture.negativeSignNoise P) = 0 := by
        rw [integral_neg, (Mixture.signNoises_centered hP).1, neg_zero]
      have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg
        (Mixture.signNoises_integrable hP).1.neg).mp hi0
      have hu0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u = 0 := by
        filter_upwards [hz] with u hu; simp only [Pi.zero_apply] at hu; linarith
      obtain ⟨hs0_0, hmu0_0⟩ := sq_cube_zero_of_ae_zero_cc hu0
      change μ₀ ≤ 0 * s₀ - s₀ ^ 2 / 0
      dsimp [s₀, μ₀]
      simp [hs0_0, hmu0_0]
    · set c : ℝ := s₀ / a₀
      have hae : ∀ᵐ u ∂Mixture.negativeSignNoise P, 0 ≤ (a₀ - u) * (u + c) ^ 2 := by
        filter_upwards [hBound₀] with u hu
        exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
      have hnn := integral_nonneg_of_ae hae
      have hexp : (fun u : ℝ => (a₀ - u) * (u + c) ^ 2) =
          fun u : ℝ => (-1) * u ^ 3 + (a₀ - 2 * c) * u ^ 2 + (2 * a₀ * c - c ^ 2) * u +
            (a₀ * c ^ 2) * (1 : ℝ) := by funext u; ring
      rw [hexp, integral_lin4_cc (Mixture.signNoises_integrable_cube hP).1
        (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable hP).1
        (integrable_const 1), (Mixture.signNoises_centered hP).1,
        integral_const, probReal_univ, one_smul] at hnn
      change 0 ≤ (-1) * μ₀ + (a₀ - 2 * c) * s₀ + (2 * a₀ * c - c ^ 2) * 0 + a₀ * c ^ 2 * 1 at hnn
      have halg : (a₀ - 2 * c) * s₀ + a₀ * c ^ 2 = a₀ * s₀ - s₀ ^ 2 / a₀ := by
        dsimp [c]; field_simp [ha₀_pos.ne']; ring
      linarith
  have hmu1_lo : s₁ ^ 2 / a₁ - a₁ * s₁ ≤ μ₁ := by
    rcases eq_or_lt_of_le ha₁_nn with rfl | ha₁_pos
    · have hnonneg : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ u := by
        filter_upwards [hBound₁] with u hu; linarith
      have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg
        (Mixture.signNoises_integrable hP).2).mp (Mixture.signNoises_centered hP).2
      have hu1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, u = 0 := by
        filter_upwards [hz] with u hu; simp only [Pi.zero_apply] at hu; exact hu
      obtain ⟨hs1_0, hmu1_0⟩ := sq_cube_zero_of_ae_zero_cc hu1
      dsimp [s₁, μ₁]
      simp [hs1_0, hmu1_0]
    · set c : ℝ := s₁ / a₁
      have hae : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ (u + a₁) * (u - c) ^ 2 := by
        filter_upwards [hBound₁] with u hu
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have hnn := integral_nonneg_of_ae hae
      have hexp : (fun u : ℝ => (u + a₁) * (u - c) ^ 2) =
          fun u : ℝ => 1 * u ^ 3 + (a₁ - 2 * c) * u ^ 2 + (c ^ 2 - 2 * a₁ * c) * u +
            (a₁ * c ^ 2) * (1 : ℝ) := by funext u; ring
      rw [hexp, integral_lin4_cc (Mixture.signNoises_integrable_cube hP).2
        (Mixture.signNoises_integrable_sq hP).2 (Mixture.signNoises_integrable hP).2
        (integrable_const 1), (Mixture.signNoises_centered hP).2,
        integral_const, probReal_univ, one_smul] at hnn
      change 0 ≤ 1 * μ₁ + (a₁ - 2 * c) * s₁ + (c ^ 2 - 2 * a₁ * c) * 0 + a₁ * c ^ 2 * 1 at hnn
      have halg : (a₁ - 2 * c) * s₁ + a₁ * c ^ 2 = a₁ * s₁ - s₁ ^ 2 / a₁ := by
        dsimp [c]; field_simp [ha₁_pos.ne']; ring
      linarith
  have hm0 := mul_le_mul_of_nonneg_left hmu0_hi (mul_nonneg (by linarith : 0 ≤ σ + 1) hq_pos.le)
  have hm1 := mul_le_mul_of_nonneg_left hmu1_lo (mul_nonneg (by linarith : 0 ≤ σ - 1) hp_pos.le)
  have ht0 :
      q * ((3 * p * (σ + 3) - (σ + 7) * a₀) * s₀ + (σ + 1) * s₀ ^ 2 / a₀) =
        q * s₀ * (3 * p * (σ + 3) - 6 * a₀) - (σ + 1) * q * (a₀ * s₀ - s₀ ^ 2 / a₀) := by ring
  have ht1 :
      p * ((3 * q * (σ + 1) - (σ + 5) * a₁) * s₁ + (σ - 1) * s₁ ^ 2 / a₁) =
        p * s₁ * (3 * q * (σ + 1) - 6 * a₁) + (σ - 1) * p * (s₁ ^ 2 / a₁ - a₁ * s₁) := by ring
  linarith

/-- **Common inward quadratic lower bound (`j:finite:common-inward`, `main.tex` lines 3052–3056):**
under `U₀ ≤ a₀`, `-a₁ ≤ U₁` a.e. with `a₀ + a₁ ≤ d` (`0 < d`) and noise split
`q s₀ = (1 - α) s`, `p s₁ = α s` (`α ∈ [0, 1]`, `s = signNoiseBudget P`),
`v (1 - 2 v) + B_* s + H_* s^2 / d ≤ ρ (v + s)^{3/2}`, where
`B_* = 3 p (1 - α) + 3 q α - d * max α (1 - α)` and `H_* = ((1 - α) / √q + α / √p)^2`. -/
theorem common_inward_rho_lower_bound {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {a₀ a₁ d α : ℝ} (_hd : 0 < d) (hinward : a₀ + a₁ ≤ d)
    (hBound₀ : ∀ᵐ u ∂Mixture.negativeSignNoise P, u ≤ a₀)
    (hBound₁ : ∀ᵐ u ∂Mixture.positiveSignNoise P, -a₁ ≤ u)
    (hα : α ∈ Icc (0 : ℝ) 1)
    (hs₀_α : (1 - (P (Ioi (0 : ℝ)) : ℝ)) * (∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P) =
      (1 - α) * Mixture.signNoiseBudget P)
    (hs₁_α : (P (Ioi (0 : ℝ)) : ℝ) * (∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P) =
      α * Mixture.signNoiseBudget P) :
    let p := (P (Ioi (0 : ℝ)) : ℝ)
    let q := 1 - p
    let v := p * q
    let s := Mixture.signNoiseBudget P
    let Bstar := 3 * p * (1 - α) + 3 * q * α - d * max α (1 - α)
    let Hstar := ((1 - α) / Real.sqrt q + α / Real.sqrt p) ^ 2
    v * (1 - 2 * v) + Bstar * s + Hstar * s ^ 2 / d ≤
      thirdAbsoluteMoment P * (v + s) ^ (3 / 2 : ℝ) := by
  dsimp only
  set p : ℝ := (P (Ioi (0 : ℝ)) : ℝ)
  set q : ℝ := 1 - p
  set v : ℝ := p * q
  set s : ℝ := Mixture.signNoiseBudget P
  set s₀ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.negativeSignNoise P
  set s₁ : ℝ := ∫ x : ℝ, x ^ 2 ∂Mixture.positiveSignNoise P
  set μ₀ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.negativeSignNoise P
  set μ₁ : ℝ := ∫ x : ℝ, x ^ 3 ∂Mixture.positiveSignNoise P
  have hp_ioo := hP.real_positive_weight_mem_Ioo
  have hp_coe : p = (P : Measure ℝ).real (Ioi (0 : ℝ)) := by
    simp [p, measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  rw [← hp_coe] at hp_ioo
  have hp_pos : 0 < p := hp_ioo.1
  have hq_pos : 0 < q := sub_pos.mpr hp_ioo.2
  have hw : (P (Ioi (0 : ℝ))ᶜ : ℝ) + (P (Ioi (0 : ℝ)) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Ioi 0) measurableSet_Ioi
  have hqc : (P (Ioi (0 : ℝ))ᶜ : ℝ) = q := by dsimp [q, p]; linarith
  have hvs_eq : v + s = Mixture.signTotalVariance P := by
    unfold Mixture.signTotalVariance; dsimp [v, s, q]; rw [hqc]
  have hvs_pos : 0 < v + s := by rw [hvs_eq]; exact Mixture.signTotalVariance_pos hP
  have hh3_eq : (v + s) ^ (3 / 2 : ℝ) = (signScaleH P) ^ 3 := by
    rw [rpow_three_halves_eq_mul_sqrt hvs_pos.le, signScaleH_eq_sqrt_totalVariance hP, ← hvs_eq]
    have hsq : (Real.sqrt (v + s)) ^ 2 = v + s := Real.sq_sqrt hvs_pos.le
    calc
      (v + s) * Real.sqrt (v + s) = (Real.sqrt (v + s)) ^ 2 * Real.sqrt (v + s) := by rw [hsq]
      _ = (Real.sqrt (v + s)) ^ 3 := by ring
  rw [hh3_eq, rho_mul_signScaleH_cube_eq hP]
  have ha₀_nn : 0 ≤ a₀ := by
    have hm := integral_mono_ae (Mixture.signNoises_integrable hP).1 (integrable_const a₀) hBound₀
    rw [(Mixture.signNoises_centered hP).1, integral_const, probReal_univ, one_smul] at hm
    exact hm
  have ha₁_nn : 0 ≤ a₁ := by
    have hm := integral_mono_ae (integrable_const (-a₁)) (Mixture.signNoises_integrable hP).2 hBound₁
    rw [(Mixture.signNoises_centered hP).2, integral_const, probReal_univ, one_smul] at hm
    linarith
  -- Cubic bounds `-q μ₀ ≥ q s₀^2 / a₀ - q a₀ s₀` and `p μ₁ ≥ p s₁^2 / a₁ - p a₁ s₁`
  -- (exact even at `a_i = 0`, where `s_i = 0` and `μ_i = 0`).
  have hcub0 : q * s₀ ^ 2 / a₀ - q * a₀ * s₀ ≤ -q * μ₀ := by
    rcases eq_or_lt_of_le ha₀_nn with rfl | ha₀_pos
    · have hnonneg : ∀ᵐ u ∂Mixture.negativeSignNoise P, 0 ≤ -u := by
        filter_upwards [hBound₀] with u hu; linarith
      have hi0 : (∫ u : ℝ, -u ∂Mixture.negativeSignNoise P) = 0 := by
        rw [integral_neg, (Mixture.signNoises_centered hP).1, neg_zero]
      have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg
        (Mixture.signNoises_integrable hP).1.neg).mp hi0
      have hu0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u = 0 := by
        filter_upwards [hz] with u hu; simp only [Pi.zero_apply] at hu; linarith
      obtain ⟨hs0_0, hmu0_0⟩ := sq_cube_zero_of_ae_zero_cc hu0
      dsimp [s₀, μ₀]
      simp [hs0_0, hmu0_0]
    · set c : ℝ := s₀ / a₀
      have hae : ∀ᵐ u ∂Mixture.negativeSignNoise P, 0 ≤ (a₀ - u) * (u + c) ^ 2 := by
        filter_upwards [hBound₀] with u hu
        exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)
      have hnn := integral_nonneg_of_ae hae
      have hexp : (fun u : ℝ => (a₀ - u) * (u + c) ^ 2) =
          fun u : ℝ => (-1) * u ^ 3 + (a₀ - 2 * c) * u ^ 2 + (2 * a₀ * c - c ^ 2) * u +
            (a₀ * c ^ 2) * (1 : ℝ) := by funext u; ring
      rw [hexp, integral_lin4_cc (Mixture.signNoises_integrable_cube hP).1
        (Mixture.signNoises_integrable_sq hP).1 (Mixture.signNoises_integrable hP).1
        (integrable_const 1), (Mixture.signNoises_centered hP).1,
        integral_const, probReal_univ, one_smul] at hnn
      change 0 ≤ (-1) * μ₀ + (a₀ - 2 * c) * s₀ + (2 * a₀ * c - c ^ 2) * 0 + a₀ * c ^ 2 * 1 at hnn
      have halg : (a₀ - 2 * c) * s₀ + a₀ * c ^ 2 = a₀ * s₀ - s₀ ^ 2 / a₀ := by
        dsimp [c]; field_simp [ha₀_pos.ne']; ring
      have hm := mul_le_mul_of_nonneg_left (by linarith : s₀ ^ 2 / a₀ - a₀ * s₀ ≤ -μ₀) hq_pos.le
      linarith [show q * (s₀ ^ 2 / a₀ - a₀ * s₀) = q * s₀ ^ 2 / a₀ - q * a₀ * s₀ by ring]
  have hcub1 : p * s₁ ^ 2 / a₁ - p * a₁ * s₁ ≤ p * μ₁ := by
    rcases eq_or_lt_of_le ha₁_nn with rfl | ha₁_pos
    · have hnonneg : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ u := by
        filter_upwards [hBound₁] with u hu; linarith
      have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg
        (Mixture.signNoises_integrable hP).2).mp (Mixture.signNoises_centered hP).2
      have hu1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, u = 0 := by
        filter_upwards [hz] with u hu; simp only [Pi.zero_apply] at hu; exact hu
      obtain ⟨hs1_0, hmu1_0⟩ := sq_cube_zero_of_ae_zero_cc hu1
      dsimp [s₁, μ₁]
      simp [hs1_0, hmu1_0]
    · set c : ℝ := s₁ / a₁
      have hae : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ (u + a₁) * (u - c) ^ 2 := by
        filter_upwards [hBound₁] with u hu
        exact mul_nonneg (by linarith) (sq_nonneg _)
      have hnn := integral_nonneg_of_ae hae
      have hexp : (fun u : ℝ => (u + a₁) * (u - c) ^ 2) =
          fun u : ℝ => 1 * u ^ 3 + (a₁ - 2 * c) * u ^ 2 + (c ^ 2 - 2 * a₁ * c) * u +
            (a₁ * c ^ 2) * (1 : ℝ) := by funext u; ring
      rw [hexp, integral_lin4_cc (Mixture.signNoises_integrable_cube hP).2
        (Mixture.signNoises_integrable_sq hP).2 (Mixture.signNoises_integrable hP).2
        (integrable_const 1), (Mixture.signNoises_centered hP).2,
        integral_const, probReal_univ, one_smul] at hnn
      change 0 ≤ 1 * μ₁ + (a₁ - 2 * c) * s₁ + (c ^ 2 - 2 * a₁ * c) * 0 + a₁ * c ^ 2 * 1 at hnn
      have halg : (a₁ - 2 * c) * s₁ + a₁ * c ^ 2 = a₁ * s₁ - s₁ ^ 2 / a₁ := by
        dsimp [c]; field_simp [ha₁_pos.ne']; ring
      have hm := mul_le_mul_of_nonneg_left (by linarith : s₁ ^ 2 / a₁ - a₁ * s₁ ≤ μ₁) hp_pos.le
      linarith [show p * (s₁ ^ 2 / a₁ - a₁ * s₁) = p * s₁ ^ 2 / a₁ - p * a₁ * s₁ by ring]
  -- Linear part: `3 v (s₀ + s₁) - q a₀ s₀ - p a₁ s₁ ≥ B_* s`.
  have hs_nn : 0 ≤ s := Mixture.signNoiseBudget_nonneg P
  have hlin :
      (3 * p * (1 - α) + 3 * q * α - d * max α (1 - α)) * s ≤
        3 * v * (s₀ + s₁) - q * a₀ * s₀ - p * a₁ * s₁ := by
    have h3v : 3 * v * (s₀ + s₁) = (3 * p * (1 - α) + 3 * q * α) * s := by
      calc
        3 * v * (s₀ + s₁) = 3 * p * (q * s₀) + 3 * q * (p * s₁) := by dsimp [v]; ring
        _ = (3 * p * (1 - α) + 3 * q * α) * s := by rw [hs₀_α, hs₁_α]; ring
    have hqa : q * a₀ * s₀ + p * a₁ * s₁ ≤ d * max α (1 - α) * s := by
      have heq : q * a₀ * s₀ + p * a₁ * s₁ = (a₀ * (1 - α) + a₁ * α) * s := by
        calc
          q * a₀ * s₀ + p * a₁ * s₁ = a₀ * (q * s₀) + a₁ * (p * s₁) := by ring
          _ = (a₀ * (1 - α) + a₁ * α) * s := by rw [hs₀_α, hs₁_α]; ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ hs_nn
      have hm0 : a₀ * (1 - α) ≤ a₀ * max α (1 - α) :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ha₀_nn
      have hm1 : a₁ * α ≤ a₁ * max α (1 - α) :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) ha₁_nn
      have hmax_nn : 0 ≤ max α (1 - α) := hα.1.trans (le_max_left _ _)
      have hsum_le : (a₀ + a₁) * max α (1 - α) ≤ d * max α (1 - α) :=
        mul_le_mul_of_nonneg_right hinward hmax_nn
      linarith
    linarith
  -- Quadratic Cauchy–Schwarz part: `H_* s^2 / d ≤ q s₀^2 / a₀ + p s₁^2 / a₁`.
  have hquad :
      ((1 - α) / Real.sqrt q + α / Real.sqrt p) ^ 2 * s ^ 2 / d ≤
        q * s₀ ^ 2 / a₀ + p * s₁ ^ 2 / a₁ := by
    rcases eq_or_lt_of_le hs_nn with hs0 | hs_pos
    · rw [← hs0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
        zero_div]
      exact add_nonneg (div_nonneg (by positivity) ha₀_nn) (div_nonneg (by positivity) ha₁_nn)
    rcases eq_or_lt_of_le ha₀_nn with rfl | ha₀_pos
    · -- `a₀ = 0` and `s > 0` force `s₀ = 0`, hence `α = 1`, `s₁ = s / p > 0`, and `a₁ > 0`.
      have hnonneg : ∀ᵐ u ∂Mixture.negativeSignNoise P, 0 ≤ -u := by
        filter_upwards [hBound₀] with u hu; linarith
      have hi0 : (∫ u : ℝ, -u ∂Mixture.negativeSignNoise P) = 0 := by
        rw [integral_neg, (Mixture.signNoises_centered hP).1, neg_zero]
      have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg
        (Mixture.signNoises_integrable hP).1.neg).mp hi0
      have hu0 : ∀ᵐ u ∂Mixture.negativeSignNoise P, u = 0 := by
        filter_upwards [hz] with u hu; simp only [Pi.zero_apply] at hu; linarith
      have hs0_0 : s₀ = 0 := (sq_cube_zero_of_ae_zero_cc hu0).1
      have hα1 : α = 1 := by
        rw [hs0_0, mul_zero] at hs₀_α
        have := mul_eq_zero.mp hs₀_α.symm
        rcases this with h1 | h2
        · linarith
        · linarith [hs_pos]
      have ha₁_pos : 0 < a₁ := by
        by_contra hle
        have ha1_0 : a₁ = 0 := le_antisymm (not_lt.mp hle) ha₁_nn
        have hnn1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ u := by
          filter_upwards [hBound₁] with u hu; rw [ha1_0] at hu; linarith
        have hz1 := (integral_eq_zero_iff_of_nonneg_ae hnn1
          (Mixture.signNoises_integrable hP).2).mp (Mixture.signNoises_centered hP).2
        have hu1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, u = 0 := by
          filter_upwards [hz1] with u hu; simp only [Pi.zero_apply] at hu; exact hu
        have hs1_0 : s₁ = 0 := (sq_cube_zero_of_ae_zero_cc hu1).1
        rw [hs1_0, mul_zero, hα1, one_mul] at hs₁_α
        linarith [hs_pos]
      rw [hα1, hs0_0]
      simp only [sub_self, zero_div, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      have hsq_p : (1 / Real.sqrt p) ^ 2 = 1 / p := by
        rw [div_pow, one_pow, Real.sq_sqrt hp_pos.le]
      rw [hsq_p]
      have hs1_eq : p * s₁ ^ 2 = s ^ 2 / p := by
        rw [hα1, one_mul] at hs₁_α
        have : (p * s₁) ^ 2 = s ^ 2 := by rw [hs₁_α]
        field_simp [hp_pos.ne']; linarith
      rw [hs1_eq]
      have ha1_le_d : a₁ ≤ d := by linarith
      have hlhs : 1 / p * s ^ 2 / d = (s ^ 2 / p) / d := by ring
      rw [hlhs]
      exact div_le_div_of_nonneg_left (by positivity) ha₁_pos ha1_le_d
    rcases eq_or_lt_of_le ha₁_nn with rfl | ha₁_pos
    · -- `a₁ = 0` and `s > 0` force `s₁ = 0`, hence `α = 0` and `a₀ > 0`.
      have hnonneg : ∀ᵐ u ∂Mixture.positiveSignNoise P, 0 ≤ u := by
        filter_upwards [hBound₁] with u hu; linarith
      have hz := (integral_eq_zero_iff_of_nonneg_ae hnonneg
        (Mixture.signNoises_integrable hP).2).mp (Mixture.signNoises_centered hP).2
      have hu1 : ∀ᵐ u ∂Mixture.positiveSignNoise P, u = 0 := by
        filter_upwards [hz] with u hu; simp only [Pi.zero_apply] at hu; exact hu
      have hs1_0 : s₁ = 0 := (sq_cube_zero_of_ae_zero_cc hu1).1
      have hα0 : α = 0 := by
        rw [hs1_0, mul_zero] at hs₁_α
        rcases mul_eq_zero.mp hs₁_α.symm with h1 | h2
        · exact h1
        · linarith [hs_pos]
      rw [hα0, hs1_0]
      simp only [sub_zero, zero_div, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, mul_zero]
      have hsq_q : (1 / Real.sqrt q) ^ 2 = 1 / q := by
        rw [div_pow, one_pow, Real.sq_sqrt hq_pos.le]
      rw [hsq_q]
      have hs0_eq : q * s₀ ^ 2 = s ^ 2 / q := by
        rw [hα0, sub_zero, one_mul] at hs₀_α
        have : (q * s₀) ^ 2 = s ^ 2 := by rw [hs₀_α]
        field_simp [hq_pos.ne']; linarith
      rw [hs0_eq]
      have ha0_le_d : a₀ ≤ d := by linarith
      have hlhs : 1 / q * s ^ 2 / d = (s ^ 2 / q) / d := by ring
      rw [hlhs]
      exact div_le_div_of_nonneg_left (by positivity) ha₀_pos ha0_le_d
    · -- Both `a₀ > 0` and `a₁ > 0`: Sedrakyan / Cauchy–Schwarz inequality.
      set u₀ : ℝ := (1 - α) * s / Real.sqrt q
      set u₁ : ℝ := α * s / Real.sqrt p
      have hu0_sq : u₀ ^ 2 = q * s₀ ^ 2 := by
        dsimp [u₀]
        rw [div_pow, Real.sq_sqrt hq_pos.le, ← hs₀_α]
        field_simp [hq_pos.ne']
      have hu1_sq : u₁ ^ 2 = p * s₁ ^ 2 := by
        dsimp [u₁]
        rw [div_pow, Real.sq_sqrt hp_pos.le, ← hs₁_α]
        field_simp [hp_pos.ne']
      have htitu : (u₀ + u₁) ^ 2 / (a₀ + a₁) ≤ u₀ ^ 2 / a₀ + u₁ ^ 2 / a₁ := by
        have hsum_pos : 0 < a₀ + a₁ := add_pos ha₀_pos ha₁_pos
        rw [div_le_iff₀ hsum_pos]
        have hdiff :
            (u₀ ^ 2 / a₀ + u₁ ^ 2 / a₁) * (a₀ + a₁) - (u₀ + u₁) ^ 2 =
              (u₀ * a₁ - u₁ * a₀) ^ 2 / (a₀ * a₁) := by
          field_simp [ha₀_pos.ne', ha₁_pos.ne']
          ring
        have hnn : 0 ≤ (u₀ * a₁ - u₁ * a₀) ^ 2 / (a₀ * a₁) := by positivity
        linarith
      have hsum_le_d :
          (u₀ + u₁) ^ 2 / d ≤ (u₀ + u₁) ^ 2 / (a₀ + a₁) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (add_pos ha₀_pos ha₁_pos) hinward
      have hlhs_eq :
          ((1 - α) / Real.sqrt q + α / Real.sqrt p) ^ 2 * s ^ 2 / d =
            (u₀ + u₁) ^ 2 / d := by
        dsimp [u₀, u₁]; ring
      rw [hlhs_eq, ← hu0_sq, ← hu1_sq]
      exact hsum_le_d.trans htitu
  linarith

end BerryEsseen
