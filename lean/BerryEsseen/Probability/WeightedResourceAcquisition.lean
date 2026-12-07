module

public import BerryEsseen.Probability.TwoPointDefectClassification
public import BerryEsseen.Probability.OptimizerConservation
public import BerryEsseen.Probability.ConservationPhasePrice
public import BerryEsseen.Analysis.PairedCancellationNorm
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Common Certificate Soundness Rules and Simultaneous Weighted Resource Acquisition

This module formalizes the general soundness rules of `Section j:cert` (`main.tex`,
lines 869–984) together with the simultaneous actual-law resource acquisition and
all-index weighted export machinery of `Subsection j:local:sign` (`main.tex`,
lines 3357–3483):

1. **Expectation and closed-event majorization under one iid marginal
   (`Lemma j:cert:tensor`, `main.tex` lines 869–886):**
   - `integral_iid_tensor_monomial` and `integral_iid_tensor_sum`: exact Fubini
     factorization `E[T(X_1, ..., X_n)] = M_T(m)` for any finite tensor sum of
     absolutely `P`-integrable coordinate features `f_j`, with no extra continuity
     or finite-support assumption;
   - `rawSumCDF_le_of_support_tensor_majorant`: if `T ≥ 1_{∑ x_i ≤ b}` on
     `(supp P)^n`, then `rawSumCDF P n b ≤ B` (retaining atoms on the closed
     boundary `∑ x_i = b`) whenever `M_T(m(P)) ≤ B` on a moment box containing `m(P)`.

2. **Positive-measure resource pricing (`Lemma j:cert:resource-pricing`,
   `main.tex` lines 925–949):**
   - `setIntegral_le_of_resource_pricing_ae` and `setIntegral_le_of_resource_pricing`:
     for any Borel measure `ν` finite on a measurable set `S`, signed constant `c`,
     nonnegative resource multipliers `a_i ≥ 0`, and signed exact-moment multipliers
     `b_j ∈ ℝ`, bounds `∫_S f dν ≤ max(c m_-, c m_+) + ∑ a_i r_i + ∑ b_j e_j`;
   - `simplex_pricing_via_discrete_resource`: derives the discrete simplex bound
     `∑ β_i z_i ≤ r * simplexMaxRatio α β` (`eq. j:local:re:simplex`) directly as an
     instance of `setIntegral_le_of_resource_pricing` on an atomic measure on `Fin k`.

3. **Ordered schedules and coverage (`Proposition j:cert:schedule`, `main.tex`
   lines 951–983):**
   - Inductive finite schedule structure `ScheduleTree` and soundness predicate
     `WellFormedSchedule` covering closed splits, same-law intersections, exclusions,
     and monotone index-floor transfers (`WellFormedSchedule.exists_survivingLeaf`
     and `WellFormedSchedule.target_of_root_cover`), plus concrete interval-split,
     empty/nonnegative exclusion, antitone floor-transfer, and `n D ≤ N d → D ≤ d`
     transfer lemmas.

4. **Refined conservation budget and direct defect cell exclusion
   (`Subsection j:local:sign`, `eq. j:local:budget`, `eq. j:local:re:extra`,
   `main.tex` lines 3359–3378):**
   - `mul_exp_neg_le_one_sub_exp_neg`: `w * exp(-w) ≤ 1 - exp(-w)` for all `w ∈ ℝ`;
   - `conservation_refined_budget_with_extra_curvature_of_attains`: sharpens the
     shared conservation budget on an actual attaining maximizer by subtracting
     `extraPhaseCurvature r N d ρ * H^2` once `n * supportGapDefect P ≤ N * d` and
     `extraPhaseCurvature r N d ρ > 0` hold;
   - `optimalConstant_lt_or_defect_cell_excluded_of_attains`: proves the direct cell
     upper bound `C_n < 0.40974 + {r/N - 0.3988(1 - 5r/(2N)) d_l / 6} / ρ_l` and
     excludes the cell whenever the brace is negative.

5. **Simultaneous weighted state updates, all-index exports, moments, and outer
   resources (`Subsection j:local:sign`, `main.tex` lines 3415–3483):**
   - Both exact (`exactBinaryCellDefect`) and certified rational (`rationalBinaryCellDefect`,
     via `C44` `CERT-CONST-BINARY-DEFECT`) unavoidable binary cell defect bounds `b_I`;
   - Residual defect inequality `eq. j:local:re:residual` and `r_I < 0` exclusion;
   - Geometry improvement `eq. j:local:re:geometry`;
   - All-index weighted exports `eq. j:local:re:exports` (`n θ`, `n d_Y`, and
     `λ = n E[U^2] = n p q θ / (1 - θ)`) from the weighted invariant `n D ≤ N d`;
   - Remaining-budget moment bounds `eq. j:local:re:moments` (`j = 3, 4, 5`) and
     outer-resource bounds `eq. j:local:re:outerresource` (`W_o` and merged `d_o`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace BerryEsseen

/-! ## 1. Expectation and closed-event majorization under one iid marginal (`Lemma j:cert:tensor`) -/

/-- Monomial coordinate product `∏_{i=1}^n f_{α_i}(x_i)` for feature index tuple `α : Fin n → ι`. -/
def evalTensorMonomial {ι : Type*} {n : ℕ} (f : ι → ℝ → ℝ) (α : Fin n → ι) (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, f (α i) (x i)

/-- Finite tensor sum `T(x_1, ..., x_n) = ∑_{α ∈ terms} t(α) ∏_{i=1}^n f_{α_i}(x_i)`
(`Lemma j:cert:tensor`, `main.tex` line 873). -/
def evalTensorSum {ι : Type*} {n : ℕ} (terms : Finset (Fin n → ι))
    (t : (Fin n → ι) → ℝ) (f : ι → ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ α ∈ terms, t α * evalTensorMonomial f α x

/-- Moment polynomial `M_T(m) = ∑_{α ∈ terms} t(α) ∏_{i=1}^n m_{α_i}` evaluated on a moment
vector `m : ι → ℝ` (`Lemma j:cert:tensor`, `main.tex` line 875). -/
def evalTensorMomentPoly {ι : Type*} {n : ℕ} (terms : Finset (Fin n → ι))
    (t : (Fin n → ι) → ℝ) (m : ι → ℝ) : ℝ :=
  ∑ α ∈ terms, t α * ∏ i : Fin n, m (α i)

/-- Fubini factorization for an `n`-fold product of absolutely integrable coordinate functions
under an iid probability measure `Measure.pi (fun _ : Fin n => (P : Measure ℝ))`. -/
theorem integrable_and_integral_iid_prod (P : ProbabilityMeasure ℝ) :
    ∀ (n : ℕ) (g : Fin n → ℝ → ℝ),
      (∀ i : Fin n, Integrable (g i) (P : Measure ℝ)) →
      Integrable (fun x : Fin n → ℝ => ∏ i : Fin n, g i (x i))
        (Measure.pi (fun _ : Fin n => (P : Measure ℝ))) ∧
      (∫ x : Fin n → ℝ, (∏ i : Fin n, g i (x i))
          ∂Measure.pi (fun _ : Fin n => (P : Measure ℝ))) =
        ∏ i : Fin n, ∫ u : ℝ, g i u ∂(P : Measure ℝ)
  | 0, g, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      refine ⟨integrable_const 1, ?_⟩
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
  | m + 1, g, hg => by
      let πm : Measure (Fin m → ℝ) := Measure.pi (fun _ : Fin m => (P : Measure ℝ))
      let πn : Measure (Fin (m + 1) → ℝ) := Measure.pi (fun _ : Fin (m + 1) => (P : Measure ℝ))
      obtain ⟨hint_tail, heq_tail⟩ :=
        integrable_and_integral_iid_prod P m (fun j : Fin m => g j.succ) (fun j => hg j.succ)
      have hprod_int :
          Integrable (fun z : ℝ × (Fin m → ℝ) => g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j))
            ((P : Measure ℝ).prod πm) :=
        (hg 0).mul_prod hint_tail
      let e0 : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      let e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) := e0.symm
      have hpCons : MeasurePreserving e ((P : Measure ℝ).prod πm) πn :=
        MeasurePreserving.symm e0
          (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (P : Measure ℝ)) 0)
      have he_apply : ∀ z : ℝ × (Fin m → ℝ), e z = Fin.cons z.1 z.2 := by
        intro z
        simp [e, e0, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
      have hcomp_eq :
          ((fun x : Fin (m + 1) → ℝ => ∏ i : Fin (m + 1), g i (x i)) ∘ e) =
            fun z : ℝ × (Fin m → ℝ) => g 0 z.1 * ∏ j : Fin m, g j.succ (z.2 j) := by
        funext z
        simp only [Function.comp_apply, he_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have hint_n :
          Integrable (fun x : Fin (m + 1) → ℝ => ∏ i : Fin (m + 1), g i (x i)) πn := by
        rw [← hpCons.integrable_comp_emb e.measurableEmbedding, hcomp_eq]
        exact hprod_int
      have hint_eq :
          (∫ x : Fin (m + 1) → ℝ, (∏ i : Fin (m + 1), g i (x i)) ∂πn) =
            ∏ i : Fin (m + 1), ∫ u : ℝ, g i u ∂(P : Measure ℝ) := by
        rw [← hpCons.integral_comp e.measurableEmbedding]
        simp_rw [he_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have hmul := integral_prod_mul (μ := (P : Measure ℝ)) (ν := πm)
          (f := g 0) (g := fun y : Fin m → ℝ => ∏ j : Fin m, g j.succ (y j))
        rw [hmul, heq_tail]
      exact ⟨hint_n, hint_eq⟩

/-- **Lemma `j:cert:tensor` (Expectation part, `main.tex` lines 870–876):**
if each coordinate feature `f j` is absolutely integrable under `P`, then the finite tensor sum
`evalTensorSum terms t f` is integrable under the `n`-fold iid product law and its expectation
equals `evalTensorMomentPoly terms t (fun j => ∫ u, f j u ∂P)`. -/
theorem integral_iid_tensor_sum {ι : Type*} {n : ℕ}
    (P : ProbabilityMeasure ℝ)
    (terms : Finset (Fin n → ι))
    (t : (Fin n → ι) → ℝ)
    (f : ι → ℝ → ℝ)
    (hf : ∀ j : ι, Integrable (f j) (P : Measure ℝ)) :
    Integrable (evalTensorSum terms t f) (Measure.pi (fun _ : Fin n => (P : Measure ℝ))) ∧
      (∫ x : Fin n → ℝ, evalTensorSum terms t f x
          ∂Measure.pi (fun _ : Fin n => (P : Measure ℝ))) =
        evalTensorMomentPoly terms t (fun j => ∫ u : ℝ, f j u ∂(P : Measure ℝ)) := by
  have hterm : ∀ α ∈ terms,
      Integrable (fun x : Fin n → ℝ => t α * evalTensorMonomial f α x)
        (Measure.pi (fun _ : Fin n => (P : Measure ℝ))) := by
    intro α _
    exact (integrable_and_integral_iid_prod P n (fun i => f (α i)) (fun i => hf (α i))).1.const_mul (t α)
  refine ⟨integrable_finsetSum terms hterm, ?_⟩
  unfold evalTensorSum evalTensorMomentPoly
  rw [integral_finsetSum terms hterm]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_const_mul]
  congr 1
  exact (integrable_and_integral_iid_prod P n (fun i => f (α i)) (fun i => hf (α i))).2

/-- Under the `n`-fold iid product measure, almost every sample vector lies in `(supp P)^n`. -/
theorem ae_forall_mem_support_pi (P : ProbabilityMeasure ℝ) (n : ℕ) :
    ∀ᵐ x : Fin n → ℝ ∂Measure.pi (fun _ : Fin n => (P : Measure ℝ)),
      ∀ i : Fin n, x i ∈ (P : Measure ℝ).support := by
  rw [ae_all_iff]
  intro i
  have hmp : MeasurePreserving (Function.eval i)
      (Measure.pi (fun _ : Fin n => (P : Measure ℝ))) (P : Measure ℝ) :=
    measurePreserving_eval (fun _ : Fin n => (P : Measure ℝ)) i
  rw [ae_iff]
  exact hmp.quasiMeasurePreserving.preimage_null Measure.measure_compl_support

/-- **Lemma `j:cert:tensor` (Closed-event majorant part, `main.tex` lines 877–886):**
if `T ≥ 1_{∑ x_i ≤ b}` on `(supp P)^n` (including boundary atoms on `∑ x_i = b`) and `B` upper-bounds
`M_T(m)` over a moment set `M` containing the moment vector of `P`, then `rawSumCDF P n b ≤ B`. -/
theorem rawSumCDF_le_of_support_tensor_majorant {ι : Type*} {n : ℕ}
    (P : ProbabilityMeasure ℝ)
    (terms : Finset (Fin n → ι))
    (t : (Fin n → ι) → ℝ)
    (f : ι → ℝ → ℝ)
    (hf : ∀ j : ι, Integrable (f j) (P : Measure ℝ))
    (b B : ℝ)
    (hmaj : ∀ x : Fin n → ℝ,
      (∀ i : Fin n, x i ∈ (P : Measure ℝ).support) →
        Set.indicator {y : Fin n → ℝ | (∑ i : Fin n, y i) ≤ b} (1 : (Fin n → ℝ) → ℝ) x ≤
          evalTensorSum terms t f x)
    (M : Set (ι → ℝ))
    (hmem : (fun j : ι => ∫ u : ℝ, f j u ∂(P : Measure ℝ)) ∈ M)
    (hB : ∀ m ∈ M, evalTensorMomentPoly terms t m ≤ B) :
    rawSumCDF P n b ≤ B := by
  let πn : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => (P : Measure ℝ))
  obtain ⟨hintT, heqT⟩ := integral_iid_tensor_sum P terms t f hf
  have hmeas_event : MeasurableSet {y : Fin n → ℝ | (∑ i : Fin n, y i) ≤ b} := by
    have hsum_meas : Measurable (fun y : Fin n → ℝ => ∑ i : Fin n, y i) :=
      Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
    exact measurableSet_le hsum_meas measurable_const
  have hind_int :
      Integrable (Set.indicator {y : Fin n → ℝ | (∑ i : Fin n, y i) ≤ b} (1 : (Fin n → ℝ) → ℝ)) πn :=
    (integrable_const (1 : ℝ)).indicator hmeas_event
  have hae_le :
      Set.indicator {y : Fin n → ℝ | (∑ i : Fin n, y i) ≤ b} (1 : (Fin n → ℝ) → ℝ) ≤ᵐ[πn]
        evalTensorSum terms t f := by
    filter_upwards [ae_forall_mem_support_pi P n] with x hx
    exact hmaj x hx
  have hint_le := integral_mono_ae hind_int hintT hae_le
  have hind_eq :
      (∫ x : Fin n → ℝ,
          Set.indicator {y : Fin n → ℝ | (∑ i : Fin n, y i) ≤ b} (1 : (Fin n → ℝ) → ℝ) x ∂πn) =
        rawSumCDF P n b := by
    rw [integral_indicator_one hmeas_event]
    rfl
  rw [hind_eq, heqT] at hint_le
  exact hint_le.trans (hB _ hmem)

/-! ## 2. Positive-measure resource pricing (`Lemma j:cert:resource-pricing`) -/

/-- **Lemma `j:cert:resource-pricing` (a.e. form, `main.tex` lines 925–938):**
for any Borel measure `ν` finite on a measurable set `S`, signed constant `c`, nonnegative
multipliers `a i ≥ 0`, and signed multipliers `b j ∈ ℝ`, an a.e. pointwise upper bound on `S`
integrates to `max (c * m_lo) (c * m_hi) + ∑ i, a i * r i + ∑ j, b j * e j`. -/
theorem setIntegral_le_of_resource_pricing_ae {E : Type*} [MeasurableSpace E]
    (ν : Measure E) {S : Set E} (_hS : MeasurableSet S) [IsFiniteMeasure (ν.restrict S)]
    {m k : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {h : Fin k → E → ℝ}
    {m_lo m_hi c : ℝ} {a r : Fin m → ℝ} {b e : Fin k → ℝ}
    (hf : IntegrableOn f S ν)
    (hg : ∀ i : Fin m, IntegrableOn (g i) S ν)
    (hh : ∀ j : Fin k, IntegrableOn (h j) S ν)
    (hm_lo : m_lo ≤ ν.real S) (hm_hi : ν.real S ≤ m_hi)
    (hr : ∀ i : Fin m, (∫ x in S, g i x ∂ν) ≤ r i)
    (he : ∀ j : Fin k, (∫ x in S, h j x ∂ν) = e j)
    (ha : ∀ i : Fin m, 0 ≤ a i)
    (hpt : ∀ᵐ x ∂ν.restrict S,
      f x ≤ c + (∑ i : Fin m, a i * g i x) + (∑ j : Fin k, b j * h j x)) :
    (∫ x in S, f x ∂ν) ≤
      max (c * m_lo) (c * m_hi) + (∑ i : Fin m, a i * r i) + (∑ j : Fin k, b j * e j) := by
  have hint_g : Integrable (fun x : E => ∑ i : Fin m, a i * g i x) (ν.restrict S) :=
    integrable_finsetSum Finset.univ fun i _ => (hg i).const_mul (a i)
  have hint_h : Integrable (fun x : E => ∑ j : Fin k, b j * h j x) (ν.restrict S) :=
    integrable_finsetSum Finset.univ fun j _ => (hh j).const_mul (b j)
  have hint_cg : Integrable (fun x : E => c + ∑ i : Fin m, a i * g i x) (ν.restrict S) :=
    (integrable_const c).add hint_g
  have hint_rhs :
      Integrable (fun x : E => (c + ∑ i : Fin m, a i * g i x) + ∑ j : Fin k, b j * h j x)
        (ν.restrict S) :=
    hint_cg.add hint_h
  have hm := integral_mono_ae hf hint_rhs hpt
  have hrhs_eq :
      (∫ x in S, (c + ∑ i : Fin m, a i * g i x) + ∑ j : Fin k, b j * h j x ∂ν) =
        c * ν.real S + (∑ i : Fin m, ∫ x in S, a i * g i x ∂ν) +
          (∑ j : Fin k, ∫ x in S, b j * h j x ∂ν) := by
    rw [integral_add hint_cg hint_h,
      integral_add (integrable_const c) hint_g,
      integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
      integral_finsetSum Finset.univ (fun i _ => (hg i).const_mul (a i)),
      integral_finsetSum Finset.univ (fun j _ => (hh j).const_mul (b j))]
    change (ν S).toReal * c + _ + _ = c * (ν S).toReal + _ + _
    ring
  rw [hrhs_eq] at hm
  have hc_bound : c * ν.real S ≤ max (c * m_lo) (c * m_hi) := by
    rcases le_or_gt 0 c with hc_nn | hc_neg
    · exact (mul_le_mul_of_nonneg_left hm_hi hc_nn).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left hm_lo hc_neg.le).trans (le_max_left _ _)
  have hg_bound :
      (∑ i : Fin m, ∫ x in S, a i * g i x ∂ν) ≤ ∑ i : Fin m, a i * r i := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hr i) (ha i)
  have hh_eq :
      (∑ j : Fin k, ∫ x in S, b j * h j x ∂ν) = ∑ j : Fin k, b j * e j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, he j]
  linarith only [hm, hc_bound, hg_bound, hh_eq]

/-- **Lemma `j:cert:resource-pricing` (pointwise on `S` form, `main.tex` lines 925–938):**
pointwise inequality `∀ x ∈ S, f x ≤ c + ∑ a_i g_i(x) + ∑ b_j h_j(x)` implies the resource-pricing
integral upper bound. -/
theorem setIntegral_le_of_resource_pricing {E : Type*} [MeasurableSpace E]
    (ν : Measure E) {S : Set E} (hS : MeasurableSet S) [IsFiniteMeasure (ν.restrict S)]
    {m k : ℕ} {f : E → ℝ} {g : Fin m → E → ℝ} {h : Fin k → E → ℝ}
    {m_lo m_hi c : ℝ} {a r : Fin m → ℝ} {b e : Fin k → ℝ}
    (hf : IntegrableOn f S ν)
    (hg : ∀ i : Fin m, IntegrableOn (g i) S ν)
    (hh : ∀ j : Fin k, IntegrableOn (h j) S ν)
    (hm_lo : m_lo ≤ ν.real S) (hm_hi : ν.real S ≤ m_hi)
    (hr : ∀ i : Fin m, (∫ x in S, g i x ∂ν) ≤ r i)
    (he : ∀ j : Fin k, (∫ x in S, h j x ∂ν) = e j)
    (ha : ∀ i : Fin m, 0 ≤ a i)
    (hpt : ∀ x ∈ S, f x ≤ c + (∑ i : Fin m, a i * g i x) + (∑ j : Fin k, b j * h j x)) :
    (∫ x in S, f x ∂ν) ≤
      max (c * m_lo) (c * m_hi) + (∑ i : Fin m, a i * r i) + (∑ j : Fin k, b j * e j) := by
  refine setIntegral_le_of_resource_pricing_ae ν hS hf hg hh hm_lo hm_hi hr he ha ?_
  rw [ae_restrict_iff' hS]
  exact Filter.Eventually.of_forall hpt

private instance smul_dirac_isFinite {k : ℕ} (w : ℝ) (i : Fin k) :
    IsFiniteMeasure (ENNReal.ofReal w • Measure.dirac i) := by
  refine ⟨?_⟩
  simp only [Measure.smul_apply, Measure.dirac_apply' i (MeasurableSet.univ), Set.mem_univ,
    Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.ofReal_lt_top]

private def discreteResourceMeasure {k : ℕ} (z : Fin k → ℝ) : Measure (Fin k) :=
  ∑ i : Fin k, ENNReal.ofReal (z i) • Measure.dirac i

private instance discreteResourceMeasure_isFinite {k : ℕ} (z : Fin k → ℝ) :
    IsFiniteMeasure (discreteResourceMeasure z) := by
  refine ⟨?_⟩
  unfold discreteResourceMeasure
  rw [Measure.finsetSum_apply]
  exact ENNReal.sum_lt_top.mpr fun i _ => (smul_dirac_isFinite (z i) i).measure_univ_lt_top

/-- **Discrete simplex resource pricing via atomic Borel measure (`Lemma j:cert:resource-pricing`,
`main.tex` lines 939–948):**
instantiates `setIntegral_le_of_resource_pricing` on the finite discrete measure
`ν = ∑_{i : Fin k} ENNReal.ofReal (z i) • Measure.dirac i` on `Fin k` with `c = 0`, `m = 1`,
and `a_0 = simplexMaxRatio α β ≥ 0` to deduce `∑ β_i z_i ≤ r * simplexMaxRatio α β`. -/
theorem simplex_pricing_via_discrete_resource {k : ℕ}
    {α β z : Fin k → ℝ} {r : ℝ}
    (hz : ∀ i : Fin k, 0 ≤ z i)
    (hα : ∀ i : Fin k, 0 < α i)
    (hbud : (∑ i : Fin k, α i * z i) ≤ r) :
    (∑ i : Fin k, β i * z i) ≤ r * simplexMaxRatio α β := by
  let ν : Measure (Fin k) := discreteResourceMeasure z
  have hint_any : ∀ φ : Fin k → ℝ,
      IntegrableOn φ Set.univ ν ∧ (∫ i in Set.univ, φ i ∂ν) = ∑ i : Fin k, φ i * z i := by
    intro φ
    rw [IntegrableOn, Measure.restrict_univ]
    have hint_φ : Integrable φ ν := Integrable.of_finite
    refine ⟨hint_φ, ?_⟩
    have hsum_eq : (∫ x : Fin k, φ x ∂ν) =
        ∑ i : Fin k, ∫ x : Fin k, φ x ∂(ENNReal.ofReal (z i) • Measure.dirac i) := by
      dsimp [ν, discreteResourceMeasure]
      exact integral_finsetSum_measure (f := φ)
        (μ := fun i => ENNReal.ofReal (z i) • Measure.dirac i)
        (fun i _ => Integrable.of_finite)
    rw [hsum_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hz i), smul_eq_mul, mul_comm]
  have hm_lo : (0 : ℝ) ≤ ν.real Set.univ := measureReal_nonneg
  have hm_hi : ν.real Set.univ ≤ ν.real Set.univ := le_rfl
  have hpt : ∀ x ∈ (Set.univ : Set (Fin k)),
      β x ≤ 0 + (∑ _ : Fin 1, simplexMaxRatio α β * α x) + (∑ j : Fin 0, (0 : ℝ) * (0 : ℝ)) := by
    intro x _
    simp only [Fin.sum_univ_one, Fin.sum_univ_zero, zero_add, add_zero]
    have hdiv : β x / α x ≤ simplexMaxRatio α β := div_le_simplexMaxRatio α β x
    exact (div_le_iff₀ (hα x)).mp hdiv
  have hres := setIntegral_le_of_resource_pricing ν MeasurableSet.univ
    (f := β) (g := fun _ => α) (h := fun _ _ => 0)
    (m_lo := 0) (m_hi := ν.real Set.univ) (c := 0)
    (a := fun _ => simplexMaxRatio α β) (r := fun _ => r)
    (b := fun _ => 0) (e := fun _ => 0)
    (hint_any β).1 (fun _ => (hint_any α).1) (fun j => Fin.elim0 j)
    hm_lo hm_hi
    (fun _ => by rw [(hint_any α).2]; exact hbud)
    (fun j => Fin.elim0 j)
    (fun _ => simplexMaxRatio_nonneg α β)
    hpt
  rw [(hint_any β).2] at hres
  simp only [zero_mul, max_self, Fin.sum_univ_one, Fin.sum_univ_zero, zero_add, add_zero] at hres
  linarith only [hres]

/-! ## 3. Ordered schedules and coverage (`Proposition j:cert:schedule`) -/

/-- Finite verification schedule of closed splits, same-law intersections, exclusions, and
uniform index-floor transfers (`Proposition j:cert:schedule`, `main.tex` lines 955–971). -/
inductive ScheduleTree (State : Type*) : Type _
  | survivingLeaf (s : State) : ScheduleTree State
  | excluded (s : State) : ScheduleTree State
  | closedSplit (s : State) (children : List (ScheduleTree State)) : ScheduleTree State
  | sameLawIntersect (s s' : State) (child : ScheduleTree State) : ScheduleTree State
  | floorTransfer (s s' : State) (child : ScheduleTree State) : ScheduleTree State

/-- Root state recorded at the entry of a `ScheduleTree`. -/
def ScheduleTree.rootState {State : Type*} : ScheduleTree State → State
  | .survivingLeaf s => s
  | .excluded s => s
  | .closedSplit s _ => s
  | .sameLawIntersect s _ _ => s
  | .floorTransfer s _ _ => s

/-- List of all non-excluded leaf states of a `ScheduleTree`. -/
def ScheduleTree.survivingLeaves {State : Type*} : ScheduleTree State → List State
  | .survivingLeaf s => [s]
  | .excluded _ => []
  | .closedSplit _ children => children.flatMap ScheduleTree.survivingLeaves
  | .sameLawIntersect _ _ child => child.survivingLeaves
  | .floorTransfer _ _ child => child.survivingLeaves

/-- Inductive soundness conditions for a `ScheduleTree` wrt a tuple-validity predicate
`Valid : α → State → Prop` (`Proposition j:cert:schedule`(i)–(iv)). -/
def WellFormedSchedule {α State : Type*} (Valid : α → State → Prop) :
    ScheduleTree State → Prop
  | .survivingLeaf _ => True
  | .excluded s => ∀ x : α, ¬Valid x s
  | .closedSplit s children =>
      (∀ x : α, Valid x s → ∃ t ∈ children, Valid x t.rootState) ∧
        ∀ t ∈ children, WellFormedSchedule Valid t
  | .sameLawIntersect s s' child =>
      (∀ x : α, Valid x s → Valid x s') ∧
        child.rootState = s' ∧
        WellFormedSchedule Valid child
  | .floorTransfer s s' child =>
      (∀ x : α, Valid x s → Valid x s') ∧
        child.rootState = s' ∧
        WellFormedSchedule Valid child

/-- **Proposition `j:cert:schedule` (Surviving-leaf coverage, `main.tex` lines 972–973):**
every tuple `x` valid at the root of a well-formed schedule belongs to at least one surviving
leaf state and satisfies all enclosures recorded there. -/
theorem WellFormedSchedule.exists_survivingLeaf {α State : Type*}
    {Valid : α → State → Prop} :
    ∀ {tree : ScheduleTree State},
      WellFormedSchedule Valid tree → ∀ {x : α}, Valid x tree.rootState →
        ∃ s ∈ tree.survivingLeaves, Valid x s
  | .survivingLeaf s, _, _, hx => by
      unfold ScheduleTree.survivingLeaves
      unfold ScheduleTree.rootState at hx
      exact ⟨s, List.mem_singleton_self s, hx⟩
  | .excluded _, hwf, x, hx => by
      unfold WellFormedSchedule at hwf
      unfold ScheduleTree.rootState at hx
      exact False.elim (hwf x hx)
  | .closedSplit _ children, hwf, x, hx => by
      unfold WellFormedSchedule at hwf
      unfold ScheduleTree.rootState at hx
      unfold ScheduleTree.survivingLeaves
      obtain ⟨hcov, hchildren⟩ := hwf
      obtain ⟨t, ht_mem, ht_val⟩ := hcov x hx
      obtain ⟨leaf, hleaf_mem, hleaf_val⟩ :=
        WellFormedSchedule.exists_survivingLeaf (hchildren t ht_mem) ht_val
      exact ⟨leaf, List.mem_flatMap.mpr ⟨t, ht_mem, hleaf_mem⟩, hleaf_val⟩
  | .sameLawIntersect _ _ child, hwf, x, hx => by
      unfold WellFormedSchedule at hwf
      unfold ScheduleTree.rootState at hx
      unfold ScheduleTree.survivingLeaves
      obtain ⟨himp, hroot, hchild⟩ := hwf
      have hx' : Valid x child.rootState := hroot ▸ himp x hx
      exact WellFormedSchedule.exists_survivingLeaf hchild hx'
  | .floorTransfer _ _ child, hwf, x, hx => by
      unfold WellFormedSchedule at hwf
      unfold ScheduleTree.rootState at hx
      unfold ScheduleTree.survivingLeaves
      obtain ⟨himp, hroot, hchild⟩ := hwf
      have hx' : Valid x child.rootState := hroot ▸ himp x hx
      exact WellFormedSchedule.exists_survivingLeaf hchild hx'

/-- **Proposition `j:cert:schedule` (Global target soundness across root cover, `main.tex`
lines 973–975):**
if a finite family of well-formed schedules covers a mapped class `MappedClass` at its roots
and every surviving leaf establishes `Target`, then `Target` holds across all of `MappedClass`. -/
theorem WellFormedSchedule.target_of_root_cover {α State : Type*}
    {MappedClass Target : α → Prop} {Valid : α → State → Prop}
    (roots : List (ScheduleTree State))
    (hcover : ∀ x : α, MappedClass x → ∃ t ∈ roots, Valid x t.rootState)
    (hwf : ∀ t ∈ roots, WellFormedSchedule Valid t)
    (hleaves : ∀ t ∈ roots, ∀ s ∈ t.survivingLeaves, ∀ x : α, Valid x s → Target x) :
    ∀ x : α, MappedClass x → Target x := by
  intro x hmap
  obtain ⟨t, ht_mem, ht_root⟩ := hcover x hmap
  obtain ⟨s, hs_mem, hs_val⟩ := (hwf t ht_mem).exists_survivingLeaf ht_root
  exact hleaves t ht_mem s hs_mem x hs_val

/-- Closed binary interval split (`Proposition j:cert:schedule`(i)):
splitting `[l, u]` at `m ∈ [l, u]` covers `[l, u]` by two closed intervals `[l, m]` and `[m, u]`,
retaining the shared boundary point `m` in both children. -/
theorem schedule_closedSplit_Icc {l m u v : ℝ}
    (_hlm : l ≤ m) (_hmu : m ≤ u) (hv : v ∈ Icc l u) :
    v ∈ Icc l m ∨ v ∈ Icc m u := by
  rcases le_total v m with h1 | h2
  · exact Or.inl ⟨hv.1, h1⟩
  · exact Or.inr ⟨h2, hv.2⟩

/-- Exclusion by empty interval or negative upper cap on a nonnegative functional
(`Proposition j:cert:schedule`(iii)). -/
theorem schedule_exclude_empty_or_neg {l u q : ℝ}
    (h : (v : ℝ) → v ∈ Icc l u → u < l → False) :
    (∀ v : ℝ, v ∈ Icc l u → u < l → False) ∧ (0 ≤ q → q ≤ u → u < 0 → False) :=
  ⟨h, fun hq0 hqu hu0 => by linarith only [hq0, hqu, hu0]⟩

/-- Uniform floor transfer (`Proposition j:cert:schedule`(iv)):
an antitone index bound evaluated at floor `N` remains valid for every `n ≥ N`, and a weighted
defect invariant `n * D ≤ N * d` implies the unweighted bound `D ≤ d` while preserving `n * D ≤ N * d`. -/
theorem schedule_floorTransfer_antitone_and_weighted {N n : ℕ}
    {Q D d : ℝ} {B : ℕ → ℝ}
    (hN_pos : 0 < N) (hNn : N ≤ n)
    (hantitone : AntitoneOn B (Ici N))
    (hQn : Q ≤ B n)
    (hD_nn : 0 ≤ D)
    (hweighted : (n : ℝ) * D ≤ (N : ℝ) * d) :
    Q ≤ B N ∧ D ≤ d ∧ (n : ℝ) * D ≤ (N : ℝ) * d := by
  have hBN : B n ≤ B N := hantitone (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hNn) hNn
  have hN_real : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hNn_real : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hNn
  have hND : (N : ℝ) * D ≤ (n : ℝ) * D := mul_le_mul_of_nonneg_right hNn_real hD_nn
  have hD_le : D ≤ d := le_of_mul_le_mul_left (hND.trans hweighted) hN_real
  exact ⟨hQn.trans hBN, hD_le, hweighted⟩

/-! ## 4. Extra phase curvature, refined shared budget (`eq. j:local:budget`), and cell exclusion -/

/-- Convexity lower bound `w * exp(-w) ≤ 1 - exp(-w)` for every real `w`
(`Subsection j:local:sign`, `main.tex` line 3367). -/
theorem mul_exp_neg_le_one_sub_exp_neg (w : ℝ) :
    w * Real.exp (-w) ≤ 1 - Real.exp (-w) := by
  have h1 : 1 + w ≤ Real.exp w := by linarith [Real.add_one_le_exp w]
  have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-w)).le
  have hexp : Real.exp w * Real.exp (-w) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hexp] at hm
  linarith only [hm]

/-- Extra `H^2` curvature `q_extra(ρ) = (1/2) * (1 - 5 r / (2 N)) * (0.4095 ρ - d / 15)`
(`eq. j:local:re:extra`, `main.tex` line 3371). -/
def extraPhaseCurvature (r N d ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 - 5 * r / (2 * N)) * ((4095 / 10000 : ℝ) * ρ - d / 15)

/-- **Refined shared conservation budget (`eq. j:local:budget` & `eq. j:local:re:extra`,
`main.tex` lines 3367–3375):**
for an attained positive-score maximizer at sample size `n ≥ N > 0` with `C_n ≥ C_E`,
first-pass remainder cap `conservationRemainder P n H C_n ≤ r ≤ (2/5) N`, weighted defect
bound `n * supportGapDefect P ≤ N * d`, and checked positivity `0 < extraPhaseCurvature r N d ρ`,
the shared budget is sharpened by subtracting `extraPhaseCurvature r N d ρ * H^2` from the
raw remainder `conservationRemainder P n H C_n`. -/
theorem conservation_refined_budget_with_extra_curvature_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n)
    {r N d : ℝ}
    (hN : 0 < N) (hNn : N ≤ (n : ℝ))
    (hR_le : conservationRemainder P n H (optimalConstant n) ≤ r)
    (hrN : r ≤ (2 / 5 : ℝ) * N)
    (hweighted : (n : ℝ) * supportGapDefect P ≤ N * d)
    (hq_pos : 0 < extraPhaseCurvature r N d (thirdAbsoluteMoment P)) :
    (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
        (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P +
        (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H ≤
      conservationRemainder P n H (optimalConstant n) -
        extraPhaseCurvature r N d (thirdAbsoluteMoment P) * H ^ 2 := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcons := conservation_positive_identity_of_attains hP n hn H hmax
  have hD_nn : 0 ≤ supportGapDefect P := hP.supportGapDefect_nonneg
  have hL_nn : 0 ≤ contactGapL P n H := hP.contactGapL_nonneg n H
  have hρ_ge1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have hρ_pos : 0 < thirdAbsoluteMoment P := by linarith only [hρ_ge1]
  have hw_nn : 0 ≤ H ^ 2 / (2 * (n : ℝ)) := by positivity
  have hexp_le1 : Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw_nn)
  have h1m_exp : 0 ≤ 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := sub_nonneg.mpr hexp_le1
  have hD_le_d : supportGapDefect P ≤ d := by
    have hND : N * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
      mul_le_mul_of_nonneg_right hNn hD_nn
    exact le_of_mul_le_mul_left (hND.trans hweighted) hN
  -- Deduce `1 - 5 r / (2 N) ≤ exp(-w)` directly from the conservation identity.
  have hCE_gt : (2 / 5 : ℝ) < esseenConstant := by linarith [certConstCE_lower]
  have hexp_floor : 1 - 5 * r / (2 * N) ≤ Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := by
    have he_term_nn : 0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P :=
      mul_nonneg (mul_nonneg hn_real.le (sub_nonneg.mpr hC)) hρ_pos.le
    have hd_term_nn :
        0 ≤ (n : ℝ) * gaussianPDFReal 0 1 0 *
          Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) * supportGapDefect P / 6 := by
      positivity [gaussianPDFReal_nonneg 0 1 0]
    have hl_term_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by positivity
    have hmid_le_r :
        (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
          (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ r := by
      linarith only [hcons, hR_le, he_term_nn, hd_term_nn, hl_term_nn]
    have h25_le :
        (2 / 5 : ℝ) * (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ r := by
      have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
        nlinarith only [hCE_gt, hρ_ge1]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hce_rho hn_real.le) h1m_exp
      have hid : (n : ℝ) * (esseenConstant * thirdAbsoluteMoment P) *
          (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) =
        (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
          (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) := by ring
      rw [hid] at hm
      linarith only [hm, hmid_le_r]
    have hr_nn : 0 ≤ r :=
      (mul_nonneg (by positivity) h1m_exp).trans h25_le
    have h1m_le_n : 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) ≤ 5 * r / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      linarith only [h25_le]
    have h5r_mono : 5 * r / (2 * (n : ℝ)) ≤ 5 * r / (2 * N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hNn])
    linarith only [h1m_le_n, h5r_mono]
  have h1m5r_nn : 0 ≤ 1 - 5 * r / (2 * N) := by
    have hdiv : 5 * r / (2 * N) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
      linarith only [hrN]
    linarith only [hdiv]
  have h1m5r_pos : 0 < 1 - 5 * r / (2 * N) := by
    rcases eq_or_lt_of_le h1m5r_nn with h0 | hgt
    · unfold extraPhaseCurvature at hq_pos
      rw [← h0, mul_zero, zero_mul] at hq_pos
      exact False.elim ((lt_irrefl 0) hq_pos)
    · exact hgt
  have hbrace_pos : 0 < (4095 / 10000 : ℝ) * thirdAbsoluteMoment P - d / 15 := by
    unfold extraPhaseCurvature at hq_pos
    have hfac : 0 < (1 / 2 : ℝ) * (1 - 5 * r / (2 * N)) := by positivity
    exact (mul_pos_iff_of_pos_left hfac).mp hq_pos
  have hCE_rho_ge :
      (4095 / 10000 : ℝ) * thirdAbsoluteMoment P - d / 15 ≤
        esseenConstant * thirdAbsoluteMoment P - gaussianPDFReal 0 1 0 * supportGapDefect P / 6 := by
    have h1 : (4095 / 10000 : ℝ) * thirdAbsoluteMoment P ≤ esseenConstant * thirdAbsoluteMoment P :=
      mul_le_mul_of_nonneg_right (by linarith [certConstCE_lower]) hρ_pos.le
    have h2 : gaussianPDFReal 0 1 0 * supportGapDefect P / 6 ≤ d / 15 := by
      have hk := certConstKappa_upper
      have hd1 : (gaussianPDFReal 0 1 0 / 6) * supportGapDefect P ≤ (1 / 15 : ℝ) * supportGapDefect P :=
        mul_le_mul_of_nonneg_right hk.le hD_nn
      have hd2 : (1 / 15 : ℝ) * supportGapDefect P ≤ (1 / 15 : ℝ) * d :=
        mul_le_mul_of_nonneg_left hD_le_d (by norm_num)
      linarith only [hd1, hd2]
    linarith only [h1, h2]
  have hcurv_lower :
      extraPhaseCurvature r N d (thirdAbsoluteMoment P) * H ^ 2 ≤
        (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) *
          (esseenConstant * thirdAbsoluteMoment P -
            gaussianPDFReal 0 1 0 * supportGapDefect P / 6) := by
    have hw_exp := mul_exp_neg_le_one_sub_exp_neg (H ^ 2 / (2 * (n : ℝ)))
    have hprod_exp :
        (H ^ 2 / (2 * (n : ℝ))) * (1 - 5 * r / (2 * N)) ≤
          1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) :=
      (mul_le_mul_of_nonneg_left hexp_floor hw_nn).trans hw_exp
    have hn_prod :
        (1 / 2 : ℝ) * (1 - 5 * r / (2 * N)) * H ^ 2 ≤
          (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) := by
      have hid : (n : ℝ) * ((H ^ 2 / (2 * (n : ℝ))) * (1 - 5 * r / (2 * N))) =
          (1 / 2 : ℝ) * (1 - 5 * r / (2 * N)) * H ^ 2 := by
        field_simp [hn_real.ne']
      have hm := mul_le_mul_of_nonneg_left hprod_exp hn_real.le
      rwa [hid] at hm
    calc extraPhaseCurvature r N d (thirdAbsoluteMoment P) * H ^ 2
        = ((1 / 2 : ℝ) * (1 - 5 * r / (2 * N)) * H ^ 2) *
            ((4095 / 10000 : ℝ) * thirdAbsoluteMoment P - d / 15) := by
            unfold extraPhaseCurvature; ring
      _ ≤ ((n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))))) *
            (esseenConstant * thirdAbsoluteMoment P -
              gaussianPDFReal 0 1 0 * supportGapDefect P / 6) :=
            mul_le_mul hn_prod hCE_rho_ge hbrace_pos.le (mul_nonneg hn_real.le h1m_exp)
  have hkap_le :
      (997 / 15000 : ℝ) * (n : ℝ) * supportGapDefect P ≤
        (n : ℝ) * gaussianPDFReal 0 1 0 * supportGapDefect P / 6 := by
    have hk := certConstKappa_lower.le
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk hn_real.le) hD_nn
    linarith only [hm]
  have hregroup :
      conservationRemainder P n H (optimalConstant n) =
        (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
          (n : ℝ) * gaussianPDFReal 0 1 0 * supportGapDefect P / 6 +
          (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) *
            (esseenConstant * thirdAbsoluteMoment P -
              gaussianPDFReal 0 1 0 * supportGapDefect P / 6) +
          (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by
    rw [hcons]; ring
  linarith only [hregroup, hcurv_lower, hkap_le]

/-- **Direct defect-floor cell upper bound and exclusion (`Subsection j:local:sign`,
`main.tex` lines 3375–3378):**
on a cell where `0 ≤ d_l ≤ supportGapDefect P`, `0 < ρ_l ≤ thirdAbsoluteMoment P`,
`conservationRemainder P n H (optimalConstant n) ≤ r ≤ (2/5) N`, and `0 < N ≤ n`:
1. if the brace `r / N - (3988 / 10000) * (1 - 5 * r / (2 * N)) * d_l / 6 < 0`, no attaining
   maximizer with `esseenConstant ≤ optimalConstant n` can lie in the cell;
2. whenever `esseenConstant ≤ optimalConstant n`, the brace is nonnegative and
   `optimalConstant n < 40974 / 100000 + (r / N - (3988 / 10000) * (1 - 5 * r / (2 * N)) * d_l / 6) / ρ_l`. -/
theorem optimalConstant_lt_and_defect_cell_exclusion_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n)
    (hC : esseenConstant ≤ optimalConstant n)
    {r N d_l ρ_l : ℝ}
    (hN : 0 < N) (hNn : N ≤ (n : ℝ))
    (hR_le : conservationRemainder P n H (optimalConstant n) ≤ r)
    (hrN : r ≤ (2 / 5 : ℝ) * N)
    (hdl_nn : 0 ≤ d_l) (hD_ge : d_l ≤ supportGapDefect P)
    (hρl_pos : 0 < ρ_l) (hρ_ge : ρ_l ≤ thirdAbsoluteMoment P) :
    0 ≤ r / N - (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) * d_l / 6 ∧
      optimalConstant n <
        (40974 / 100000 : ℝ) +
          (r / N - (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) * d_l / 6) / ρ_l := by
  have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcons := conservation_positive_identity_of_attains hP n hn H hmax
  have hD_nn : 0 ≤ supportGapDefect P := hP.supportGapDefect_nonneg
  have hL_nn : 0 ≤ contactGapL P n H := hP.contactGapL_nonneg n H
  have hρ_ge1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have hw_nn : 0 ≤ H ^ 2 / (2 * (n : ℝ)) := by positivity
  have h1m_exp : 0 ≤ 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hw_nn))
  have hr_nn : 0 ≤ r :=
    (conservationRemainder_nonneg_of_attains hP n hn H hmax hC).trans hR_le
  have hCE_gt : (2 / 5 : ℝ) < esseenConstant := by linarith [certConstCE_lower]
  have hexp_floor : 1 - 5 * r / (2 * N) ≤ Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) := by
    have he_nn : 0 ≤ (n : ℝ) * (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P :=
      mul_nonneg (mul_nonneg hn_real.le (sub_nonneg.mpr hC)) (by linarith only [hρ_ge1])
    have hd_nn : 0 ≤ (n : ℝ) * gaussianPDFReal 0 1 0 *
        Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) * supportGapDefect P / 6 := by
      positivity [gaussianPDFReal_nonneg 0 1 0]
    have hl_nn : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by positivity
    have hmid_le_r :
        (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
          (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ r := by
      linarith only [hcons, hR_le, he_nn, hd_nn, hl_nn]
    have h25_le :
        (2 / 5 : ℝ) * (n : ℝ) * (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) ≤ r := by
      have hce_rho : (2 / 5 : ℝ) ≤ esseenConstant * thirdAbsoluteMoment P := by
        nlinarith only [hCE_gt, hρ_ge1]
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hce_rho hn_real.le) h1m_exp
      have hid : (n : ℝ) * (esseenConstant * thirdAbsoluteMoment P) *
          (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) =
        (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
          (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) := by ring
      rw [hid] at hm
      linarith only [hm, hmid_le_r]
    have h1m_le_n : 1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) ≤ 5 * r / (2 * (n : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (n : ℝ))]
      linarith only [h25_le]
    have h5r_mono : 5 * r / (2 * (n : ℝ)) ≤ 5 * r / (2 * N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith only [hNn])
    linarith only [h1m_le_n, h5r_mono]
  have h1m5r_nn : 0 ≤ 1 - 5 * r / (2 * N) := by
    have hdiv : 5 * r / (2 * N) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < 2 * N)]
      linarith only [hrN]
    linarith only [hdiv]
  have hphi_3988 : (3988 / 10000 : ℝ) < gaussianPDFReal 0 1 0 := by
    have heq : (3988 / 10000 : ℝ) = 997 / 2500 := by norm_num
    rw [heq]
    exact phi0_gt_997_div_2500
  have hd_lower :
      (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) * d_l / 6 ≤
        gaussianPDFReal 0 1 0 * Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) *
          supportGapDefect P / 6 := by
    have h1 : (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) ≤
        gaussianPDFReal 0 1 0 * Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) :=
      mul_le_mul hphi_3988.le hexp_floor h1m5r_nn (gaussianPDFReal_nonneg 0 1 0)
    have h2 : (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) * d_l ≤
        gaussianPDFReal 0 1 0 * Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) * supportGapDefect P :=
      mul_le_mul h1 hD_ge hdl_nn (mul_nonneg (gaussianPDFReal_nonneg 0 1 0) (Real.exp_pos _).le)
    linarith only [h2]
  have hsum_le_r :
      (n : ℝ) * ((optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
          gaussianPDFReal 0 1 0 * Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) *
            supportGapDefect P / 6) ≤ r := by
    have ht2 : 0 ≤ (n : ℝ) * esseenConstant * thirdAbsoluteMoment P *
        (1 - Real.exp (-(H ^ 2 / (2 * (n : ℝ))))) := by
      positivity [esseenConstant_pos]
    have ht4 : 0 ≤ (n : ℝ) * Real.sqrt (n : ℝ) * contactGapL P n H := by positivity
    linarith only [hcons, hR_le, ht2, ht4]
  have hdiv_n :
      (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P +
          gaussianPDFReal 0 1 0 * Real.exp (-(H ^ 2 / (2 * (n : ℝ)))) *
            supportGapDefect P / 6 ≤ r / (n : ℝ) := by
    rw [le_div_iff₀ hn_real]
    linarith only [hsum_le_r]
  have hrn_le_rN : r / (n : ℝ) ≤ r / N :=
    div_le_div_of_nonneg_left hr_nn hN hNn
  have he_rho_le :
      (optimalConstant n - esseenConstant) * thirdAbsoluteMoment P ≤
        r / N - (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) * d_l / 6 := by
    linarith only [hdiv_n, hrn_le_rN, hd_lower]
  have he_rhol_le :
      (optimalConstant n - esseenConstant) * ρ_l ≤
        r / N - (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) * d_l / 6 :=
    (mul_le_mul_of_nonneg_left hρ_ge (sub_nonneg.mpr hC)).trans he_rho_le
  have hbrace_nn : 0 ≤ r / N - (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) * d_l / 6 :=
    (mul_nonneg (sub_nonneg.mpr hC) hρl_pos.le).trans he_rhol_le
  have he_le_div :
      optimalConstant n - esseenConstant ≤
        (r / N - (3988 / 10000 : ℝ) * (1 - 5 * r / (2 * N)) * d_l / 6) / ρ_l :=
    (le_div_iff₀ hρl_pos).mpr he_rhol_le
  exact ⟨hbrace_nn, by linarith [certConstCE_upper, he_le_div]⟩

/-! ## 5. Unavoidable binary defect, residual defect, geometry, exports, and moments (`j:local:sign`) -/

/-- Squared distance `dist(x, [l, u])^2 = (max 0 (max (l - x) (x - u)))^2` from `x` to `[l, u]`. -/
def sqIntervalDist (x l u : ℝ) : ℝ :=
  (max 0 (max (l - x) (x - u))) ^ 2

/-- For every `p ∈ [l, u]`, `sqIntervalDist x l u ≤ (p - x)^2`. -/
theorem sqIntervalDist_le_sq_sub {x l u p : ℝ} (hp : p ∈ Icc l u) :
    sqIntervalDist x l u ≤ (p - x) ^ 2 := by
  unfold sqIntervalDist
  have hm_nn : 0 ≤ max 0 (max (l - x) (x - u)) := le_max_left _ _
  have hm_le_abs : max 0 (max (l - x) (x - u)) ≤ |p - x| := by
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · have h1 : l - x ≤ p - x := by linarith only [hp.1]
      exact h1.trans (le_abs_self _)
    · have h2 : x - u ≤ -(p - x) := by linarith only [hp.2]
      exact h2.trans (neg_le_abs _)
  have hsq := pow_le_pow_left₀ hm_nn hm_le_abs 2
  rwa [sq_abs] at hsq

/-- Exact cell binary defect lower bound
`b_I = (6 + 2 √10) * (1 - Θ)^(3/2) / √s_+ * dist(p_*, I)^2` (`main.tex` line 3425). -/
def exactBinaryCellDefect (Θ s_pos l u : ℝ) : ℝ :=
  (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / Real.sqrt s_pos *
    sqIntervalDist pstar l u

/-- Certified rational binary defect lower bound
`b_I = (616 / 25) * (1 - Θ)^2 * dist(p_*, I)^2` (`main.tex` line 3429, via `C44`). -/
def rationalBinaryCellDefect (Θ l u : ℝ) : ℝ :=
  (616 / 25 : ℝ) * (1 - Θ) ^ 2 * sqIntervalDist pstar l u

/-- Bernoulli-coordinate total inward displacement
`d_Y = (Δ_A + Δ_B) / (ā_- + ā_+) = a₀ + a₁` (`main.tex` line 3450). -/
def bernoulliInwardSum (P : ProbabilityMeasure ℝ) (A_neg A_pos : ℝ) : ℝ :=
  (negCentralInward P A_neg + posCentralInward P A_pos) /
    (negSignMeanMag P + posSignMeanMag P)

/-- Identity `bernoulliInwardSum P A_neg A_pos = negNormInward P A_neg + posNormInward P A_pos`. -/
theorem bernoulliInwardSum_eq_normInward {P : ProbabilityMeasure ℝ}
    (_hP : StandardizedLaw P) (A_neg A_pos : ℝ) :
    bernoulliInwardSum P A_neg A_pos =
      negNormInward P A_neg + posNormInward P A_pos := by
  unfold bernoulliInwardSum negNormInward posNormInward negSignMeanMag posSignMeanMag
  have hsum : Mixture.signGap P * (P (Set.Ioi 0) : ℝ) +
      Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ)) = Mixture.signGap P := by ring
  rw [hsum, add_div]

/-- Identity `Mixture.signNoiseBudget P = p * (1 - p) * totalCondVariance P / (1 - totalCondVariance P)`,
identifying `λ = n E[U^2]` with `n p q θ / (1 - θ)` (`main.tex` line 3451). -/
theorem StandardizedLaw.signNoiseBudget_eq_pq_mul_condVariance_div
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P) :
    Mixture.signNoiseBudget P =
      (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * totalCondVariance P /
        (1 - totalCondVariance P) := by
  have hℓ_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
  have h1mθ_eq := hP.one_sub_totalCondVariance_eq
  have h1mθ_pos : 0 < 1 - totalCondVariance P := sub_pos.mpr hP.totalCondVariance_lt_one
  rw [eq_div_iff h1mθ_pos.ne', h1mθ_eq, hP.totalCondVariance_eq_signGap_sq_mul_budget]
  ring

/-- Both `exactBinaryCellDefect` and `rationalBinaryCellDefect` (`C44`) lower-bound the binary
defect term `(1 - θ)^(3/2) D_B(p)` across any cell `p ∈ [l, u]`, `θ ≤ Θ ≤ 1`, `p(1 - p) ≤ s_+`. -/
theorem binaryCellDefect_le_bernoulli_part {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {l u Θ s_pos : ℝ}
    (hp_mem : (P (Set.Ioi 0) : ℝ) ∈ Icc l u)
    (hθ_le : totalCondVariance P ≤ Θ) (hΘ_le_one : Θ ≤ 1)
    (hs_pos : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ s_pos) :
    rationalBinaryCellDefect Θ l u ≤
        (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
          bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) ∧
      exactBinaryCellDefect Θ s_pos l u ≤
        (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
          bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) := by
  have hp_ioo : (P (Set.Ioi 0) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    rw [probMeasure_coe_eq_measureReal]
    exact hP.real_positive_weight_mem_Ioo
  have hv_pos : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) :=
    mul_one_sub_pos_of_mem_Ioo hp_ioo
  have hs_pos_gt : 0 < s_pos := hv_pos.trans_le hs_pos
  have hsq_pq_pos : 0 < Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) :=
    Real.sqrt_pos.mpr hv_pos
  have h1Θ_nn : 0 ≤ 1 - Θ := sub_nonneg.mpr hΘ_le_one
  have h1θ_ge : 1 - Θ ≤ 1 - totalCondVariance P := by linarith only [hθ_le]
  have hθ_nn : 0 ≤ totalCondVariance P := totalCondVariance_nonneg P
  have h1Θ_le_one : 1 - Θ ≤ 1 := by linarith only [hθ_nn, hθ_le]
  have hdist_le : sqIntervalDist pstar l u ≤ ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 :=
    sqIntervalDist_le_sq_sub hp_mem
  have hdist_nn : 0 ≤ sqIntervalDist pstar l u := sq_nonneg _
  have hw_mono :
      (1 - Θ) * Real.sqrt (1 - Θ) ≤
        (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) :=
    mul_le_mul h1θ_ge (Real.sqrt_le_sqrt h1θ_ge) (Real.sqrt_nonneg _) (h1Θ_nn.trans h1θ_ge)
  have hexact :
      exactBinaryCellDefect Θ s_pos l u ≤
        (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
          bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) := by
    unfold exactBinaryCellDefect bernoulliDefectProfile
    have hdiv_mono :
        (6 + 2 * Real.sqrt 10) / Real.sqrt s_pos ≤
          (6 + 2 * Real.sqrt 10) /
            Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) hsq_pq_pos (Real.sqrt_le_sqrt hs_pos)
    have hfac1 :
        (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / Real.sqrt s_pos ≤
          (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
            ((6 + 2 * Real.sqrt 10) /
              Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)))) := by
      have hid : (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / Real.sqrt s_pos =
          ((1 - Θ) * Real.sqrt (1 - Θ)) * ((6 + 2 * Real.sqrt 10) / Real.sqrt s_pos) := by ring
      rw [hid]
      exact mul_le_mul hw_mono hdiv_mono (by positivity)
        (mul_nonneg (h1Θ_nn.trans h1θ_ge) (Real.sqrt_nonneg _))
    calc (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / Real.sqrt s_pos *
            sqIntervalDist pstar l u
        ≤ ((1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
            ((6 + 2 * Real.sqrt 10) /
              Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))))) *
            ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 :=
          mul_le_mul hfac1 hdist_le hdist_nn
            (mul_nonneg (mul_nonneg (h1Θ_nn.trans h1θ_ge) (Real.sqrt_nonneg _)) (by positivity))
      _ = _ := by ring
  have hrat_le_quarter :
      rationalBinaryCellDefect Θ l u ≤ exactBinaryCellDefect Θ (1 / 4) l u := by
    unfold rationalBinaryCellDefect exactBinaryCellDefect
    have hsq_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq_quarter]
    have hsq_le_rpow : (1 - Θ) ^ 2 ≤ (1 - Θ) * Real.sqrt (1 - Θ) := by
      have hsq_ge : 1 - Θ ≤ Real.sqrt (1 - Θ) := by
        have h1 : (1 - Θ) ^ 2 ≤ 1 - Θ := by nlinarith only [h1Θ_nn, h1Θ_le_one]
        calc 1 - Θ = Real.sqrt ((1 - Θ) ^ 2) := (Real.sqrt_sq h1Θ_nn).symm
          _ ≤ Real.sqrt (1 - Θ) := Real.sqrt_le_sqrt h1
      calc (1 - Θ) ^ 2 = (1 - Θ) * (1 - Θ) := sq (1 - Θ)
        _ ≤ (1 - Θ) * Real.sqrt (1 - Θ) := mul_le_mul_of_nonneg_left hsq_ge h1Θ_nn
    have hc44 := certConstBinaryDefect_lower.le
    have hcoef :
        (616 / 25 : ℝ) * (1 - Θ) ^ 2 ≤
          (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / (1 / 2 : ℝ) := by
      have hid : (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / (1 / 2 : ℝ) =
          (2 * (6 + 2 * Real.sqrt 10)) * ((1 - Θ) * Real.sqrt (1 - Θ)) := by ring
      rw [hid]
      exact mul_le_mul hc44 hsq_le_rpow (sq_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right hcoef hdist_nn
  have hexact_quarter :
      exactBinaryCellDefect Θ (1 / 4) l u ≤
        (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
          bernoulliDefectProfile (P (Set.Ioi 0) : ℝ) := by
    have hv_quarter : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ 1 / 4 := by
      nlinarith [sq_nonneg ((P (Set.Ioi 0) : ℝ) - 1 / 2)]
    unfold exactBinaryCellDefect bernoulliDefectProfile
    have hdiv_mono :
        (6 + 2 * Real.sqrt 10) / Real.sqrt (1 / 4 : ℝ) ≤
          (6 + 2 * Real.sqrt 10) /
            Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) hsq_pq_pos (Real.sqrt_le_sqrt hv_quarter)
    have hfac1 :
        (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / Real.sqrt (1 / 4 : ℝ) ≤
          (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
            ((6 + 2 * Real.sqrt 10) /
              Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)))) := by
      have hid : (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / Real.sqrt (1 / 4 : ℝ) =
          ((1 - Θ) * Real.sqrt (1 - Θ)) * ((6 + 2 * Real.sqrt 10) / Real.sqrt (1 / 4 : ℝ)) := by ring
      rw [hid]
      exact mul_le_mul hw_mono hdiv_mono (by positivity)
        (mul_nonneg (h1Θ_nn.trans h1θ_ge) (Real.sqrt_nonneg _))
    calc (6 + 2 * Real.sqrt 10) * (1 - Θ) * Real.sqrt (1 - Θ) / Real.sqrt (1 / 4 : ℝ) *
            sqIntervalDist pstar l u
        ≤ ((1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
            ((6 + 2 * Real.sqrt 10) /
              Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))))) *
            ((P (Set.Ioi 0) : ℝ) - pstar) ^ 2 :=
          mul_le_mul hfac1 hdist_le hdist_nn
            (mul_nonneg (mul_nonneg (h1Θ_nn.trans h1θ_ge) (Real.sqrt_nonneg _)) (by positivity))
      _ = _ := by ring
  exact ⟨hrat_le_quarter.trans hexact_quarter, hexact⟩

/-- **Residual defect inequality (`eq. j:local:re:residual`, `main.tex` lines 3434–3437):**
given a canonical central support gap `g` with `0 < A_l ≤ -g.left`, `0 < B_l ≤ g.right`, and
any binary-defect lower bound `b_I` on `(1 - θ)^(3/2) D_B(p)`:
1. at the actual defect `D = supportGapDefect P`,
   `6 m (A_l + B_l) (Δ_A + Δ_B) + 3(√10 + 1) B_l θ_+ + 3(√10 + 3) A_l θ_- ≤ D - b_I`;
2. under `supportGapDefect P ≤ d`, the same LHS is at most `r_I = d - b_I` (hence `0 ≤ d - b_I`,
   excluding the cell whenever `d - b_I < 0`). -/
theorem StandardizedLaw.residual_defect_budget_of_central_gap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P)
    {A_l B_l b_I d : ℝ}
    (hAl_pos : 0 < A_l) (hBl_pos : 0 < B_l)
    (hAl_le : A_l ≤ -g.left) (hBl_le : B_l ≤ g.right)
    (hb_I : b_I ≤ (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
      bernoulliDefectProfile (P (Set.Ioi 0) : ℝ))
    (hD_le : supportGapDefect P ≤ d) :
    6 * halfAbsMean P * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) +
        3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P ≤
      supportGapDefect P - b_I ∧
    6 * halfAbsMean P * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) +
        3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P ≤
      d - b_I ∧
    0 ≤ d - b_I := by
  have hu : g.left < 0 := by linarith only [hAl_pos, hAl_le]
  have hv : 0 < g.right := hBl_pos.trans_le hBl_le
  obtain ⟨hΔ_n, hΔ_p, _, _, _, _, _, _, hsim⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hu hv
  have hm_nn : 0 ≤ halfAbsMean P := hP.halfAbsMean_pos.le
  have hprod_Δ : 0 ≤ negCentralInward P (-g.left) * posCentralInward P g.right :=
    mul_nonneg hΔ_n hΔ_p
  have hsum_AB : A_l + B_l ≤ -g.left + g.right := add_le_add hAl_le hBl_le
  have hmid_mono :
      6 * halfAbsMean P * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) ≤
        6 * halfAbsMean P *
          ((-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
            negCentralInward P (-g.left) * posCentralInward P g.right) := by
    have h1 : (A_l + B_l) * (negCentralInward P (-g.left) + posCentralInward P g.right) ≤
        (-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) :=
      mul_le_mul_of_nonneg_right hsum_AB (add_nonneg hΔ_n hΔ_p)
    have h2 : (A_l + B_l) * (negCentralInward P (-g.left) + posCentralInward P g.right) ≤
        (-g.left + g.right) * (negCentralInward P (-g.left) + posCentralInward P g.right) +
          negCentralInward P (-g.left) * posCentralInward P g.right := by
      linarith only [h1, hprod_Δ]
    have hm := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 6 * halfAbsMean P by positivity)
    linarith only [hm]
  have hk_pos_mono :
      3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P ≤
        3 * (Real.sqrt 10 + 1) * g.right * posCondVariance P :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hBl_le (by positivity)) (posCondVariance_nonneg P)
  have hk_neg_mono :
      3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P ≤
        3 * (Real.sqrt 10 + 3) * (-g.left) * negCondVariance P :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hAl_le (by positivity)) (negCondVariance_nonneg P)
  have hres_D :
      6 * halfAbsMean P * (A_l + B_l) *
            (negCentralInward P (-g.left) + posCentralInward P g.right) +
          3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P +
          3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P ≤
        supportGapDefect P - b_I := by
    linarith only [hsim, hb_I, hmid_mono, hk_pos_mono, hk_neg_mono]
  have hres_d :
      6 * halfAbsMean P * (A_l + B_l) *
            (negCentralInward P (-g.left) + posCentralInward P g.right) +
          3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P +
          3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P ≤
        d - b_I := by
    linarith only [hres_D, hD_le]
  have hlhs_nn :
      0 ≤ 6 * halfAbsMean P * (A_l + B_l) *
            (negCentralInward P (-g.left) + posCentralInward P g.right) +
          3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P +
          3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P := by
    have ht1 : 0 ≤ 6 * halfAbsMean P * (A_l + B_l) *
        (negCentralInward P (-g.left) + posCentralInward P g.right) := by
      positivity [add_nonneg hΔ_n hΔ_p]
    have ht2 : 0 ≤ 3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P :=
      mul_nonneg (by positivity) (posCondVariance_nonneg P)
    have ht3 : 0 ≤ 3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P :=
      mul_nonneg (by positivity) (negCondVariance_nonneg P)
    linarith only [ht1, ht2, ht3]
  exact ⟨hres_D, hres_d, hlhs_nn.trans hres_d⟩

/-- **Geometry improvement (`eq. j:local:re:geometry`, `main.tex` lines 3440–3446):**
from the residual defect inequality on `I = [l, u] ⊂ (0, 1)` with `s_- ≤ p(1 - p)` (`0 < s_-`),
`θ ≤ Θ < 1`, `m_l = √((1 - Θ) s_-)`, and `K = min(3(√10 + 1) B_l, 3(√10 + 3) A_l)`:
1. `totalCondVariance P ≤ min Θ (r_I / K)`;
2. `max A_l (√((1 - Θ) l / (1 - l)) - r_I / (6 m_l (A_l + B_l))) ≤ -g.left`;
3. `max B_l (√((1 - Θ) (1 - u) / u) - r_I / (6 m_l (A_l + B_l))) ≤ g.right`. -/
theorem StandardizedLaw.geometry_updates_of_residual_defect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P)
    {l u s_neg Θ A_l B_l r_I : ℝ}
    (hl_pos : 0 < l) (hu_lt : u < 1)
    (hp_mem : (P (Set.Ioi 0) : ℝ) ∈ Icc l u)
    (hs_pos : 0 < s_neg)
    (hs_le : s_neg ≤ (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)))
    (hΘ_lt : Θ < 1) (hθ_le : totalCondVariance P ≤ Θ)
    (hAl_pos : 0 < A_l) (hBl_pos : 0 < B_l)
    (hAl_le : A_l ≤ -g.left) (hBl_le : B_l ≤ g.right)
    (hres :
      6 * halfAbsMean P * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) +
        3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P ≤ r_I) :
    let K := min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l)
    let m_l := Real.sqrt ((1 - Θ) * s_neg)
    totalCondVariance P ≤ min Θ (r_I / K) ∧
      max A_l (Real.sqrt ((1 - Θ) * l / (1 - l)) - r_I / (6 * m_l * (A_l + B_l))) ≤ -g.left ∧
      max B_l (Real.sqrt ((1 - Θ) * (1 - u) / u) - r_I / (6 * m_l * (A_l + B_l))) ≤ g.right := by
  dsimp only
  have hu : g.left < 0 := by linarith only [hAl_pos, hAl_le]
  have hv : 0 < g.right := hBl_pos.trans_le hBl_le
  obtain ⟨hΔ_n, hΔ_p, _, _, _, _, _, _, _⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hu hv
  have h1Θ_pos : 0 < 1 - Θ := sub_pos.mpr hΘ_lt
  have h1θ_ge : 1 - Θ ≤ 1 - totalCondVariance P := by linarith only [hθ_le]
  have hK_pos : 0 < min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) :=
    lt_min (by positivity) (by positivity)
  have hml_pos : 0 < Real.sqrt ((1 - Θ) * s_neg) :=
    Real.sqrt_pos.mpr (mul_pos h1Θ_pos hs_pos)
  -- 1. `θ ≤ min Θ (r_I / K)`.
  have hθ_K :
      min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) *
          totalCondVariance P ≤ r_I := by
    have hk1 : min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) * posCondVariance P ≤
        3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (posCondVariance_nonneg P)
    have hk2 : min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) * negCondVariance P ≤
        3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (negCondVariance_nonneg P)
    have hmid_nn : 0 ≤ 6 * halfAbsMean P * (A_l + B_l) *
        (negCentralInward P (-g.left) + posCentralInward P g.right) := by
      positivity [hP.halfAbsMean_pos, add_nonneg hΔ_n hΔ_p]
    have hθ_sum := hP.posCondVariance_add_negCondVariance
    rw [← hθ_sum, mul_add]
    linarith only [hres, hk1, hk2, hmid_nn]
  have hθ_upd :
      totalCondVariance P ≤
        min Θ (r_I / min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l)) :=
    le_min hθ_le ((le_div_iff₀ hK_pos).mpr (by rwa [mul_comm]))
  -- 2. `m ≥ m_l > 0` from `m^2 = (1 - θ) p (1 - p)`.
  have hm_eq : halfAbsMean P =
      (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P := by
    have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P =
        Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ)) := by
      have hc := Mixture.signCenter_eq_neg_gap_mul_prob hP
      linarith only [hc]
    have h1 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x)
    have hcomp : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
        Mixture.signCenter P + Mixture.signGap P := by
      unfold Mixture.signGap; ring
    rw [hcomp, hc_pos_mean] at h1
    unfold halfAbsMean
    linarith only [h1]
  have hm_sq :
      (halfAbsMean P) ^ 2 =
        (1 - totalCondVariance P) * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by
    rw [hm_eq, hP.one_sub_totalCondVariance_eq]
    ring
  have hm_ge : Real.sqrt ((1 - Θ) * s_neg) ≤ halfAbsMean P := by
    rw [← Real.sqrt_sq hP.halfAbsMean_pos.le, hm_sq]
    exact Real.sqrt_le_sqrt (mul_le_mul h1θ_ge hs_le hs_pos.le (h1Θ_pos.le.trans h1θ_ge))
  -- 3. Conditional-mean magnitude lower bounds `ā_- ≥ √((1 - Θ) l / (1 - l))` and `ā_+ ≥ √((1 - Θ) (1 - u) / u)`.
  have hp_pos : 0 < (P (Set.Ioi 0) : ℝ) := hl_pos.trans_le hp_mem.1
  have h1p_pos : 0 < 1 - (P (Set.Ioi 0) : ℝ) := by linarith only [hp_mem.2, hu_lt]
  have h1l_pos : 0 < 1 - l := by linarith only [hp_mem.1, hp_mem.2, hu_lt]
  have hu_pos : 0 < u := hp_pos.trans_le hp_mem.2
  have hAbar_neg_ge : Real.sqrt ((1 - Θ) * l / (1 - l)) ≤ negSignMeanMag P := by
    have hnn : 0 ≤ negSignMeanMag P := by
      unfold negSignMeanMag; exact mul_nonneg (Mixture.signGap_pos hP).le hp_pos.le
    have hsq_eq : (negSignMeanMag P) ^ 2 =
        (1 - totalCondVariance P) * (P (Set.Ioi 0) : ℝ) / (1 - (P (Set.Ioi 0) : ℝ)) := by
      unfold negSignMeanMag
      rw [hP.one_sub_totalCondVariance_eq]
      field_simp [h1p_pos.ne']
    rw [← Real.sqrt_sq hnn, hsq_eq]
    apply Real.sqrt_le_sqrt
    have hfrac : l / (1 - l) ≤ (P (Set.Ioi 0) : ℝ) / (1 - (P (Set.Ioi 0) : ℝ)) := by
      rw [div_le_div_iff₀ h1l_pos h1p_pos]
      nlinarith only [hp_mem.1]
    have hm := mul_le_mul h1θ_ge hfrac (by positivity) (h1Θ_pos.le.trans h1θ_ge)
    simpa only [mul_div_assoc] using hm
  have hAbar_pos_ge : Real.sqrt ((1 - Θ) * (1 - u) / u) ≤ posSignMeanMag P := by
    have hnn : 0 ≤ posSignMeanMag P := by
      unfold posSignMeanMag; exact mul_nonneg (Mixture.signGap_pos hP).le h1p_pos.le
    have hsq_eq : (posSignMeanMag P) ^ 2 =
        (1 - totalCondVariance P) * (1 - (P (Set.Ioi 0) : ℝ)) / (P (Set.Ioi 0) : ℝ) := by
      unfold posSignMeanMag
      rw [hP.one_sub_totalCondVariance_eq]
      field_simp [hp_pos.ne']
    rw [← Real.sqrt_sq hnn, hsq_eq]
    apply Real.sqrt_le_sqrt
    have hfrac : (1 - u) / u ≤ (1 - (P (Set.Ioi 0) : ℝ)) / (P (Set.Ioi 0) : ℝ) := by
      rw [div_le_div_iff₀ hu_pos hp_pos]
      nlinarith only [hp_mem.2]
    have hm := mul_le_mul h1θ_ge hfrac (by positivity) (h1Θ_pos.le.trans h1θ_ge)
    simpa only [mul_div_assoc] using hm
  -- 4. Upper-bound `Δ_A` and `Δ_B` by `r_I / (6 m_l (A_l + B_l))`.
  have hden_pos : 0 < 6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l) := by positivity
  have hsum_Δ_le :
      6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) ≤ r_I := by
    have hm1 : 6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) ≤
        6 * halfAbsMean P * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hm_ge]) (by positivity))
        (add_nonneg hΔ_n hΔ_p)
    have ht2 : 0 ≤ 3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P :=
      mul_nonneg (by positivity) (posCondVariance_nonneg P)
    have ht3 : 0 ≤ 3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P :=
      mul_nonneg (by positivity) (negCondVariance_nonneg P)
    linarith only [hres, hm1, ht2, ht3]
  have hΔ_n_le :
      negCentralInward P (-g.left) ≤
        r_I / (6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l)) := by
    rw [le_div_iff₀ hden_pos]
    have hle : 6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l) * negCentralInward P (-g.left) ≤
        6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) :=
      mul_le_mul_of_nonneg_left (by linarith only [hΔ_p]) hden_pos.le
    exact le_trans (by simpa only [mul_comm] using hle) hsum_Δ_le
  have hΔ_p_le :
      posCentralInward P g.right ≤
        r_I / (6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l)) := by
    rw [le_div_iff₀ hden_pos]
    have hle : 6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l) * posCentralInward P g.right ≤
        6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) :=
      mul_le_mul_of_nonneg_left (by linarith only [hΔ_n]) hden_pos.le
    exact le_trans (by simpa only [mul_comm] using hle) hsum_Δ_le
  have hA_upd :
      max A_l (Real.sqrt ((1 - Θ) * l / (1 - l)) -
          r_I / (6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l))) ≤ -g.left := by
    refine max_le hAl_le ?_
    unfold negCentralInward at hΔ_n_le
    linarith only [hAbar_neg_ge, hΔ_n_le]
  have hB_upd :
      max B_l (Real.sqrt ((1 - Θ) * (1 - u) / u) -
          r_I / (6 * Real.sqrt ((1 - Θ) * s_neg) * (A_l + B_l))) ≤ g.right := by
    refine max_le hBl_le ?_
    unfold posCentralInward at hΔ_p_le
    linarith only [hAbar_pos_ge, hΔ_p_le]
  exact ⟨hθ_upd, hA_upd, hB_upd⟩

/-- **All-index weighted exports (`eq. j:local:re:exports`, `main.tex` lines 3448–3463):**
under the weighted floor invariant `(n : ℝ) * supportGapDefect P ≤ N * d` (`0 < N ≤ n`) and a
nonnegative binary-defect floor `0 ≤ b_I ≤ (1 - θ)^(3/2) D_B(p)`, one has `r_I = d - b_I` with:
1. `(n : ℝ) * (supportGapDefect P - b_I) ≤ N * (d - b_I)`;
2. `(n : ℝ) * totalCondVariance P ≤ N * (d - b_I) / K`;
3. `(n : ℝ) * bernoulliInwardSum P (-g.left) g.right ≤ N * (d - b_I) / (6 * (1 - Θ) * (A_l + B_l))`;
4. `(n : ℝ) * Mixture.signNoiseBudget P ≤ N * s_pos * (d - b_I) / ((1 - Θ) * K)`. -/
theorem StandardizedLaw.weighted_exports_of_residual_defect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P)
    {n : ℕ} {N d b_I s_pos Θ A_l B_l : ℝ}
    (hN_pos : 0 < N) (hNn : N ≤ (n : ℝ))
    (hweighted : (n : ℝ) * supportGapDefect P ≤ N * d)
    (hb_I_nn : 0 ≤ b_I)
    (hb_I : b_I ≤ (1 - totalCondVariance P) * Real.sqrt (1 - totalCondVariance P) *
      bernoulliDefectProfile (P (Set.Ioi 0) : ℝ))
    (hs_pos : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ s_pos)
    (hΘ_lt : Θ < 1) (hθ_le : totalCondVariance P ≤ Θ)
    (hAl_pos : 0 < A_l) (hBl_pos : 0 < B_l)
    (hAl_le : A_l ≤ -g.left) (hBl_le : B_l ≤ g.right) :
    let K := min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l)
    let r_I := d - b_I
    (n : ℝ) * (supportGapDefect P - b_I) ≤ N * r_I ∧
      (n : ℝ) * totalCondVariance P ≤ N * r_I / K ∧
      (n : ℝ) * bernoulliInwardSum P (-g.left) g.right ≤
        N * r_I / (6 * (1 - Θ) * (A_l + B_l)) ∧
      (n : ℝ) * Mixture.signNoiseBudget P ≤
        N * s_pos * r_I / ((1 - Θ) * K) := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := hN_pos.trans_le hNn
  have hD_le_d : supportGapDefect P ≤ d := by
    have hND : N * supportGapDefect P ≤ (n : ℝ) * supportGapDefect P :=
      mul_le_mul_of_nonneg_right hNn hP.supportGapDefect_nonneg
    exact le_of_mul_le_mul_left (hND.trans hweighted) hN_pos
  obtain ⟨hres_D, _, hr_I_nn⟩ :=
    hP.residual_defect_budget_of_central_gap g hAl_pos hBl_pos hAl_le hBl_le hb_I hD_le_d
  -- 1. `n (D - b_I) ≤ N d - n b_I ≤ N (d - b_I)`.
  have hn_rem : (n : ℝ) * (supportGapDefect P - b_I) ≤ N * (d - b_I) := by
    have hnb : N * b_I ≤ (n : ℝ) * b_I := mul_le_mul_of_nonneg_right hNn hb_I_nn
    linarith only [hweighted, hnb]
  have hu : g.left < 0 := by linarith only [hAl_pos, hAl_le]
  have hv : 0 < g.right := hBl_pos.trans_le hBl_le
  obtain ⟨hΔ_n, hΔ_p, _, _, _, _, _, _, _⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hu hv
  have hK_pos : 0 < min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) :=
    lt_min (by positivity) (by positivity)
  have h1Θ_pos : 0 < 1 - Θ := sub_pos.mpr hΘ_lt
  have h1θ_ge : 1 - Θ ≤ 1 - totalCondVariance P := by linarith only [hθ_le]
  -- 2. `n θ ≤ N r_I / K`.
  have hnθ_le :
      (n : ℝ) * totalCondVariance P ≤
        N * (d - b_I) / min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) := by
    rw [le_div_iff₀ hK_pos]
    have hk1 : min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) * posCondVariance P ≤
        3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (posCondVariance_nonneg P)
    have hk2 : min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) * negCondVariance P ≤
        3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (negCondVariance_nonneg P)
    have hmid_nn : 0 ≤ 6 * halfAbsMean P * (A_l + B_l) *
        (negCentralInward P (-g.left) + posCentralInward P g.right) := by
      positivity [hP.halfAbsMean_pos, add_nonneg hΔ_n hΔ_p]
    have hKθ_le :
        min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) * totalCondVariance P ≤
          supportGapDefect P - b_I := by
      rw [← hP.posCondVariance_add_negCondVariance, mul_add]
      linarith only [hres_D, hk1, hk2, hmid_nn]
    have hm := mul_le_mul_of_nonneg_left hKθ_le hn_pos.le
    calc (n : ℝ) * totalCondVariance P *
          min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l)
        = (n : ℝ) *
          (min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l) *
            totalCondVariance P) := by ring
      _ ≤ (n : ℝ) * (supportGapDefect P - b_I) := hm
      _ ≤ N * (d - b_I) := hn_rem
  -- 3. `n d_Y ≤ N r_I / (6 (1 - Θ) (A_l + B_l))`.
  have hndY_le :
      (n : ℝ) * bernoulliInwardSum P (-g.left) g.right ≤
        N * (d - b_I) / (6 * (1 - Θ) * (A_l + B_l)) := by
    have hden_pos : 0 < 6 * (1 - Θ) * (A_l + B_l) := by positivity
    rw [le_div_iff₀ hden_pos]
    have hm_eq : halfAbsMean P =
        (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * Mixture.signGap P := by
      have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P =
          Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ)) := by
        have hc := Mixture.signCenter_eq_neg_gap_mul_prob hP
        linarith only [hc]
      have h1 := setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x)
      have hcomp : (∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) =
          Mixture.signCenter P + Mixture.signGap P := by
        unfold Mixture.signGap; ring
      rw [hcomp, hc_pos_mean] at h1
      unfold halfAbsMean
      linarith only [h1]
    have hℓ_pos : 0 < Mixture.signGap P := Mixture.signGap_pos hP
    have hm_dY :
        halfAbsMean P * (negCentralInward P (-g.left) + posCentralInward P g.right) =
          (1 - totalCondVariance P) * bernoulliInwardSum P (-g.left) g.right := by
      unfold bernoulliInwardSum negSignMeanMag posSignMeanMag
      have hsum_ℓ : Mixture.signGap P * (P (Set.Ioi 0) : ℝ) +
          Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ)) = Mixture.signGap P := by ring
      rw [hsum_ℓ, hm_eq, hP.one_sub_totalCondVariance_eq]
      field_simp [hℓ_pos.ne']
    have hdY_nn : 0 ≤ bernoulliInwardSum P (-g.left) g.right := by
      rw [bernoulliInwardSum_eq_normInward hP]
      exact add_nonneg (div_nonneg hΔ_n hℓ_pos.le) (div_nonneg hΔ_p hℓ_pos.le)
    have h1 :
        6 * (1 - Θ) * (A_l + B_l) * bernoulliInwardSum P (-g.left) g.right ≤
          6 * (1 - totalCondVariance P) * (A_l + B_l) * bernoulliInwardSum P (-g.left) g.right :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [h1θ_ge]) (by positivity)) hdY_nn
    have h2 :
        6 * (1 - totalCondVariance P) * (A_l + B_l) * bernoulliInwardSum P (-g.left) g.right =
          6 * halfAbsMean P * (A_l + B_l) *
            (negCentralInward P (-g.left) + posCentralInward P g.right) := by
      calc 6 * (1 - totalCondVariance P) * (A_l + B_l) * bernoulliInwardSum P (-g.left) g.right
          = 6 * (A_l + B_l) * ((1 - totalCondVariance P) * bernoulliInwardSum P (-g.left) g.right) := by ring
        _ = 6 * halfAbsMean P * (A_l + B_l) *
              (negCentralInward P (-g.left) + posCentralInward P g.right) := by
              rw [← hm_dY]; ring
    have ht2 : 0 ≤ 3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P :=
      mul_nonneg (by positivity) (posCondVariance_nonneg P)
    have ht3 : 0 ≤ 3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P :=
      mul_nonneg (by positivity) (negCondVariance_nonneg P)
    have hdY_rem :
        6 * (1 - Θ) * (A_l + B_l) * bernoulliInwardSum P (-g.left) g.right ≤
          supportGapDefect P - b_I := by
      linarith only [h1, h2, hres_D, ht2, ht3]
    have hm := mul_le_mul_of_nonneg_left hdY_rem hn_pos.le
    calc (n : ℝ) * bernoulliInwardSum P (-g.left) g.right * (6 * (1 - Θ) * (A_l + B_l))
        = (n : ℝ) * (6 * (1 - Θ) * (A_l + B_l) * bernoulliInwardSum P (-g.left) g.right) := by ring
      _ ≤ (n : ℝ) * (supportGapDefect P - b_I) := hm
      _ ≤ N * (d - b_I) := hn_rem
  -- 4. `λ = n * signNoiseBudget P ≤ N s_+ r_I / ((1 - Θ) K)`.
  have hlam_le :
      (n : ℝ) * Mixture.signNoiseBudget P ≤
        N * s_pos * (d - b_I) /
          ((1 - Θ) * min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l)) := by
    rw [hP.signNoiseBudget_eq_pq_mul_condVariance_div]
    have hp_ioo : (P (Set.Ioi 0) : ℝ) ∈ Ioo (0 : ℝ) 1 := by
      rw [probMeasure_coe_eq_measureReal]
      exact hP.real_positive_weight_mem_Ioo
    have hv_pos : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) :=
      mul_one_sub_pos_of_mem_Ioo hp_ioo
    have hs_pos_nn : 0 ≤ s_pos := hv_pos.le.trans hs_pos
    have h1θ_pos : 0 < 1 - totalCondVariance P := h1Θ_pos.trans_le h1θ_ge
    have hratio :
        ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) / (1 - totalCondVariance P) ≤
          s_pos / (1 - Θ) := by
      calc ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) / (1 - totalCondVariance P)
          ≤ s_pos / (1 - totalCondVariance P) :=
            div_le_div_of_nonneg_right hs_pos h1θ_pos.le
        _ ≤ s_pos / (1 - Θ) :=
            div_le_div_of_nonneg_left hs_pos_nn h1Θ_pos h1θ_ge
    have hnθ_nn : 0 ≤ (n : ℝ) * totalCondVariance P :=
      mul_nonneg hn_pos.le (totalCondVariance_nonneg P)
    calc (n : ℝ) *
          ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) * totalCondVariance P /
            (1 - totalCondVariance P))
        = (((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) / (1 - totalCondVariance P)) *
            ((n : ℝ) * totalCondVariance P) := by ring
      _ ≤ (s_pos / (1 - Θ)) *
            (N * (d - b_I) /
              min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l)) :=
          mul_le_mul hratio hnθ_le hnθ_nn (div_nonneg hs_pos_nn h1Θ_pos.le)
      _ = N * s_pos * (d - b_I) /
            ((1 - Θ) * min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l)) := by
          rw [div_mul_div_comm]
          congr 1
          ring
  exact ⟨hn_rem, hnθ_le, hndY_le, hlam_le⟩

/-! ### Remaining budget for higher moments (`eq. j:local:re:moments`) and outer resources (`eq. j:local:re:outerresource`) -/

/-- Chord slope `k_j = [1 - (1 - Θ)^{j/2}] / Θ` (with `k_j = j / 2` at `Θ = 0`,
`main.tex` line 3468). -/
def condPowerChordSlope (j : ℕ) (Θ : ℝ) : ℝ :=
  if Θ = 0 then (j : ℝ) / 2 else (1 - (1 - Θ) ^ ((j : ℝ) / 2)) / Θ

/-- Chord convexity inequality `(1 - θ)^{j/2} ≤ 1 - k_j θ` for all `j ≥ 2` and `0 ≤ θ ≤ Θ < 1`
(`main.tex` line 3471). -/
theorem one_sub_rpow_le_one_sub_chord_slope {j : ℕ} (hj : 2 ≤ j)
    {θ Θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_le : θ ≤ Θ) (hΘ_lt : Θ < 1) :
    (1 - θ) ^ ((j : ℝ) / 2) ≤ 1 - condPowerChordSlope j Θ * θ := by
  unfold condPowerChordSlope
  by_cases hΘ0 : Θ = 0
  · have hθ0 : θ = 0 := le_antisymm (hθ_le.trans_eq hΘ0) hθ_nn
    simp [hΘ0, hθ0]
  · simp only [hΘ0, ↓reduceIte]
    have hΘ_pos : 0 < Θ := lt_of_le_of_ne (hθ_nn.trans hθ_le) (Ne.symm hΘ0)
    have hp_ge1 : (1 : ℝ) ≤ (j : ℝ) / 2 := by
      have hj_real : (2 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
      linarith only [hj_real]
    have hconv := convexOn_rpow hp_ge1
    set α : ℝ := θ / Θ
    have hα_nn : 0 ≤ α := div_nonneg hθ_nn hΘ_pos.le
    have hα_le1 : α ≤ 1 := (div_le_one hΘ_pos).mpr hθ_le
    have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα_le1
    have hcomb_arg : 1 - θ = (1 - α) * (1 : ℝ) + α * (1 - Θ) := by
      dsimp [α]; field_simp [hΘ_pos.ne']; ring
    have hconv_step :=
      hconv.2 (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr (sub_pos.mpr hΘ_lt).le)
        h1α_nn hα_nn (by ring)
    dsimp only [smul_eq_mul] at hconv_step
    rw [← hcomb_arg, Real.one_rpow, mul_one] at hconv_step
    have hlin :
        1 - α + α * (1 - Θ) ^ ((j : ℝ) / 2) =
          1 - (1 - (1 - Θ) ^ ((j : ℝ) / 2)) / Θ * θ := by
      dsimp [α]; field_simp [hΘ_pos.ne']; ring
    exact hconv_step.trans_eq hlin

/-- Monotonicity of the binary third, fourth, and fifth moments on `0 < s ≤ t ≤ 1 / 4`
(`main.tex` lines 3469–3470). -/
theorem binary_moments_antitone_on_Ioc {s t : ℝ}
    (hs_pos : 0 < s) (hst : s ≤ t) (ht_hi : t ≤ 1 / 4) :
    (1 - 2 * t) / Real.sqrt t ≤ (1 - 2 * s) / Real.sqrt s ∧
      m4Binary t ≤ m4Binary s ∧
      e5Binary t ≤ e5Binary s := by
  have ht_pos : 0 < t := hs_pos.trans_le hst
  set u : ℝ := Real.sqrt s
  set w : ℝ := Real.sqrt t
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hs_pos
  have hw_pos : 0 < w := Real.sqrt_pos.mpr ht_pos
  have huw : u ≤ w := Real.sqrt_le_sqrt hst
  have hu_sq : u ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hw_sq : w ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hw_le_half : w ≤ 1 / 2 := by
    have h1 : w ≤ Real.sqrt (1 / 4 : ℝ) := Real.sqrt_le_sqrt ht_hi
    have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith only [h1, h2]
  have hu_le_half : u ≤ 1 / 2 := huw.trans hw_le_half
  -- 1. `(1 - 2 t) / √t ≤ (1 - 2 s) / √s`.
  have hb3 : (1 - 2 * t) / w ≤ (1 - 2 * s) / u := by
    rw [div_le_div_iff₀ hw_pos hu_pos, ← hu_sq, ← hw_sq]
    have hid : (1 - 2 * u ^ 2) * w - (1 - 2 * w ^ 2) * u =
        (w - u) * (1 + 2 * u * w) := by ring
    have hnn : 0 ≤ (w - u) * (1 + 2 * u * w) :=
      mul_nonneg (sub_nonneg.mpr huw) (by positivity)
    linarith only [hid, hnn]
  -- 2. `m4Binary t = 1 / t - 3 ≤ 1 / s - 3 = m4Binary s`.
  have hb4 : m4Binary t ≤ m4Binary s := by
    unfold m4Binary
    have hinv : 1 / t ≤ 1 / s := one_div_le_one_div_of_le hs_pos hst
    linarith only [hinv]
  -- 3. `e5Binary t ≤ e5Binary s`.
  have hb5 : e5Binary t ≤ e5Binary s := by
    unfold e5Binary
    have hs32 : s ^ (3 / 2 : ℝ) = u ^ 3 := by
      rw [rpow_three_halves_eq_mul_sqrt hs_pos.le]
      change s * u = u ^ 3
      rw [← hu_sq]; ring
    have ht32 : t ^ (3 / 2 : ℝ) = w ^ 3 := by
      rw [rpow_three_halves_eq_mul_sqrt ht_pos.le]
      change t * w = w ^ 3
      rw [← hw_sq]; ring
    rw [hs32, ht32, div_le_div_iff₀ (pow_pos hw_pos 3) (pow_pos hu_pos 3), ← hu_sq, ← hw_sq]
    have hid :
        (1 - 4 * u ^ 2 + 2 * (u ^ 2) ^ 2) * w ^ 3 -
          (1 - 4 * w ^ 2 + 2 * (w ^ 2) ^ 2) * u ^ 3 =
          (w - u) * ((w ^ 2 - 2 * u ^ 3 * w ^ 3) + (u * w - 4 * u ^ 2 * w ^ 2) + u ^ 2) := by
      ring
    have hterm1 : 0 ≤ w ^ 2 - 2 * u ^ 3 * w ^ 3 := by
      have hu3 : u ^ 3 ≤ 1 / 8 := by
        calc u ^ 3 ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hu_pos.le hu_le_half 3
          _ = 1 / 8 := by norm_num
      have h2u3w : 2 * u ^ 3 * w ≤ 1 := by nlinarith only [hu3, hw_pos, hw_le_half]
      have hm := mul_le_mul_of_nonneg_right h2u3w (sq_nonneg w)
      linarith only [hm]
    have hterm2 : 0 ≤ u * w - 4 * u ^ 2 * w ^ 2 := by
      have huw_quarter : 4 * (u * w) ≤ 1 := by nlinarith only [hu_pos, hw_pos, hu_le_half, hw_le_half]
      have hm := mul_le_mul_of_nonneg_left huw_quarter (mul_nonneg hu_pos.le hw_pos.le)
      linarith only [hm]
    have hnn :
        0 ≤ (w - u) * ((w ^ 2 - 2 * u ^ 3 * w ^ 3) + (u * w - 4 * u ^ 2 * w ^ 2) + u ^ 2) :=
      mul_nonneg (sub_nonneg.mpr huw) (by positivity [sq_nonneg u])
    linarith only [hid, hnn]
  exact ⟨hb3, hb4, hb5⟩

/-- Signwise conditional-pricing upper bound on `E|X|^j - E|V|^j` (`j ≥ 2`):
under `|X| ≤ R` a.e. (`0 ≤ R`) and `p ∈ [l, u] ⊂ (0, 1)`, with `v_+ = √((1 - l) / l)` and
`v_- = √(u / (1 - u))`,
`E|X|^j - E|V|^j ≤ L_j(v_+) θ_+ + L_j(v_-) θ_-`. -/
theorem StandardizedLaw.abs_moment_sub_signMean_le_signwise
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {j : ℕ} (hj : 2 ≤ j)
    {R l u : ℝ} (_hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hl_pos : 0 < l) (hu_lt : u < 1)
    (hp_mem : (P (Set.Ioi 0) : ℝ) ∈ Icc l u) :
    let v_pos := Real.sqrt ((1 - l) / l)
    let v_neg := Real.sqrt (u / (1 - u))
    (∫ x : ℝ, |x| ^ j ∂(P : Measure ℝ)) - (∫ x : ℝ, |signMean P x| ^ j ∂(P : Measure ℝ)) ≤
      conditionalPricingCeiling j v_pos R * posCondVariance P +
        conditionalPricingCeiling j v_neg R * negCondVariance P := by
  dsimp only
  have hp_pos : 0 < (P (Set.Ioi 0) : ℝ) := hl_pos.trans_le hp_mem.1
  have h1p_pos : 0 < 1 - (P (Set.Ioi 0) : ℝ) := by linarith only [hp_mem.2, hu_lt]
  have h1l_pos : 0 < 1 - l := by linarith only [hp_mem.1, hp_mem.2, hu_lt]
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have h1θ_le1 : 1 - totalCondVariance P ≤ 1 := by linarith [totalCondVariance_nonneg P]
  have h1θ_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  -- Bound `|signMean P x| ≤ v_+` on `{x > 0}` and `|signMean P x| ≤ v_-` on `{x ≤ 0}`.
  have hv_pos_bound : ∀ x : ℝ, 0 < x → |signMean P x| ≤ Real.sqrt ((1 - l) / l) := by
    intro x hx
    rw [hP.abs_signMean_pos_eq hx]
    apply Real.sqrt_le_sqrt
    have hfrac : (1 - (P (Set.Ioi 0) : ℝ)) / (P (Set.Ioi 0) : ℝ) ≤ (1 - l) / l := by
      rw [div_le_div_iff₀ hp_pos hl_pos]
      nlinarith only [hp_mem.1]
    have hm := mul_le_mul h1θ_le1 hfrac (by positivity) zero_le_one
    simpa only [one_mul, mul_div_assoc] using hm
  have hv_neg_bound : ∀ x : ℝ, x ≤ 0 → |signMean P x| ≤ Real.sqrt (u / (1 - u)) := by
    intro x hx
    rw [hP.abs_signMean_nonpos_eq hx]
    apply Real.sqrt_le_sqrt
    have hfrac : (P (Set.Ioi 0) : ℝ) / (1 - (P (Set.Ioi 0) : ℝ)) ≤ u / (1 - u) := by
      rw [div_le_div_iff₀ h1p_pos h1u_pos]
      nlinarith only [hp_mem.2]
    have hm := mul_le_mul h1θ_le1 hfrac (by positivity) zero_le_one
    simpa only [one_mul, mul_div_assoc] using hm
  -- Apply conditional Taylor pricing (`j:local:re:conditional`) to `h = 1` and split `{x > 0}` / `{x ≤ 0}`.
  have hint_xj : Integrable (fun x : ℝ => |x| ^ j) (P : Measure ℝ) :=
    integrable_abs_pow_of_ae_abs_le hsupp j
  have hcond := hP.integral_mul_abs_pow_sub_signMean hj hint_xj (isSignClassConst_const 1)
  simp only [one_mul] at hcond
  rw [integral_sub hint_xj (integrable_signMean_pow P j)] at hcond
  have hint_rhs :
      Integrable (fun x : ℝ => (signResidual P x) ^ 2 *
        conditionalPricingKernel j |signMean P x| |x|) (P : Measure ℝ) := by
    have hvStar : ∀ x : ℝ, |signMean P x| ≤ max (Real.sqrt ((1 - l) / l)) (Real.sqrt (u / (1 - u))) := by
      intro x
      by_cases hx : 0 < x
      · exact (hv_pos_bound x hx).trans (le_max_left _ _)
      · exact (hv_neg_bound x (not_lt.mp hx)).trans (le_max_right _ _)
    refine (hP.integrable_signResidual_sq.const_mul
      (conditionalPricingCeiling j (max (Real.sqrt ((1 - l) / l)) (Real.sqrt (u / (1 - u)))) R)).mono'
      (measurable_signResidual P |>.pow_const 2 |>.mul
        (measurable_conditionalPricingKernel_signMean P j) |>.aestronglyMeasurable) ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (conditionalPricingKernel_nonneg j (abs_nonneg _) (abs_nonneg _)), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (conditionalPricingKernel_mono j (abs_nonneg _) (hvStar x) (abs_nonneg _) hx) (sq_nonneg _)
  rw [← integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_rhs] at hcond
  have hpos_int :
      (∫ x in Set.Ioi (0 : ℝ),
          (signResidual P x) ^ 2 * conditionalPricingKernel j |signMean P x| |x| ∂(P : Measure ℝ)) ≤
        conditionalPricingCeiling j (Real.sqrt ((1 - l) / l)) R * posCondVariance P := by
    unfold posCondVariance
    rw [← integral_const_mul]
    refine integral_mono_ae hint_rhs.restrict
      (hP.integrable_signResidual_sq.restrict.const_mul _) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [hsupp] with x hx hx_pos
    show (signResidual P x) ^ 2 * conditionalPricingKernel j |signMean P x| |x| ≤
      conditionalPricingCeiling j (Real.sqrt ((1 - l) / l)) R * (signResidual P x) ^ 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (conditionalPricingKernel_mono j (abs_nonneg _) (hv_pos_bound x hx_pos) (abs_nonneg _) hx)
      (sq_nonneg _)
  have hneg_int :
      (∫ x in (Set.Ioi (0 : ℝ))ᶜ,
          (signResidual P x) ^ 2 * conditionalPricingKernel j |signMean P x| |x| ∂(P : Measure ℝ)) ≤
        conditionalPricingCeiling j (Real.sqrt (u / (1 - u))) R * negCondVariance P := by
    unfold negCondVariance
    rw [← integral_const_mul]
    refine integral_mono_ae hint_rhs.restrict
      (hP.integrable_signResidual_sq.restrict.const_mul _) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi.compl]
    filter_upwards [hsupp] with x hx hx_le
    show (signResidual P x) ^ 2 * conditionalPricingKernel j |signMean P x| |x| ≤
      conditionalPricingCeiling j (Real.sqrt (u / (1 - u))) R * (signResidual P x) ^ 2
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (conditionalPricingKernel_mono j (abs_nonneg _) (hv_neg_bound x (not_lt.mp hx_le))
        (abs_nonneg _) hx)
      (sq_nonneg _)
  linarith only [hcond, hpos_int, hneg_int]

/-- **Remaining-budget moment bounds (`eq. j:local:re:moments`, `j = 3, 4, 5`,
`main.tex` lines 3465–3474):**
on `I = [l, u]` with `0 < l ≤ p ≤ u ≤ 1 / 2`, `|X| ≤ R` a.e. (`0 ≤ R`), `θ ≤ Θ < 1`,
and `K_+ θ_+ + K_- θ_- ≤ r_I` (`K_+, K_- > 0`, `r_I ≥ 0`), all three higher moments
`ρ = M_3`, `M_4`, and `M_5` satisfy
`M_j ≤ B_j^* + r_I * max(0, max((L_j(v_+) - k_j B_j^*) / K_+, (L_j(v_-) - k_j B_j^*) / K_-))`. -/
theorem StandardizedLaw.moments_le_of_residual_defect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R l u Θ K_pos K_neg r_I : ℝ}
    (hR : 0 ≤ R) (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hl_pos : 0 < l) (hu_half : u ≤ 1 / 2)
    (hp_mem : (P (Set.Ioi 0) : ℝ) ∈ Icc l u)
    (hΘ_lt : Θ < 1) (hθ_le : totalCondVariance P ≤ Θ)
    (hKp : 0 < K_pos) (hKn : 0 < K_neg)
    (hvar_bud : K_pos * posCondVariance P + K_neg * negCondVariance P ≤ r_I) :
    let s := l * (1 - l)
    let v_pos := Real.sqrt ((1 - l) / l)
    let v_neg := Real.sqrt (u / (1 - u))
    let B3 := (1 - 2 * s) / Real.sqrt s
    let B4 := 1 / s - 3
    let B5 := (1 - 4 * s + 2 * s ^ 2) / (s ^ (3 / 2 : ℝ))
    thirdAbsoluteMoment P ≤
        B3 + r_I * max 0 (max ((conditionalPricingCeiling 3 v_pos R - condPowerChordSlope 3 Θ * B3) / K_pos)
          ((conditionalPricingCeiling 3 v_neg R - condPowerChordSlope 3 Θ * B3) / K_neg)) ∧
      fourthMoment P ≤
        B4 + r_I * max 0 (max ((conditionalPricingCeiling 4 v_pos R - condPowerChordSlope 4 Θ * B4) / K_pos)
          ((conditionalPricingCeiling 4 v_neg R - condPowerChordSlope 4 Θ * B4) / K_neg)) ∧
      fifthAbsoluteMoment P ≤
        B5 + r_I * max 0 (max ((conditionalPricingCeiling 5 v_pos R - condPowerChordSlope 5 Θ * B5) / K_pos)
          ((conditionalPricingCeiling 5 v_neg R - condPowerChordSlope 5 Θ * B5) / K_neg)) := by
  dsimp only
  have hu_lt : u < 1 := by linarith only [hu_half]
  have hs_pos : 0 < l * (1 - l) := mul_pos hl_pos (by linarith only [hp_mem.1, hp_mem.2, hu_half])
  have hst : l * (1 - l) ≤ (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) := by
    have hid : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) - l * (1 - l) =
        ((P (Set.Ioi 0) : ℝ) - l) * (1 - l - (P (Set.Ioi 0) : ℝ)) := by ring
    have h1 : 0 ≤ (P (Set.Ioi 0) : ℝ) - l := sub_nonneg.mpr hp_mem.1
    have h2 : 0 ≤ 1 - l - (P (Set.Ioi 0) : ℝ) := by linarith only [hp_mem.1, hp_mem.2, hu_half]
    nlinarith only [hid, h1, h2]
  have ht_hi : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ 1 / 4 := by
    nlinarith [sq_nonneg ((P (Set.Ioi 0) : ℝ) - 1 / 2)]
  obtain ⟨hb3_mono, hb4_mono, hb5_mono⟩ := binary_moments_antitone_on_Ioc hs_pos hst ht_hi
  have hr_I_nn : 0 ≤ r_I :=
    (add_nonneg (mul_nonneg hKp.le (posCondVariance_nonneg P))
      (mul_nonneg hKn.le (negCondVariance_nonneg P))).trans hvar_bud
  have hθ_nn : 0 ≤ totalCondVariance P := totalCondVariance_nonneg P
  have h1θ_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  have hθ_sum := hP.posCondVariance_add_negCondVariance
  -- Two-variable simplex helper on `(θ_+, θ_-)`.
  have hsimplex2 : ∀ c_p c_n : ℝ,
      c_p * posCondVariance P + c_n * negCondVariance P ≤
        r_I * max 0 (max (c_p / K_pos) (c_n / K_neg)) := by
    intro c_p c_n
    set M := max 0 (max (c_p / K_pos) (c_n / K_neg))
    have hM_nn : 0 ≤ M := le_max_left _ _
    have hcp : c_p ≤ M * K_pos := (div_le_iff₀ hKp).mp ((le_max_left _ _).trans (le_max_right _ _))
    have hcn : c_n ≤ M * K_neg := (div_le_iff₀ hKn).mp ((le_max_right _ _).trans (le_max_right _ _))
    calc c_p * posCondVariance P + c_n * negCondVariance P
        ≤ M * K_pos * posCondVariance P + M * K_neg * negCondVariance P :=
          add_le_add (mul_le_mul_of_nonneg_right hcp (posCondVariance_nonneg P))
            (mul_le_mul_of_nonneg_right hcn (negCondVariance_nonneg P))
      _ = M * (K_pos * posCondVariance P + K_neg * negCondVariance P) := by ring
      _ ≤ M * r_I := mul_le_mul_of_nonneg_left hvar_bud hM_nn
      _ = r_I * M := mul_comm _ _
  -- `j = 3`.
  have hm3 :
      thirdAbsoluteMoment P ≤
        (1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l)) +
          r_I * max 0
            (max ((conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R -
                condPowerChordSlope 3 Θ * ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l)))) / K_pos)
              ((conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R -
                condPowerChordSlope 3 Θ * ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l)))) / K_neg)) := by
    have hdiff := hP.abs_moment_sub_signMean_le_signwise (j := 3) (by norm_num) hR hsupp hl_pos hu_lt hp_mem
    dsimp only at hdiff
    rw [hP.integral_abs_signMean_cube] at hdiff
    change thirdAbsoluteMoment P - _ ≤ _ at hdiff
    have hchord := one_sub_rpow_le_one_sub_chord_slope (j := 3) (by norm_num) hθ_nn hθ_le hΘ_lt
    have hB3_nn : 0 ≤ (1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l)) := by
      have hnum : 0 ≤ 1 - 2 * (l * (1 - l)) := by linarith [one_sub_two_mul_self_sub_pos l]
      exact div_nonneg hnum (Real.sqrt_nonneg _)
    have hrhoB_le : rhoB (P (Set.Ioi 0) : ℝ) ≤ (1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l)) := by
      unfold rhoB
      have hmul_assoc : 1 - 2 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) =
          1 - 2 * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by ring
      rwa [hmul_assoc]
    have hV3 :
        (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * rhoB (P (Set.Ioi 0) : ℝ) ≤
          (1 - condPowerChordSlope 3 Θ * totalCondVariance P) *
            ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l))) := by
      have hr1 : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * rhoB (P (Set.Ioi 0) : ℝ) ≤
          (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
            ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l))) :=
        mul_le_mul_of_nonneg_left hrhoB_le (Real.rpow_nonneg h1θ_nn _)
      have hr2 : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
            ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l))) ≤
          (1 - condPowerChordSlope 3 Θ * totalCondVariance P) *
            ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l))) :=
        mul_le_mul_of_nonneg_right (by simpa using hchord) hB3_nn
      exact hr1.trans hr2
    have hsp := hsimplex2
      (conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R -
        condPowerChordSlope 3 Θ * ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l))))
      (conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R -
        condPowerChordSlope 3 Θ * ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l))))
    have hlin_id :
        (1 - condPowerChordSlope 3 Θ * totalCondVariance P) *
            ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l))) +
          (conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R * posCondVariance P +
            conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R * negCondVariance P) =
        (1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l)) +
          ((conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R -
              condPowerChordSlope 3 Θ * ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l)))) *
              posCondVariance P +
            (conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R -
              condPowerChordSlope 3 Θ * ((1 - 2 * (l * (1 - l))) / Real.sqrt (l * (1 - l)))) *
              negCondVariance P) := by
      rw [← hθ_sum]; ring
    linarith only [hdiff, hV3, hsp, hlin_id]
  -- `j = 4`.
  have hm4 :
      fourthMoment P ≤
        (1 / (l * (1 - l)) - 3) +
          r_I * max 0
            (max ((conditionalPricingCeiling 4 (Real.sqrt ((1 - l) / l)) R -
                condPowerChordSlope 4 Θ * (1 / (l * (1 - l)) - 3)) / K_pos)
              ((conditionalPricingCeiling 4 (Real.sqrt (u / (1 - u))) R -
                condPowerChordSlope 4 Θ * (1 / (l * (1 - l)) - 3)) / K_neg)) := by
    have hdiff := hP.abs_moment_sub_signMean_le_signwise (j := 4) (by norm_num) hR hsupp hl_pos hu_lt hp_mem
    dsimp only at hdiff
    have habs4 : ∀ y : ℝ, |y| ^ 4 = y ^ 4 := fun y => by
      calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
        _ = (y ^ 2) ^ 2 := by rw [sq_abs]
        _ = y ^ 4 := by ring
    rw [hP.integral_signMean_four] at hdiff
    simp_rw [habs4] at hdiff
    change fourthMoment P - _ ≤ _ at hdiff
    have hchord := one_sub_rpow_le_one_sub_chord_slope (j := 4) (by norm_num) hθ_nn hθ_le hΘ_lt
    have hrpow4 : (1 - totalCondVariance P) ^ ((4 : ℕ) / (2 : ℝ)) = (1 - totalCondVariance P) ^ 2 := by
      rw [show ((4 : ℕ) : ℝ) / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hrpow4] at hchord
    have hB4_nn : 0 ≤ 1 / (l * (1 - l)) - 3 := by
      have hs_quarter : l * (1 - l) ≤ 1 / 4 := hst.trans ht_hi
      have hinv : (4 : ℝ) ≤ 1 / (l * (1 - l)) := by
        rw [le_div_iff₀ hs_pos]; linarith only [hs_quarter]
      linarith only [hinv]
    have hV4 :
        (1 - totalCondVariance P) ^ 2 *
            m4Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
          (1 - condPowerChordSlope 4 Θ * totalCondVariance P) * (1 / (l * (1 - l)) - 3) := by
      have hr1 : (1 - totalCondVariance P) ^ 2 *
            m4Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
          (1 - totalCondVariance P) ^ 2 * (1 / (l * (1 - l)) - 3) :=
        mul_le_mul_of_nonneg_left hb4_mono (sq_nonneg _)
      have hr2 : (1 - totalCondVariance P) ^ 2 * (1 / (l * (1 - l)) - 3) ≤
          (1 - condPowerChordSlope 4 Θ * totalCondVariance P) * (1 / (l * (1 - l)) - 3) :=
        mul_le_mul_of_nonneg_right hchord hB4_nn
      exact hr1.trans hr2
    have hsp := hsimplex2
      (conditionalPricingCeiling 4 (Real.sqrt ((1 - l) / l)) R -
        condPowerChordSlope 4 Θ * (1 / (l * (1 - l)) - 3))
      (conditionalPricingCeiling 4 (Real.sqrt (u / (1 - u))) R -
        condPowerChordSlope 4 Θ * (1 / (l * (1 - l)) - 3))
    have hlin_id :
        (1 - condPowerChordSlope 4 Θ * totalCondVariance P) * (1 / (l * (1 - l)) - 3) +
          (conditionalPricingCeiling 4 (Real.sqrt ((1 - l) / l)) R * posCondVariance P +
            conditionalPricingCeiling 4 (Real.sqrt (u / (1 - u))) R * negCondVariance P) =
        (1 / (l * (1 - l)) - 3) +
          ((conditionalPricingCeiling 4 (Real.sqrt ((1 - l) / l)) R -
              condPowerChordSlope 4 Θ * (1 / (l * (1 - l)) - 3)) * posCondVariance P +
            (conditionalPricingCeiling 4 (Real.sqrt (u / (1 - u))) R -
              condPowerChordSlope 4 Θ * (1 / (l * (1 - l)) - 3)) * negCondVariance P) := by
      rw [← hθ_sum]; ring
    linarith only [hdiff, hV4, hsp, hlin_id]
  -- `j = 5`.
  have hm5 :
      fifthAbsoluteMoment P ≤
        (1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ)) +
          r_I * max 0
            (max ((conditionalPricingCeiling 5 (Real.sqrt ((1 - l) / l)) R -
                condPowerChordSlope 5 Θ *
                  ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ)))) / K_pos)
              ((conditionalPricingCeiling 5 (Real.sqrt (u / (1 - u))) R -
                condPowerChordSlope 5 Θ *
                  ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ)))) / K_neg)) := by
    have hdiff := hP.abs_moment_sub_signMean_le_signwise (j := 5) (by norm_num) hR hsupp hl_pos hu_lt hp_mem
    dsimp only at hdiff
    rw [hP.integral_abs_signMean_five] at hdiff
    change fifthAbsoluteMoment P - _ ≤ _ at hdiff
    have hchord := one_sub_rpow_le_one_sub_chord_slope (j := 5) (by norm_num) hθ_nn hθ_le hΘ_lt
    have hs_mem : l * (1 - l) ∈ Set.Ioc 0 (1 / 4) := ⟨hs_pos, hst.trans ht_hi⟩
    have hB5_nn :
        0 ≤ (1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ)) :=
      (e5Binary_pos_of_mem_Ioc hs_mem).le
    have hV5 :
        (1 - totalCondVariance P) ^ (5 / 2 : ℝ) *
            e5Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
          (1 - condPowerChordSlope 5 Θ * totalCondVariance P) *
            ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ))) := by
      have hr1 : (1 - totalCondVariance P) ^ (5 / 2 : ℝ) *
            e5Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
          (1 - totalCondVariance P) ^ (5 / 2 : ℝ) *
            ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hb5_mono (Real.rpow_nonneg h1θ_nn _)
      have hr2 : (1 - totalCondVariance P) ^ (5 / 2 : ℝ) *
            ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ))) ≤
          (1 - condPowerChordSlope 5 Θ * totalCondVariance P) *
            ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by simpa using hchord) hB5_nn
      exact hr1.trans hr2
    have hsp := hsimplex2
      (conditionalPricingCeiling 5 (Real.sqrt ((1 - l) / l)) R -
        condPowerChordSlope 5 Θ *
          ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ))))
      (conditionalPricingCeiling 5 (Real.sqrt (u / (1 - u))) R -
        condPowerChordSlope 5 Θ *
          ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ))))
    have hlin_id :
        (1 - condPowerChordSlope 5 Θ * totalCondVariance P) *
            ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ))) +
          (conditionalPricingCeiling 5 (Real.sqrt ((1 - l) / l)) R * posCondVariance P +
            conditionalPricingCeiling 5 (Real.sqrt (u / (1 - u))) R * negCondVariance P) =
        (1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ)) +
          ((conditionalPricingCeiling 5 (Real.sqrt ((1 - l) / l)) R -
              condPowerChordSlope 5 Θ *
                ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ)))) *
              posCondVariance P +
            (conditionalPricingCeiling 5 (Real.sqrt (u / (1 - u))) R -
              condPowerChordSlope 5 Θ *
                ((1 - 4 * (l * (1 - l)) + 2 * (l * (1 - l)) ^ 2) / ((l * (1 - l)) ^ (3 / 2 : ℝ)))) *
              negCondVariance P) := by
      rw [← hθ_sum]; ring
    linarith only [hdiff, hV5, hsp, hlin_id]
  exact ⟨hm3, hm4, hm5⟩

/-- **Outer-resource bounds (`eq. j:local:re:outerresource` and merged `d_o`,
`main.tex` lines 3475–3483):**
for any `StandardizedLaw P` with canonical central gap `g`, `|X| ≤ R` a.e. (`0 ≤ R`),
`p ∈ [l, u] ⊂ (0, 1)`, `0 < A_l ≤ -g.left`, `0 < B_l ≤ g.right`, `supportGapDefect P ≤ d`,
and residual defect budget `r_I`:
1. `centralTPos P g.right ≤ 2 m v_+ Δ_B + L_3(v_+) θ_+` and
   `centralTNeg P (-g.left) ≤ 2 m v_- Δ_A + L_3(v_-) θ_-`;
2. `W_o = (√10 - 1) T_+ + (√10 + 1) T_-` satisfies `eq. j:local:re:outerresource`;
3. `T_+ + T_- ≤ T_*` and `W_o ≤ min d ((√10 + 1) T_*) = d_o`. -/
theorem StandardizedLaw.outer_resource_le_of_residual_defect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P)
    {R l u A_l B_l d r_I : ℝ}
    (_hR : 0 ≤ R) (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hl_pos : 0 < l) (hu_lt : u < 1)
    (hp_mem : (P (Set.Ioi 0) : ℝ) ∈ Icc l u)
    (hAl_pos : 0 < A_l) (hBl_pos : 0 < B_l)
    (hAl_le : A_l ≤ -g.left) (hBl_le : B_l ≤ g.right)
    (hD_le : supportGapDefect P ≤ d)
    (hres :
      6 * halfAbsMean P * (A_l + B_l) *
          (negCentralInward P (-g.left) + posCentralInward P g.right) +
        3 * (Real.sqrt 10 + 1) * B_l * posCondVariance P +
        3 * (Real.sqrt 10 + 3) * A_l * negCondVariance P ≤ r_I) :
    let v_pos := Real.sqrt ((1 - l) / l)
    let v_neg := Real.sqrt (u / (1 - u))
    let v_star := max v_pos v_neg
    let K_pos := 3 * (Real.sqrt 10 + 1) * B_l
    let K_neg := 3 * (Real.sqrt 10 + 3) * A_l
    let K := min K_pos K_neg
    let T_star := r_I * max (v_star / (3 * (A_l + B_l))) ((R + 2 * v_star) / K)
    let W_o := (Real.sqrt 10 - 1) * centralTPos P g.right +
      (Real.sqrt 10 + 1) * centralTNeg P (-g.left)
    centralTPos P g.right ≤
        2 * halfAbsMean P * v_pos * posCentralInward P g.right +
          conditionalPricingCeiling 3 v_pos R * posCondVariance P ∧
      centralTNeg P (-g.left) ≤
        2 * halfAbsMean P * v_neg * negCentralInward P (-g.left) +
          conditionalPricingCeiling 3 v_neg R * negCondVariance P ∧
      W_o ≤
        r_I * max
          (max ((Real.sqrt 10 - 1) * v_pos / (3 * (A_l + B_l)))
            ((Real.sqrt 10 + 1) * v_neg / (3 * (A_l + B_l))))
          (max ((Real.sqrt 10 - 1) * conditionalPricingCeiling 3 v_pos R / K_pos)
            ((Real.sqrt 10 + 1) * conditionalPricingCeiling 3 v_neg R / K_neg)) ∧
      centralTPos P g.right + centralTNeg P (-g.left) ≤ T_star ∧
      W_o ≤ min d ((Real.sqrt 10 + 1) * T_star) := by
  dsimp only
  have hu : g.left < 0 := by linarith only [hAl_pos, hAl_le]
  have hv : 0 < g.right := hBl_pos.trans_le hBl_le
  obtain ⟨hΔ_n, hΔ_p, _, _, _, _, _, _, _⟩ :=
    hP.supportGapDefect_ge_joint_and_simultaneous g hu hv
  have hzero_atom : (P : Measure ℝ) ({0} : Set ℝ) = 0 := by
    apply measure_mono_null _ Measure.measure_compl_support
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact g.not_mem_support ⟨hu, hv⟩
  obtain ⟨_, _, hM3_pos, hM3_neg⟩ := hP.signwise_moments_eq_condVariance hzero_atom
  have hp_pos : 0 < (P (Set.Ioi 0) : ℝ) := hl_pos.trans_le hp_mem.1
  have h1p_pos : 0 < 1 - (P (Set.Ioi 0) : ℝ) := by linarith only [hp_mem.2, hu_lt]
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu_lt
  have h1θ_le1 : 1 - totalCondVariance P ≤ 1 := by linarith [totalCondVariance_nonneg P]
  have hBbar_le : posSignMeanMag P ≤ Real.sqrt ((1 - l) / l) := by
    have hnn : 0 ≤ posSignMeanMag P := by
      unfold posSignMeanMag; exact mul_nonneg (Mixture.signGap_pos hP).le h1p_pos.le
    have hsq_eq : (posSignMeanMag P) ^ 2 =
        (1 - totalCondVariance P) * (1 - (P (Set.Ioi 0) : ℝ)) / (P (Set.Ioi 0) : ℝ) := by
      unfold posSignMeanMag; rw [hP.one_sub_totalCondVariance_eq]; field_simp [hp_pos.ne']
    rw [← Real.sqrt_sq hnn, hsq_eq]
    apply Real.sqrt_le_sqrt
    have hfrac : (1 - (P (Set.Ioi 0) : ℝ)) / (P (Set.Ioi 0) : ℝ) ≤ (1 - l) / l := by
      rw [div_le_div_iff₀ hp_pos hl_pos]; nlinarith only [hp_mem.1]
    have hm := mul_le_mul h1θ_le1 hfrac (by positivity) zero_le_one
    simpa only [one_mul, mul_div_assoc] using hm
  have hAbar_le : negSignMeanMag P ≤ Real.sqrt (u / (1 - u)) := by
    have hnn : 0 ≤ negSignMeanMag P := by
      unfold negSignMeanMag; exact mul_nonneg (Mixture.signGap_pos hP).le hp_pos.le
    have hsq_eq : (negSignMeanMag P) ^ 2 =
        (1 - totalCondVariance P) * (P (Set.Ioi 0) : ℝ) / (1 - (P (Set.Ioi 0) : ℝ)) := by
      unfold negSignMeanMag; rw [hP.one_sub_totalCondVariance_eq]; field_simp [h1p_pos.ne']
    rw [← Real.sqrt_sq hnn, hsq_eq]
    apply Real.sqrt_le_sqrt
    have hfrac : (P (Set.Ioi 0) : ℝ) / (1 - (P (Set.Ioi 0) : ℝ)) ≤ u / (1 - u) := by
      rw [div_le_div_iff₀ h1p_pos h1u_pos]; nlinarith only [hp_mem.2]
    have hm := mul_le_mul h1θ_le1 hfrac (by positivity) zero_le_one
    simpa only [one_mul, mul_div_assoc] using hm
  have hL3_eq : ∀ v : ℝ, conditionalPricingCeiling 3 v R = R + 2 * v := by
    intro v
    unfold conditionalPricingCeiling
    rw [conditionalPricingKernel_three]
  -- 1. `T_+ ≤ 2 m v_+ Δ_B + L_3(v_+) θ_+` and `T_- ≤ 2 m v_- Δ_A + L_3(v_-) θ_-`.
  have hTp_le :
      centralTPos P g.right ≤
        2 * halfAbsMean P * Real.sqrt ((1 - l) / l) * posCentralInward P g.right +
          conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R * posCondVariance P := by
    unfold centralTPos
    rw [hM3_pos]
    have hd_sq :
        halfAbsMean P * (posSignMeanMag P) ^ 2 - halfAbsMean P * g.right ^ 2 ≤
          2 * halfAbsMean P * Real.sqrt ((1 - l) / l) * posCentralInward P g.right := by
      have hid : (posSignMeanMag P) ^ 2 - g.right ^ 2 =
          (posSignMeanMag P + g.right) * posCentralInward P g.right := by
        unfold posCentralInward; ring
      have hsum_le : posSignMeanMag P + g.right ≤ 2 * Real.sqrt ((1 - l) / l) := by
        unfold posCentralInward at hΔ_p
        linarith only [hBbar_le, hΔ_p]
      calc halfAbsMean P * (posSignMeanMag P) ^ 2 - halfAbsMean P * g.right ^ 2
          = halfAbsMean P * ((posSignMeanMag P + g.right) * posCentralInward P g.right) := by
              rw [← hid]; ring
        _ ≤ halfAbsMean P * (2 * Real.sqrt ((1 - l) / l) * posCentralInward P g.right) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le hΔ_p)
                hP.halfAbsMean_pos.le
        _ = 2 * halfAbsMean P * Real.sqrt ((1 - l) / l) * posCentralInward P g.right := by ring
    have hint_pos3 : Integrable (fun x : ℝ => (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2)
        ((P : Measure ℝ).restrict (Set.Ioi 0)) := by
      have hc_pos_mean : Mixture.signCenter P + Mixture.signGap P = posSignMeanMag P := by
        rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
        unfold posSignMeanMag; ring
      have heq_k : (fun x : ℝ => (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2) =ᵐ[(P : Measure ℝ).restrict (Set.Ioi 0)]
          (fun x : ℝ => (|x| ^ 3 - 3 * (posSignMeanMag P) ^ 2 * x) + 2 * (posSignMeanMag P) ^ 3) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
        exact Filter.Eventually.of_forall fun x hx => by
          have hx0 := Set.mem_Ioi.mp hx
          change (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 =
            (|x| ^ 3 - 3 * (posSignMeanMag P) ^ 2 * x) + 2 * (posSignMeanMag P) ^ 3
          unfold signResidual signMean
          simp only [hx0, ↓reduceIte, abs_of_pos hx0]
          rw [hc_pos_mean]; ring
      exact ((hP.integrable_abs_cube.restrict.sub
        (hP.integrable_id.restrict.const_mul (3 * (posSignMeanMag P) ^ 2))).add
        (integrable_const _)).congr heq_k.symm
    have hint_le :
        (∫ x in Set.Ioi (0 : ℝ), (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
          conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R * posCondVariance P := by
      unfold posCondVariance
      rw [← integral_const_mul, hL3_eq]
      refine integral_mono_ae hint_pos3 (hP.integrable_signResidual_sq.restrict.const_mul _) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [hsupp] with x hx _
      show (x + 2 * posSignMeanMag P) * (signResidual P x) ^ 2 ≤
        (R + 2 * Real.sqrt ((1 - l) / l)) * (signResidual P x) ^ 2
      have hx_le : x ≤ R := (le_abs_self x).trans hx
      exact mul_le_mul_of_nonneg_right (by linarith only [hx_le, hBbar_le]) (sq_nonneg _)
    linarith only [hd_sq, hint_le]
  have hTn_le :
      centralTNeg P (-g.left) ≤
        2 * halfAbsMean P * Real.sqrt (u / (1 - u)) * negCentralInward P (-g.left) +
          conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R * negCondVariance P := by
    unfold centralTNeg
    rw [hM3_neg]
    have hd_sq :
        halfAbsMean P * (negSignMeanMag P) ^ 2 - halfAbsMean P * (-g.left) ^ 2 ≤
          2 * halfAbsMean P * Real.sqrt (u / (1 - u)) * negCentralInward P (-g.left) := by
      have hid : (negSignMeanMag P) ^ 2 - (-g.left) ^ 2 =
          (negSignMeanMag P + (-g.left)) * negCentralInward P (-g.left) := by
        unfold negCentralInward; ring
      have hsum_le : negSignMeanMag P + (-g.left) ≤ 2 * Real.sqrt (u / (1 - u)) := by
        unfold negCentralInward at hΔ_n
        linarith only [hAbar_le, hΔ_n]
      calc halfAbsMean P * (negSignMeanMag P) ^ 2 - halfAbsMean P * (-g.left) ^ 2
          = halfAbsMean P * ((negSignMeanMag P + (-g.left)) * negCentralInward P (-g.left)) := by
              rw [← hid]; ring
        _ ≤ halfAbsMean P * (2 * Real.sqrt (u / (1 - u)) * negCentralInward P (-g.left)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsum_le hΔ_n)
                hP.halfAbsMean_pos.le
        _ = 2 * halfAbsMean P * Real.sqrt (u / (1 - u)) * negCentralInward P (-g.left) := by ring
    have hint_neg3 : Integrable (fun x : ℝ => (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2)
        ((P : Measure ℝ).restrict (Set.Iio 0)) := by
      have hc_center : Mixture.signCenter P = -negSignMeanMag P := by
        rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
        unfold negSignMeanMag; ring
      have heq_k : (fun x : ℝ => (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2) =ᵐ[(P : Measure ℝ).restrict (Set.Iio 0)]
          (fun x : ℝ => (|x| ^ 3 + 3 * (negSignMeanMag P) ^ 2 * x) + 2 * (negSignMeanMag P) ^ 3) := by
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio]
        exact Filter.Eventually.of_forall fun x hx => by
          have hx0 := Set.mem_Iio.mp hx
          have hn : ¬(0 < x) := not_lt.mpr hx0.le
          change (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 =
            (|x| ^ 3 + 3 * (negSignMeanMag P) ^ 2 * x) + 2 * (negSignMeanMag P) ^ 3
          unfold signResidual signMean
          simp only [hn, ↓reduceIte, abs_of_neg hx0]
          rw [hc_center]; ring
      exact ((hP.integrable_abs_cube.restrict.add
        (hP.integrable_id.restrict.const_mul (3 * (negSignMeanMag P) ^ 2))).add
        (integrable_const _)).congr heq_k.symm
    have hnegCond_iio : negCondVariance P =
        ∫ x in Set.Iio (0 : ℝ), (signResidual P x) ^ 2 ∂(P : Measure ℝ) := by
      unfold negCondVariance
      have hset : ((Set.Ioi (0 : ℝ))ᶜ : Set ℝ) =ᵐ[(P : Measure ℝ)] Set.Iio 0 := by
        rw [ae_eq_set]
        refine ⟨measure_mono_null (fun x ⟨hx1, hx2⟩ =>
          Set.mem_singleton_iff.mpr (le_antisymm (not_lt.mp hx1) (not_lt.mp hx2))) hzero_atom, ?_⟩
        have hempty : Set.Iio (0 : ℝ) \ (Set.Ioi (0 : ℝ))ᶜ = ∅ := by
          ext x
          simp only [Set.mem_sdiff, Set.mem_Iio, Set.mem_compl_iff, Set.mem_Ioi, not_not,
            Set.mem_empty_iff_false, iff_false, not_and]
          intro hx; linarith
        rw [hempty, measure_empty]
      exact setIntegral_congr_set hset
    have hint_le :
        (∫ x in Set.Iio (0 : ℝ), (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ∂(P : Measure ℝ)) ≤
          conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R * negCondVariance P := by
      rw [hnegCond_iio, ← integral_const_mul, hL3_eq]
      refine integral_mono_ae hint_neg3 (hP.integrable_signResidual_sq.restrict.const_mul _) ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Iio]
      filter_upwards [hsupp] with x hx _
      show (-x + 2 * negSignMeanMag P) * (signResidual P x) ^ 2 ≤
        (R + 2 * Real.sqrt (u / (1 - u))) * (signResidual P x) ^ 2
      have hnx_le : -x ≤ R := (neg_le_abs x).trans hx
      exact mul_le_mul_of_nonneg_right (by linarith only [hnx_le, hAbar_le]) (sq_nonneg _)
    linarith only [hd_sq, hint_le]
  -- 2. Four-ratio simplex bound `eq. j:local:re:outerresource`.
  have hσ_gt : 3 < Real.sqrt 10 := by
    have h9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← h9]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set M4 : ℝ := max
    (max ((Real.sqrt 10 - 1) * Real.sqrt ((1 - l) / l) / (3 * (A_l + B_l)))
      ((Real.sqrt 10 + 1) * Real.sqrt (u / (1 - u)) / (3 * (A_l + B_l))))
    (max ((Real.sqrt 10 - 1) * conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R /
        (3 * (Real.sqrt 10 + 1) * B_l))
      ((Real.sqrt 10 + 1) * conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R /
        (3 * (Real.sqrt 10 + 3) * A_l)))
  have hM4_nn : 0 ≤ M4 := by
    have h1 : 0 ≤ (Real.sqrt 10 - 1) * Real.sqrt ((1 - l) / l) / (3 * (A_l + B_l)) :=
      div_nonneg (mul_nonneg (by linarith only [hσ_gt]) (Real.sqrt_nonneg _)) (by positivity)
    exact h1.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hWo_le :
      (Real.sqrt 10 - 1) * centralTPos P g.right +
          (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ r_I * M4 := by
    have hr1 : (Real.sqrt 10 - 1) * (2 * halfAbsMean P * Real.sqrt ((1 - l) / l)) ≤
        M4 * (6 * halfAbsMean P * (A_l + B_l)) := by
      have hm1 : (Real.sqrt 10 - 1) * Real.sqrt ((1 - l) / l) / (3 * (A_l + B_l)) ≤ M4 :=
        (le_max_left _ _).trans (le_max_left _ _)
      have hm2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (A_l + B_l))).mp hm1
      have hm3 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 2 * halfAbsMean P by positivity [hP.halfAbsMean_pos])
      linarith only [hm3]
    have hr2 : (Real.sqrt 10 + 1) * (2 * halfAbsMean P * Real.sqrt (u / (1 - u))) ≤
        M4 * (6 * halfAbsMean P * (A_l + B_l)) := by
      have hm1 : (Real.sqrt 10 + 1) * Real.sqrt (u / (1 - u)) / (3 * (A_l + B_l)) ≤ M4 :=
        (le_max_right _ _).trans (le_max_left _ _)
      have hm2 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (A_l + B_l))).mp hm1
      have hm3 := mul_le_mul_of_nonneg_left hm2 (show 0 ≤ 2 * halfAbsMean P by positivity [hP.halfAbsMean_pos])
      linarith only [hm3]
    have hr3 :
        (Real.sqrt 10 - 1) * conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R ≤
          M4 * (3 * (Real.sqrt 10 + 1) * B_l) :=
      (div_le_iff₀ (by positivity)).mp ((le_max_left _ _).trans (le_max_right _ _))
    have hr4 :
        (Real.sqrt 10 + 1) * conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R ≤
          M4 * (3 * (Real.sqrt 10 + 3) * A_l) :=
      (div_le_iff₀ (by positivity)).mp ((le_max_right _ _).trans (le_max_right _ _))
    have ht_p := mul_le_mul_of_nonneg_left hTp_le (show 0 ≤ Real.sqrt 10 - 1 by linarith only [hσ_gt])
    have ht_n := mul_le_mul_of_nonneg_left hTn_le (show 0 ≤ Real.sqrt 10 + 1 by linarith only [hσ_gt])
    have hp1 := mul_le_mul_of_nonneg_right hr1 hΔ_p
    have hp2 := mul_le_mul_of_nonneg_right hr2 hΔ_n
    have hp3 := mul_le_mul_of_nonneg_right hr3 (posCondVariance_nonneg P)
    have hp4 := mul_le_mul_of_nonneg_right hr4 (negCondVariance_nonneg P)
    have hres_M := mul_le_mul_of_nonneg_left hres hM4_nn
    linarith only [ht_p, ht_n, hp1, hp2, hp3, hp4, hres_M]
  -- 3. Merged-sign variant `T_+ + T_- ≤ T_*` and `W_o ≤ min d ((√10 + 1) T_*)`.
  set v_star : ℝ := max (Real.sqrt ((1 - l) / l)) (Real.sqrt (u / (1 - u)))
  set K : ℝ := min (3 * (Real.sqrt 10 + 1) * B_l) (3 * (Real.sqrt 10 + 3) * A_l)
  set M2 : ℝ := max (v_star / (3 * (A_l + B_l))) ((R + 2 * v_star) / K)
  have hK_pos : 0 < K := lt_min (by positivity) (by positivity)
  have hv_star_nn : 0 ≤ v_star := (Real.sqrt_nonneg _).trans (le_max_left _ _)
  have hM2_nn : 0 ≤ M2 := (div_nonneg hv_star_nn (by positivity)).trans (le_max_left _ _)
  have hTsum_le : centralTPos P g.right + centralTNeg P (-g.left) ≤ r_I * M2 := by
    have hv1 : Real.sqrt ((1 - l) / l) ≤ v_star := le_max_left _ _
    have hv2 : Real.sqrt (u / (1 - u)) ≤ v_star := le_max_right _ _
    have hc1 : conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R ≤ R + 2 * v_star := by
      rw [hL3_eq]; linarith only [hv1]
    have hc2 : conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R ≤ R + 2 * v_star := by
      rw [hL3_eq]; linarith only [hv2]
    have hm_inw : 2 * halfAbsMean P * v_star ≤ M2 * (6 * halfAbsMean P * (A_l + B_l)) := by
      have hm0 : v_star / (3 * (A_l + B_l)) ≤ M2 := le_max_left _ _
      have hm1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (A_l + B_l))).mp hm0
      have hm2 := mul_le_mul_of_nonneg_left hm1 (show 0 ≤ 2 * halfAbsMean P by positivity [hP.halfAbsMean_pos])
      linarith only [hm2]
    have hm_kp : R + 2 * v_star ≤ M2 * (3 * (Real.sqrt 10 + 1) * B_l) := by
      have hm0 : (R + 2 * v_star) / K ≤ M2 := le_max_right _ _
      have hm1 := (div_le_iff₀ hK_pos).mp hm0
      exact hm1.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hM2_nn)
    have hm_kn : R + 2 * v_star ≤ M2 * (3 * (Real.sqrt 10 + 3) * A_l) := by
      have hm0 : (R + 2 * v_star) / K ≤ M2 := le_max_right _ _
      have hm1 := (div_le_iff₀ hK_pos).mp hm0
      exact hm1.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM2_nn)
    have hd1 : 2 * halfAbsMean P * Real.sqrt ((1 - l) / l) * posCentralInward P g.right ≤
        2 * halfAbsMean P * v_star * posCentralInward P g.right :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv1 (by positivity [hP.halfAbsMean_pos])) hΔ_p
    have hd2 : 2 * halfAbsMean P * Real.sqrt (u / (1 - u)) * negCentralInward P (-g.left) ≤
        2 * halfAbsMean P * v_star * negCentralInward P (-g.left) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv2 (by positivity [hP.halfAbsMean_pos])) hΔ_n
    have hp_inw := mul_le_mul_of_nonneg_right hm_inw (add_nonneg hΔ_n hΔ_p)
    have hp_vp' : conditionalPricingCeiling 3 (Real.sqrt ((1 - l) / l)) R * posCondVariance P ≤
        M2 * (3 * (Real.sqrt 10 + 1) * B_l) * posCondVariance P :=
      mul_le_mul_of_nonneg_right (hc1.trans hm_kp) (posCondVariance_nonneg P)
    have hp_vn' : conditionalPricingCeiling 3 (Real.sqrt (u / (1 - u))) R * negCondVariance P ≤
        M2 * (3 * (Real.sqrt 10 + 3) * A_l) * negCondVariance P :=
      mul_le_mul_of_nonneg_right (hc2.trans hm_kn) (negCondVariance_nonneg P)
    have hres_M2 := mul_le_mul_of_nonneg_left hres hM2_nn
    linarith only [hTp_le, hTn_le, hd1, hd2, hp_inw, hp_vp', hp_vn', hres_M2]
  have hgap_ae : ∀ᵐ x ∂(P : Measure ℝ), x ≤ -(-g.left) ∨ g.right ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa only [neg_neg] using g.measure_gap)
  obtain ⟨hRp_nn, hRn_nn, hTp_nn, _, _, _, _, _, _⟩ :=
    hP.central_gap_moment_bounds (neg_pos.mpr hu).le hv.le hgap_ae
  have hWo_le_d :
      (Real.sqrt 10 - 1) * centralTPos P g.right +
        (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤ d := by
    have hout := ((boundedSupportGaps P).central_remainder_bounds hP
      (fun i => i.left_lt_right) g hu hv).2
    change supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2 ≤
      (centralTPos P g.right - 2 * g.right * centralRPos P g.right) +
        (centralTNeg P (-g.left) - 2 * (-g.left) * centralRNeg P (-g.left)) at hout
    have hdec := hP.central_gap_defect_decomposition (-g.left) g.right
      (supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2)
    dsimp only at hdec
    have hJ_split : halfAbsMean P * (-g.left + g.right) ^ 2 +
        (supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2) = supportGapJ P := by ring
    rw [hJ_split] at hdec
    change supportGapDefect P = _ at hdec
    have hsq_nn : 0 ≤ halfAbsMean P *
        (Real.sqrt (Real.sqrt 10 + 1) * (-g.left) - Real.sqrt (Real.sqrt 10 - 1) * g.right) ^ 2 :=
      mul_nonneg hP.halfAbsMean_pos.le (sq_nonneg _)
    have hrp_nn : 0 ≤ 2 * g.right * centralRPos P g.right :=
      mul_nonneg (by positivity) hRp_nn
    have hrn_nn : 0 ≤ 2 * (-g.left) * centralRNeg P (-g.left) :=
      mul_nonneg (by linarith only [hu]) hRn_nn
    have hout3 : 0 ≤ 3 * (centralTPos P g.right + centralTNeg P (-g.left) -
        (supportGapJ P - halfAbsMean P * (-g.left + g.right) ^ 2)) := by
      linarith only [hout, hrp_nn, hrn_nn]
    linarith only [hdec, hsq_nn, hout3, hD_le]
  have hWo_le_Tstar :
      (Real.sqrt 10 - 1) * centralTPos P g.right +
        (Real.sqrt 10 + 1) * centralTNeg P (-g.left) ≤
        (Real.sqrt 10 + 1) * (r_I * M2) := by
    have hm := mul_le_mul_of_nonneg_left hTsum_le (show 0 ≤ Real.sqrt 10 + 1 by linarith only [hσ_gt])
    linarith only [hTp_nn, hm]
  exact ⟨hTp_le, hTn_le, hWo_le, hTsum_le, le_min hWo_le_d hWo_le_Tstar⟩

end BerryEsseen
