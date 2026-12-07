module

public import BerryEsseen.Probability.ConditionalVariance
public import BerryEsseen.Analysis.ConditionalMeanK1
public import BerryEsseen.Analysis.BinaryHigherMoments
public import BerryEsseen.Analysis.RadialPricingAndKBounds
public import BerryEsseen.Certificates.SignMassAndKExactCerts

/-!
# Conditional Taylor pricing, moment enclosures, and exact conditional $K_1$ remainder

This file formalizes the conditional Taylor pricing identity (`j:local:re:conditional` in
Lemma `j:local:re:pricing`, `sections/acquisition.tex`) on actual Borel probability
measures `P : ProbabilityMeasure ℝ` satisfying `StandardizedLaw P`, and derives its
downstream manuscript consequences:

1. **Conditional Taylor pricing (`j:local:re:conditional`):**
   for `V = E[X | 1_{X > 0}]` (`signMean P`), `W = X - V` (`signResidual P`), any `j ≥ 2`
   with `E|X|^j < ∞`, and any function `h` constant on `{x > 0}` and `{x ≤ 0}`,
   `E[h (|X|^j - |V|^j)] = E[h W^2 ∑_{k=0}^{j-2} (k + 1) |V|^k |X|^{j - 2 - k}]`.
   Because `signMean P 0 = signCenter P < 0` on `{x ≤ 0}`, `|0| - |signMean P 0| = -signResidual P 0`,
   so the identity holds **unconditionally** even when `P({0}) > 0`.

2. **Variance decomposition and conditional-mean moments:**
   `θ = E[W^2] ∈ [0, 1)`, `E[V^2] = 1 - θ = signGap(P)^2 p (1 - p)`,
   `θ = signGap(P)^2 * signNoiseBudget P`, and exact binary formulas for
   `E[V |V|]`, `E[|V|^3]`, `E[V^3]`, `E[V^4]`, `E[|V|^5]`, and `K_1(V) = -K(p, 1 - θ)`.

3. **Unconditional discharge of conditional pricing premises and cell boxes
   (`j:local:mom:boxes`, `j:local:entry201:m4lower`, `j:local:mom:rho-lower`, `j:local:re:gamma`):**
   - Discharges the pricing hypotheses left explicit in `rho_ge_rhoB_add_nine_twentieths_of_pricing`,
     `mu4_ge_m4LowerBound_of_pricing`, and `eta5_ge_e5LowerBound_of_pricing`.
   - Proves exact `β` identities and bounds (`β ≥ 1 - 2 p - 2 (1 - p) θ`,
     `|β| ≤ b_B + (1 - b_B) Θ`), upper enclosures for `ρ`, `|γ|`, `μ_4`, `η_5`, and the
     signed lower bound `j:local:re:gamma` for `γ`.

4. **Exact conditional-variance $K_1$ remainder (`j:local:entry201:Kexact`, `C65`):**
   proves `K_1(P) + K(p, 1 - θ) = E[W^2 {ε (w_4 - 3 - (3/2) ρ w_3) - (3/2) γ_V w_3}]`
   both unconditionally for the canonical partition sign `partitionSign` (`ε(0) = -1`)
   and under `P({0}) = 0` (`0 ∉ supp P`) for any sign convention `sgn` with `sgn = ±1`
   on `{±x > 0}` (such as `sgn(0) = 0`), together with the certified `[Θ min(0, L), Θ max(0, U)]`
   rectangle enclosure via `C65`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace BerryEsseen

/-! ## Canonical partition sign, conditional mean `V`, residual `W`, and kernel -/

/-- Sign indicator of the canonical partition `{x > 0}` versus `{x ≤ 0}`, assigning `-1` at `0`
so that `partitionSign` is constant on both partition classes and satisfies
`partitionSign x * |x| = x` for every real `x`. -/
def partitionSign (x : ℝ) : ℝ :=
  if 0 < x then 1 else -1

/-- Predicate that `h : ℝ → ℝ` is constant on `{x > 0}` and constant on `{x ≤ 0}`. -/
def IsSignClassConst (h : ℝ → ℝ) : Prop :=
  (∀ x : ℝ, 0 < x → h x = h 1) ∧ (∀ x : ℝ, x ≤ 0 → h x = h 0)

/-- Conditional mean `V = E[X | 1_{X > 0}]` on the canonical `{x > 0}` / `{x ≤ 0}` partition. -/
def signMean (P : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  if 0 < x then Mixture.signCenter P + Mixture.signGap P else Mixture.signCenter P

/-- Conditional residual `W = X - V` around `signMean P`. -/
def signResidual (P : ProbabilityMeasure ℝ) (x : ℝ) : ℝ :=
  x - signMean P x

/-- Positive-side conditional variance `θ_+ = E[W^2; X > 0]`. -/
def posCondVariance (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (signResidual P x) ^ 2 ∂(P : Measure ℝ)

/-- Nonpositive-side conditional variance `θ_- = E[W^2; X ≤ 0]` (including any zero atom). -/
def negCondVariance (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x in (Set.Ioi (0 : ℝ))ᶜ, (signResidual P x) ^ 2 ∂(P : Measure ℝ)

/-- Total conditional variance `θ = E[W^2] = θ_+ + θ_-`. -/
def totalCondVariance (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ x : ℝ, (signResidual P x) ^ 2 ∂(P : Measure ℝ)

/-- Conditional Taylor pricing kernel `∑_{k=0}^{j-2} (k + 1) a^k x^{j - 2 - k}`
appearing in `j:local:re:conditional`. -/
def conditionalPricingKernel (j : ℕ) (a x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (j - 1), ((k : ℝ) + 1) * a ^ k * x ^ (j - 2 - k)

/-- Ceiling polynomial `L_j(v) = ∑_{k=0}^{j-2} (k + 1) v^k R^{j - 2 - k}`
(`sections/acquisition.tex`, line 279). -/
def conditionalPricingCeiling (j : ℕ) (v R : ℝ) : ℝ :=
  conditionalPricingKernel j v R

/-! ## Pointwise algebraic identities for `partitionSign` and `conditionalPricingKernel` -/

theorem isSignClassConst_const (c : ℝ) : IsSignClassConst (fun _ => c) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem isSignClassConst_partitionSign : IsSignClassConst partitionSign := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp [partitionSign, hx]
  · simp [partitionSign, not_lt.mpr hx]

theorem IsSignClassConst.eq_ite {h : ℝ → ℝ} (hh : IsSignClassConst h) (x : ℝ) :
    h x = if 0 < x then h 1 else h 0 := by
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte, hh.1 x hx]
  · simp only [hx, ↓reduceIte, hh.2 x (not_lt.mp hx)]

theorem IsSignClassConst.measurable {h : ℝ → ℝ} (hh : IsSignClassConst h) :
    Measurable h := by
  have heq : h = fun x : ℝ => if 0 < x then h 1 else h 0 := funext hh.eq_ite
  rw [heq]
  exact Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem IsSignClassConst.abs_le {h : ℝ → ℝ} (hh : IsSignClassConst h) (x : ℝ) :
    |h x| ≤ max |h 1| |h 0| := by
  rw [hh.eq_ite x]
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem partitionSign_mul_abs (x : ℝ) : partitionSign x * |x| = x := by
  unfold partitionSign
  by_cases hx : 0 < x
  · simp only [hx, ↓reduceIte, one_mul, abs_of_pos hx]
  · have hxle : x ≤ 0 := not_lt.mp hx
    simp only [hx, ↓reduceIte, abs_of_nonpos hxle]
    ring

theorem partitionSign_sq (x : ℝ) : (partitionSign x) ^ 2 = 1 := by
  unfold partitionSign
  split_ifs <;> norm_num

theorem abs_partitionSign (x : ℝ) : |partitionSign x| = 1 := by
  unfold partitionSign
  split_ifs <;> norm_num

theorem partitionSign_mul_abs_sq (x : ℝ) : partitionSign x * |x| ^ 2 = x * |x| := by
  calc
    partitionSign x * |x| ^ 2 = (partitionSign x * |x|) * |x| := by ring
    _ = x * |x| := by rw [partitionSign_mul_abs]

theorem partitionSign_mul_abs_cube (x : ℝ) : partitionSign x * |x| ^ 3 = x ^ 3 := by
  calc
    partitionSign x * |x| ^ 3 = (partitionSign x * |x|) * |x| ^ 2 := by ring
    _ = x * x ^ 2 := by rw [partitionSign_mul_abs, sq_abs]
    _ = x ^ 3 := by ring

theorem partitionSign_mul_abs_four (x : ℝ) : partitionSign x * |x| ^ 4 = x * |x| ^ 3 := by
  calc
    partitionSign x * |x| ^ 4 = (partitionSign x * |x|) * |x| ^ 3 := by ring
    _ = x * |x| ^ 3 := by rw [partitionSign_mul_abs]

theorem conditionalPricingKernel_two (a x : ℝ) :
    conditionalPricingKernel 2 a x = 1 := by
  unfold conditionalPricingKernel
  simp

theorem conditionalPricingKernel_three (a x : ℝ) :
    conditionalPricingKernel 3 a x = x + 2 * a := by
  unfold conditionalPricingKernel
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast
  ring

theorem conditionalPricingKernel_four (a x : ℝ) :
    conditionalPricingKernel 4 a x = x ^ 2 + 2 * a * x + 3 * a ^ 2 := by
  unfold conditionalPricingKernel
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast
  ring

theorem conditionalPricingKernel_five (a x : ℝ) :
    conditionalPricingKernel 5 a x = x ^ 3 + 2 * a * x ^ 2 + 3 * a ^ 2 * x + 4 * a ^ 3 := by
  unfold conditionalPricingKernel
  simp only [Nat.reduceSub, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  push_cast
  ring

theorem conditionalPricingKernel_nonneg (j : ℕ) {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    0 ≤ conditionalPricingKernel j a x := by
  unfold conditionalPricingKernel
  refine Finset.sum_nonneg fun k _ => ?_
  positivity

theorem conditionalPricingKernel_mono (j : ℕ) {a₁ a₂ x₁ x₂ : ℝ}
    (ha₁ : 0 ≤ a₁) (ha : a₁ ≤ a₂) (hx₁ : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    conditionalPricingKernel j a₁ x₁ ≤ conditionalPricingKernel j a₂ x₂ := by
  unfold conditionalPricingKernel
  refine Finset.sum_le_sum fun k _ => ?_
  have hc : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
  have hpa : a₁ ^ k ≤ a₂ ^ k := pow_le_pow_left₀ ha₁ ha k
  have hpx : x₁ ^ (j - 2 - k) ≤ x₂ ^ (j - 2 - k) := pow_le_pow_left₀ hx₁ hx _
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpa hc) hpx
    (pow_nonneg hx₁ _) (mul_nonneg hc (pow_nonneg (ha₁.trans ha) _))

private theorem pow_sub_pow_sub_linear_aux (m : ℕ) (x a : ℝ) :
    x ^ (2 + m) - a ^ (2 + m) - ((2 + m : ℕ) : ℝ) * a ^ (m + 1) * (x - a) =
      (x - a) ^ 2 * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * a ^ k * x ^ (m - k) := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hsum :
        (∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * a ^ k * x ^ (m + 1 - k)) =
          x * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * a ^ k * x ^ (m - k) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hsub : m + 1 - k = (m - k) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsum, Nat.sub_self, pow_zero, mul_one]
    calc
      x ^ (2 + (m + 1)) - a ^ (2 + (m + 1)) -
          ((2 + (m + 1) : ℕ) : ℝ) * a ^ (m + 1 + 1) * (x - a)
        = x * (x ^ (2 + m) - a ^ (2 + m) - ((2 + m : ℕ) : ℝ) * a ^ (m + 1) * (x - a)) +
            ((m : ℝ) + 1 + 1) * a ^ (m + 1) * (x - a) ^ 2 := by
            push_cast
            simp only [pow_add, pow_one]
            ring
      _ = x * ((x - a) ^ 2 * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * a ^ k * x ^ (m - k)) +
            ((m : ℝ) + 1 + 1) * a ^ (m + 1) * (x - a) ^ 2 := by
            rw [ih]
      _ = (x - a) ^ 2 *
            (x * ∑ k ∈ Finset.range (m + 1), ((k : ℝ) + 1) * a ^ k * x ^ (m - k) +
              (((m + 1 : ℕ) : ℝ) + 1) * a ^ (m + 1)) := by
            push_cast
            ring

/-- Exact polynomial Taylor remainder identity (`j:local:re:conditional`):
for every `j ≥ 2` and all real `x, a`,
`x^j - a^j - j * a^{j-1} * (x - a) = (x - a)^2 * ∑_{k=0}^{j-2} (k + 1) a^k x^{j - 2 - k}`. -/
theorem pow_sub_pow_sub_linear_eq_sq_mul_sum {j : ℕ} (hj : 2 ≤ j) (x a : ℝ) :
    x ^ j - a ^ j - (j : ℝ) * a ^ (j - 1) * (x - a) =
      (x - a) ^ 2 * conditionalPricingKernel j a x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have h1 : 2 + m - 1 = m + 1 := by omega
  have h2 : 2 + m - 2 = m := by omega
  unfold conditionalPricingKernel
  rw [h1, h2]
  exact pow_sub_pow_sub_linear_aux m x a

/-! ## Conditional centering, sign alignment, and Lemma `j:local:re:conditional` -/

theorem probMeasure_coe_eq_measureReal (P : ProbabilityMeasure ℝ) (S : Set ℝ) :
    (P S : ℝ) = (P : Measure ℝ).real S := by
  rw [measureReal_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

theorem probMeasure_coe_eq_toReal (P : ProbabilityMeasure ℝ) (S : Set ℝ) :
    ((P : Measure ℝ) S).toReal = (P S : ℝ) := by
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]

/-- Restriction integral recovered from `partitionComponent` for any measurable set `S`. -/
theorem setIntegral_eq_prob_mul_partitionComponent (P : ProbabilityMeasure ℝ) (S : Set ℝ)
    (f : ℝ → ℝ) :
    (∫ x in S, f x ∂(P : Measure ℝ)) =
      (P S : ℝ) * ∫ x : ℝ, f x ∂(Mixture.partitionComponent P S : Measure ℝ) := by
  rw [← Mixture.mass_smul_partitionComponent P S, integral_smul_nnreal_measure]
  rfl

theorem StandardizedLaw.signMean_pos_of_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {x : ℝ} (hx : 0 < x) :
    0 < signMean P x := by
  unfold signMean
  simp only [hx, ↓reduceIte]
  have heq : Mixture.signCenter P + Mixture.signGap P =
      ∫ y : ℝ, y ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ) := by
    unfold Mixture.signGap
    ring
  rw [heq]
  exact hP.positive_component_mean_pos

theorem StandardizedLaw.signMean_neg_of_nonpos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {x : ℝ} (hx : x ≤ 0) :
    signMean P x < 0 := by
  unfold signMean
  have hn : ¬ (0 < x) := not_lt.mpr hx
  simp only [hn, ↓reduceIte]
  exact hP.nonpositive_component_mean_neg

theorem StandardizedLaw.partitionSign_signMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (x : ℝ) :
    partitionSign (signMean P x) = partitionSign x := by
  by_cases hx : 0 < x
  · have hv : 0 < signMean P x := hP.signMean_pos_of_pos hx
    simp [partitionSign, hx, hv]
  · have hv : signMean P x < 0 := hP.signMean_neg_of_nonpos (not_lt.mp hx)
    simp [partitionSign, hx, not_lt.mpr hv.le]

/-- Even at `x = 0`, `|0| - |signMean P 0| = -signResidual P 0`, so
`|x| - |signMean P x| = partitionSign x * signResidual P x` holds for ALL real `x`. -/
theorem StandardizedLaw.abs_sub_abs_signMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (x : ℝ) :
    |x| - |signMean P x| = partitionSign x * signResidual P x := by
  unfold signResidual
  by_cases hx : 0 < x
  · have hv : 0 < signMean P x := hP.signMean_pos_of_pos hx
    simp [partitionSign, hx, abs_of_pos hx, abs_of_pos hv]
  · have hxle : x ≤ 0 := not_lt.mp hx
    have hv : signMean P x < 0 := hP.signMean_neg_of_nonpos hxle
    unfold partitionSign
    simp only [hx, ↓reduceIte, abs_of_nonpos hxle, abs_of_neg hv]
    ring

/-- Squaring `abs_sub_abs_signMean` gives `(|x| - |signMean P x|)^2 = (signResidual P x)^2`
at every real point `x` (including `x = 0`). -/
theorem StandardizedLaw.abs_sub_abs_signMean_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (x : ℝ) :
    (|x| - |signMean P x|) ^ 2 = (signResidual P x) ^ 2 := by
  rw [hP.abs_sub_abs_signMean x, mul_pow, partitionSign_sq, one_mul]

theorem measurable_signMean (P : ProbabilityMeasure ℝ) : Measurable (signMean P) :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem measurable_signResidual (P : ProbabilityMeasure ℝ) : Measurable (signResidual P) :=
  measurable_id.sub (measurable_signMean P)

theorem measurable_conditionalPricingKernel_signMean (P : ProbabilityMeasure ℝ) (j : ℕ) :
    Measurable (fun x : ℝ => conditionalPricingKernel j |signMean P x| |x|) := by
  unfold conditionalPricingKernel
  refine Finset.measurable_sum _ fun k _ => ?_
  have h1 : Measurable (fun x : ℝ => |signMean P x| ^ k) := by
    simpa only [Real.norm_eq_abs] using (measurable_signMean P).norm.pow_const k
  have h2 : Measurable (fun x : ℝ => |x| ^ (j - 2 - k)) := by
    simpa only [Real.norm_eq_abs] using
      (measurable_id' : Measurable fun x : ℝ => x).norm.pow_const (j - 2 - k)
  exact (measurable_const.mul h1).mul h2

theorem abs_signMean_le (P : ProbabilityMeasure ℝ) (x : ℝ) :
    |signMean P x| ≤ max |Mixture.signCenter P + Mixture.signGap P| |Mixture.signCenter P| := by
  unfold signMean
  split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem integrable_signMean_pow (P : ProbabilityMeasure ℝ) (k : ℕ) :
    Integrable (fun x : ℝ => |signMean P x| ^ k) (P : Measure ℝ) := by
  set M := max |Mixture.signCenter P + Mixture.signGap P| |Mixture.signCenter P|
  refine (integrable_const (M ^ k)).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((measurable_signMean P).norm.pow_const k).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_pow, abs_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_signMean_le P x) k

theorem StandardizedLaw.integrable_signResidual {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (signResidual P) (P : Measure ℝ) := by
  refine hP.integrable_id.sub ?_
  have h1 := integrable_signMean_pow P 1
  refine h1.mono' (measurable_signMean P).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  simp [Real.norm_eq_abs]

theorem StandardizedLaw.integrable_signResidual_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (fun x : ℝ => (signResidual P x) ^ 2) (P : Measure ℝ) := by
  have heq : (fun x : ℝ => (signResidual P x) ^ 2) =
      fun x : ℝ => x ^ 2 - 2 * x * signMean P x + (signMean P x) ^ 2 := by
    funext x; unfold signResidual; ring
  rw [heq]
  set M := max |Mixture.signCenter P + Mixture.signGap P| |Mixture.signCenter P|
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg (Mixture.signCenter P)) (le_max_right _ _)
  have hmid : Integrable (fun x : ℝ => 2 * x * signMean P x) (P : Measure ℝ) := by
    refine (hP.integrable_id.norm.const_mul (2 * M)).mono'
      ((measurable_const.mul measurable_id).mul (measurable_signMean P)).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_eq_abs]
    have hle := abs_signMean_le P x
    calc
      2 * |x| * |signMean P x| ≤ 2 * |x| * M :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 2 * M * |x| := by ring
  have hlast : Integrable (fun x : ℝ => (signMean P x) ^ 2) (P : Measure ℝ) := by
    simpa only [sq_abs] using integrable_signMean_pow P 2
  exact (hP.integrable_sq.sub hmid).add hlast

/-- Conditional residual `W = X - V` has zero integral on `{x > 0}`. -/
theorem StandardizedLaw.setIntegral_signResidual_Ioi {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x in Set.Ioi (0 : ℝ), signResidual P x ∂(P : Measure ℝ)) = 0 := by
  have hcongr : Set.EqOn (signResidual P)
      (fun x : ℝ => x - (Mixture.signCenter P + Mixture.signGap P)) (Set.Ioi 0) := by
    intro x hx
    simp [signResidual, signMean, Set.mem_Ioi.mp hx]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_sub hP.integrable_id.restrict (integrable_const _),
    integral_const, Measure.real, Measure.restrict_apply_univ,
    probMeasure_coe_eq_toReal P (Set.Ioi 0),
    setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0) (fun x => x), smul_eq_mul]
  have hmean : Mixture.signCenter P + Mixture.signGap P =
      ∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ) := by
    unfold Mixture.signGap; ring
  rw [hmean]
  ring

/-- Conditional residual `W = X - V` has zero integral on `{x ≤ 0}` (including any zero atom). -/
theorem StandardizedLaw.setIntegral_signResidual_compl_Ioi {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x in (Set.Ioi (0 : ℝ))ᶜ, signResidual P x ∂(P : Measure ℝ)) = 0 := by
  have hcongr : Set.EqOn (signResidual P)
      (fun x : ℝ => x - Mixture.signCenter P) (Set.Ioi 0)ᶜ := by
    intro x hx
    have hn : ¬ (0 < x) := hx
    simp [signResidual, signMean, hn]
  rw [setIntegral_congr_fun measurableSet_Ioi.compl hcongr,
    integral_sub hP.integrable_id.restrict (integrable_const _),
    integral_const, Measure.real, Measure.restrict_apply_univ,
    probMeasure_coe_eq_toReal P (Set.Ioi 0)ᶜ,
    setIntegral_eq_prob_mul_partitionComponent P (Set.Ioi 0)ᶜ (fun x => x), smul_eq_mul]
  unfold Mixture.signCenter
  ring

/-- Any sign-class-constant multiplier against `signResidual P` integrates to `0`. -/
theorem StandardizedLaw.integral_mul_signResidual_eq_zero {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {g : ℝ → ℝ} (hg : IsSignClassConst g) :
    (∫ x : ℝ, g x * signResidual P x ∂(P : Measure ℝ)) = 0 := by
  have hint : Integrable (fun x : ℝ => g x * signResidual P x) (P : Measure ℝ) := by
    set C := max |g 1| |g 0|
    refine (hP.integrable_signResidual.norm.const_mul C).mono'
      (hg.measurable.mul (measurable_signResidual P)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hg.abs_le x) (abs_nonneg _)
  rw [← integral_add_compl measurableSet_Ioi hint]
  have hpos : Set.EqOn (fun x : ℝ => g x * signResidual P x)
      (fun x : ℝ => g 1 * signResidual P x) (Set.Ioi 0) := by
    intro x hx; dsimp only; rw [hg.1 x hx]
  have hneg : Set.EqOn (fun x : ℝ => g x * signResidual P x)
      (fun x : ℝ => g 0 * signResidual P x) (Set.Ioi 0)ᶜ := by
    intro x hx; dsimp only; rw [hg.2 x (not_lt.mp hx)]
  rw [setIntegral_congr_fun measurableSet_Ioi hpos,
    setIntegral_congr_fun measurableSet_Ioi.compl hneg,
    integral_const_mul, integral_const_mul,
    hP.setIntegral_signResidual_Ioi, hP.setIntegral_signResidual_compl_Ioi]
  ring

/-- Integrability of `h * W^2 * conditionalPricingKernel j |V| |X|` whenever `E[|X|^j] < ∞`. -/
theorem StandardizedLaw.integrable_mul_signResidual_sq_kernel {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {j : ℕ} (hj : 2 ≤ j)
    (hij : Integrable (fun x : ℝ => |x| ^ j) (P : Measure ℝ))
    {h : ℝ → ℝ} (hh : IsSignClassConst h) :
    Integrable (fun x : ℝ => h x * (signResidual P x) ^ 2 *
      conditionalPricingKernel j |signMean P x| |x|) (P : Measure ℝ) := by
  set g : ℝ → ℝ := fun x =>
    h x * (j : ℝ) * |signMean P x| ^ (j - 1) * partitionSign x
  have hg : IsSignClassConst g := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · dsimp [g]; rw [hh.1 x hx]; simp [signMean, partitionSign, hx]
    · dsimp [g]; have hn : ¬ (0 < x) := not_lt.mpr hx; rw [hh.2 x hx]
      simp [signMean, partitionSign, hn]
  have hF_int : Integrable (fun x : ℝ => h x * (|x| ^ j - |signMean P x| ^ j))
      (P : Measure ℝ) := by
    set C := max |h 1| |h 0|
    have hdiff : Integrable (fun x : ℝ => |x| ^ j - |signMean P x| ^ j) (P : Measure ℝ) :=
      hij.sub (integrable_signMean_pow P j)
    refine (hdiff.norm.const_mul C).mono'
      (hh.measurable.mul ((measurable_id.norm.pow_const j).sub
        ((measurable_signMean P).norm.pow_const j))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hh.abs_le x) (abs_nonneg _)
  have hL_int : Integrable (fun x : ℝ => g x * signResidual P x) (P : Measure ℝ) := by
    set C := max |g 1| |g 0|
    refine (hP.integrable_signResidual.norm.const_mul C).mono'
      (hg.measurable.mul (measurable_signResidual P)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hg.abs_le x) (abs_nonneg _)
  have hpt : (fun x : ℝ => h x * (signResidual P x) ^ 2 *
        conditionalPricingKernel j |signMean P x| |x|) =
      fun x : ℝ => h x * (|x| ^ j - |signMean P x| ^ j) - g x * signResidual P x := by
    funext x
    have htaylor := pow_sub_pow_sub_linear_eq_sq_mul_sum hj |x| |signMean P x|
    rw [hP.abs_sub_abs_signMean_sq x, hP.abs_sub_abs_signMean x] at htaylor
    dsimp [g]
    linear_combination -h x * htaylor
  rw [hpt]
  exact hF_int.sub hL_int

/-- **Lemma `j:local:re:pricing`, conditional Taylor identity (`j:local:re:conditional`):**
for every standardized law `P`, every integer `j ≥ 2` with `E[|X|^j] < ∞`, and every
sign-class-constant function `h`,
`E[h (|X|^j - |V|^j)] = E[h W^2 ∑_{k=0}^{j-2} (k + 1) |V|^k |X|^{j - 2 - k}]`.
No central-gap, zero-atom-exclusion, or bounded-support assumption is needed. -/
theorem StandardizedLaw.integral_mul_abs_pow_sub_signMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {j : ℕ} (hj : 2 ≤ j)
    (hij : Integrable (fun x : ℝ => |x| ^ j) (P : Measure ℝ))
    {h : ℝ → ℝ} (hh : IsSignClassConst h) :
    (∫ x : ℝ, h x * (|x| ^ j - |signMean P x| ^ j) ∂(P : Measure ℝ)) =
      ∫ x : ℝ, h x * (signResidual P x) ^ 2 *
        conditionalPricingKernel j |signMean P x| |x| ∂(P : Measure ℝ) := by
  set g : ℝ → ℝ := fun x =>
    h x * (j : ℝ) * |signMean P x| ^ (j - 1) * partitionSign x
  have hg : IsSignClassConst g := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · dsimp [g]; rw [hh.1 x hx]; simp [signMean, partitionSign, hx]
    · dsimp [g]; have hn : ¬ (0 < x) := not_lt.mpr hx; rw [hh.2 x hx]
      simp [signMean, partitionSign, hn]
  have hF_int : Integrable (fun x : ℝ => h x * (|x| ^ j - |signMean P x| ^ j))
      (P : Measure ℝ) := by
    set C := max |h 1| |h 0|
    have hdiff : Integrable (fun x : ℝ => |x| ^ j - |signMean P x| ^ j) (P : Measure ℝ) :=
      hij.sub (integrable_signMean_pow P j)
    refine (hdiff.norm.const_mul C).mono'
      (hh.measurable.mul ((measurable_id.norm.pow_const j).sub
        ((measurable_signMean P).norm.pow_const j))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hh.abs_le x) (abs_nonneg _)
  have hL_int : Integrable (fun x : ℝ => g x * signResidual P x) (P : Measure ℝ) := by
    set C := max |g 1| |g 0|
    refine (hP.integrable_signResidual.norm.const_mul C).mono'
      (hg.measurable.mul (measurable_signResidual P)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hg.abs_le x) (abs_nonneg _)
  have hpt : (fun x : ℝ => h x * (signResidual P x) ^ 2 *
        conditionalPricingKernel j |signMean P x| |x|) =
      fun x : ℝ => h x * (|x| ^ j - |signMean P x| ^ j) - g x * signResidual P x := by
    funext x
    have htaylor := pow_sub_pow_sub_linear_eq_sq_mul_sum hj |x| |signMean P x|
    rw [hP.abs_sub_abs_signMean_sq x, hP.abs_sub_abs_signMean x] at htaylor
    dsimp [g]
    linear_combination -h x * htaylor
  rw [hpt, integral_sub hF_int hL_int, hP.integral_mul_signResidual_eq_zero hg, sub_zero]

/-! ## Conditional variance decomposition and exact moments of `V = signMean P` -/

theorem posCondVariance_nonneg (P : ProbabilityMeasure ℝ) : 0 ≤ posCondVariance P :=
  integral_nonneg fun _ => sq_nonneg _

theorem negCondVariance_nonneg (P : ProbabilityMeasure ℝ) : 0 ≤ negCondVariance P :=
  integral_nonneg fun _ => sq_nonneg _

theorem totalCondVariance_nonneg (P : ProbabilityMeasure ℝ) : 0 ≤ totalCondVariance P :=
  integral_nonneg fun _ => sq_nonneg _

theorem StandardizedLaw.posCondVariance_add_negCondVariance {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    posCondVariance P + negCondVariance P = totalCondVariance P :=
  integral_add_compl measurableSet_Ioi hP.integrable_signResidual_sq

/-- Integral of any function composed with `signMean P` reduces to the two-point weighted sum. -/
theorem integral_comp_signMean (P : ProbabilityMeasure ℝ) (φ : ℝ → ℝ) :
    (∫ x : ℝ, φ (signMean P x) ∂(P : Measure ℝ)) =
      (P (Set.Ioi 0) : ℝ) * φ (Mixture.signCenter P + Mixture.signGap P) +
        (1 - (P (Set.Ioi 0) : ℝ)) * φ (Mixture.signCenter P) := by
  have hint : Integrable (fun x : ℝ => φ (signMean P x)) (P : Measure ℝ) := by
    have heq : (fun x : ℝ => φ (signMean P x)) =
        fun x : ℝ => if 0 < x then φ (Mixture.signCenter P + Mixture.signGap P)
          else φ (Mixture.signCenter P) := by
      funext x; unfold signMean; split_ifs <;> rfl
    rw [heq]
    set M := max |φ (Mixture.signCenter P + Mixture.signGap P)| |φ (Mixture.signCenter P)|
    refine (integrable_const M).mono'
      (Measurable.ite measurableSet_Ioi measurable_const measurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  rw [← integral_add_compl measurableSet_Ioi hint]
  have hpos : Set.EqOn (fun x : ℝ => φ (signMean P x))
      (fun _ => φ (Mixture.signCenter P + Mixture.signGap P)) (Set.Ioi 0) := by
    intro x hx; simp [signMean, Set.mem_Ioi.mp hx]
  have hneg : Set.EqOn (fun x : ℝ => φ (signMean P x))
      (fun _ => φ (Mixture.signCenter P)) (Set.Ioi 0)ᶜ := by
    intro x hx; have hn : ¬ (0 < x) := hx; simp [signMean, hn]
  rw [setIntegral_congr_fun measurableSet_Ioi hpos,
    setIntegral_congr_fun measurableSet_Ioi.compl hneg,
    integral_const, integral_const, Measure.real, Measure.restrict_apply_univ,
    Measure.real, Measure.restrict_apply_univ,
    probMeasure_coe_eq_toReal P (Set.Ioi 0),
    probMeasure_coe_eq_toReal P (Set.Ioi 0)ᶜ]
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hq : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith
  rw [hq, smul_eq_mul, smul_eq_mul]

/-- Exact variance decomposition `E[V^2] = 1 - θ`. -/
theorem StandardizedLaw.integral_signMean_sq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, (signMean P x) ^ 2 ∂(P : Measure ℝ)) = 1 - totalCondVariance P := by
  have h2 := hP.integral_mul_abs_pow_sub_signMean (j := 2) le_rfl
    (by simpa only [sq_abs] using hP.integrable_sq) (isSignClassConst_const 1)
  simp only [one_mul, sq_abs, conditionalPricingKernel_two, mul_one] at h2
  have hV2 : Integrable (fun x : ℝ => (signMean P x) ^ 2) (P : Measure ℝ) := by
    simpa only [sq_abs] using integrable_signMean_pow P 2
  rw [integral_sub hP.integrable_sq hV2, hP.second_moment_one] at h2
  unfold totalCondVariance
  linarith

/-- Identification `1 - θ = signGap(P)^2 * p * (1 - p)`. -/
theorem StandardizedLaw.one_sub_totalCondVariance_eq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    1 - totalCondVariance P =
      (Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) := by
  rw [← hP.integral_signMean_sq, integral_comp_signMean P (fun y => y ^ 2),
    Mixture.signCenter_eq_neg_gap_mul_prob hP]
  ring

/-- Exact bridge between `totalCondVariance P` (`θ`) and `Mixture.signNoiseBudget P` (`s`):
`θ = signGap(P)^2 * s`. -/
theorem StandardizedLaw.totalCondVariance_eq_signGap_sq_mul_budget {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    totalCondVariance P = (Mixture.signGap P) ^ 2 * Mixture.signNoiseBudget P := by
  have hv := Mixture.signGap_sq_mul_variance hP
  have hw : (P (Set.Ioi 0)ᶜ : ℝ) + (P (Set.Ioi 0) : ℝ) = 1 := by
    exact_mod_cast Mixture.partition_masses_add P (Set.Ioi 0) measurableSet_Ioi
  have hq : (P (Set.Ioi 0)ᶜ : ℝ) = 1 - (P (Set.Ioi 0) : ℝ) := by linarith
  rw [hq] at hv
  linarith [hP.one_sub_totalCondVariance_eq, hv]

/-- Strict upper bound `totalCondVariance P < 1` (`1 - θ > 0`) for every standardized law. -/
theorem StandardizedLaw.totalCondVariance_lt_one {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    totalCondVariance P < 1 := by
  have hpos : 0 < 1 - totalCondVariance P := by
    rw [hP.one_sub_totalCondVariance_eq]
    have hp := hP.real_positive_weight_mem_Ioo
    rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
    rcases hp with ⟨hp0, hp1⟩
    have hd := Mixture.signGap_pos hP
    have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp1
    positivity
  linarith

theorem StandardizedLaw.totalCondVariance_mem_Ico {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    totalCondVariance P ∈ Set.Ico (0 : ℝ) 1 :=
  ⟨totalCondVariance_nonneg P, hP.totalCondVariance_lt_one⟩

/-- Conditional-mean magnitudes `|V| = √((1 - θ)(1 - p)/p)` on `{x > 0}` and
`|V| = √((1 - θ) p / (1 - p))` on `{x ≤ 0}`. -/
theorem StandardizedLaw.abs_signMean_pos_eq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {x : ℝ} (hx : 0 < x) :
    |signMean P x| =
      Real.sqrt ((1 - totalCondVariance P) * (1 - (P (Set.Ioi 0) : ℝ)) / (P (Set.Ioi 0) : ℝ)) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hd := Mixture.signGap_pos hP
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  have hv := hP.signMean_pos_of_pos hx
  rw [abs_of_pos hv]
  unfold signMean
  simp only [hx, ↓reduceIte]
  rw [Mixture.signCenter_eq_neg_gap_mul_prob hP, hP.one_sub_totalCondVariance_eq]
  have hlhs : -Mixture.signGap P * (P (Set.Ioi 0) : ℝ) + Mixture.signGap P =
      Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ)) := by ring
  have hrhs : (Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) *
      (1 - (P (Set.Ioi 0) : ℝ)) / (P (Set.Ioi 0) : ℝ) =
      (Mixture.signGap P * (1 - (P (Set.Ioi 0) : ℝ))) ^ 2 := by
    field_simp [hp.1.ne']
  rw [hlhs, hrhs, Real.sqrt_sq (mul_nonneg hd.le hq.le)]

theorem StandardizedLaw.abs_signMean_nonpos_eq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {x : ℝ} (hx : x ≤ 0) :
    |signMean P x| =
      Real.sqrt ((1 - totalCondVariance P) * (P (Set.Ioi 0) : ℝ) / (1 - (P (Set.Ioi 0) : ℝ))) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hd := Mixture.signGap_pos hP
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  have hv := hP.signMean_neg_of_nonpos hx
  rw [abs_of_neg hv]
  unfold signMean
  have hn : ¬ (0 < x) := not_lt.mpr hx
  simp only [hn, ↓reduceIte]
  rw [Mixture.signCenter_eq_neg_gap_mul_prob hP, hP.one_sub_totalCondVariance_eq]
  have hlhs : -(-Mixture.signGap P * (P (Set.Ioi 0) : ℝ)) =
      Mixture.signGap P * (P (Set.Ioi 0) : ℝ) := by ring
  have hrhs : (Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) *
      (P (Set.Ioi 0) : ℝ) / (1 - (P (Set.Ioi 0) : ℝ)) =
      (Mixture.signGap P * (P (Set.Ioi 0) : ℝ)) ^ 2 := by
    field_simp [hq.ne']
  rw [hlhs, hrhs, Real.sqrt_sq (mul_nonneg hd.le hp.1.le)]

/-- Exact signed second moment of `V = signMean P`: `E[V |V|] = (1 - θ)(1 - 2 p)`. -/
theorem StandardizedLaw.integral_signMean_mul_abs {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, signMean P x * |signMean P x| ∂(P : Measure ℝ)) =
      (1 - totalCondVariance P) * (1 - 2 * (P (Set.Ioi 0) : ℝ)) := by
  rw [integral_comp_signMean P (fun y => y * |y|)]
  have hpos : 0 < Mixture.signCenter P + Mixture.signGap P := by
    simpa [signMean] using hP.signMean_pos_of_pos zero_lt_one
  have hneg : Mixture.signCenter P < 0 := hP.nonpositive_component_mean_neg
  rw [abs_of_pos hpos, abs_of_neg hneg, Mixture.signCenter_eq_neg_gap_mul_prob hP,
    hP.one_sub_totalCondVariance_eq]
  ring

/-- Exact third absolute moment of `V = signMean P`: `E[|V|^3] = (1 - θ)^{3/2} ρ_B(p)`. -/
theorem StandardizedLaw.integral_abs_signMean_cube {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, |signMean P x| ^ 3 ∂(P : Measure ℝ)) =
      (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * rhoB (P (Set.Ioi 0) : ℝ) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hd := Mixture.signGap_pos hP
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  have hs : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) := mul_pos hp.1 hq
  have hv_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  rw [integral_comp_signMean P (fun y => |y| ^ 3)]
  have hpos : 0 < Mixture.signCenter P + Mixture.signGap P := by
    simpa [signMean] using hP.signMean_pos_of_pos zero_lt_one
  have hneg : Mixture.signCenter P < 0 := hP.nonpositive_component_mean_neg
  rw [abs_of_pos hpos, abs_of_neg hneg, rpow_three_halves_eq_mul_sqrt hv_nn,
    Mixture.signCenter_eq_neg_gap_mul_prob hP, hP.one_sub_totalCondVariance_eq]
  have hsqrt : Real.sqrt ((Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) *
      (1 - (P (Set.Ioi 0) : ℝ))) =
      Mixture.signGap P * Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by
    have hmul : (Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) =
        (Mixture.signGap P) ^ 2 * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  rw [hsqrt]
  unfold rhoB
  have hden : Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr hs).ne'
  field_simp [hden]
  ring

/-- Exact signed third moment of `V = signMean P`:
`E[V^3] = (1 - θ)^{3/2} * (1 - 2 p) / √(p (1 - p))`. -/
theorem StandardizedLaw.integral_signMean_cube {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)) =
      (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
        ((1 - 2 * (P (Set.Ioi 0) : ℝ)) /
          Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)))) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hd := Mixture.signGap_pos hP
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  have hs : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) := mul_pos hp.1 hq
  have hv_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  rw [integral_comp_signMean P (fun y => y ^ 3), rpow_three_halves_eq_mul_sqrt hv_nn,
    Mixture.signCenter_eq_neg_gap_mul_prob hP, hP.one_sub_totalCondVariance_eq]
  have hsqrt : Real.sqrt ((Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) *
      (1 - (P (Set.Ioi 0) : ℝ))) =
      Mixture.signGap P * Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by
    have hmul : (Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) =
        (Mixture.signGap P) ^ 2 * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  rw [hsqrt]
  have hden : Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr hs).ne'
  field_simp [hden]
  ring

/-- Exact fourth moment of `V = signMean P`: `E[V^4] = (1 - θ)^2 * m4Binary (p (1 - p))`. -/
theorem StandardizedLaw.integral_signMean_four {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, |signMean P x| ^ 4 ∂(P : Measure ℝ)) =
      (1 - totalCondVariance P) ^ 2 *
        m4Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  rw [integral_comp_signMean P (fun y => |y| ^ 4)]
  have hpow4 : ∀ y : ℝ, |y| ^ 4 = y ^ 4 := fun y => by
    calc |y| ^ 4 = (|y| ^ 2) ^ 2 := by ring
      _ = (y ^ 2) ^ 2 := by rw [sq_abs]
      _ = y ^ 4 := by ring
  rw [hpow4, hpow4, Mixture.signCenter_eq_neg_gap_mul_prob hP,
    hP.one_sub_totalCondVariance_eq]
  unfold m4Binary
  field_simp [hp.1.ne', hq.ne']
  ring

/-- Exact fifth absolute moment of `V = signMean P`:
`E[|V|^5] = (1 - θ)^{5/2} * e5Binary (p (1 - p))`. -/
theorem StandardizedLaw.integral_abs_signMean_five {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ x : ℝ, |signMean P x| ^ 5 ∂(P : Measure ℝ)) =
      (1 - totalCondVariance P) ^ (5 / 2 : ℝ) *
        e5Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hd := Mixture.signGap_pos hP
  have hq : 0 < 1 - (P (Set.Ioi 0) : ℝ) := sub_pos.mpr hp.2
  have hs : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) := mul_pos hp.1 hq
  have hv_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  rw [integral_comp_signMean P (fun y => |y| ^ 5)]
  have hpos : 0 < Mixture.signCenter P + Mixture.signGap P := by
    simpa [signMean] using hP.signMean_pos_of_pos zero_lt_one
  have hneg : Mixture.signCenter P < 0 := hP.nonpositive_component_mean_neg
  rw [abs_of_pos hpos, abs_of_neg hneg, rpow_five_halves_eq_sq_mul_sqrt hv_nn]
  unfold e5Binary
  rw [rpow_three_halves_eq_mul_sqrt hs.le, Mixture.signCenter_eq_neg_gap_mul_prob hP,
    hP.one_sub_totalCondVariance_eq]
  have hsqrt : Real.sqrt ((Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) *
      (1 - (P (Set.Ioi 0) : ℝ))) =
      Mixture.signGap P * Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by
    have hmul : (Mixture.signGap P) ^ 2 * (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) =
        (Mixture.signGap P) ^ 2 * ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by ring
    rw [hmul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hd.le]
  rw [hsqrt]
  have hden : Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr hs).ne'
  field_simp [hp.1.ne', hq.ne', hden]
  ring

/-- Measure-level evaluation `K_1(V) = -conditionalMeanK p (1 - θ)` for `V = signMean P`. -/
theorem StandardizedLaw.k1FromMoments_signMean {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    k1FromMoments
      (∫ x : ℝ, signMean P x * |signMean P x| ^ 3 ∂(P : Measure ℝ))
      (∫ x : ℝ, signMean P x * |signMean P x| ∂(P : Measure ℝ))
      (∫ x : ℝ, |signMean P x| ^ 3 ∂(P : Measure ℝ))
      (∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)) =
      -conditionalMeanK (P (Set.Ioi 0) : ℝ) (1 - totalCondVariance P) := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  set p := (P (Set.Ioi 0) : ℝ)
  set b := Mixture.signCenter P + Mixture.signGap P
  set a := -Mixture.signCenter P
  have hb : 0 ≤ b := by
    have hpos : 0 < Mixture.signCenter P + Mixture.signGap P := by
      simpa [signMean] using hP.signMean_pos_of_pos zero_lt_one
    exact hpos.le
  have ha : 0 ≤ a := by
    have hneg : Mixture.signCenter P < 0 := hP.nonpositive_component_mean_neg
    linarith
  have hcenter : p * b = (1 - p) * a := by
    dsimp [a, b]
    rw [Mixture.signCenter_eq_neg_gap_mul_prob hP]
    ring
  have hvar : p * b ^ 2 + (1 - p) * a ^ 2 = 1 - totalCondVariance P := by
    rw [← hP.integral_signMean_sq, integral_comp_signMean P (fun y => y ^ 2)]
    dsimp [a, b, p]
    ring
  rw [integral_comp_signMean P (fun y => y * |y| ^ 3),
    integral_comp_signMean P (fun y => y * |y|),
    integral_comp_signMean P (fun y => |y| ^ 3),
    integral_comp_signMean P (fun y => y ^ 3)]
  have hna : Mixture.signCenter P = -a := by dsimp [a]; ring
  rw [show Mixture.signCenter P + Mixture.signGap P = b from rfl, hna]
  exact twoPoint_k1FromMoments_eq_neg_conditionalMeanK hp ha hb hcenter hvar

/-! ## Helper integrability lemmas for signed powers of `signMean P` -/

theorem integrable_signMean_mul_abs (P : ProbabilityMeasure ℝ) :
    Integrable (fun x : ℝ => signMean P x * |signMean P x|) (P : Measure ℝ) := by
  refine (integrable_signMean_pow P 2).mono'
    ((measurable_signMean P).mul (measurable_signMean P).norm).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  ring_nf
  exact le_rfl

theorem integrable_signMean_cube_signed (P : ProbabilityMeasure ℝ) :
    Integrable (fun x : ℝ => (signMean P x) ^ 3) (P : Measure ℝ) := by
  refine (integrable_signMean_pow P 3).mono'
    ((measurable_signMean P).pow_const 3).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow]

theorem integrable_signMean_mul_abs_cube (P : ProbabilityMeasure ℝ) :
    Integrable (fun x : ℝ => signMean P x * |signMean P x| ^ 3) (P : Measure ℝ) := by
  refine (integrable_signMean_pow P 4).mono'
    ((measurable_signMean P).mul ((measurable_signMean P).norm.pow_const 3)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  ring_nf
  exact le_rfl

/-! ## Discharging pricing premises and whole-cell moment enclosures -/

/-- Exact signed second moment decomposition `β = (1 - θ)(1 - 2 p) + θ_+ - θ_-`. -/
theorem StandardizedLaw.signedSecondMoment_eq_condVariance {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    signedSecondMoment P =
      (1 - totalCondVariance P) * (1 - 2 * (P (Set.Ioi 0) : ℝ)) +
        posCondVariance P - negCondVariance P := by
  have h2 := hP.integral_mul_abs_pow_sub_signMean (j := 2) le_rfl
    (by simpa only [sq_abs] using hP.integrable_sq) isSignClassConst_partitionSign
  simp only [conditionalPricingKernel_two, mul_one] at h2
  have hlhs : (fun x : ℝ => partitionSign x * (|x| ^ 2 - |signMean P x| ^ 2)) =
      fun x : ℝ => x * |x| - signMean P x * |signMean P x| := by
    funext x
    calc
      partitionSign x * (|x| ^ 2 - |signMean P x| ^ 2) =
          partitionSign x * |x| ^ 2 - partitionSign (signMean P x) * |signMean P x| ^ 2 := by
            rw [hP.partitionSign_signMean x]
            ring
      _ = x * |x| - signMean P x * |signMean P x| := by
            rw [partitionSign_mul_abs_sq, partitionSign_mul_abs_sq]
  rw [hlhs, integral_sub hP.integrable_mul_abs (integrable_signMean_mul_abs P),
    hP.integral_signMean_mul_abs] at h2
  have hrhs_int : Integrable (fun x : ℝ => partitionSign x * (signResidual P x) ^ 2)
      (P : Measure ℝ) := by
    refine hP.integrable_signResidual_sq.mono'
      (isSignClassConst_partitionSign.measurable.mul
        ((measurable_signResidual P).pow_const 2)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_partitionSign, one_mul, abs_of_nonneg (sq_nonneg _)]
  rw [← integral_add_compl measurableSet_Ioi hrhs_int] at h2
  have hpos : Set.EqOn (fun x : ℝ => partitionSign x * (signResidual P x) ^ 2)
      (fun x : ℝ => (signResidual P x) ^ 2) (Set.Ioi 0) := by
    intro x hx; simp [partitionSign, Set.mem_Ioi.mp hx]
  have hneg : Set.EqOn (fun x : ℝ => partitionSign x * (signResidual P x) ^ 2)
      (fun x : ℝ => -((signResidual P x) ^ 2)) (Set.Ioi 0)ᶜ := by
    intro x hx; have hn : ¬ (0 < x) := hx; simp [partitionSign, hn]
  rw [setIntegral_congr_fun measurableSet_Ioi hpos,
    setIntegral_congr_fun measurableSet_Ioi.compl hneg, integral_neg] at h2
  change signedSecondMoment P - (1 - totalCondVariance P) * (1 - 2 * (P (Set.Ioi 0) : ℝ)) =
    posCondVariance P + -negCondVariance P at h2
  linarith

/-- Unconditional lower bound `β ≥ 1 - 2 p - 2 (1 - p) θ` (`j:local:mom:boxes`, line 468),
with exact slack `2 * posCondVariance P ≥ 0`. -/
theorem StandardizedLaw.signedSecondMoment_ge {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    1 - 2 * (P (Set.Ioi 0) : ℝ) - 2 * (1 - (P (Set.Ioi 0) : ℝ)) * totalCondVariance P ≤
      signedSecondMoment P := by
  have hid := hP.signedSecondMoment_eq_condVariance
  have hsum := hP.posCondVariance_add_negCondVariance
  have hpos := posCondVariance_nonneg P
  linarith

/-- Unconditional upper bound `β ≤ 1 - 2 p + 2 p θ`, with exact slack `2 * negCondVariance P ≥ 0`. -/
theorem StandardizedLaw.signedSecondMoment_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    signedSecondMoment P ≤
      1 - 2 * (P (Set.Ioi 0) : ℝ) + 2 * (P (Set.Ioi 0) : ℝ) * totalCondVariance P := by
  have hid := hP.signedSecondMoment_eq_condVariance
  have hsum := hP.posCondVariance_add_negCondVariance
  have hneg := negCondVariance_nonneg P
  linarith

/-- Whole-cell enclosure `|β| ≤ b_B + (1 - b_B) Θ` (`j:local:mom:boxes`, line 467). -/
theorem StandardizedLaw.abs_signedSecondMoment_le_of_condVariance {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {bB Theta : ℝ}
    (hbB : |1 - 2 * (P (Set.Ioi 0) : ℝ)| ≤ bB) (hbB_one : bB ≤ 1)
    (hth : totalCondVariance P ≤ Theta) :
    |signedSecondMoment P| ≤ bB + (1 - bB) * Theta := by
  have hid := hP.signedSecondMoment_eq_condVariance
  have hsum := hP.posCondVariance_add_negCondVariance
  have hpos := posCondVariance_nonneg P
  have hneg := negCondVariance_nonneg P
  have h1mth : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  have hdiff : |posCondVariance P - negCondVariance P| ≤ totalCondVariance P := by
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  calc
    |signedSecondMoment P| =
        |(1 - totalCondVariance P) * (1 - 2 * (P (Set.Ioi 0) : ℝ)) +
          (posCondVariance P - negCondVariance P)| := by
          rw [hid]; ring_nf
    _ ≤ |(1 - totalCondVariance P) * (1 - 2 * (P (Set.Ioi 0) : ℝ))| +
          |posCondVariance P - negCondVariance P| := abs_add_le _ _
    _ = (1 - totalCondVariance P) * |1 - 2 * (P (Set.Ioi 0) : ℝ)| +
          |posCondVariance P - negCondVariance P| := by
          rw [abs_mul, abs_of_nonneg h1mth]
    _ ≤ (1 - totalCondVariance P) * bB + totalCondVariance P :=
          add_le_add (mul_le_mul_of_nonneg_left hbB h1mth) hdiff
    _ = bB + (1 - bB) * totalCondVariance P := by ring
    _ ≤ bB + (1 - bB) * Theta := by
          nlinarith

/-- Under an a.e. central gap `(-A, B)`, the conditional means inherit
`E[X | X > 0] ≥ B` and `-E[X | X ≤ 0] ≥ A`, and Lemma `j:local:re:pricing` (`j = 3`)
proves `ρ ≥ (1 - θ)^{3/2} ρ_B(p) + 3 min(A, B) θ` (`j:local:mom:rho-lower`). -/
theorem StandardizedLaw.thirdAbsoluteMoment_ge_of_centralGap {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {A B : ℝ}
    (hgap_pos : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → B ≤ x)
    (hgap_neg : ∀ᵐ x ∂(P : Measure ℝ), x ≤ 0 → x ≤ -A) :
    (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * rhoB (P (Set.Ioi 0) : ℝ) +
      3 * min A B * totalCondVariance P ≤ thirdAbsoluteMoment P := by
  obtain ⟨hp_ne, hq_ne⟩ := hP.sign_partition_masses_ne_zero
  have hmean_pos : B ≤ Mixture.signCenter P + Mixture.signGap P := by
    have heq : Mixture.signCenter P + Mixture.signGap P =
        ∫ x : ℝ, x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ) := by
      unfold Mixture.signGap; ring
    rw [heq]
    have hae : ∀ᵐ x ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ), B ≤ x := by
      rw [Mixture.partitionComponent_eq_inv_mass_smul P (Set.Ioi 0) hp_ne]
      exact Measure.ae_smul_measure
        ((ae_restrict_iff' measurableSet_Ioi).mpr hgap_pos) _
    have hconst : (∫ _ : ℝ, B ∂(Mixture.partitionComponent P (Set.Ioi 0) : Measure ℝ)) = B := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hconst]
    exact integral_mono_ae (integrable_const B)
      (Mixture.integrable_partitionComponent P (Set.Ioi 0) hp_ne hP.integrable_id) hae
  have hmean_neg : Mixture.signCenter P ≤ -A := by
    unfold Mixture.signCenter
    have hae : ∀ᵐ x ∂(Mixture.partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ), x ≤ -A := by
      rw [Mixture.partitionComponent_eq_inv_mass_smul P (Set.Ioi 0)ᶜ hq_ne]
      refine Measure.ae_smul_measure
        ((ae_restrict_iff' measurableSet_Ioi.compl).mpr ?_) _
      filter_upwards [hgap_neg] with x hx hmem
      exact hx (not_lt.mp hmem)
    have hconst : (∫ _ : ℝ, (-A) ∂(Mixture.partitionComponent P (Set.Ioi 0)ᶜ : Measure ℝ)) =
        -A := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hconst]
    exact integral_mono_ae
      (Mixture.integrable_partitionComponent P (Set.Ioi 0)ᶜ hq_ne hP.integrable_id)
      (integrable_const (-A)) hae
  have h3 := hP.integral_mul_abs_pow_sub_signMean (j := 3) (by norm_num)
    hP.integrable_abs_cube (isSignClassConst_const 1)
  have hrhs_int := hP.integrable_mul_signResidual_sq_kernel (j := 3) (by norm_num)
    hP.integrable_abs_cube (isSignClassConst_const 1)
  simp only [one_mul, conditionalPricingKernel_three] at h3 hrhs_int
  rw [integral_sub hP.integrable_abs_cube (integrable_signMean_pow P 3),
    hP.integral_abs_signMean_cube] at h3
  have hae_lower : ∀ᵐ x ∂(P : Measure ℝ),
      3 * min A B * (signResidual P x) ^ 2 ≤
        (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) := by
    filter_upwards [hgap_pos, hgap_neg] with x hxp hxn
    have hsum_ge : 3 * min A B ≤ |x| + 2 * |signMean P x| := by
      by_cases hx : 0 < x
      · have h1 : B ≤ |x| := (hxp hx).trans (le_abs_self x)
        have h2 : B ≤ |signMean P x| := by
          unfold signMean; simp only [hx, ↓reduceIte]
          exact hmean_pos.trans (le_abs_self _)
        have hm : min A B ≤ B := min_le_right A B
        linarith
      · have hxle : x ≤ 0 := not_lt.mp hx
        have h1 : A ≤ |x| := by
          rw [abs_of_nonpos hxle]; linarith [hxn hxle]
        have h2 : A ≤ |signMean P x| := by
          unfold signMean
          simp only [hx, ↓reduceIte]
          have hnc : Mixture.signCenter P < 0 := hP.nonpositive_component_mean_neg
          rw [abs_of_neg hnc]
          linarith
        have hm : min A B ≤ A := min_le_left A B
        linarith
    nlinarith [sq_nonneg (signResidual P x), hsum_ge]
  have hint_le := integral_mono_ae (hP.integrable_signResidual_sq.const_mul (3 * min A B))
    hrhs_int hae_lower
  rw [integral_const_mul] at hint_le
  change 3 * min A B * totalCondVariance P ≤ _ at hint_le
  change thirdAbsoluteMoment P - _ = _ at h3
  linarith

/-- Unconditional measure-level theorem at `j:local:mom:rho-lower` (`C58`), discharging the
pricing premise of `rho_ge_rhoB_add_nine_twentieths_of_pricing` on actual `StandardizedLaw P`. -/
theorem StandardizedLaw.thirdAbsoluteMoment_ge_rhoB_add_nine_twentieths
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc (37 / 100 : ℝ) (47 / 100 : ℝ))
    {A B : ℝ} (hA : 3 / 4 ≤ A) (hB : 21 / 20 ≤ B)
    (hgap_pos : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → B ≤ x)
    (hgap_neg : ∀ᵐ x ∂(P : Measure ℝ), x ≤ 0 → x ≤ -A) :
    rhoB (P (Set.Ioi 0) : ℝ) + (9 / 20 : ℝ) * totalCondVariance P ≤
      thirdAbsoluteMoment P := by
  have hth : totalCondVariance P ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨totalCondVariance_nonneg P, hP.totalCondVariance_lt_one.le⟩
  exact rho_ge_rhoB_add_nine_twentieths_of_pricing hp hth hA hB
    (hP.thirdAbsoluteMoment_ge_of_centralGap hgap_pos hgap_neg)

/-- Unconditional conditional-pricing lower bound `μ_4 ≥ (1 - θ)^2 * m4Binary (p (1 - p))`. -/
theorem StandardizedLaw.fourthMoment_ge_binary_of_integrable {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    (1 - totalCondVariance P) ^ 2 *
        m4Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
      fourthMoment P := by
  have habs4 : (fun x : ℝ => |x| ^ 4) = fun x : ℝ => x ^ 4 := by
    funext x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  have h := hP.integral_mul_abs_pow_sub_signMean (j := 4) (by norm_num)
    (by rwa [habs4]) (isSignClassConst_const 1)
  simp only [one_mul] at h
  rw [integral_sub (by rwa [habs4]) (integrable_signMean_pow P 4),
    hP.integral_signMean_four, habs4] at h
  have hnn : 0 ≤ ∫ x : ℝ, (signResidual P x) ^ 2 *
      conditionalPricingKernel 4 |signMean P x| |x| ∂(P : Measure ℝ) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _)
      (conditionalPricingKernel_nonneg 4 (abs_nonneg _) (abs_nonneg _))
  change fourthMoment P - _ = _ at h
  linarith

/-- Unconditional measure-level theorem for `j:local:entry201:m4lower` (first inequality),
discharging both pricing premises of `mu4_ge_m4LowerBound_of_pricing` on actual `StandardizedLaw P`. -/
theorem StandardizedLaw.fourthMoment_ge_m4LowerBound {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    {s_u Theta : ℝ}
    (hsu_ge : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ s_u)
    (hsu : s_u ≤ 1 / 4)
    (hth : totalCondVariance P ≤ Theta) (hTheta : Theta ≤ 1) :
    max 1 ((1 - Theta) ^ 2 * m4Binary s_u) ≤ fourthMoment P := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hs_pos : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) :=
    mul_pos hp.1 (sub_pos.mpr hp.2)
  exact mu4_ge_m4LowerBound_of_pricing ⟨hs_pos, hsu_ge⟩ hsu hth hTheta
    (hP.one_le_fourthMoment h4) (hP.fourthMoment_ge_binary_of_integrable h4)

/-- Unconditional conditional-pricing lower bound `η_5 ≥ (1 - θ)^{5/2} * e5Binary (p (1 - p))`. -/
theorem StandardizedLaw.fifthAbsoluteMoment_ge_binary_of_integrable {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    (1 - totalCondVariance P) ^ (5 / 2 : ℝ) *
        e5Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
      fifthAbsoluteMoment P := by
  have h := hP.integral_mul_abs_pow_sub_signMean (j := 5) (by norm_num)
    h5 (isSignClassConst_const 1)
  simp only [one_mul] at h
  rw [integral_sub h5 (integrable_signMean_pow P 5), hP.integral_abs_signMean_five] at h
  have hnn : 0 ≤ ∫ x : ℝ, (signResidual P x) ^ 2 *
      conditionalPricingKernel 5 |signMean P x| |x| ∂(P : Measure ℝ) :=
    integral_nonneg fun x => mul_nonneg (sq_nonneg _)
      (conditionalPricingKernel_nonneg 5 (abs_nonneg _) (abs_nonneg _))
  change fifthAbsoluteMoment P - _ = _ at h
  linarith

/-- Unconditional measure-level theorem for `j:local:entry201:m4lower` (second inequality, via `C57`),
discharging the pricing premise of `eta5_ge_e5LowerBound_of_pricing` on actual `StandardizedLaw P`. -/
theorem StandardizedLaw.fifthAbsoluteMoment_ge_e5LowerBound {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    {s_u Theta : ℝ}
    (hsu_ge : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ≤ s_u)
    (hsu : s_u ≤ 1 / 4)
    (hth : totalCondVariance P ≤ Theta) (hTheta : Theta ≤ 1) :
    (1 - Theta) ^ (5 / 2 : ℝ) * e5Binary s_u ≤ fifthAbsoluteMoment P := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hs_pos : 0 < (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) :=
    mul_pos hp.1 (sub_pos.mpr hp.2)
  exact eta5_ge_e5LowerBound_of_pricing ⟨hs_pos, hsu_ge⟩ hsu hth hTheta
    (hP.fifthAbsoluteMoment_ge_binary_of_integrable h5)

/-- On `p ∈ [l, u] ⊆ (0, 1)`, `|signMean P x| ≤ max √((1 - l)/l) √(u/(1 - u))` everywhere on `ℝ`. -/
theorem StandardizedLaw.abs_signMean_le_cellStar {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {l u : ℝ}
    (hl : 0 < l) (hu : u < 1)
    (hp : (P (Set.Ioi 0) : ℝ) ∈ Set.Icc l u) (x : ℝ) :
    |signMean P x| ≤ max (Real.sqrt ((1 - l) / l)) (Real.sqrt (u / (1 - u))) := by
  set p := (P (Set.Ioi 0) : ℝ)
  have hp_pos : 0 < p := lt_of_lt_of_le hl hp.1
  have hq_pos : 0 < 1 - p := by linarith [hp.2, hu]
  have hqu_pos : 0 < 1 - u := sub_pos.mpr hu
  have hv_le : 1 - totalCondVariance P ≤ 1 := by linarith [totalCondVariance_nonneg P]
  by_cases hx : 0 < x
  · rw [hP.abs_signMean_pos_eq hx]
    refine le_trans (Real.sqrt_le_sqrt ?_) (le_max_left _ _)
    calc
      (1 - totalCondVariance P) * (1 - p) / p ≤ 1 * (1 - p) / p := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le hq_pos.le) hp_pos.le
      _ ≤ (1 - l) / l := by
        rw [one_mul, div_le_div_iff₀ hp_pos hl]
        nlinarith [hp.1]
  · rw [hP.abs_signMean_nonpos_eq (not_lt.mp hx)]
    refine le_trans (Real.sqrt_le_sqrt ?_) (le_max_right _ _)
    calc
      (1 - totalCondVariance P) * p / (1 - p) ≤ 1 * p / (1 - p) := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le hp_pos.le) hq_pos.le
      _ ≤ u / (1 - u) := by
        rw [one_mul, div_le_div_iff₀ hq_pos hqu_pos]
        nlinarith [hp.2]

/-- Whole-cell conditional upper bound on `|X|^j - |V|^j` (`j ≥ 2`) under `|X| ≤ R` a.e. -/
theorem StandardizedLaw.abs_integral_mul_abs_pow_sub_signMean_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {j : ℕ} (hj : 2 ≤ j) {R vStar : ℝ} (_hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hvStar : ∀ x : ℝ, |signMean P x| ≤ vStar)
    {h : ℝ → ℝ} (hh : IsSignClassConst h) (hh1 : |h 1| ≤ 1) (hh0 : |h 0| ≤ 1) :
    |∫ x : ℝ, h x * (|x| ^ j - |signMean P x| ^ j) ∂(P : Measure ℝ)| ≤
      conditionalPricingCeiling j vStar R * totalCondVariance P := by
  have hij : Integrable (fun x : ℝ => |x| ^ j) (P : Measure ℝ) :=
    integrable_abs_pow_of_ae_abs_le hsupp j
  have hrhs_int := hP.integrable_mul_signResidual_sq_kernel hj hij hh
  rw [hP.integral_mul_abs_pow_sub_signMean hj hij hh]
  calc
    |∫ x : ℝ, h x * (signResidual P x) ^ 2 *
        conditionalPricingKernel j |signMean P x| |x| ∂(P : Measure ℝ)|
      ≤ ∫ x : ℝ, ‖h x * (signResidual P x) ^ 2 *
          conditionalPricingKernel j |signMean P x| |x|‖ ∂(P : Measure ℝ) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
    _ ≤ ∫ x : ℝ, conditionalPricingCeiling j vStar R * (signResidual P x) ^ 2
          ∂(P : Measure ℝ) := by
          refine integral_mono_ae hrhs_int.norm (hP.integrable_signResidual_sq.const_mul _) ?_
          filter_upwards [hsupp] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (sq_nonneg (signResidual P x)),
            abs_of_nonneg (conditionalPricingKernel_nonneg j (abs_nonneg _) (abs_nonneg _))]
          have hhx : |h x| ≤ 1 := (hh.abs_le x).trans (max_le hh1 hh0)
          have hk : conditionalPricingKernel j |signMean P x| |x| ≤
              conditionalPricingCeiling j vStar R :=
            conditionalPricingKernel_mono j (abs_nonneg _) (hvStar x) (abs_nonneg _) hx
          calc
            |h x| * (signResidual P x) ^ 2 * conditionalPricingKernel j |signMean P x| |x|
              ≤ 1 * (signResidual P x) ^ 2 * conditionalPricingCeiling j vStar R :=
                mul_le_mul (mul_le_mul_of_nonneg_right hhx (sq_nonneg _)) hk
                  (conditionalPricingKernel_nonneg j (abs_nonneg _) (abs_nonneg _))
                  (by positivity)
            _ = conditionalPricingCeiling j vStar R * (signResidual P x) ^ 2 := by ring
    _ = conditionalPricingCeiling j vStar R * totalCondVariance P := by
          rw [integral_const_mul]; rfl

/-- Whole-cell upper bound `ρ ≤ r_B + (L_3(v_*) - r_B) Θ` (`j:local:mom:boxes`, line 466). -/
theorem StandardizedLaw.thirdAbsoluteMoment_le_cellUpper {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R vStar rB Theta : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hvStar : ∀ x : ℝ, |signMean P x| ≤ vStar)
    (hrB : rhoB (P (Set.Ioi 0) : ℝ) ≤ rB)
    (hceil : rB ≤ conditionalPricingCeiling 3 vStar R)
    (hth : totalCondVariance P ≤ Theta) :
    thirdAbsoluteMoment P ≤ rB + (conditionalPricingCeiling 3 vStar R - rB) * Theta := by
  have hb := hP.abs_integral_mul_abs_pow_sub_signMean_le (j := 3) (by norm_num) hR hsupp hvStar
    (isSignClassConst_const 1) (by norm_num) (by norm_num)
  simp only [one_mul] at hb
  rw [integral_sub hP.integrable_abs_cube (integrable_signMean_pow P 3),
    hP.integral_abs_signMean_cube] at hb
  have hdiff : thirdAbsoluteMoment P -
      (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * rhoB (P (Set.Ioi 0) : ℝ) ≤
      conditionalPricingCeiling 3 vStar R * totalCondVariance P := by
    change |thirdAbsoluteMoment P - _| ≤ _ at hb
    exact le_of_abs_le hb
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hrhoB_pos : 0 < rhoB (P (Set.Ioi 0) : ℝ) := rhoB_pos_of_mem_Ioo hp
  have hv_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  have hv_le : 1 - totalCondVariance P ≤ 1 := by linarith [totalCondVariance_nonneg P]
  have hrpow_le : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) ≤ 1 - totalCondVariance P := by
    rw [rpow_three_halves_eq_mul_sqrt hv_nn]
    have hsq : Real.sqrt (1 - totalCondVariance P) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hv_le
    nlinarith
  have hV_le : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * rhoB (P (Set.Ioi 0) : ℝ) ≤
      (1 - totalCondVariance P) * rB := by
    calc
      (1 - totalCondVariance P) ^ (3 / 2 : ℝ) * rhoB (P (Set.Ioi 0) : ℝ)
        ≤ (1 - totalCondVariance P) * rhoB (P (Set.Ioi 0) : ℝ) :=
          mul_le_mul_of_nonneg_right hrpow_le hrhoB_pos.le
      _ ≤ (1 - totalCondVariance P) * rB :=
          mul_le_mul_of_nonneg_left hrB hv_nn
  nlinarith

/-- Whole-cell upper bound `|γ| ≤ g_B + (L_3(v_*) - g_B) Θ` (`j:local:mom:boxes`, line 466). -/
theorem StandardizedLaw.abs_thirdSignedMoment_le_cellUpper {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R vStar gB Theta : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hvStar : ∀ x : ℝ, |signMean P x| ≤ vStar)
    (hgB : |1 - 2 * (P (Set.Ioi 0) : ℝ)| /
        Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤ gB)
    (hceil : gB ≤ conditionalPricingCeiling 3 vStar R)
    (hth : totalCondVariance P ≤ Theta) :
    |thirdSignedMoment P| ≤ gB + (conditionalPricingCeiling 3 vStar R - gB) * Theta := by
  have hb := hP.abs_integral_mul_abs_pow_sub_signMean_le (j := 3) (by norm_num) hR hsupp hvStar
    isSignClassConst_partitionSign
    (by simp [partitionSign]) (by simp [partitionSign])
  have hlhs : (fun x : ℝ => partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3)) =
      fun x : ℝ => x ^ 3 - (signMean P x) ^ 3 := by
    funext x
    calc
      partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3) =
          partitionSign x * |x| ^ 3 - partitionSign (signMean P x) * |signMean P x| ^ 3 := by
            rw [hP.partitionSign_signMean x]; ring
      _ = x ^ 3 - (signMean P x) ^ 3 := by
            rw [partitionSign_mul_abs_cube, partitionSign_mul_abs_cube]
  rw [hlhs, integral_sub hP.integrable_cube (integrable_signMean_cube_signed P)] at hb
  change |thirdSignedMoment P - ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)| ≤ _ at hb
  have hv_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  have hv_le : 1 - totalCondVariance P ≤ 1 := by linarith [totalCondVariance_nonneg P]
  have hrpow_le : (1 - totalCondVariance P) ^ (3 / 2 : ℝ) ≤ 1 - totalCondVariance P := by
    rw [rpow_three_halves_eq_mul_sqrt hv_nn]
    have hsq : Real.sqrt (1 - totalCondVariance P) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hv_le
    nlinarith
  have hV_abs : |∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)| ≤
      (1 - totalCondVariance P) * gB := by
    rw [hP.integral_signMean_cube, abs_mul, abs_div,
      abs_of_nonneg (Real.rpow_nonneg hv_nn _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have hg0 : 0 ≤ |1 - 2 * (P (Set.Ioi 0) : ℝ)| /
        Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) := by positivity
    calc
      (1 - totalCondVariance P) ^ (3 / 2 : ℝ) *
          (|1 - 2 * (P (Set.Ioi 0) : ℝ)| /
            Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))))
        ≤ (1 - totalCondVariance P) *
            (|1 - 2 * (P (Set.Ioi 0) : ℝ)| /
              Real.sqrt ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)))) :=
          mul_le_mul_of_nonneg_right hrpow_le hg0
      _ ≤ (1 - totalCondVariance P) * gB :=
          mul_le_mul_of_nonneg_left hgB hv_nn
  have htri : |thirdSignedMoment P| ≤
      |∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)| +
        |thirdSignedMoment P - ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)| := by
    have heq : thirdSignedMoment P =
        (∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)) +
          (thirdSignedMoment P - ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)) := by ring
    conv_lhs => rw [heq]
    exact abs_add_le _ _
  nlinarith

/-- Whole-cell upper bound `μ_4 ≤ (1 - Θ)^2 b_4 + L_4(v_*) Θ` under the side-condition
`2 b_4 ≤ L_4(v_*)` (`j:local:mom:boxes`, lines 465–467). -/
theorem StandardizedLaw.fourthMoment_le_cellUpper {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R vStar b4 Theta : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hvStar : ∀ x : ℝ, |signMean P x| ≤ vStar)
    (hb4 : m4Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤ b4)
    (hceil : 2 * b4 ≤ conditionalPricingCeiling 4 vStar R)
    (hth : totalCondVariance P ≤ Theta) :
    fourthMoment P ≤ (1 - Theta) ^ 2 * b4 + conditionalPricingCeiling 4 vStar R * Theta := by
  have hb := hP.abs_integral_mul_abs_pow_sub_signMean_le (j := 4) (by norm_num) hR hsupp hvStar
    (isSignClassConst_const 1) (by norm_num) (by norm_num)
  simp only [one_mul] at hb
  have habs4 : (fun x : ℝ => |x| ^ 4) = fun x : ℝ => x ^ 4 := by
    funext x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  rw [integral_sub (by rw [habs4]; exact integrable_fourth_of_ae_abs_le hsupp)
    (integrable_signMean_pow P 4), hP.integral_signMean_four, habs4] at hb
  have hdiff : fourthMoment P -
      (1 - totalCondVariance P) ^ 2 *
        m4Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
      conditionalPricingCeiling 4 vStar R * totalCondVariance P := by
    change |fourthMoment P - _| ≤ _ at hb
    exact le_of_abs_le hb
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hs_mem : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ∈ Set.Ioc 0 (1 / 4) :=
    ⟨mul_pos hp.1 (sub_pos.mpr hp.2), mul_one_sub_le_one_fourth _⟩
  have hb4_pos : 0 ≤ b4 :=
    (zero_le_one.trans (one_le_m4Binary_of_mem_Ioc hs_mem)).trans hb4
  have hth_nn : 0 ≤ totalCondVariance P := totalCondVariance_nonneg P
  have hstep1 : fourthMoment P ≤
      (1 - totalCondVariance P) ^ 2 * b4 +
        conditionalPricingCeiling 4 vStar R * totalCondVariance P := by
    nlinarith [mul_le_mul_of_nonneg_left hb4 (sq_nonneg (1 - totalCondVariance P))]
  have hquad :
      ((1 - Theta) ^ 2 * b4 + conditionalPricingCeiling 4 vStar R * Theta) -
        ((1 - totalCondVariance P) ^ 2 * b4 +
          conditionalPricingCeiling 4 vStar R * totalCondVariance P) =
      (Theta - totalCondVariance P) *
        (conditionalPricingCeiling 4 vStar R -
          (2 - totalCondVariance P - Theta) * b4) := by ring
  have h2le : (2 - totalCondVariance P - Theta) * b4 ≤ 2 * b4 :=
    mul_le_mul_of_nonneg_right (by linarith) hb4_pos
  nlinarith

/-- Whole-cell upper bound `η_5 ≤ (1 - Θ)^2 e_B + L_5(v_*) Θ` under the side-condition
`2 e_B ≤ L_5(v_*)` (`j:local:mom:boxes`, lines 465–468). -/
theorem StandardizedLaw.fifthAbsoluteMoment_le_cellUpper {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {R vStar eB Theta : ℝ} (hR : 0 ≤ R)
    (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hvStar : ∀ x : ℝ, |signMean P x| ≤ vStar)
    (heB : e5Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤ eB)
    (hceil : 2 * eB ≤ conditionalPricingCeiling 5 vStar R)
    (hth : totalCondVariance P ≤ Theta) :
    fifthAbsoluteMoment P ≤
      (1 - Theta) ^ 2 * eB + conditionalPricingCeiling 5 vStar R * Theta := by
  have hb := hP.abs_integral_mul_abs_pow_sub_signMean_le (j := 5) (by norm_num) hR hsupp hvStar
    (isSignClassConst_const 1) (by norm_num) (by norm_num)
  simp only [one_mul] at hb
  rw [integral_sub (integrable_abs_pow_of_ae_abs_le hsupp 5)
    (integrable_signMean_pow P 5), hP.integral_abs_signMean_five] at hb
  have hdiff : fifthAbsoluteMoment P -
      (1 - totalCondVariance P) ^ (5 / 2 : ℝ) *
        e5Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
      conditionalPricingCeiling 5 vStar R * totalCondVariance P := by
    change |fifthAbsoluteMoment P - _| ≤ _ at hb
    exact le_of_abs_le hb
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  have hs_mem : (P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ)) ∈ Set.Ioc 0 (1 / 4) :=
    ⟨mul_pos hp.1 (sub_pos.mpr hp.2), mul_one_sub_le_one_fourth _⟩
  have he5_pos : 0 ≤ e5Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) :=
    (e5Binary_pos_of_mem_Ioc hs_mem).le
  have heB_pos : 0 ≤ eB := he5_pos.trans heB
  have hth_nn : 0 ≤ totalCondVariance P := totalCondVariance_nonneg P
  have hv_nn : 0 ≤ 1 - totalCondVariance P := sub_nonneg.mpr hP.totalCondVariance_lt_one.le
  have hv_le : 1 - totalCondVariance P ≤ 1 := by linarith
  have hrpow_le : (1 - totalCondVariance P) ^ (5 / 2 : ℝ) ≤ (1 - totalCondVariance P) ^ 2 := by
    rw [rpow_five_halves_eq_sq_mul_sqrt hv_nn]
    have hsq : Real.sqrt (1 - totalCondVariance P) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hv_le
    nlinarith [sq_nonneg (1 - totalCondVariance P)]
  have hV_le : (1 - totalCondVariance P) ^ (5 / 2 : ℝ) *
      e5Binary ((P (Set.Ioi 0) : ℝ) * (1 - (P (Set.Ioi 0) : ℝ))) ≤
      (1 - totalCondVariance P) ^ 2 * eB :=
    mul_le_mul hrpow_le heB he5_pos (sq_nonneg _)
  have hquad :
      ((1 - Theta) ^ 2 * eB + conditionalPricingCeiling 5 vStar R * Theta) -
        ((1 - totalCondVariance P) ^ 2 * eB +
          conditionalPricingCeiling 5 vStar R * totalCondVariance P) =
      (Theta - totalCondVariance P) *
        (conditionalPricingCeiling 5 vStar R -
          (2 - totalCondVariance P - Theta) * eB) := by ring
  have h2le : (2 - totalCondVariance P - Theta) * eB ≤ 2 * eB :=
    mul_le_mul_of_nonneg_right (by linarith) heB_pos
  nlinarith

/-- Signed lower bound for `γ = E[X^3]` (`j:local:re:gamma`, `sections/acquisition.tex`, eq. 540):
for `p ≤ u ≤ 1/2`, `θ ≤ Θ ≤ 1`, and `|X| ≤ R` a.e., dropping the nonnegative `{X > 0}`
pricing integral yields
`γ ≥ (1 - Θ)^{3/2} (1 - 2 u) / √(u (1 - u)) - (R + 2 √(u / (1 - u))) Θ`. -/
theorem StandardizedLaw.thirdSignedMoment_ge_cellLower {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) {u R Theta : ℝ}
    (hpu : (P (Set.Ioi 0) : ℝ) ≤ u) (hu : u ≤ 1 / 2)
    (hR : 0 ≤ R) (hsupp : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hth : totalCondVariance P ≤ Theta) (hTheta : Theta ≤ 1) :
    (1 - Theta) ^ (3 / 2 : ℝ) * ((1 - 2 * u) / Real.sqrt (u * (1 - u))) -
        (R + 2 * Real.sqrt (u / (1 - u))) * Theta ≤
      thirdSignedMoment P := by
  have hp := hP.real_positive_weight_mem_Ioo
  rw [← probMeasure_coe_eq_measureReal P (Set.Ioi 0)] at hp
  set p := (P (Set.Ioi 0) : ℝ)
  have hu_pos : 0 < u := lt_of_lt_of_le hp.1 hpu
  have hqu_pos : 0 < 1 - u := by linarith
  have hqp_pos : 0 < 1 - p := by linarith
  have h3 := hP.integral_mul_abs_pow_sub_signMean (j := 3) (by norm_num)
    hP.integrable_abs_cube isSignClassConst_partitionSign
  have hrhs_int := hP.integrable_mul_signResidual_sq_kernel (j := 3) (by norm_num)
    hP.integrable_abs_cube isSignClassConst_partitionSign
  simp only [conditionalPricingKernel_three] at h3 hrhs_int
  have hlhs : (fun x : ℝ => partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3)) =
      fun x : ℝ => x ^ 3 - (signMean P x) ^ 3 := by
    funext x
    calc
      partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3) =
          partitionSign x * |x| ^ 3 - partitionSign (signMean P x) * |signMean P x| ^ 3 := by
            rw [hP.partitionSign_signMean x]; ring
      _ = x ^ 3 - (signMean P x) ^ 3 := by
            rw [partitionSign_mul_abs_cube, partitionSign_mul_abs_cube]
  rw [hlhs, integral_sub hP.integrable_cube (integrable_signMean_cube_signed P),
    ← integral_add_compl measurableSet_Ioi hrhs_int] at h3
  have hpos_nn : 0 ≤ ∫ x in Set.Ioi (0 : ℝ),
      partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) ∂(P : Measure ℝ) := by
    refine setIntegral_nonneg measurableSet_Ioi fun x hx => ?_
    rw [Set.mem_Ioi] at hx
    simp only [partitionSign, hx, ↓reduceIte, one_mul]
    positivity
  have hneg_ge : -(R + 2 * Real.sqrt (u / (1 - u))) * negCondVariance P ≤
      ∫ x in (Set.Ioi (0 : ℝ))ᶜ,
        partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) ∂(P : Measure ℝ) := by
    have hv_le : 1 - totalCondVariance P ≤ 1 := by linarith [totalCondVariance_nonneg P]
    have hae : ∀ᵐ x ∂(P : Measure ℝ).restrict (Set.Ioi (0 : ℝ))ᶜ,
        -(R + 2 * Real.sqrt (u / (1 - u))) * (signResidual P x) ^ 2 ≤
          partitionSign x * (signResidual P x) ^ 2 * (|x| + 2 * |signMean P x|) := by
      rw [ae_restrict_iff' measurableSet_Ioi.compl]
      filter_upwards [hsupp] with x hx hmem
      have hn : ¬ (0 < x) := hmem
      have hxle : x ≤ 0 := not_lt.mp hn
      have hv_bound : |signMean P x| ≤ Real.sqrt (u / (1 - u)) := by
        rw [hP.abs_signMean_nonpos_eq hxle]
        refine Real.sqrt_le_sqrt ?_
        calc
          (1 - totalCondVariance P) * p / (1 - p) ≤ 1 * p / (1 - p) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv_le hp.1.le) hqp_pos.le
          _ ≤ u / (1 - u) := by
            rw [one_mul, div_le_div_iff₀ hqp_pos hqu_pos]
            nlinarith
      unfold partitionSign
      simp only [hn, ↓reduceIte]
      have hsum_le : |x| + 2 * |signMean P x| ≤ R + 2 * Real.sqrt (u / (1 - u)) := by linarith
      nlinarith [sq_nonneg (signResidual P x)]
    have hm := integral_mono_ae
      (hP.integrable_signResidual_sq.restrict.const_mul (-(R + 2 * Real.sqrt (u / (1 - u)))))
      hrhs_int.restrict hae
    rw [integral_const_mul] at hm
    exact hm
  have hneg_le_th : negCondVariance P ≤ Theta := by
    have hsum := hP.posCondVariance_add_negCondVariance
    have hp_nn := posCondVariance_nonneg P
    linarith
  have hV_ge : (1 - Theta) ^ (3 / 2 : ℝ) * ((1 - 2 * u) / Real.sqrt (u * (1 - u))) ≤
      ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ) := by
    rw [hP.integral_signMean_cube]
    have hrpow : (1 - Theta) ^ (3 / 2 : ℝ) ≤ (1 - totalCondVariance P) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hTheta) (by linarith) (by norm_num)
    have hsp_le : p * (1 - p) ≤ u * (1 - u) := mul_one_sub_mono_of_le_half hpu hu
    have hsqrt_le : Real.sqrt (p * (1 - p)) ≤ Real.sqrt (u * (1 - u)) :=
      Real.sqrt_le_sqrt hsp_le
    have hsp_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp.1 hqp_pos)
    have hsu_pos : 0 < Real.sqrt (u * (1 - u)) := Real.sqrt_pos.mpr (mul_pos hu_pos hqu_pos)
    have hrat : (1 - 2 * u) / Real.sqrt (u * (1 - u)) ≤
        (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
      rw [div_le_div_iff₀ hsu_pos hsp_pos]
      have h12u : 0 ≤ 1 - 2 * u := by linarith
      calc
        (1 - 2 * u) * Real.sqrt (p * (1 - p)) ≤ (1 - 2 * u) * Real.sqrt (u * (1 - u)) :=
          mul_le_mul_of_nonneg_left hsqrt_le h12u
        _ ≤ (1 - 2 * p) * Real.sqrt (u * (1 - u)) :=
          mul_le_mul_of_nonneg_right (by linarith) hsu_pos.le
    exact mul_le_mul hrpow hrat
      (div_nonneg (by linarith) hsu_pos.le)
      (Real.rpow_nonneg (sub_nonneg.mpr hP.totalCondVariance_lt_one.le) _)
  have hc_nn : 0 ≤ R + 2 * Real.sqrt (u / (1 - u)) := by positivity
  change thirdSignedMoment P - ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ) = _ at h3
  nlinarith

/-! ## Exact conditional-variance $K_1$ remainder (`j:local:entry201:Kexact`) and `C65` enclosure -/

/-- **Anchor `j:local:entry201:Kexact` (unconditional `partitionSign` version):**
for every standardized law `P` with finite fourth moment,
`K_1(P) + K(p, 1 - θ) = E[W^2 {ε (w_4 - 3 - (3/2) ρ w_3) - (3/2) γ_V w_3}]`
with `ε = partitionSign`, `w_3 = |X| + 2 |V|`, `w_4 = |X|^2 + 2 |V| |X| + 3 |V|^2`,
and `γ_V = E[V^3]`. Holds even when `P({0}) > 0`. -/
theorem StandardizedLaw.k1Moment_add_conditionalMeanK_eq_partitionSign
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    let γV := ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)
    k1Moment P + conditionalMeanK (P (Set.Ioi 0) : ℝ) (1 - totalCondVariance P) =
      ∫ x : ℝ, (signResidual P x) ^ 2 *
        (partitionSign x *
            (conditionalPricingKernel 4 |signMean P x| |x| - 3 -
              (3 / 2 : ℝ) * thirdAbsoluteMoment P *
                conditionalPricingKernel 3 |signMean P x| |x|) -
          (3 / 2 : ℝ) * γV * conditionalPricingKernel 3 |signMean P x| |x|)
        ∂(P : Measure ℝ) := by
  dsimp only
  have habs4 : (fun x : ℝ => |x| ^ 4) = fun x : ℝ => x ^ 4 := by
    funext x
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  have hj4 := hP.integral_mul_abs_pow_sub_signMean (j := 4) (by norm_num)
    (by rwa [habs4]) isSignClassConst_partitionSign
  have hj2 := hP.integral_mul_abs_pow_sub_signMean (j := 2) le_rfl
    (by simpa only [sq_abs] using hP.integrable_sq) isSignClassConst_partitionSign
  have hj3_sgn := hP.integral_mul_abs_pow_sub_signMean (j := 3) (by norm_num)
    hP.integrable_abs_cube isSignClassConst_partitionSign
  have hj3_one := hP.integral_mul_abs_pow_sub_signMean (j := 3) (by norm_num)
    hP.integrable_abs_cube (isSignClassConst_const 1)
  simp only [one_mul, conditionalPricingKernel_two, mul_one] at hj2 hj3_one
  have hlhs4 : (fun x : ℝ => partitionSign x * (|x| ^ 4 - |signMean P x| ^ 4)) =
      fun x : ℝ => x * |x| ^ 3 - signMean P x * |signMean P x| ^ 3 := by
    funext x
    calc
      partitionSign x * (|x| ^ 4 - |signMean P x| ^ 4) =
          partitionSign x * |x| ^ 4 - partitionSign (signMean P x) * |signMean P x| ^ 4 := by
            rw [hP.partitionSign_signMean x]; ring
      _ = x * |x| ^ 3 - signMean P x * |signMean P x| ^ 3 := by
            rw [partitionSign_mul_abs_four, partitionSign_mul_abs_four]
  have hlhs2 : (fun x : ℝ => partitionSign x * (|x| ^ 2 - |signMean P x| ^ 2)) =
      fun x : ℝ => x * |x| - signMean P x * |signMean P x| := by
    funext x
    calc
      partitionSign x * (|x| ^ 2 - |signMean P x| ^ 2) =
          partitionSign x * |x| ^ 2 - partitionSign (signMean P x) * |signMean P x| ^ 2 := by
            rw [hP.partitionSign_signMean x]; ring
      _ = x * |x| - signMean P x * |signMean P x| := by
            rw [partitionSign_mul_abs_sq, partitionSign_mul_abs_sq]
  have hlhs3 : (fun x : ℝ => partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3)) =
      fun x : ℝ => x ^ 3 - (signMean P x) ^ 3 := by
    funext x
    calc
      partitionSign x * (|x| ^ 3 - |signMean P x| ^ 3) =
          partitionSign x * |x| ^ 3 - partitionSign (signMean P x) * |signMean P x| ^ 3 := by
            rw [hP.partitionSign_signMean x]; ring
      _ = x ^ 3 - (signMean P x) ^ 3 := by
            rw [partitionSign_mul_abs_cube, partitionSign_mul_abs_cube]
  rw [hlhs4, integral_sub (integrable_mul_abs_cube_of_fourth h4)
    (integrable_signMean_mul_abs_cube P)] at hj4
  rw [hlhs2, integral_sub hP.integrable_mul_abs (integrable_signMean_mul_abs P)] at hj2
  rw [hlhs3, integral_sub hP.integrable_cube (integrable_signMean_cube_signed P)] at hj3_sgn
  rw [integral_sub hP.integrable_abs_cube (integrable_signMean_pow P 3)] at hj3_one
  have hi4 := hP.integrable_mul_signResidual_sq_kernel (j := 4) (by norm_num)
    (by rwa [habs4]) isSignClassConst_partitionSign
  have hi2 := hP.integrable_mul_signResidual_sq_kernel (j := 2) le_rfl
    (by simpa only [sq_abs] using hP.integrable_sq) isSignClassConst_partitionSign
  simp only [conditionalPricingKernel_two, mul_one] at hi2
  have hi3s := hP.integrable_mul_signResidual_sq_kernel (j := 3) (by norm_num)
    hP.integrable_abs_cube isSignClassConst_partitionSign
  have hi3o := hP.integrable_mul_signResidual_sq_kernel (j := 3) (by norm_num)
    hP.integrable_abs_cube (isSignClassConst_const 1)
  simp only [one_mul] at hi3o
  set γV := ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)
  set ρ := thirdAbsoluteMoment P
  set f4 : ℝ → ℝ := fun x =>
    partitionSign x * (signResidual P x) ^ 2 * conditionalPricingKernel 4 |signMean P x| |x|
  set f2 : ℝ → ℝ := fun x => 3 * (partitionSign x * (signResidual P x) ^ 2)
  set f3s : ℝ → ℝ := fun x =>
    ((3 / 2 : ℝ) * ρ) * (partitionSign x * (signResidual P x) ^ 2 *
      conditionalPricingKernel 3 |signMean P x| |x|)
  set f3o : ℝ → ℝ := fun x =>
    ((3 / 2 : ℝ) * γV) * ((signResidual P x) ^ 2 *
      conditionalPricingKernel 3 |signMean P x| |x|)
  have hf2 : Integrable f2 (P : Measure ℝ) := hi2.const_mul 3
  have hf3s : Integrable f3s (P : Measure ℝ) := hi3s.const_mul ((3 / 2 : ℝ) * ρ)
  have hf3o : Integrable f3o (P : Measure ℝ) := hi3o.const_mul ((3 / 2 : ℝ) * γV)
  have hf42 : Integrable (fun x => f4 x - f2 x) (P : Measure ℝ) := hi4.sub hf2
  have hf423 : Integrable (fun x => (f4 x - f2 x) - f3s x) (P : Measure ℝ) := hf42.sub hf3s
  have hcomb_eq :
      (fun x : ℝ => (signResidual P x) ^ 2 *
        (partitionSign x *
            (conditionalPricingKernel 4 |signMean P x| |x| - 3 -
              (3 / 2 : ℝ) * ρ * conditionalPricingKernel 3 |signMean P x| |x|) -
          (3 / 2 : ℝ) * γV * conditionalPricingKernel 3 |signMean P x| |x|)) =
      fun x : ℝ => ((f4 x - f2 x) - f3s x) - f3o x := by
    funext x; dsimp [f4, f2, f3s, f3o]; ring
  rw [hcomb_eq,
    integral_sub hf423 hf3o,
    integral_sub hf42 hf3s,
    integral_sub hi4 hf2]
  dsimp [f4, f2, f3s, f3o]
  rw [integral_const_mul, integral_const_mul, integral_const_mul,
    ← hj4, ← hj2, ← hj3_sgn, ← hj3_one]
  have hk1V := hP.k1FromMoments_signMean
  dsimp only [γV, ρ] at hk1V ⊢
  unfold k1FromMoments at hk1V
  unfold k1Moment k1FromMoments signedFourthMoment signedSecondMoment
    thirdAbsoluteMoment thirdSignedMoment
  linear_combination hk1V

/-- **Anchor `j:local:entry201:Kexact` (zero-atom-free version, `0 ∉ supp P`):**
when `(P : Measure ℝ) ({0}) = 0`, any sign function `sgn : ℝ → ℝ` equal to `+1` on `(0, ∞)`
and `-1` on `(-∞, 0)` (such as `sgn(0) = 0`) agrees almost everywhere with `partitionSign`,
yielding `j:local:entry201:Kexact` verbatim as written at `sections/acquisition.tex` eq. 516. -/
theorem StandardizedLaw.k1Moment_add_conditionalMeanK_eq_of_no_zero_atom
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (hno0 : (P : Measure ℝ) ({0} : Set ℝ) = 0)
    {sgn : ℝ → ℝ} (hpos : ∀ x : ℝ, 0 < x → sgn x = 1) (hneg : ∀ x : ℝ, x < 0 → sgn x = -1) :
    let γV := ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)
    k1Moment P + conditionalMeanK (P (Set.Ioi 0) : ℝ) (1 - totalCondVariance P) =
      ∫ x : ℝ, (signResidual P x) ^ 2 *
        (sgn x *
            (conditionalPricingKernel 4 |signMean P x| |x| - 3 -
              (3 / 2 : ℝ) * thirdAbsoluteMoment P *
                conditionalPricingKernel 3 |signMean P x| |x|) -
          (3 / 2 : ℝ) * γV * conditionalPricingKernel 3 |signMean P x| |x|)
        ∂(P : Measure ℝ) := by
  dsimp only
  rw [hP.k1Moment_add_conditionalMeanK_eq_partitionSign h4]
  refine integral_congr_ae ?_
  have hae_ne : ∀ᵐ x ∂(P : Measure ℝ), x ≠ 0 := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ x ≠ 0} = ({0} : Set ℝ) := by ext x; simp
    rw [hset]
    exact hno0
  filter_upwards [hae_ne] with x hx
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [hneg x hlt]
    simp [partitionSign, not_lt.mpr hlt.le]
  · exact absurd rfl hx
  · rw [hpos x hgt]
    simp [partitionSign, hgt]

/-- Signwise rewrite of the `j:local:entry201:Kexact` bracket into `kExactKernelPoly`:
on `{x > 0}` it equals `kExactKernelPoly |x| |V x| (ρ + γ_V)`, and on `{x ≤ 0}` it equals
`-kExactKernelPoly |x| |V x| (ρ - γ_V)`. -/
theorem kExact_bracket_eq_kExactKernelPoly (x a ρ γV : ℝ) :
    partitionSign x *
        (conditionalPricingKernel 4 a |x| - 3 -
          (3 / 2 : ℝ) * ρ * conditionalPricingKernel 3 a |x|) -
      (3 / 2 : ℝ) * γV * conditionalPricingKernel 3 a |x| =
      if 0 < x then kExactKernelPoly |x| a (ρ + γV)
      else -kExactKernelPoly |x| a (ρ - γV) := by
  rw [conditionalPricingKernel_three, conditionalPricingKernel_four]
  unfold partitionSign kExactKernelPoly
  split_ifs <;> ring

/-- **Certified rectangle enclosure for `K_1(P) - K_1(V)` via `C65` (`j:local:entry201:Kexact`,
`sections/acquisition.tex`, lines 518–523):**
given signwise support/mean boxes `[B_l, B_u] × [b_l, b_u]` on `{X > 0}` and
`[A_l, A_u] × [a_l, a_u]` on `{X ≤ 0}`, shifted parameter enclosures
`ρ + γ_V ∈ [tPos_l, tPos_u]` and `ρ - γ_V ∈ [tNeg_l, tNeg_u]`, and `totalCondVariance P ≤ Θ`,
`K_1(P) + K(p, 1 - θ)` lies in `[Θ * min 0 L, Θ * max 0 U]` where `L` and `U` are computed
from the certified 5-candidate minimum `kExactRectMin` and 4-corner maximum `kExactRectMax`. -/
theorem StandardizedLaw.k1Moment_add_conditionalMeanK_mem_Icc
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {Bl Bu bl bu Al Au al au tPos_l tPos_u tNeg_l tNeg_u Theta : ℝ}
    (hB_nn : 0 ≤ Bl + 2 * bl) (hA_nn : 0 ≤ Al + 2 * al)
    (hsupp_pos : ∀ᵐ x ∂(P : Measure ℝ), 0 < x → |x| ∈ Set.Icc Bl Bu)
    (hsupp_neg : ∀ᵐ x ∂(P : Measure ℝ), x ≤ 0 → |x| ∈ Set.Icc Al Au)
    (hmean_pos : |Mixture.signCenter P + Mixture.signGap P| ∈ Set.Icc bl bu)
    (hmean_neg : |Mixture.signCenter P| ∈ Set.Icc al au)
    (htPos : thirdAbsoluteMoment P + (∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)) ∈
      Set.Icc tPos_l tPos_u)
    (htNeg : thirdAbsoluteMoment P - (∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)) ∈
      Set.Icc tNeg_l tNeg_u)
    (hth : totalCondVariance P ≤ Theta) :
    let L := min (kExactRectMin Bl Bu bl bu tPos_u) (-kExactRectMax Al Au al au tNeg_l)
    let U := max (kExactRectMax Bl Bu bl bu tPos_l) (-kExactRectMin Al Au al au tNeg_u)
    Theta * min 0 L ≤
        k1Moment P + conditionalMeanK (P (Set.Ioi 0) : ℝ) (1 - totalCondVariance P) ∧
      k1Moment P + conditionalMeanK (P (Set.Ioi 0) : ℝ) (1 - totalCondVariance P) ≤
        Theta * max 0 U := by
  dsimp only
  have hsupp_all : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ max (max 0 Bu) Au := by
    filter_upwards [hsupp_pos, hsupp_neg] with x hxp hxn
    by_cases hx : 0 < x
    · exact (hxp hx).2.trans ((le_max_right 0 Bu).trans (le_max_left _ _))
    · exact (hxn (not_lt.mp hx)).2.trans (le_max_right _ _)
  have h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ) :=
    integrable_fourth_of_ae_abs_le hsupp_all
  set γV := ∫ x : ℝ, (signMean P x) ^ 3 ∂(P : Measure ℝ)
  set ρ := thirdAbsoluteMoment P
  set L := min (kExactRectMin Bl Bu bl bu tPos_u) (-kExactRectMax Al Au al au tNeg_l)
  set U := max (kExactRectMax Bl Bu bl bu tPos_l) (-kExactRectMin Al Au al au tNeg_u)
  set Bfun : ℝ → ℝ := fun x =>
    partitionSign x *
        (conditionalPricingKernel 4 |signMean P x| |x| - 3 -
          (3 / 2 : ℝ) * ρ * conditionalPricingKernel 3 |signMean P x| |x|) -
      (3 / 2 : ℝ) * γV * conditionalPricingKernel 3 |signMean P x| |x|
  have hae_LU : ∀ᵐ x ∂(P : Measure ℝ), L ≤ Bfun x ∧ Bfun x ≤ U := by
    filter_upwards [hsupp_pos, hsupp_neg] with x hxp hxn
    dsimp [Bfun]
    rw [kExact_bracket_eq_kExactKernelPoly]
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte]
      have hx_mem : |x| ∈ Set.Icc Bl Bu := hxp hx
      have ha_mem : |signMean P x| ∈ Set.Icc bl bu := by
        unfold signMean; simp only [hx, ↓reduceIte]; exact hmean_pos
      have hxa : 0 ≤ |x| + 2 * |signMean P x| := by
        linarith [hx_mem.1, ha_mem.1, hB_nn]
      have hlow : L ≤ kExactKernelPoly |x| |signMean P x| (ρ + γV) :=
        (min_le_left _ _).trans
          ((kExactRectMin_le_kExactKernelPoly hx_mem ha_mem).trans
            (kExactKernelPoly_antitone_t hxa htPos.2))
      have hhigh : kExactKernelPoly |x| |signMean P x| (ρ + γV) ≤ U :=
        ((kExactKernelPoly_antitone_t hxa htPos.1).trans
          (kExactKernelPoly_le_rectMax hx_mem ha_mem)).trans (le_max_left _ _)
      exact ⟨hlow, hhigh⟩
    · simp only [hx, ↓reduceIte]
      have hx_mem : |x| ∈ Set.Icc Al Au := hxn (not_lt.mp hx)
      have ha_mem : |signMean P x| ∈ Set.Icc al au := by
        unfold signMean; simp only [hx, ↓reduceIte]; exact hmean_neg
      have hxa : 0 ≤ |x| + 2 * |signMean P x| := by
        linarith [hx_mem.1, ha_mem.1, hA_nn]
      have hlow : L ≤ -kExactKernelPoly |x| |signMean P x| (ρ - γV) := by
        refine (min_le_right _ _).trans (neg_le_neg ?_)
        exact (kExactKernelPoly_antitone_t hxa htNeg.1).trans
          (kExactKernelPoly_le_rectMax hx_mem ha_mem)
      have hhigh : -kExactKernelPoly |x| |signMean P x| (ρ - γV) ≤ U := by
        refine (neg_le_neg ?_).trans (le_max_right _ _)
        exact (kExactRectMin_le_kExactKernelPoly hx_mem ha_mem).trans
          (kExactKernelPoly_antitone_t hxa htNeg.2)
      exact ⟨hlow, hhigh⟩
  have hBfun_meas : Measurable Bfun := by
    dsimp [Bfun]
    have hm4 := measurable_conditionalPricingKernel_signMean P 4
    have hm3 := measurable_conditionalPricingKernel_signMean P 3
    exact (isSignClassConst_partitionSign.measurable.mul
      ((hm4.sub measurable_const).sub (measurable_const.mul hm3))).sub
        (measurable_const.mul hm3)
  have hint_prod : Integrable (fun x : ℝ => (signResidual P x) ^ 2 * Bfun x) (P : Measure ℝ) := by
    set C := max |L| |U|
    refine (hP.integrable_signResidual_sq.const_mul C).mono'
      (((measurable_signResidual P).pow_const 2).mul hBfun_meas).aestronglyMeasurable ?_
    filter_upwards [hae_LU] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have hb_abs : |Bfun x| ≤ C := by
      rw [abs_le]
      exact ⟨by linarith [hx.1, le_abs_self (-L), abs_neg L, le_max_left |L| |U|],
        by linarith [hx.2, le_abs_self U, le_max_right |L| |U|]⟩
    calc
      (signResidual P x) ^ 2 * |Bfun x| ≤ (signResidual P x) ^ 2 * C :=
        mul_le_mul_of_nonneg_left hb_abs (sq_nonneg _)
      _ = C * (signResidual P x) ^ 2 := by ring
  rw [hP.k1Moment_add_conditionalMeanK_eq_partitionSign h4]
  have hlow_int : L * totalCondVariance P ≤
      ∫ x : ℝ, (signResidual P x) ^ 2 * Bfun x ∂(P : Measure ℝ) := by
    have hm := integral_mono_ae (hP.integrable_signResidual_sq.const_mul L) hint_prod
      (by filter_upwards [hae_LU] with x hx
          have hmul := mul_le_mul_of_nonneg_left hx.1 (sq_nonneg (signResidual P x))
          linarith)
    rw [integral_const_mul] at hm
    exact hm
  have hhigh_int : ∫ x : ℝ, (signResidual P x) ^ 2 * Bfun x ∂(P : Measure ℝ) ≤
      U * totalCondVariance P := by
    have hm := integral_mono_ae hint_prod (hP.integrable_signResidual_sq.const_mul U)
      (by filter_upwards [hae_LU] with x hx
          have hmul := mul_le_mul_of_nonneg_left hx.2 (sq_nonneg (signResidual P x))
          linarith)
    rw [integral_const_mul] at hm
    exact hm
  have hth_nn : 0 ≤ totalCondVariance P := totalCondVariance_nonneg P
  have hmin0 : min 0 L ≤ 0 := min_le_left 0 L
  have hminL : min 0 L ≤ L := min_le_right 0 L
  have hmax0 : 0 ≤ max 0 U := le_max_left 0 U
  have hmaxU : U ≤ max 0 U := le_max_right 0 U
  constructor
  · calc
      Theta * min 0 L ≤ totalCondVariance P * min 0 L :=
        mul_le_mul_of_nonpos_right hth hmin0
      _ ≤ totalCondVariance P * L :=
        mul_le_mul_of_nonneg_left hminL hth_nn
      _ = L * totalCondVariance P := by ring
      _ ≤ ∫ x : ℝ, (signResidual P x) ^ 2 * Bfun x ∂(P : Measure ℝ) := hlow_int
  · calc
      ∫ x : ℝ, (signResidual P x) ^ 2 * Bfun x ∂(P : Measure ℝ) ≤
        U * totalCondVariance P := hhigh_int
      _ = totalCondVariance P * U := by ring
      _ ≤ totalCondVariance P * max 0 U :=
        mul_le_mul_of_nonneg_left hmaxU hth_nn
      _ ≤ Theta * max 0 U :=
        mul_le_mul_of_nonneg_right hth hmax0

end BerryEsseen
