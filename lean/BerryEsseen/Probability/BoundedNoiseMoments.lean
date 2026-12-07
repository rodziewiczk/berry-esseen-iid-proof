module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-!
# Moments of bounded independent centered noise

The moment inputs immediately before manuscript equation `dc:tail-loss`.
Independence is mutual independence of the actual summands on one probability
space. Pairwise independence is insufficient for the cubic estimate.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace BerryEsseen.BoundedNoise

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_pow_of_abs_le {X : Ω → ℝ} {B : ℝ}
    (hX : Measurable X) (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (p : ℕ) :
    Integrable (fun ω => X ω ^ p) μ := by
  apply (integrable_const (B ^ p)).mono' (hX.pow_const p).aestronglyMeasurable
  filter_upwards [hB] with ω hω
  simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg (X ω)) hω p

private theorem integrable_mul_powers {X Y : Ω → ℝ} {B D : ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hD : ∀ᵐ ω ∂μ, |Y ω| ≤ D) (p q : ℕ) :
    Integrable (fun ω => X ω ^ p * Y ω ^ q) μ := by
  apply (integrable_pow_of_abs_le hY hD q).bdd_mul (hX.pow_const p).aestronglyMeasurable
  filter_upwards [hB] with ω hω
  simpa only [Real.norm_eq_abs, abs_pow] using pow_le_pow_left₀ (abs_nonneg (X ω)) hω p

omit [IsProbabilityMeasure μ] in
private theorem integral_mul_powers {X Y : Ω → ℝ}
    (hXY : IndepFun X Y μ) (hX : Measurable X) (hY : Measurable Y) (p q : ℕ) :
    (∫ ω, X ω ^ p * Y ω ^ q ∂μ) =
      (∫ ω, X ω ^ p ∂μ) * (∫ ω, Y ω ^ q ∂μ) := by
  exact hXY.integral_fun_comp_mul_comp hX.aemeasurable hY.aemeasurable
    (measurable_id.pow_const p).aestronglyMeasurable (measurable_id.pow_const q).aestronglyMeasurable

/-- Two-variable centered moment identities used in the finite-sum induction.
The two bounds may differ: a partial sum need not have a single summand's bound. -/
theorem independent_add_moments {X Y : Ω → ℝ} {B D : ℝ}
    (hXY : IndepFun X Y μ) (hX : Measurable X) (hY : Measurable Y)
    (hB : ∀ᵐ ω ∂μ, |X ω| ≤ B) (hD : ∀ᵐ ω ∂μ, |Y ω| ≤ D)
    (hX0 : (∫ ω, X ω ∂μ) = 0) (hY0 : (∫ ω, Y ω ∂μ) = 0) :
    (∫ ω, (X ω + Y ω) ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) + (∫ ω, Y ω ^ 2 ∂μ) ∧
    (∫ ω, (X ω + Y ω) ^ 3 ∂μ) = (∫ ω, X ω ^ 3 ∂μ) + (∫ ω, Y ω ^ 3 ∂μ) ∧
    (∫ ω, (X ω + Y ω) ^ 4 ∂μ) = (∫ ω, X ω ^ 4 ∂μ) + (∫ ω, Y ω ^ 4 ∂μ) +
      6 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) := by
  have hx := integrable_pow_of_abs_le hX hB
  have hy := integrable_pow_of_abs_le hY hD
  have hxy := integrable_mul_powers hX hY hB hD
  have hprod := integral_mul_powers hXY hX hY
  have h11 : (∫ ω, X ω * Y ω ∂μ) = 0 := by simpa [hX0, hY0] using hprod 1 1
  have h21 : (∫ ω, X ω ^ 2 * Y ω ∂μ) = 0 := by simpa [hY0] using hprod 2 1
  have h12 : (∫ ω, X ω * Y ω ^ 2 ∂μ) = 0 := by simpa [hX0] using hprod 1 2
  have h31 : (∫ ω, X ω ^ 3 * Y ω ∂μ) = 0 := by simpa [hY0] using hprod 3 1
  have h13 : (∫ ω, X ω * Y ω ^ 3 ∂μ) = 0 := by simpa [hX0] using hprod 1 3
  have hi11 : Integrable (fun ω => X ω * Y ω) μ := by simpa using hxy 1 1
  have hi21 : Integrable (fun ω => X ω ^ 2 * Y ω) μ := by simpa using hxy 2 1
  have hi12 : Integrable (fun ω => X ω * Y ω ^ 2) μ := by simpa using hxy 1 2
  have hi31 : Integrable (fun ω => X ω ^ 3 * Y ω) μ := by simpa using hxy 3 1
  have hi13 : Integrable (fun ω => X ω * Y ω ^ 3) μ := by simpa using hxy 1 3
  constructor
  · have hexp : (fun ω => (X ω + Y ω) ^ 2) =
        (fun ω => (X ω ^ 2 + Y ω ^ 2) + 2 * (X ω * Y ω)) := by funext ω; ring
    have hlin := integral_add ((hx 2).add (hy 2)) (hi11.const_mul 2)
    simp only [Pi.add_apply] at hlin
    rw [hexp, hlin,
      integral_add (hx 2) (hy 2), integral_const_mul, h11]
    ring

  constructor
  · have hexp : (fun ω => (X ω + Y ω) ^ 3) =
        (fun ω => (X ω ^ 3 + Y ω ^ 3) +
          (3 * (X ω ^ 2 * Y ω) + 3 * (X ω * Y ω ^ 2))) := by funext ω; ring
    have hlin := integral_add ((hx 3).add (hy 3)) ((hi21.const_mul 3).add (hi12.const_mul 3))
    simp only [Pi.add_apply] at hlin
    rw [hexp, hlin,
      integral_add (hx 3) (hy 3), integral_add (hi21.const_mul 3) (hi12.const_mul 3),
      integral_const_mul, integral_const_mul, h21, h12]
    ring
  · have hexp : (fun ω => (X ω + Y ω) ^ 4) =
        (fun ω => (X ω ^ 4 + Y ω ^ 4) +
          ((4 * (X ω ^ 3 * Y ω) + 4 * (X ω * Y ω ^ 3)) +
            6 * (X ω ^ 2 * Y ω ^ 2))) := by funext ω; ring
    have hlin := integral_add ((hx 4).add (hy 4))
      (((hi31.const_mul 4).add (hi13.const_mul 4)).add ((hxy 2 2).const_mul 6))
    have hlin2 := integral_add ((hi31.const_mul 4).add (hi13.const_mul 4)) ((hxy 2 2).const_mul 6)
    simp only [Pi.add_apply] at hlin hlin2
    rw [hexp, hlin, integral_add (hx 4) (hy 4), hlin2,
      integral_add (hi31.const_mul 4) (hi13.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, h31, h13, hprod 2 2]
    ring


private theorem single_third_bound {X : Ω → ℝ} {A : ℝ}
    (hX : Measurable X) (hA : 0 ≤ A) (hB : ∀ᵐ ω ∂μ, |X ω| ≤ A) :
    |∫ ω, X ω ^ 3 ∂μ| ≤ A * ∫ ω, X ω ^ 2 ∂μ := by
  have hmono := integral_mono_ae (integrable_pow_of_abs_le hX hB 3).norm
    ((integrable_pow_of_abs_le hX hB 2).const_mul A) (show
      ∀ᵐ ω ∂μ, ‖X ω ^ 3‖ ≤ A * X ω ^ 2 from by
    filter_upwards [hB] with ω hω
    calc
      ‖X ω ^ 3‖ = |X ω| * X ω ^ 2 := by
        rw [Real.norm_eq_abs, abs_pow, pow_succ, sq_abs]
        ring
      _ ≤ A * X ω ^ 2 := mul_le_mul hω le_rfl (sq_nonneg _) hA)
  rw [integral_const_mul] at hmono
  have hn : |∫ ω, X ω ^ 3 ∂μ| ≤ ∫ ω, ‖X ω ^ 3‖ ∂μ := by
    simpa only [Real.norm_eq_abs] using (norm_integral_le_integral_norm (fun ω => X ω ^ 3))
  exact hn.trans hmono

private theorem single_fourth_bound {X : Ω → ℝ} {A : ℝ}
    (hX : Measurable X) (hB : ∀ᵐ ω ∂μ, |X ω| ≤ A) :
    (∫ ω, X ω ^ 4 ∂μ) ≤ A ^ 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have hmono := integral_mono_ae (integrable_pow_of_abs_le hX hB 4)
    ((integrable_pow_of_abs_le hX hB 2).const_mul (A ^ 2)) (show
      ∀ᵐ ω ∂μ, X ω ^ 4 ≤ A ^ 2 * X ω ^ 2 from by
    filter_upwards [hB] with ω hω
    have hs := pow_le_pow_left₀ (abs_nonneg (X ω)) hω 2
    simp only [sq_abs] at hs
    have hp := mul_le_mul_of_nonneg_right hs (sq_nonneg (X ω))
    nlinarith only [hp])
  simpa only [integral_const_mul] using hmono

omit [IsProbabilityMeasure μ] in
private theorem sum_abs_bound {ι : Type*} (U : ι → Ω → ℝ) {A : ℝ}
    (hB : ∀ i, ∀ᵐ ω ∂μ, |U i ω| ≤ A) (s : Finset ι) :
    ∀ᵐ ω ∂μ, |∑ i ∈ s, U i ω| ≤ (s.card : ℝ) * A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    filter_upwards [hB i, ih] with ω hω hs
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    calc
      |U i ω + ∑ j ∈ s, U j ω| ≤ |U i ω| + |∑ j ∈ s, U j ω| := abs_add_le _ _
      _ ≤ A + (s.card : ℝ) * A := add_le_add hω hs
      _ = ((s.card + 1 : ℕ) : ℝ) * A := by push_cast; ring

/-- The noise moments for an actual finite mutually independent centered family.

The family need not be identically distributed. The constant `A` bounds each
summand, not the whole sum. Empty sums and zero variances are included. The
integrability conclusion is proved for every natural power, not assumed.
-/
theorem independent_sum_moments {ι : Type*} (U : ι → Ω → ℝ) (s : Finset ι) {A : ℝ}
    (hInd : iIndepFun U μ) (hMeas : ∀ i, Measurable (U i))
    (hMean : ∀ i, (∫ ω, U i ω ∂μ) = 0) (hA : 0 ≤ A)
    (hBound : ∀ i, ∀ᵐ ω ∂μ, |U i ω| ≤ A) :
    let W := fun ω => ∑ i ∈ s, U i ω
    (∫ ω, W ω ∂μ) = 0 ∧
    (∀ p : ℕ, Integrable (fun ω => W ω ^ p) μ) ∧
    |∫ ω, W ω ^ 3 ∂μ| ≤ A * (∫ ω, W ω ^ 2 ∂μ) ∧
    (∫ ω, W ω ^ 4 ∂μ) ≤ A ^ 2 * (∫ ω, W ω ^ 2 ∂μ) +
      3 * (∫ ω, W ω ^ 2 ∂μ) ^ 2 := by
  classical
  dsimp only
  have hSm (r : Finset ι) : Measurable (fun ω => ∑ i ∈ r, U i ω) :=
    r.measurable_sum (fun i _ => hMeas i)
  have hSb := sum_abs_bound U hBound
  have hSint (r : Finset ι) := integrable_pow_of_abs_le (hSm r) (hSb r)
  have hSmean (r : Finset ι) : (∫ ω, ∑ i ∈ r, U i ω ∂μ) = 0 := by
    rw [integral_finsetSum r (fun i _ => by
      simpa only [pow_one] using integrable_pow_of_abs_le (hMeas i) (hBound i) 1)]
    simp only [hMean, Finset.sum_const_zero]
  refine ⟨hSmean s, hSint s, ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hpair : IndepFun (U i) (fun ω => ∑ j ∈ s, U j ω) μ := by
      have heq : (∑ j ∈ s, U j) = (fun ω => ∑ j ∈ s, U j ω) := by
        funext ω
        simp only [Finset.sum_apply]
      rw [← heq]
      exact (hInd.indepFun_finsetSum_of_notMem hMeas hi).symm
    have hmom := independent_add_moments hpair (hMeas i) (hSm s)
      (hBound i) (hSb s) (hMean i) (hSmean s)
    have hthree := single_third_bound (hMeas i) hA (hBound i)
    have hfour := single_fourth_bound (hMeas i) (hBound i)
    simp only [Finset.sum_insert hi]
    rw [hmom.1, hmom.2.1, hmom.2.2]
    constructor
    · calc
        |(∫ ω, U i ω ^ 3 ∂μ) + (∫ ω, (∑ j ∈ s, U j ω) ^ 3 ∂μ)| ≤
            |∫ ω, U i ω ^ 3 ∂μ| + |∫ ω, (∑ j ∈ s, U j ω) ^ 3 ∂μ| := abs_add_le _ _
        _ ≤ A * (∫ ω, U i ω ^ 2 ∂μ) + A * (∫ ω, (∑ j ∈ s, U j ω) ^ 2 ∂μ) :=
          add_le_add hthree ih.1
        _ = A * ((∫ ω, U i ω ^ 2 ∂μ) + (∫ ω, (∑ j ∈ s, U j ω) ^ 2 ∂μ)) := by ring
    · nlinarith only [hfour, ih.2, sq_nonneg (∫ ω, U i ω ^ 2 ∂μ)]


end BerryEsseen.BoundedNoise
