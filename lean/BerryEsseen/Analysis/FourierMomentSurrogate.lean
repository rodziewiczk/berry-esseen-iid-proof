module

public import BerryEsseen.Analysis.FourierAnchoredCharFun

/-!
# Common Moment Surrogate (`j:fourier:surrogate`)

This module formalizes Lemma `j:fourier:surrogate` and its cell-level and compensated-skewness
corollaries (`sections/fourier.tex`, lines 1803–1849) on arbitrary `StandardizedLaw P`,
retaining full generality with respect to atoms at `0` (`(P : Measure ℝ) {0} ≥ 0`):

1. **Monotonicity of `surrogateB`:**
   `StrictAnti surrogateB` and `Antitone surrogateB` on `ℝ`.
2. **Pair-law integrability and same-sign cubic excess identity (`line 1829`):**
   - `StandardizedLaw.integrable_abs_sub_cube_pairLaw`: `p ↦ |p.1 - p.2| ^ 3` is integrable on
     `pairLaw P`.
   - `StandardizedLaw.absFirstMoment_sub_surrogateEta_eq`:
     `absFirstMoment P - surrogateEta P = ∫ p in {0 < p.1 * p.2}, min |p.1| |p.2| * (p.1 - p.2)^2 ∂pairLaw P`.
3. **Unconditional Lemma `j:fourier:surrogate` (`lines 1806–1809`):**
   `surrogateEta P ≤ absFirstMoment P`, `absFirstMoment P ≤ 1`,
   `absFirstMoment P ≤ surrogateZeta P`,
   `2 / absFirstMoment P ≤ thirdAbsoluteMoment P + surrogateZeta P`,
   `surrogateB (thirdAbsoluteMoment P) ≤ surrogateZeta P`,
   `thirdSignedMoment P ^ 2 + surrogateZeta P ^ 2 ≤ thirdAbsoluteMoment P ^ 2`, and
   `36 * (marginalCharFun P u).im ^ 2 ≤ u ^ 6 * (thirdAbsoluteMoment P ^ 2 - surrogateZeta P ^ 2)`
   for all `u : ℝ`.
4. **Bounded-support refinements (`lines 1810–1815, 1830–1833`):**
   Under `∀ᵐ x ∂P, |x| ≤ R` (`1 ≤ R` derived automatically via `hP.one_le_support_radius`):
   - `(absFirstMoment P * (thirdAbsoluteMoment P + surrogateZeta P) - 2) / R ≤ absFirstMoment P - surrogateEta P`,
   - `surrogateEta P ≤ surrogateB (thirdAbsoluteMoment P) + max 0 (R - Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) ^ 2 / (4 * R)`,
   - corollaries for `R ≤ Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)` and `R ≤ 3`.
5. **Cell-level and `compensatedSkewCapG` consequences (`lines 1836–1839, 1849`).**
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Linear-combination integral helpers and `surrogateB` monotonicity -/

private theorem integral_lin2_surrogate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (c₁ c₂ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) := by
  rw [integral_add (h₁.const_mul c₁) (h₂.const_mul c₂),
    integral_const_mul, integral_const_mul]

private theorem integral_lin3_surrogate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (c₁ c₂ c₃ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) := by
  have h12 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x) μ :=
    (h₁.const_mul c₁).add (h₂.const_mul c₂)
  rw [integral_add h12 (h₃.const_mul c₃), integral_lin2_surrogate h₁ h₂, integral_const_mul]

private theorem integral_lin4_surrogate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ : α → ℝ} (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) (c₁ c₂ c₃ c₄ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) +
        c₃ * (∫ x, f₃ x ∂μ) + c₄ * (∫ x, f₄ x ∂μ) := by
  have h123 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x) μ :=
    ((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)
  rw [integral_add h123 (h₄.const_mul c₄), integral_lin3_surrogate h₁ h₂ h₃, integral_const_mul]

private theorem integral_lin6_surrogate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ f₃ f₄ f₅ f₆ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ)
    (h₄ : Integrable f₄ μ) (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ)
    (c₁ c₂ c₃ c₄ c₅ c₆ : ℝ) :
    (∫ x, (c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x + c₆ * f₆ x) ∂μ) =
      c₁ * (∫ x, f₁ x ∂μ) + c₂ * (∫ x, f₂ x ∂μ) + c₃ * (∫ x, f₃ x ∂μ) +
        c₄ * (∫ x, f₄ x ∂μ) + c₅ * (∫ x, f₅ x ∂μ) + c₆ * (∫ x, f₆ x ∂μ) := by
  have h1234 : Integrable (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x) μ :=
    (((h₁.const_mul c₁).add (h₂.const_mul c₂)).add (h₃.const_mul c₃)).add (h₄.const_mul c₄)
  have h12345 : Integrable
      (fun x => c₁ * f₁ x + c₂ * f₂ x + c₃ * f₃ x + c₄ * f₄ x + c₅ * f₅ x) μ :=
    h1234.add (h₅.const_mul c₅)
  rw [integral_add h12345 (h₆.const_mul c₆), integral_add h1234 (h₅.const_mul c₅),
    integral_lin4_surrogate h₁ h₂ h₃ h₄, integral_const_mul, integral_const_mul]

/-- `surrogateB r = (√(r^2 + 8) - r) / 2` is strictly decreasing on `ℝ`. -/
theorem strictAnti_surrogateB : StrictAnti surrogateB := by
  intro s t hst
  have hbs_pos : 0 < surrogateB s := surrogateB_pos s
  have hbt_pos : 0 < surrogateB t := surrogateB_pos t
  have hs_eq : surrogateB s * (s + surrogateB s) = 2 := surrogateB_mul_add s
  have ht_eq : surrogateB t * (t + surrogateB t) = 2 := surrogateB_mul_add t
  have ht_sum_pos : 0 < t + surrogateB t := by
    nlinarith [ht_eq, hbt_pos]
  have hden_pos : 0 < t + surrogateB s + surrogateB t := by linarith
  have hprod : (surrogateB s - surrogateB t) * (t + surrogateB s + surrogateB t) =
      surrogateB s * (t - s) := by
    linear_combination hs_eq - ht_eq
  have hrhs_pos : 0 < surrogateB s * (t - s) := mul_pos hbs_pos (sub_pos.mpr hst)
  rw [← hprod] at hrhs_pos
  have hdiff_pos : 0 < surrogateB s - surrogateB t :=
    pos_of_mul_pos_left hrhs_pos hden_pos.le
  linarith

/-- `surrogateB` is antitone on `ℝ`. -/
theorem antitone_surrogateB : Antitone surrogateB :=
  strictAnti_surrogateB.antitone

/-- Strict positivity `0 < absFirstMoment P` for every `StandardizedLaw P`. -/
theorem StandardizedLaw.absFirstMoment_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 0 < absFirstMoment P := by
  unfold absFirstMoment
  linarith [hP.halfAbsMean_pos]

/-- Strict positivity `0 < surrogateZeta P` for every `StandardizedLaw P`. -/
theorem StandardizedLaw.surrogateZeta_pos {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 0 < surrogateZeta P := by
  unfold surrogateZeta
  obtain ⟨ha, hb⟩ := hP.pos_and_neg_secondMoment_pos
  have hm := hP.halfAbsMean_pos
  positivity

/-! ## 2. Pair-law integrability and same-sign cubic excess identity -/

/-- `p ↦ |p.1 - p.2| ^ 3` is integrable on `pairLaw P` for every `StandardizedLaw P`. -/
theorem StandardizedLaw.integrable_abs_sub_cube_pairLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ 3) (pairLaw P) := by
  unfold pairLaw
  have hdom : Integrable
      (fun p : ℝ × ℝ => 1 * (|p.1| ^ 3 * (1 : ℝ)) + 3 * (p.1 ^ 2 * |p.2|) +
        3 * (|p.1| * p.2 ^ 2) + 1 * ((1 : ℝ) * |p.2| ^ 3))
      ((P : Measure ℝ).prod (P : Measure ℝ)) :=
    ((((hP.integrable_abs_cube.mul_prod (integrable_const 1)).const_mul 1).add
      ((hP.integrable_sq.mul_prod hP.integrable_abs).const_mul 3)).add
      ((hP.integrable_abs.mul_prod hP.integrable_sq).const_mul 3)).add
      (((integrable_const 1).mul_prod hP.integrable_abs_cube).const_mul 1)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
  have htri : |p.1 - p.2| ≤ |p.1| + |p.2| := abs_sub p.1 p.2
  calc
    |p.1 - p.2| ^ 3 ≤ (|p.1| + |p.2|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) htri 3
    _ = |p.1| ^ 3 + 3 * (|p.1| ^ 2 * |p.2|) + 3 * (|p.1| * |p.2| ^ 2) + |p.2| ^ 3 := by ring
    _ = 1 * (|p.1| ^ 3 * (1 : ℝ)) + 3 * (p.1 ^ 2 * |p.2|) +
        3 * (|p.1| * p.2 ^ 2) + 1 * ((1 : ℝ) * |p.2| ^ 3) := by
      rw [sq_abs, sq_abs]
      ring

/-- Identity `∫ |p.1 - p.2|^3 ∂pairLaw P = 2 * (thirdAbsoluteMoment P + surrogateEta P)`. -/
theorem StandardizedLaw.integral_abs_sub_cube_pairLaw {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    (∫ p : ℝ × ℝ, |p.1 - p.2| ^ 3 ∂pairLaw P) =
      2 * (thirdAbsoluteMoment P + surrogateEta P) := by
  let _ := hP
  unfold surrogateEta
  ring

private theorem pointwise_sameSign_cubic_excess (x y : ℝ) :
    ((x - y) ^ 2 * (|x| + |y|) - |x - y| ^ 3) / 2 =
      Set.indicator {p : ℝ × ℝ | 0 < p.1 * p.2}
        (fun p : ℝ × ℝ => min |p.1| |p.2| * (p.1 - p.2) ^ 2) (x, y) := by
  by_cases hxy : 0 < x * y
  · have hmem : (x, y) ∈ {p : ℝ × ℝ | 0 < p.1 * p.2} := hxy
    rw [Set.indicator_of_mem hmem]
    have hprod_abs : |x| * |y| = x * y := by
      rw [← abs_mul, abs_of_pos hxy]
    have hsq_eq : (x - y) ^ 2 = (|x| - |y|) ^ 2 := by
      calc
        (x - y) ^ 2 = x ^ 2 - 2 * (x * y) + y ^ 2 := by ring
        _ = |x| ^ 2 - 2 * (|x| * |y|) + |y| ^ 2 := by rw [sq_abs, sq_abs, hprod_abs]
        _ = (|x| - |y|) ^ 2 := by ring
    have habs_eq : |x - y| = |(|x| - |y|)| := by
      have h1 : |x - y| = Real.sqrt ((x - y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      have h2 : |(|x| - |y|)| = Real.sqrt ((|x| - |y|) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      rw [h1, h2, hsq_eq]
    have hmin : (|x| + |y| - |(|x| - |y|)|) / 2 = min |x| |y| := by
      rcases le_total |x| |y| with hle | hge
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
        ring
      · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hge)]
        ring
    calc
      ((x - y) ^ 2 * (|x| + |y|) - |x - y| ^ 3) / 2 =
          ((x - y) ^ 2 * (|x| + |y|) - |x - y| ^ 2 * |x - y|) / 2 := by ring
      _ = (x - y) ^ 2 * ((|x| + |y| - |(|x| - |y|)|) / 2) := by
        rw [sq_abs (x - y), habs_eq]
        ring
      _ = min |x| |y| * (x - y) ^ 2 := by rw [hmin]; ring
  · have hnmem : (x, y) ∉ {p : ℝ × ℝ | 0 < p.1 * p.2} := hxy
    rw [Set.indicator_of_notMem hnmem]
    have hle : x * y ≤ 0 := not_lt.mp hxy
    have hprod_abs : |x| * |y| = -(x * y) := by
      rw [← abs_mul, abs_of_nonpos hle]
    have hsq_eq : (x - y) ^ 2 = (|x| + |y|) ^ 2 := by
      calc
        (x - y) ^ 2 = x ^ 2 - 2 * (x * y) + y ^ 2 := by ring
        _ = |x| ^ 2 + 2 * (|x| * |y|) + |y| ^ 2 := by
          rw [sq_abs, sq_abs, hprod_abs]; ring
        _ = (|x| + |y|) ^ 2 := by ring
    have habs_eq : |x - y| = |x| + |y| := by
      have h1 : |x - y| = Real.sqrt ((x - y) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      have h2 : |x| + |y| = Real.sqrt ((|x| + |y|) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
      rw [h1, hsq_eq, ← h2]
    rw [hsq_eq, habs_eq]
    ring

private theorem measurableSet_sameSignEvent :
    MeasurableSet {p : ℝ × ℝ | 0 < p.1 * p.2} := by
  have heq : {p : ℝ × ℝ | 0 < p.1 * p.2} =
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∪ (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio,
      mul_pos_iff]
  rw [heq]
  exact (measurableSet_Ioi.prod measurableSet_Ioi).union
    (measurableSet_Iio.prod measurableSet_Iio)

/-- **Exact same-sign cubic excess identity (`sections/fourier.tex`, line 1829):**
for every `StandardizedLaw P` (allowing atoms at `0`),
`absFirstMoment P - surrogateEta P = ∫ p in {0 < p.1 * p.2}, min |p.1| |p.2| * (p.1 - p.2)^2 ∂pairLaw P`. -/
theorem StandardizedLaw.absFirstMoment_sub_surrogateEta_eq {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    absFirstMoment P - surrogateEta P =
      ∫ p in {p : ℝ × ℝ | 0 < p.1 * p.2}, min |p.1| |p.2| * (p.1 - p.2) ^ 2 ∂pairLaw P := by
  set Q := pairLaw P
  have hexp_major : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * (|p.1| + |p.2|)) =
      fun p : ℝ × ℝ =>
        1 * (|p.1| ^ 3 * (1 : ℝ)) + 1 * (p.1 ^ 2 * |p.2|) +
        (-2) * ((p.1 * |p.1|) * p.2) + (-2) * (p.1 * (p.2 * |p.2|)) +
        1 * (|p.1| * p.2 ^ 2) + 1 * ((1 : ℝ) * |p.2| ^ 3) := by
    funext ⟨x, y⟩
    have hx3 : x ^ 2 * |x| = |x| ^ 3 := by rw [← sq_abs x]; ring
    have hy3 : y ^ 2 * |y| = |y| ^ 3 := by rw [← sq_abs y]; ring
    calc
      (x - y) ^ 2 * (|x| + |y|) =
          x ^ 2 * |x| + x ^ 2 * |y| - 2 * (x * |x| * y) - 2 * (x * (y * |y|)) +
            |x| * y ^ 2 + y ^ 2 * |y| := by ring
      _ = 1 * (|x| ^ 3 * (1 : ℝ)) + 1 * (x ^ 2 * |y|) +
          (-2) * ((x * |x|) * y) + (-2) * (x * (y * |y|)) +
          1 * (|x| * y ^ 2) + 1 * ((1 : ℝ) * |y| ^ 3) := by
        rw [hx3, hy3]; ring
  have hi1 : Integrable (fun p : ℝ × ℝ => |p.1| ^ 3 * (1 : ℝ)) Q :=
    hP.integrable_abs_cube.mul_prod (integrable_const 1)
  have hi2 : Integrable (fun p : ℝ × ℝ => p.1 ^ 2 * |p.2|) Q :=
    hP.integrable_sq.mul_prod hP.integrable_abs
  have hi3 : Integrable (fun p : ℝ × ℝ => (p.1 * |p.1|) * p.2) Q :=
    hP.integrable_mul_abs.mul_prod hP.integrable_id
  have hi4 : Integrable (fun p : ℝ × ℝ => p.1 * (p.2 * |p.2|)) Q :=
    hP.integrable_id.mul_prod hP.integrable_mul_abs
  have hi5 : Integrable (fun p : ℝ × ℝ => |p.1| * p.2 ^ 2) Q :=
    hP.integrable_abs.mul_prod hP.integrable_sq
  have hi6 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * |p.2| ^ 3) Q :=
    (integrable_const 1).mul_prod hP.integrable_abs_cube
  have hint_major : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * (|p.1| + |p.2|)) Q := by
    rw [hexp_major]
    exact (((((hi1.const_mul 1).add (hi2.const_mul 1)).add (hi3.const_mul (-2))).add
      (hi4.const_mul (-2))).add (hi5.const_mul 1)).add (hi6.const_mul 1)
  have heval_major : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * (|p.1| + |p.2|) ∂Q) =
      2 * thirdAbsoluteMoment P + 2 * absFirstMoment P := by
    dsimp [Q, pairLaw] at hi1 hi2 hi3 hi4 hi5 hi6 ⊢
    rw [hexp_major, integral_lin6_surrogate hi1 hi2 hi3 hi4 hi5 hi6,
      integral_prod_mul (fun x => |x| ^ 3) (fun _ => (1 : ℝ)),
      integral_prod_mul (fun x => x ^ 2) (fun y => |y|),
      integral_prod_mul (fun x => x * |x|) (fun y => y),
      integral_prod_mul (fun x => x) (fun y => y * |y|),
      integral_prod_mul (fun x => |x|) (fun y => y ^ 2),
      integral_prod_mul (fun _ => (1 : ℝ)) (fun y => |y| ^ 3),
      integral_const, probReal_univ, smul_eq_mul, mul_one,
      hP.second_moment_one, hP.mean_zero, ← hP.absFirstMoment_eq_integral_abs]
    change 1 * (thirdAbsoluteMoment P * 1) + 1 * (1 * absFirstMoment P) +
        (-2) * ((∫ x : ℝ, x * |x| ∂(P : Measure ℝ)) * 0) +
        (-2) * (0 * (∫ y : ℝ, y * |y| ∂(P : Measure ℝ))) +
        1 * (absFirstMoment P * 1) + 1 * (1 * thirdAbsoluteMoment P) = _
    ring
  have hfun_eq : (fun p : ℝ × ℝ =>
      Set.indicator {p : ℝ × ℝ | 0 < p.1 * p.2}
        (fun p : ℝ × ℝ => min |p.1| |p.2| * (p.1 - p.2) ^ 2) p) =
      fun p : ℝ × ℝ => (1 / 2 : ℝ) * ((p.1 - p.2) ^ 2 * (|p.1| + |p.2|)) +
        (-1 / 2 : ℝ) * |p.1 - p.2| ^ 3 := by
    funext ⟨x, y⟩
    rw [← pointwise_sameSign_cubic_excess x y]
    ring
  rw [← integral_indicator measurableSet_sameSignEvent, hfun_eq,
    integral_lin2_surrogate hint_major hP.integrable_abs_sub_cube_pairLaw,
    heval_major]
  unfold surrogateEta
  ring

/-! ## 3. Unconditional Lemma `j:fourier:surrogate` -/

/-- `surrogateEta P ≤ absFirstMoment P` (`η ≤ h`, `sections/fourier.tex`, line 1806). -/
theorem StandardizedLaw.surrogateEta_le_absFirstMoment {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    surrogateEta P ≤ absFirstMoment P := by
  have hnn : 0 ≤ ∫ p in {p : ℝ × ℝ | 0 < p.1 * p.2},
      min |p.1| |p.2| * (p.1 - p.2) ^ 2 ∂pairLaw P :=
    integral_nonneg fun p => mul_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
  linarith [hP.absFirstMoment_sub_surrogateEta_eq]

/-- `absFirstMoment P ≤ 1` (`h ≤ 1`, `sections/fourier.tex`, line 1806). -/
theorem StandardizedLaw.absFirstMoment_le_one {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    absFirstMoment P ≤ 1 := by
  unfold absFirstMoment
  linarith [hP.four_mul_halfAbsMean_sq_le.2]

/-- `absFirstMoment P ≤ surrogateZeta P` (`h ≤ ζ`, `sections/fourier.tex`, line 1806). -/
theorem StandardizedLaw.absFirstMoment_le_surrogateZeta {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    absFirstMoment P ≤ surrogateZeta P := by
  unfold absFirstMoment surrogateZeta
  have hm := hP.halfAbsMean_pos
  rw [le_div_iff₀ hm]
  nlinarith [hP.halfAbsMean_sq_le_second_prod]

/-- `2 / absFirstMoment P ≤ thirdAbsoluteMoment P + surrogateZeta P`
(`ρ + ζ ≥ 2 / h`, `sections/fourier.tex`, line 1806). -/
theorem StandardizedLaw.two_div_absFirstMoment_le_add_surrogateZeta {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    2 / absFirstMoment P ≤ thirdAbsoluteMoment P + surrogateZeta P := by
  unfold absFirstMoment surrogateZeta
  set m := halfAbsMean P
  set A := posSecondMoment P
  set B := negSecondMoment P
  have hm : 0 < m := hP.halfAbsMean_pos
  have hAB : A + B = 1 := posSecondMoment_add_negSecondMoment hP
  have hb_sum : posThirdMoment P + negThirdMoment P = thirdAbsoluteMoment P :=
    posThirdMoment_add_negThirdMoment hP
  have hA2 : A ^ 2 ≤ m * posThirdMoment P := hP.posSecondMoment_sq_le
  have hB2 : B ^ 2 ≤ m * negThirdMoment P := hP.negSecondMoment_sq_le
  have h1 : 1 ≤ m * thirdAbsoluteMoment P + 2 * A * B := by
    calc
      (1 : ℝ) = (A + B) ^ 2 := by rw [hAB]; norm_num
      _ = A ^ 2 + B ^ 2 + 2 * A * B := by ring
      _ ≤ m * posThirdMoment P + m * negThirdMoment P + 2 * A * B := by linarith
      _ = m * thirdAbsoluteMoment P + 2 * A * B := by rw [← hb_sum]; ring
  have hdiv : 2 / (2 * m) = 1 / m := by field_simp [hm.ne']
  rw [hdiv, div_le_iff₀ hm]
  calc
    (1 : ℝ) ≤ m * thirdAbsoluteMoment P + 2 * A * B := h1
    _ = (thirdAbsoluteMoment P + 2 * A * B / m) * m := by field_simp [hm.ne']

/-- `surrogateB (thirdAbsoluteMoment P) ≤ surrogateZeta P`
(`ζ ≥ b(ρ)`, `sections/fourier.tex`, line 1807). -/
theorem StandardizedLaw.surrogateB_le_surrogateZeta {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    surrogateB (thirdAbsoluteMoment P) ≤ surrogateZeta P := by
  set ρ := thirdAbsoluteMoment P
  set ζ := surrogateZeta P
  set h := absFirstMoment P
  set b := surrogateB ρ
  have hh_pos : 0 < h := hP.absFirstMoment_pos
  have hζ_pos : 0 < ζ := hP.surrogateZeta_pos
  have hb_pos : 0 < b := surrogateB_pos ρ
  have hρ_ge : 1 ≤ ρ := hP.thirdAbsoluteMoment_ge_one
  have hh_le_ζ : h ≤ ζ := hP.absFirstMoment_le_surrogateZeta
  have h2_le_h : 2 ≤ h * (ρ + ζ) := by
    have hd := hP.two_div_absFirstMoment_le_add_surrogateZeta
    rwa [div_le_iff₀ hh_pos, mul_comm] at hd
  have h2_le_ζ : 2 ≤ ζ * (ρ + ζ) := by
    have hρζ_nn : 0 ≤ ρ + ζ := by linarith
    exact h2_le_h.trans (mul_le_mul_of_nonneg_right hh_le_ζ hρζ_nn)
  have hb_eq : b * (ρ + b) = 2 := surrogateB_mul_add ρ
  have hprod_nn : 0 ≤ (ζ - b) * (ρ + ζ + b) := by
    calc
      (0 : ℝ) ≤ ζ * (ρ + ζ) - b * (ρ + b) := by linarith
      _ = (ζ - b) * (ρ + ζ + b) := by ring
  have hsum_pos : 0 < ρ + ζ + b := by linarith
  have hdiff_nn : 0 ≤ ζ - b := nonneg_of_mul_nonneg_left hprod_nn hsum_pos
  linarith

/-- `thirdSignedMoment P ^ 2 + surrogateZeta P ^ 2 ≤ thirdAbsoluteMoment P ^ 2`
(`γ^2 + ζ^2 ≤ ρ^2`, `sections/fourier.tex`, line 1807). -/
theorem StandardizedLaw.thirdSignedMoment_sq_add_surrogateZeta_sq_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    thirdSignedMoment P ^ 2 + surrogateZeta P ^ 2 ≤ thirdAbsoluteMoment P ^ 2 := by
  unfold surrogateZeta
  set m := halfAbsMean P
  set A := posSecondMoment P
  set B := negSecondMoment P
  set b_pos := posThirdMoment P
  set b_neg := negThirdMoment P
  have hm : 0 < m := hP.halfAbsMean_pos
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hsum : b_pos + b_neg = thirdAbsoluteMoment P := posThirdMoment_add_negThirdMoment hP
  have hdiff : b_pos - b_neg = thirdSignedMoment P := posThirdMoment_sub_negThirdMoment hP
  have hA2 : A ^ 2 ≤ m * b_pos := hP.posSecondMoment_sq_le
  have hB2 : B ^ 2 ≤ m * b_neg := hP.negSecondMoment_sq_le
  have hprod : 4 * A ^ 2 * B ^ 2 ≤ m ^ 2 * (thirdAbsoluteMoment P ^ 2 - thirdSignedMoment P ^ 2) := by
    have h1 : A ^ 2 * B ^ 2 ≤ (m * b_pos) * (m * b_neg) :=
      mul_le_mul hA2 hB2 (sq_nonneg B) (le_trans (sq_nonneg A) hA2)
    calc
      4 * A ^ 2 * B ^ 2 = 4 * (A ^ 2 * B ^ 2) := by ring
      _ ≤ 4 * ((m * b_pos) * (m * b_neg)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = m ^ 2 * ((b_pos + b_neg) ^ 2 - (b_pos - b_neg) ^ 2) := by ring
      _ = m ^ 2 * (thirdAbsoluteMoment P ^ 2 - thirdSignedMoment P ^ 2) := by rw [hsum, hdiff]
  have hζ2 : (2 * A * B / m) ^ 2 ≤ thirdAbsoluteMoment P ^ 2 - thirdSignedMoment P ^ 2 := by
    rw [div_pow, div_le_iff₀ hm2]
    calc
      (2 * A * B) ^ 2 = 4 * A ^ 2 * B ^ 2 := by ring
      _ ≤ (thirdAbsoluteMoment P ^ 2 - thirdSignedMoment P ^ 2) * m ^ 2 := by linarith
  linarith

private theorem minkowski_r2_setIntegral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) {F₁ F₂ G : α → ℝ}
    (hF₁ : IntegrableOn F₁ s μ) (hF₂ : IntegrableOn F₂ s μ) (hG : IntegrableOn G s μ)
    (hG_nn : ∀ z ∈ s, 0 ≤ G z)
    (hsq : ∀ z ∈ s, F₁ z ^ 2 + F₂ z ^ 2 ≤ G z ^ 2) :
    (∫ z in s, F₁ z ∂μ) ^ 2 + (∫ z in s, F₂ z ∂μ) ^ 2 ≤ (∫ z in s, G z ∂μ) ^ 2 := by
  set I₁ := ∫ z in s, F₁ z ∂μ
  set I₂ := ∫ z in s, F₂ z ∂μ
  set J := ∫ z in s, G z ∂μ
  by_cases hI : I₁ ^ 2 + I₂ ^ 2 = 0
  · rw [hI]
    exact sq_nonneg J
  · have hI_nn : 0 ≤ I₁ ^ 2 + I₂ ^ 2 := by positivity
    have hI_pos : 0 < I₁ ^ 2 + I₂ ^ 2 := lt_of_le_of_ne hI_nn (Ne.symm hI)
    set N := Real.sqrt (I₁ ^ 2 + I₂ ^ 2)
    have hN_pos : 0 < N := Real.sqrt_pos.mpr hI_pos
    set c₁ := I₁ / N
    set c₂ := I₂ / N
    have hc_unit : c₁ ^ 2 + c₂ ^ 2 = 1 := by
      dsimp [c₁, c₂, N]
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hI_nn, div_self hI_pos.ne']
    have hlin_le : ∫ z in s, (c₁ * F₁ z + c₂ * F₂ z) ∂μ ≤ J := by
      refine setIntegral_mono_on ((hF₁.const_mul c₁).add (hF₂.const_mul c₂)) hG hs fun z hz => ?_
      have hcs : (c₁ * F₁ z + c₂ * F₂ z) ^ 2 ≤ G z ^ 2 := by
        have hdiff : 0 ≤ (c₁ * F₂ z - c₂ * F₁ z) ^ 2 := sq_nonneg _
        calc
          (c₁ * F₁ z + c₂ * F₂ z) ^ 2 ≤
              (c₁ * F₁ z + c₂ * F₂ z) ^ 2 + (c₁ * F₂ z - c₂ * F₁ z) ^ 2 := by linarith
          _ = (c₁ ^ 2 + c₂ ^ 2) * (F₁ z ^ 2 + F₂ z ^ 2) := by ring
          _ = F₁ z ^ 2 + F₂ z ^ 2 := by rw [hc_unit, one_mul]
          _ ≤ G z ^ 2 := hsq z hz
      have habs : |c₁ * F₁ z + c₂ * F₂ z| ≤ G z := by
        have h1 : |c₁ * F₁ z + c₂ * F₂ z| = Real.sqrt ((c₁ * F₁ z + c₂ * F₂ z) ^ 2) :=
          (Real.sqrt_sq_eq_abs _).symm
        have h2 : G z = Real.sqrt (G z ^ 2) := (Real.sqrt_sq (hG_nn z hz)).symm
        rw [h1, h2]
        exact Real.sqrt_le_sqrt hcs
      exact (le_abs_self _).trans habs
    rw [integral_lin2_surrogate hF₁ hF₂] at hlin_le
    change c₁ * I₁ + c₂ * I₂ ≤ J at hlin_le
    have hN_le_J : N ≤ J := by
      have heq : c₁ * I₁ + c₂ * I₂ = N := by
        dsimp [c₁, c₂]
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
        have hN2 : I₁ * I₁ + I₂ * I₂ = N ^ 2 := by
          rw [← sq, ← sq]
          exact (Real.sq_sqrt hI_nn).symm
        rw [hN2]
        field_simp [hN_pos.ne']
      linarith
    calc
      I₁ ^ 2 + I₂ ^ 2 = N ^ 2 := (Real.sq_sqrt hI_nn).symm
      _ ≤ J ^ 2 := pow_le_pow_left₀ hN_pos.le hN_le_J 2

/-- **Frequency-uniform imaginary surrogate bound (`sections/fourier.tex`, line 1809):**
for every `StandardizedLaw P` (allowing atoms at `0`) and **all** `u : ℝ`,
`36 * (marginalCharFun P u).im ^ 2 ≤ u ^ 6 * (thirdAbsoluteMoment P ^ 2 - surrogateZeta P ^ 2)`. -/
theorem StandardizedLaw.thirtySix_mul_im_marginalCharFun_sq_le {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) (u : ℝ) :
    36 * (marginalCharFun P u).im ^ 2 ≤
      u ^ 6 * (thirdAbsoluteMoment P ^ 2 - surrogateZeta P ^ 2) := by
  set Q := (P : Measure ℝ).prod (P : Measure ℝ)
  set E := Set.Ioi (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)
  set μp := (P : Measure ℝ).restrict (Set.Ioi (0 : ℝ))
  set μn := (P : Measure ℝ).restrict (Set.Iio (0 : ℝ))
  have hE_meas : MeasurableSet E := measurableSet_Ioi.prod measurableSet_Iio
  have hm : 0 < halfAbsMean P := hP.halfAbsMean_pos
  have hm2 : 0 < halfAbsMean P ^ 2 := sq_pos_of_pos hm
  have hint_sin : Integrable (fun x : ℝ => Real.sin (u * x)) (P : Measure ℝ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  let F₁ : ℝ × ℝ → ℝ := fun z => (|u| ^ 3 * 2) * (z.1 ^ 2 * z.2 ^ 2)
  let F₂ : ℝ × ℝ → ℝ :=
    fun z => 6 * (Real.sin (u * z.1) * (-z.2)) + 6 * (z.1 * Real.sin (u * z.2))
  let G : ℝ × ℝ → ℝ :=
    fun z => |u| ^ 3 * (|z.1| ^ 3 * (-z.2)) + |u| ^ 3 * (z.1 * |z.2| ^ 3)
  have hF₁_prod : Integrable F₁ (μp.prod μn) :=
    (hP.integrable_sq.restrict.mul_prod hP.integrable_sq.restrict).const_mul _
  have hF₂_prod : Integrable F₂ (μp.prod μn) :=
    ((hint_sin.restrict.mul_prod hP.integrable_id.neg.restrict).const_mul 6).add
      ((hP.integrable_id.restrict.mul_prod hint_sin.restrict).const_mul 6)
  have hG_prod : Integrable G (μp.prod μn) :=
    ((hP.integrable_abs_cube.restrict.mul_prod hP.integrable_id.neg.restrict).const_mul _).add
      ((hP.integrable_id.restrict.mul_prod hP.integrable_abs_cube.restrict).const_mul _)
  have hF₁_on : IntegrableOn F₁ E Q := by
    dsimp [IntegrableOn, Q, E]
    rwa [← Measure.prod_restrict]
  have hF₂_on : IntegrableOn F₂ E Q := by
    dsimp [IntegrableOn, Q, E]
    rwa [← Measure.prod_restrict]
  have hG_on : IntegrableOn G E Q := by
    dsimp [IntegrableOn, Q, E]
    rwa [← Measure.prod_restrict]
  have hG_nn : ∀ z ∈ E, 0 ≤ G z := by
    intro z hz
    dsimp [G]
    have hx : 0 < z.1 := hz.1
    have hy : 0 < -z.2 := neg_pos.mpr hz.2
    positivity
  have hsq : ∀ z ∈ E, F₁ z ^ 2 + F₂ z ^ 2 ≤ G z ^ 2 := by
    intro z hz
    have hx : 0 < z.1 := hz.1
    have hy : 0 < -z.2 := neg_pos.mpr hz.2
    have hF₂_abs : |F₂ z| ≤ |u| ^ 3 * z.1 * (-z.2) * |z.1 ^ 2 - z.2 ^ 2| := by
      have hid : F₂ z = 6 * (u * z.1 * (-z.2)) * (Real.sinc (u * z.1) - Real.sinc (u * z.2)) := by
        dsimp [F₂]
        rw [← mul_sinc_eq_sin (u * z.1), ← mul_sinc_eq_sin (u * z.2)]
        ring
      have hsinc := abs_sinc_sub_sinc_le_sq_sub_div_six (u * z.1) (u * z.2)
      have hsq_diff : |(u * z.1) ^ 2 - (u * z.2) ^ 2| = u ^ 2 * |z.1 ^ 2 - z.2 ^ 2| := by
        have heq : (u * z.1) ^ 2 - (u * z.2) ^ 2 = u ^ 2 * (z.1 ^ 2 - z.2 ^ 2) := by ring
        rw [heq, abs_mul, abs_of_nonneg (sq_nonneg u)]
      rw [hsq_diff] at hsinc
      have hu3 : |u| ^ 3 = |u| * u ^ 2 := by
        calc
          |u| ^ 3 = |u| * |u| ^ 2 := by ring
          _ = |u| * u ^ 2 := by rw [sq_abs]
      rw [hid, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos hx, abs_of_pos hy]
      calc
        6 * (|u| * z.1 * (-z.2)) * |Real.sinc (u * z.1) - Real.sinc (u * z.2)| ≤
            6 * (|u| * z.1 * (-z.2)) * (u ^ 2 * |z.1 ^ 2 - z.2 ^ 2| / 6) :=
          mul_le_mul_of_nonneg_left hsinc (by positivity)
        _ = |u| ^ 3 * z.1 * (-z.2) * |z.1 ^ 2 - z.2 ^ 2| := by rw [hu3]; ring
    have hF₂_sq : F₂ z ^ 2 ≤ (|u| ^ 3) ^ 2 * z.1 ^ 2 * z.2 ^ 2 * (z.1 ^ 2 - z.2 ^ 2) ^ 2 := by
      calc
        F₂ z ^ 2 = |F₂ z| ^ 2 := (sq_abs _).symm
        _ ≤ (|u| ^ 3 * z.1 * (-z.2) * |z.1 ^ 2 - z.2 ^ 2|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hF₂_abs 2
        _ = (|u| ^ 3) ^ 2 * z.1 ^ 2 * z.2 ^ 2 * |z.1 ^ 2 - z.2 ^ 2| ^ 2 := by ring
        _ = (|u| ^ 3) ^ 2 * z.1 ^ 2 * z.2 ^ 2 * (z.1 ^ 2 - z.2 ^ 2) ^ 2 := by rw [sq_abs]
    have hG_eq : G z = |u| ^ 3 * z.1 * (-z.2) * (z.1 ^ 2 + z.2 ^ 2) := by
      dsimp [G]
      rw [abs_of_pos hx, abs_of_neg hz.2]
      ring
    calc
      F₁ z ^ 2 + F₂ z ^ 2 ≤
          F₁ z ^ 2 + (|u| ^ 3) ^ 2 * z.1 ^ 2 * z.2 ^ 2 * (z.1 ^ 2 - z.2 ^ 2) ^ 2 := by linarith
      _ = (|u| ^ 3 * z.1 * (-z.2) * (z.1 ^ 2 + z.2 ^ 2)) ^ 2 := by dsimp [F₁]; ring
      _ = G z ^ 2 := by rw [hG_eq]
  have hmink := minkowski_r2_setIntegral hE_meas hF₁_on hF₂_on hG_on hG_nn hsq
  have hI₁ : (∫ z in E, F₁ z ∂Q) = |u| ^ 3 * halfAbsMean P * surrogateZeta P := by
    dsimp [Q, E, F₁]
    rw [← Measure.prod_restrict, integral_const_mul,
      integral_prod_mul (fun x => x ^ 2) (fun y => y ^ 2)]
    change (|u| ^ 3 * 2) * (posSecondMoment P * negSecondMoment P) = _
    unfold surrogateZeta
    field_simp [hm.ne']
  have hI₂ : (∫ z in E, F₂ z ∂Q) = 6 * halfAbsMean P * (marginalCharFun P u).im := by
    dsimp [Q, E, F₂]
    have hi_a : Integrable (fun z : ℝ × ℝ => Real.sin (u * z.1) * (-z.2)) (μp.prod μn) :=
      hint_sin.restrict.mul_prod hP.integrable_id.neg.restrict
    have hi_b : Integrable (fun z : ℝ × ℝ => z.1 * Real.sin (u * z.2)) (μp.prod μn) :=
      hP.integrable_id.restrict.mul_prod hint_sin.restrict
    rw [← Measure.prod_restrict]
    change (∫ z : ℝ × ℝ, (6 * (Real.sin (u * z.1) * (-z.2)) + 6 * (z.1 * Real.sin (u * z.2)))
      ∂(μp.prod μn)) = _
    rw [integral_lin2_surrogate hi_a hi_b,
      integral_prod_mul (fun x => Real.sin (u * x)) (fun y => -y),
      integral_prod_mul (fun x => x) (fun y => Real.sin (u * y))]
    have hneg_m : (∫ y : ℝ, -y ∂μn) = halfAbsMean P := hP.integral_neg_Iio_eq_halfAbsMean
    have hpos_m : (∫ x : ℝ, x ∂μp) = halfAbsMean P := rfl
    have hsin_sum : (∫ x : ℝ, Real.sin (u * x) ∂μp) + (∫ y : ℝ, Real.sin (u * y) ∂μn) =
        (marginalCharFun P u).im := by
      rw [im_marginalCharFun_eq_integral_sin]
      have hsplit := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint_sin
      rw [setIntegral_compl_Ioi_eq_Iio_of_zero (by simp)] at hsplit
      exact hsplit
    rw [hneg_m, hpos_m, ← hsin_sum]
    ring
  have hJ : (∫ z in E, G z ∂Q) = |u| ^ 3 * halfAbsMean P * thirdAbsoluteMoment P := by
    dsimp [Q, E, G]
    have hi_a : Integrable (fun z : ℝ × ℝ => |z.1| ^ 3 * (-z.2)) (μp.prod μn) :=
      hP.integrable_abs_cube.restrict.mul_prod hP.integrable_id.neg.restrict
    have hi_b : Integrable (fun z : ℝ × ℝ => z.1 * |z.2| ^ 3) (μp.prod μn) :=
      hP.integrable_id.restrict.mul_prod hP.integrable_abs_cube.restrict
    rw [← Measure.prod_restrict]
    change (∫ z : ℝ × ℝ, (|u| ^ 3 * (|z.1| ^ 3 * (-z.2)) + |u| ^ 3 * (z.1 * |z.2| ^ 3))
      ∂(μp.prod μn)) = _
    rw [integral_lin2_surrogate hi_a hi_b,
      integral_prod_mul (fun x => |x| ^ 3) (fun y => -y),
      integral_prod_mul (fun x => x) (fun y => |y| ^ 3)]
    have hneg_m : (∫ y : ℝ, -y ∂μn) = halfAbsMean P := hP.integral_neg_Iio_eq_halfAbsMean
    have hpos_m : (∫ x : ℝ, x ∂μp) = halfAbsMean P := rfl
    have hb_sum : (∫ x : ℝ, |x| ^ 3 ∂μp) + (∫ y : ℝ, |y| ^ 3 ∂μn) = thirdAbsoluteMoment P :=
      posThirdMoment_add_negThirdMoment hP
    rw [hneg_m, hpos_m, ← hb_sum]
    ring
  rw [hI₁, hI₂, hJ] at hmink
  have hu6 : (|u| ^ 3) ^ 2 = u ^ 6 := by
    calc
      (|u| ^ 3) ^ 2 = (|u| ^ 2) ^ 3 := by ring
      _ = u ^ 6 := by rw [sq_abs]; ring
  have hfac : halfAbsMean P ^ 2 *
      (u ^ 6 * (thirdAbsoluteMoment P ^ 2 - surrogateZeta P ^ 2) -
        36 * (marginalCharFun P u).im ^ 2) =
      (|u| ^ 3 * halfAbsMean P * thirdAbsoluteMoment P) ^ 2 -
        ((|u| ^ 3 * halfAbsMean P * surrogateZeta P) ^ 2 +
          (6 * halfAbsMean P * (marginalCharFun P u).im) ^ 2) := by
    rw [ ← hu6 ]
    ring
  have hnn : 0 ≤ halfAbsMean P ^ 2 *
      (u ^ 6 * (thirdAbsoluteMoment P ^ 2 - surrogateZeta P ^ 2) -
        36 * (marginalCharFun P u).im ^ 2) := by linarith
  have hdiff_nn := nonneg_of_mul_nonneg_right hnn hm2
  linarith

/-- **Lemma `j:fourier:surrogate` (unconditional clause, `sections/fourier.tex`, lines 1806–1809):**
complete common-moment surrogate package for any `StandardizedLaw P` (allowing zero atoms). -/
theorem StandardizedLaw.moment_surrogate_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    surrogateEta P ≤ absFirstMoment P ∧
      absFirstMoment P ≤ 1 ∧
      absFirstMoment P ≤ surrogateZeta P ∧
      2 / absFirstMoment P ≤ thirdAbsoluteMoment P + surrogateZeta P ∧
      surrogateB (thirdAbsoluteMoment P) ≤ surrogateZeta P ∧
      thirdSignedMoment P ^ 2 + surrogateZeta P ^ 2 ≤ thirdAbsoluteMoment P ^ 2 ∧
      ∀ u : ℝ, 36 * (marginalCharFun P u).im ^ 2 ≤
        u ^ 6 * (thirdAbsoluteMoment P ^ 2 - surrogateZeta P ^ 2) :=
  ⟨hP.surrogateEta_le_absFirstMoment,
    hP.absFirstMoment_le_one,
    hP.absFirstMoment_le_surrogateZeta,
    hP.two_div_absFirstMoment_le_add_surrogateZeta,
    hP.surrogateB_le_surrogateZeta,
    hP.thirdSignedMoment_sq_add_surrogateZeta_sq_le,
    hP.thirtySix_mul_im_marginalCharFun_sq_le⟩

/-! ## 4. Bounded-support refinements (`|X| ≤ R` a.e.) -/

private theorem ae_pairLaw_abs_le {P : ProbabilityMeasure ℝ} {R : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    ∀ᵐ p ∂pairLaw P, |p.1| ≤ R ∧ |p.2| ≤ R := by
  have h0 : (P : Measure ℝ) {x : ℝ | ¬ |x| ≤ R} = 0 := ae_iff.mp hR
  rw [ae_iff]
  unfold pairLaw
  let N := {x : ℝ | ¬ |x| ≤ R}
  have hsub : {p : ℝ × ℝ | ¬ (|p.1| ≤ R ∧ |p.2| ≤ R)} ⊆
      (N ×ˢ (Set.univ : Set ℝ)) ∪ ((Set.univ : Set ℝ) ×ˢ N) := by
    intro ⟨x, y⟩ hxy
    simp only [Set.mem_ofPred_eq, not_and_or] at hxy
    rcases hxy with hx | hy
    · exact Or.inl ⟨hx, trivial⟩
    · exact Or.inr ⟨trivial, hy⟩
  refine measure_mono_null hsub (measure_union_null ?_ ?_)
  · rw [Measure.prod_prod, h0, zero_mul]
  · rw [Measure.prod_prod, h0, mul_zero]

/-- **Lower bound on `h - η` under `|X| ≤ R` a.e. (`sections/fourier.tex`, line 1830):**
`(absFirstMoment P * (thirdAbsoluteMoment P + surrogateZeta P) - 2) / R ≤ absFirstMoment P - surrogateEta P`. -/
theorem StandardizedLaw.absFirstMoment_sub_surrogateEta_ge_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    (absFirstMoment P * (thirdAbsoluteMoment P + surrogateZeta P) - 2) / R ≤
      absFirstMoment P - surrogateEta P := by
  have hR1 : 1 ≤ R := hP.one_le_support_radius hR
  have hR_pos : 0 < R := by linarith
  set Q := pairLaw P
  set S := {p : ℝ × ℝ | 0 < p.1 * p.2}
  have hS_eq : S = (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) ∪
      (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) := by
    ext ⟨x, y⟩
    simp only [S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_Ioi, Set.mem_Iio,
      mul_pos_iff]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ))
      (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun ⟨x, _⟩ hx1 hx2 => lt_asymm hx1.1 hx2.1
  have hm_neg_rect : MeasurableSet (Set.Iio (0 : ℝ) ×ˢ Set.Iio (0 : ℝ)) :=
    measurableSet_Iio.prod measurableSet_Iio
  let g : ℝ × ℝ → ℝ := fun p => |p.1| * |p.2| * (p.1 - p.2) ^ 2
  have hg_exp : g = fun p : ℝ × ℝ =>
      1 * (|p.1| ^ 3 * |p.2|) + (-2) * ((p.1 * |p.1|) * (p.2 * |p.2|)) +
        1 * (|p.1| * |p.2| ^ 3) := by
    funext ⟨x, y⟩
    dsimp [g]
    have hx3 : |x| * x ^ 2 = |x| ^ 3 := by rw [← sq_abs x]; ring
    have hy3 : |y| * y ^ 2 = |y| ^ 3 := by rw [← sq_abs y]; ring
    calc
      |x| * |y| * (x - y) ^ 2 =
          (|x| * x ^ 2) * |y| - 2 * (x * |x|) * (y * |y|) + |x| * (|y| * y ^ 2) := by ring
      _ = 1 * (|x| ^ 3 * |y|) + (-2) * ((x * |x|) * (y * |y|)) + 1 * (|x| * |y| ^ 3) := by
        rw [hx3, hy3]; ring
  have hg_int : Integrable g Q := by
    rw [hg_exp]
    dsimp [Q, pairLaw]
    exact (((hP.integrable_abs_cube.mul_prod hP.integrable_abs).const_mul 1).add
      ((hP.integrable_mul_abs.mul_prod hP.integrable_mul_abs).const_mul (-2))).add
      ((hP.integrable_abs.mul_prod hP.integrable_abs_cube).const_mul 1)
  have hmin_int : IntegrableOn (fun p : ℝ × ℝ => min |p.1| |p.2| * (p.1 - p.2) ^ 2) S Q := by
    rw [← integrable_indicator_iff measurableSet_sameSignEvent]
    have hfun : Set.indicator S (fun p : ℝ × ℝ => min |p.1| |p.2| * (p.1 - p.2) ^ 2) =
        fun p : ℝ × ℝ => (1 / 2 : ℝ) * ((p.1 - p.2) ^ 2 * (|p.1| + |p.2|)) +
          (-1 / 2 : ℝ) * |p.1 - p.2| ^ 3 := by
      funext ⟨x, y⟩
      dsimp [S]
      rw [← pointwise_sameSign_cubic_excess x y]
      ring
    rw [hfun]
    have hexp_major : (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * (|p.1| + |p.2|)) =
        fun p : ℝ × ℝ =>
          1 * (|p.1| ^ 3 * (1 : ℝ)) + 1 * (p.1 ^ 2 * |p.2|) +
          (-2) * ((p.1 * |p.1|) * p.2) + (-2) * (p.1 * (p.2 * |p.2|)) +
          1 * (|p.1| * p.2 ^ 2) + 1 * ((1 : ℝ) * |p.2| ^ 3) := by
      funext ⟨x, y⟩
      have hx3 : x ^ 2 * |x| = |x| ^ 3 := by rw [← sq_abs x]; ring
      have hy3 : y ^ 2 * |y| = |y| ^ 3 := by rw [← sq_abs y]; ring
      calc
        (x - y) ^ 2 * (|x| + |y|) =
            x ^ 2 * |x| + x ^ 2 * |y| - 2 * (x * |x| * y) - 2 * (x * (y * |y|)) +
              |x| * y ^ 2 + y ^ 2 * |y| := by ring
        _ = _ := by rw [hx3, hy3]; ring
    have hmaj : Integrable (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2 * (|p.1| + |p.2|)) Q := by
      rw [hexp_major]
      dsimp [Q, pairLaw]
      exact ((((((hP.integrable_abs_cube.mul_prod (integrable_const 1)).const_mul 1).add
        ((hP.integrable_sq.mul_prod hP.integrable_abs).const_mul 1)).add
        ((hP.integrable_mul_abs.mul_prod hP.integrable_id).const_mul (-2))).add
        ((hP.integrable_id.mul_prod hP.integrable_mul_abs).const_mul (-2))).add
        ((hP.integrable_abs.mul_prod hP.integrable_sq).const_mul 1)).add
        (((integrable_const 1).mul_prod hP.integrable_abs_cube).const_mul 1)
    exact (hmaj.const_mul _).add (hP.integrable_abs_sub_cube_pairLaw.const_mul _)
  have hmono : (∫ p in S, (1 / R) * g p ∂Q) ≤
      ∫ p in S, min |p.1| |p.2| * (p.1 - p.2) ^ 2 ∂Q := by
    refine integral_mono_ae (hg_int.integrableOn.const_mul _) hmin_int ?_
    filter_upwards [ae_restrict_of_ae (ae_pairLaw_abs_le hR)] with p hp
    dsimp [g]
    have hmin_ge : |p.1| * |p.2| / R ≤ min |p.1| |p.2| := by
      refine le_min ?_ ?_
      · rw [div_le_iff₀ hR_pos]
        exact mul_le_mul_of_nonneg_left hp.2 (abs_nonneg _)
      · rw [div_le_iff₀ hR_pos]
        calc
          |p.1| * |p.2| ≤ R * |p.2| := mul_le_mul_of_nonneg_right hp.1 (abs_nonneg _)
          _ = |p.2| * R := mul_comm _ _
    have hmul := mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg (p.1 - p.2))
    linarith [show (1 / R) * (|p.1| * |p.2| * (p.1 - p.2) ^ 2) =
      (|p.1| * |p.2| / R) * (p.1 - p.2) ^ 2 by ring]
  have heval_rect : ∀ T : Set ℝ,
      (∫ p in T ×ˢ T, g p ∂Q) =
        2 * (∫ x in T, |x| ∂(P : Measure ℝ)) * (∫ x in T, |x| ^ 3 ∂(P : Measure ℝ)) -
          2 * (∫ x in T, x * |x| ∂(P : Measure ℝ)) ^ 2 := by
    intro T
    dsimp [Q, pairLaw]
    rw [← Measure.prod_restrict T T, hg_exp]
    set μT := (P : Measure ℝ).restrict T
    have hi1 : Integrable (fun p : ℝ × ℝ => |p.1| ^ 3 * |p.2|) (μT.prod μT) :=
      hP.integrable_abs_cube.restrict.mul_prod hP.integrable_abs.restrict
    have hi2 : Integrable (fun p : ℝ × ℝ => (p.1 * |p.1|) * (p.2 * |p.2|)) (μT.prod μT) :=
      hP.integrable_mul_abs.restrict.mul_prod hP.integrable_mul_abs.restrict
    have hi3 : Integrable (fun p : ℝ × ℝ => |p.1| * |p.2| ^ 3) (μT.prod μT) :=
      hP.integrable_abs.restrict.mul_prod hP.integrable_abs_cube.restrict
    rw [integral_lin3_surrogate hi1 hi2 hi3,
      integral_prod_mul (fun x => |x| ^ 3) (fun y => |y|),
      integral_prod_mul (fun x => x * |x|) (fun y => y * |y|),
      integral_prod_mul (fun x => |x|) (fun y => |y| ^ 3)]
    ring
  have hpos_abs : (∫ x in Set.Ioi (0 : ℝ), |x| ∂(P : Measure ℝ)) = halfAbsMean P :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx => abs_of_pos hx
  have hneg_abs : (∫ x in Set.Iio (0 : ℝ), |x| ∂(P : Measure ℝ)) = halfAbsMean P := by
    have hc : EqOn (fun x : ℝ => |x|) (fun x : ℝ => -x) (Set.Iio 0) :=
      fun _ hx => abs_of_neg hx
    rw [setIntegral_congr_fun measurableSet_Iio hc, hP.integral_neg_Iio_eq_halfAbsMean]
  have hpos_mul_abs : (∫ x in Set.Ioi (0 : ℝ), x * |x| ∂(P : Measure ℝ)) = posSecondMoment P := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [abs_of_pos hx]; ring
  have hneg_mul_abs : (∫ x in Set.Iio (0 : ℝ), x * |x| ∂(P : Measure ℝ)) = -negSecondMoment P := by
    have hc : EqOn (fun x : ℝ => x * |x|) (fun x : ℝ => -(x ^ 2)) (Set.Iio 0) := by
      intro x hx; change x * |x| = -(x ^ 2); rw [abs_of_neg hx]; ring
    rw [setIntegral_congr_fun measurableSet_Iio hc, integral_neg]
    rfl
  have heval_S : (∫ p in S, g p ∂Q) =
      absFirstMoment P * (thirdAbsoluteMoment P + surrogateZeta P) - 2 := by
    rw [hS_eq, setIntegral_union hdisj hm_neg_rect hg_int.integrableOn hg_int.integrableOn,
      heval_rect (Set.Ioi 0), heval_rect (Set.Iio 0),
      hpos_abs, hneg_abs, hpos_mul_abs, hneg_mul_abs]
    change 2 * halfAbsMean P * posThirdMoment P - 2 * posSecondMoment P ^ 2 +
        (2 * halfAbsMean P * negThirdMoment P - 2 * (-negSecondMoment P) ^ 2) = _
    have hAB : posSecondMoment P + negSecondMoment P = 1 := posSecondMoment_add_negSecondMoment hP
    have hb_sum : posThirdMoment P + negThirdMoment P = thirdAbsoluteMoment P :=
      posThirdMoment_add_negThirdMoment hP
    have hm_pos : 0 < halfAbsMean P := hP.halfAbsMean_pos
    unfold absFirstMoment surrogateZeta
    have hsq_sum : posSecondMoment P ^ 2 + negSecondMoment P ^ 2 =
        1 - 2 * posSecondMoment P * negSecondMoment P := by
      linear_combination (posSecondMoment P + negSecondMoment P + 1) * hAB
    field_simp [hm_pos.ne']
    rw [← hb_sum]
    linarith [hsq_sum]
  rw [hP.absFirstMoment_sub_surrogateEta_eq]
  rw [integral_const_mul, heval_S] at hmono
  linarith [show (1 / R) * (absFirstMoment P * (thirdAbsoluteMoment P + surrogateZeta P) - 2) =
    (absFirstMoment P * (thirdAbsoluteMoment P + surrogateZeta P) - 2) / R by ring]

/-- **Bounded-support clause of Lemma `j:fourier:surrogate` (`sections/fourier.tex`, line 1812):**
if `|X| ≤ R` a.e. under `P`, then
`surrogateEta P ≤ surrogateB (thirdAbsoluteMoment P) + max 0 (R - √(thirdAbsoluteMoment P ^ 2 + 8)) ^ 2 / (4 * R)`. -/
theorem StandardizedLaw.surrogateEta_le_surrogateB_add_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) :
    surrogateEta P ≤
      surrogateB (thirdAbsoluteMoment P) +
        max 0 (R - Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) ^ 2 / (4 * R) := by
  set h := absFirstMoment P
  set ρ := thirdAbsoluteMoment P
  set ζ := surrogateZeta P
  set b := surrogateB ρ
  set S := Real.sqrt (ρ ^ 2 + 8)
  set M := max 0 (R - S)
  have hR1 : 1 ≤ R := hP.one_le_support_radius hR
  have hR_pos : 0 < R := by linarith
  rcases le_or_gt h b with hhb | hbh
  · have hη_le : surrogateEta P ≤ b := hP.surrogateEta_le_absFirstMoment.trans hhb
    have hadd_nn : 0 ≤ M ^ 2 / (4 * R) := by positivity
    linarith
  · have hh_pos : 0 < h := hP.absFirstMoment_pos
    have hh_le_ζ : h ≤ ζ := hP.absFirstMoment_le_surrogateZeta
    have hb_eq : b * (ρ + b) = 2 := surrogateB_mul_add ρ
    have hS_eq : ρ + 2 * b = S := by
      dsimp [b, S]
      unfold surrogateB
      ring
    have hgap := hP.absFirstMoment_sub_surrogateEta_ge_of_ae_abs_le hR
    set t := h - b
    have ht_pos : 0 < t := sub_pos.mpr hbh
    have hnum_ge : t * (S + t) ≤ h * (ρ + ζ) - 2 := by
      have h1 : h * (ρ + h) ≤ h * (ρ + ζ) :=
        mul_le_mul_of_nonneg_left (by linarith) hh_pos.le
      calc
        t * (S + t) = (h - b) * (ρ + h + b) := by
          dsimp [t]; rw [← hS_eq]; ring
        _ = h * (ρ + h) - b * (ρ + b) := by ring
        _ = h * (ρ + h) - 2 := by rw [hb_eq]
        _ ≤ h * (ρ + ζ) - 2 := by linarith
    have hdiv_ge : t * (S + t) / R ≤ h - surrogateEta P :=
      (div_le_div_of_nonneg_right hnum_ge hR_pos.le).trans hgap
    have hRS_le_M : R - S ≤ M := le_max_right 0 (R - S)
    have hquad : t * (M - t) ≤ M ^ 2 / 4 := by
      have hsq : 0 ≤ (t - M / 2) ^ 2 := sq_nonneg _
      linarith
    have hstep : surrogateEta P - b ≤ M ^ 2 / (4 * R) := by
      calc
        surrogateEta P - b = t - (h - surrogateEta P) := by dsimp [t]; ring
        _ ≤ t - t * (S + t) / R := by linarith
        _ = t * (R - S - t) / R := by field_simp [hR_pos.ne']; ring
        _ ≤ t * (M - t) / R := by
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          exact mul_le_mul_of_nonneg_left (by linarith) ht_pos.le
        _ ≤ (M ^ 2 / 4) / R := div_le_div_of_nonneg_right hquad hR_pos.le
        _ = M ^ 2 / (4 * R) := by ring
    linarith

/-- Corollary (`sections/fourier.tex`, line 1814): when `|X| ≤ R` a.e. and
`R ≤ √(thirdAbsoluteMoment P ^ 2 + 8)`, `surrogateEta P ≤ surrogateB (thirdAbsoluteMoment P)`. -/
theorem StandardizedLaw.surrogateEta_le_surrogateB_of_ae_abs_le_sqrt
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hR_le : R ≤ Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) :
    surrogateEta P ≤ surrogateB (thirdAbsoluteMoment P) := by
  have h := hP.surrogateEta_le_surrogateB_add_of_ae_abs_le hR
  have hmax : max 0 (R - Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) = 0 :=
    max_eq_left (sub_nonpos.mpr hR_le)
  rw [hmax] at h
  norm_num at h
  exact h

/-- Corollary (`sections/fourier.tex`, line 1814): when `|X| ≤ R` a.e. and `R ≤ 3`,
`surrogateEta P ≤ surrogateB (thirdAbsoluteMoment P)`. -/
theorem StandardizedLaw.surrogateEta_le_surrogateB_of_ae_abs_le_three
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR3 : R ≤ 3) :
    surrogateEta P ≤ surrogateB (thirdAbsoluteMoment P) := by
  refine hP.surrogateEta_le_surrogateB_of_ae_abs_le_sqrt hR (hR3.trans ?_)
  have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have h9 : (3 : ℝ) ^ 2 ≤ thirdAbsoluteMoment P ^ 2 + 8 := by nlinarith
  calc
    (3 : ℝ) = Real.sqrt ((3 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    _ ≤ Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8) := Real.sqrt_le_sqrt h9

/-! ## 5. Cell-level consequences and `compensatedSkewCapG` (`lines 1836–1849`) -/

/-- **Cell-level surrogate bounds (`sections/fourier.tex`, lines 1836–1838):**
if `H_* = max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ [a, b]` and
`thirdAbsoluteMoment P ∈ [ℓ, r]`, then `surrogateEta P ≤ b` and
`max a (max (2 / b - r) (surrogateB r)) ≤ surrogateZeta P`
(without mistaking `H_* ≥ a` for `absFirstMoment P ≥ a`). -/
theorem StandardizedLaw.surrogate_cell_bounds
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {a b ℓ r : ℝ}
    (hH : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ∈ Set.Icc a b)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r) :
    surrogateEta P ≤ b ∧
      max a (max (2 / b - r) (surrogateB r)) ≤ surrogateZeta P := by
  have hh_pos : 0 < absFirstMoment P := hP.absFirstMoment_pos
  have hh_le_H : absFirstMoment P ≤
      max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) := le_max_left _ _
  have hh_le_b : absFirstMoment P ≤ b := hh_le_H.trans hH.2
  have hη_le_b : surrogateEta P ≤ b := hP.surrogateEta_le_absFirstMoment.trans hh_le_b
  have hH_le_ζ : max (absFirstMoment P) (surrogateB (thirdAbsoluteMoment P)) ≤
      surrogateZeta P :=
    max_le hP.absFirstMoment_le_surrogateZeta hP.surrogateB_le_surrogateZeta
  have ha_le_ζ : a ≤ surrogateZeta P := hH.1.trans hH_le_ζ
  have h2b_le_ζ : 2 / b - r ≤ surrogateZeta P := by
    have hdiv : 2 / b ≤ 2 / absFirstMoment P :=
      div_le_div_of_nonneg_left (by norm_num) hh_pos hh_le_b
    have hsum := hP.two_div_absFirstMoment_le_add_surrogateZeta
    linarith [hρ.2]
  have hbr_le_ζ : surrogateB r ≤ surrogateZeta P :=
    (antitone_surrogateB hρ.2).trans hP.surrogateB_le_surrogateZeta
  exact ⟨hη_le_b, max_le ha_le_ζ (max_le h2b_le_ζ hbr_le_ζ)⟩

/-- **Bounded-support cell-level surrogate bounds (`sections/fourier.tex`, line 1839):**
under `|X| ≤ R` a.e. and `0 ≤ ℓ`, `thirdAbsoluteMoment P ∈ [ℓ, r]`,
`surrogateEta P ≤ surrogateB ℓ + max 0 (R - √(ℓ ^ 2 + 8)) ^ 2 / (4 * R)` and
`surrogateB r ≤ surrogateZeta P`. -/
theorem StandardizedLaw.surrogate_cell_bounds_of_ae_abs_le
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {R ℓ r : ℝ} (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hℓ : 0 ≤ ℓ) (hρ : thirdAbsoluteMoment P ∈ Set.Icc ℓ r) :
    surrogateEta P ≤ surrogateB ℓ + max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 / (4 * R) ∧
      surrogateB r ≤ surrogateZeta P := by
  have hR1 : 1 ≤ R := hP.one_le_support_radius hR
  have hR_pos : 0 < R := by linarith
  have hη_base := hP.surrogateEta_le_surrogateB_add_of_ae_abs_le hR
  have hb_mono : surrogateB (thirdAbsoluteMoment P) ≤ surrogateB ℓ :=
    antitone_surrogateB hρ.1
  have hsq_mono : ℓ ^ 2 + 8 ≤ thirdAbsoluteMoment P ^ 2 + 8 := by
    nlinarith [pow_le_pow_left₀ hℓ hρ.1 2]
  have hsqrt_mono : Real.sqrt (ℓ ^ 2 + 8) ≤ Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8) :=
    Real.sqrt_le_sqrt hsq_mono
  have hmax_mono : max 0 (R - Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) ≤
      max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) :=
    max_le_max le_rfl (by linarith)
  have hmax_sq : max 0 (R - Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) ^ 2 ≤
      max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 :=
    pow_le_pow_left₀ (le_max_left 0 _) hmax_mono 2
  have hdiv_mono : max 0 (R - Real.sqrt (thirdAbsoluteMoment P ^ 2 + 8)) ^ 2 / (4 * R) ≤
      max 0 (R - Real.sqrt (ℓ ^ 2 + 8)) ^ 2 / (4 * R) :=
    div_le_div_of_nonneg_right hmax_sq (by positivity)
  exact ⟨by linarith, (antitone_surrogateB hρ.2).trans hP.surrogateB_le_surrogateZeta⟩

/-- **Compensated skewness cap (`sections/fourier.tex`, line 1849):**
when `thirdAbsoluteMoment P ≤ r` and `0 ≤ Z ≤ surrogateZeta P`,
`thirdSignedMoment P ^ 2 ≤ compensatedSkewCapG r Z`. -/
theorem StandardizedLaw.thirdSignedMoment_sq_le_compensatedSkewCapG
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r Z : ℝ} (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P) :
    thirdSignedMoment P ^ 2 ≤ compensatedSkewCapG r Z := by
  unfold compensatedSkewCapG
  have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  refine le_min ?_ ?_
  · calc
      thirdSignedMoment P ^ 2 ≤
          (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) :=
        hP.thirdSignedMoment_sq_le_anchor
      _ ≤ (r - 1) * (r + 5 / 3) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  · have hsum := hP.thirdSignedMoment_sq_add_surrogateZeta_sq_le
    have hr2 : thirdAbsoluteMoment P ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (by linarith) hr 2
    have hZ2 : Z ^ 2 ≤ surrogateZeta P ^ 2 :=
      pow_le_pow_left₀ hZ0 hZ 2
    linarith

/-- Frequency-uniform imaginary-part square bound in terms of `compensatedSkewCapG r Z`. -/
theorem StandardizedLaw.im_marginalCharFun_sq_le_compensatedSkewCapG
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {r Z : ℝ} (hr : thirdAbsoluteMoment P ≤ r) (hZ0 : 0 ≤ Z) (hZ : Z ≤ surrogateZeta P)
    (u : ℝ) :
    (marginalCharFun P u).im ^ 2 ≤ (u ^ 6 / 36) * compensatedSkewCapG r Z := by
  unfold compensatedSkewCapG
  have hρ1 : 1 ≤ thirdAbsoluteMoment P := hP.thirdAbsoluteMoment_ge_one
  have hu6_nn : 0 ≤ u ^ 6 / 36 := by positivity
  rcases le_total ((r - 1) * (r + 5 / 3)) (r ^ 2 - Z ^ 2) with hle | hge
  · rw [min_eq_left hle]
    have hmon : (thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3) ≤
        (r - 1) * (r + 5 / 3) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc
      (marginalCharFun P u).im ^ 2 ≤
          (u ^ 6 / 36) * ((thirdAbsoluteMoment P - 1) * (thirdAbsoluteMoment P + 5 / 3)) := by
        linarith [hP.im_marginalCharFun_sq_le_anchor u]
      _ ≤ (u ^ 6 / 36) * ((r - 1) * (r + 5 / 3)) :=
        mul_le_mul_of_nonneg_left hmon hu6_nn
  · rw [min_eq_right hge]
    have hr2 : thirdAbsoluteMoment P ^ 2 ≤ r ^ 2 :=
      pow_le_pow_left₀ (by linarith) hr 2
    have hZ2 : Z ^ 2 ≤ surrogateZeta P ^ 2 :=
      pow_le_pow_left₀ hZ0 hZ 2
    have hmon : thirdAbsoluteMoment P ^ 2 - surrogateZeta P ^ 2 ≤ r ^ 2 - Z ^ 2 := by
      linarith
    have him := hP.thirtySix_mul_im_marginalCharFun_sq_le u
    have him' : (marginalCharFun P u).im ^ 2 ≤
        (u ^ 6 / 36) * (thirdAbsoluteMoment P ^ 2 - surrogateZeta P ^ 2) := by linarith
    exact him'.trans (mul_le_mul_of_nonneg_left hmon hu6_nn)

end BerryEsseen
