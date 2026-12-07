module

public import BerryEsseen.Probability.SupportGapDefect

/-! Before the conservation step we can already charge part of the actual
gap defect. A gap across zero has inner endpoints -A and B. Their product
is bounded both by one and by the product of the two conditional means. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.GapCharge

theorem endpoint_means {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    {A B : ℝ} (a : 0 < A) (b : 0 < B) (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -A ∨ B ≤ x) :
    let p := (P:Measure ℝ).real (Ioi 0)
    p*B ≤ halfAbsMean P ∧ (1-p)*A ≤ halfAbsMean P := by
  constructor
  · have ordered : ∀ᵐ x ∂((P:Measure ℝ).restrict (Ioi 0)), B ≤ x := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards [gap] with x side pos
      exact side.resolve_left (by change 0 < x at pos; linarith)
    have integral := integral_mono_ae (integrable_const B).integrableOn law.integrable_id.integrableOn ordered
    rwa [setIntegral_const,smul_eq_mul] at integral
  · have ordered : ∀ᵐ x ∂((P:Measure ℝ).restrict (Ioi 0)ᶜ), A ≤ -x := by
      rw [ae_restrict_iff' measurableSet_Ioi.compl]
      filter_upwards [gap] with x side nonpos
      have hx : x ≤ 0 := not_lt.mp nonpos
      rcases side with left | right <;> linarith
    have integral := integral_mono_ae (integrable_const A).integrableOn law.integrable_id.neg.integrableOn ordered
    rw [setIntegral_const,smul_eq_mul,measureReal_compl measurableSet_Ioi,probReal_univ,
      setIntegral_compl_Ioi_eq_Iio_of_zero (by simp)] at integral
    change (1-_)*A ≤ ∫ x in Iio 0, -x ∂(P:Measure ℝ) at integral
    rwa [law.integral_neg_Iio_eq_halfAbsMean] at integral

/-- Subtracting the total third moment cancels the squares of the two
endpoints in the central charge. The remaining two outer-gap costs
retain their signs. -/
theorem central_balance {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (g : BoundedSupportGap P) (hl : g.left < 0) (hr : 0 < g.right) :
    let A := -g.left
    let B := g.right
    supportGapJ P-thirdAbsoluteMoment P ≤
      2*halfAbsMean P*A*B-2*B*centralRPos P B-2*A*centralRNeg P A := by
  have outer := ((boundedSupportGaps P).central_remainder_bounds law
    (fun i => i.left_lt_right) g hl hr).2
  change supportGapJ P - halfAbsMean P*(-g.left+g.right)^2 ≤
    (centralTPos P g.right-2*g.right*centralRPos P g.right)+
    (centralTNeg P (-g.left)-2*(-g.left)*centralRNeg P (-g.left)) at outer
  unfold centralTPos centralTNeg at outer
  dsimp only
  linarith only [outer,posThirdMoment_add_negThirdMoment law]

/-- This holds before imposing a small defect or excluding an atom at zero. -/
theorem defect_lower {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) :
    let p := (P:Measure ℝ).real (Ioi 0)
    let m := halfAbsMean P
    Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-6*m*min 1 (m^2/(p*(1-p)))
      ≤ supportGapDefect P := by
  let p := (P:Measure ℝ).real (Ioi 0)
  let m := halfAbsMean P
  have m₀ : 0 ≤ m := law.halfAbsMean_pos.le
  obtain ⟨hp,_,_,hp',_,_⟩ := law.halfAbsMean_sq_le_pos_mul_one_sub
  have var : 0 < p*(1-p) := mul_pos hp (sub_pos.mpr hp')
  let cost := min 1 (m^2/(p*(1-p)))
  have cost₀ : 0 ≤ cost := le_min (by norm_num) (div_nonneg (sq_nonneg m) var.le)
  have cap : supportGapJ P ≤ thirdAbsoluteMoment P + 2*m*cost := by
    by_cases zero : (0:ℝ) ∈ (P:Measure ℝ).support
    · exact (law.supportGapDefect_ge_of_zero_mem_support zero).1.trans
        (le_add_of_nonneg_right (by positivity))
    obtain ⟨g,⟨hl,hr⟩,_⟩ := law.existsUnique_boundedSupportGap_at_zero zero
    let A := -g.left
    let B := g.right
    have a : 0 < A := neg_pos.mpr hl
    have b : 0 < B := hr
    have gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -A ∨ B ≤ x :=
      measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa [A,B] using g.measure_gap)
    obtain ⟨u,v,_,_,_,_,_,_,ab⟩ := law.central_gap_moment_bounds a.le b.le gap
    obtain ⟨plus,minus⟩ := endpoint_means law a b gap
    have product : A*B ≤ cost := by
      apply le_min ab
      apply (le_div_iff₀ var).mpr
      have price := mul_le_mul plus minus (mul_nonneg (sub_nonneg.mpr hp'.le) a.le) m₀
      change p*B*((1-p)*A) ≤ m*m at price
      nlinarith only [price]
    have outer := central_balance law g hl hr
    change supportGapJ P-thirdAbsoluteMoment P ≤
      2*m*A*B-2*B*centralRPos P B-2*A*centralRNeg P A at outer
    have paid := mul_le_mul_of_nonneg_left product (show 0 ≤ 2*m by positivity)
    nlinarith only [outer,paid,mul_nonneg b.le u,mul_nonneg a.le v]
  change Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-6*m*cost ≤
    (3+Real.sqrt 10)*thirdAbsoluteMoment P-thirdSignedMoment P-3*supportGapJ P
  linarith only [cap]

/-- Positive excess forces a central gap. Its two nearest support
points satisfy the cut inequalities needed to invert the signed roots.
The same gap works for both sides. -/
theorem central_cuts {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (opens : 0 < Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-supportGapDefect P) :
    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      let G := Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-supportGapDefect P
      G ≤ 6*halfAbsMean P*(-g.left)^2+6*signedSecondMoment P*(-g.left) ∧
      G ≤ 6*halfAbsMean P*g.right^2-6*signedSecondMoment P*g.right := by
  let G := Real.sqrt 10*thirdAbsoluteMoment P-thirdSignedMoment P-supportGapDefect P
  have ident : G = 3*(supportGapJ P-thirdAbsoluteMoment P) := by
    unfold G supportGapDefect GapFamily.defect supportGapJ
    ring
  have nz : (0:ℝ) ∉ (P:Measure ℝ).support := by
    intro zero
    change 0 < G at opens
    linarith only [ident,opens,(law.supportGapDefect_ge_of_zero_mem_support zero).1]
  obtain ⟨g,⟨hl,hr⟩,_⟩ := law.existsUnique_boundedSupportGap_at_zero nz
  let A := -g.left
  let B := g.right
  have a : 0 ≤ A := neg_nonneg.mpr hl.le
  have b : 0 ≤ B := hr.le
  have gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -A ∨ B ≤ x :=
    measure_Ioo_eq_zero_iff_ae_le_or_ge.mp (by simpa [A,B] using g.measure_gap)
  obtain ⟨rp,rn,_⟩ := law.central_gap_moment_bounds a b gap
  have outer := central_balance law g hl hr
  change supportGapJ P-thirdAbsoluteMoment P ≤
    2*halfAbsMean P*A*B-2*B*centralRPos P B-2*A*centralRNeg P A at outer
  have beta : signedSecondMoment P =
      halfAbsMean P*(B-A)+centralRPos P B-centralRNeg P A := by
    unfold centralRPos centralRNeg
    linarith only [posSecondMoment_sub_negSecondMoment law]
  refine ⟨g,hl,hr,?_,?_⟩
  · change G ≤ 6*halfAbsMean P*A^2+6*signedSecondMoment P*A
    rw [beta]
    nlinarith only [ident,outer,mul_nonneg (add_nonneg a b) rp]
  · change G ≤ 6*halfAbsMean P*B^2-6*signedSecondMoment P*B
    rw [beta]
    nlinarith only [ident,outer,mul_nonneg (add_nonneg a b) rn]

end Sharp.GapCharge
