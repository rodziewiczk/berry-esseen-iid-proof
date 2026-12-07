module

public import BerryEsseen.Probability.SeparatedPairEvent
public import Sharp.FourierTailPrices
public import Sharp.SeedFeasibility

/-! The initial separated-pair event used in the fifteen-summand checker.
One quadratic proves both the conditional second moment and the mass.
For U = |X-X'|², a = d² and B = 2 + V/(2-a), the polynomial
(U-B)(U-a) has nonpositive expectation. Outside the event it is
nonnegative. On the event it majorizes (B-a)(U-B) by a square. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory Set
namespace Sharp.HighFrequency

theorem separated_pair {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M d : ℝ}
    (four : fourthMoment P ≤ M) (small : d^2 < 2) :
    let h := 2-d^2
    let V := 2*M+2
    let E := separatedPairEvent d
    h^2/(V+h^2) ≤ (pairLaw P).real E ∧ pairCondSqDist P E ≤ 2+V/h := by
  intro h V E
  let a := d^2
  let B := 2+V/h
  let U (p : ℝ × ℝ) := (p.1-p.2)^2
  let μ := pairLaw P
  let p := μ.real E
  have h₀ : 0 < h := sub_pos.mpr small
  have M₁ := (law.one_le_fourthMoment h4).trans four
  have V₀ : 0 < V := by dsimp [V]; linarith
  have diff : 0 < B-a := by dsimp only [B,a]; linarith only [small, div_pos V₀ h₀]
  have mh : MeasurableSet E := measurableSet_separatedPairEvent d
  have prob : 0 < p := (law.separatedPairMassLower_pos h4 four small).trans_le
    (law.separatedPairEvent_mass_lower h4 four small)
  have Bu : B*h = 2*h+V := by dsimp [B]; field_simp [h₀.ne']
  have hi : Integrable U μ := law.integrable_pair_sub_sq
  have hs : Integrable (fun q => U q ^ 2) μ := by
    simpa [U,←pow_mul] using law.integrable_pair_sub_pow4 h4
  have mean : ∫ q, U q ∂μ = 2 := law.integral_pair_sub_sq
  have second : (∫ q, U q^2 ∂μ) ≤ 2*M+6 := by
    simpa [U,μ,←pow_mul,law.integral_pair_sub_pow4 h4] using (show 2*fourthMoment P+6 ≤ 2*M+6 by linarith)
  let F (q : ℝ × ℝ) := U q^2-(B+a)*U q+B*a
  have subInt : Integrable (fun q => U q^2-(B+a)*U q) μ := hs.sub (hi.const_mul _)
  have hF : Integrable F μ := subInt.add (integrable_const _)
  have whole : (∫ q, F q ∂μ) ≤ 0 := by
    dsimp only [F]
    rw [integral_add subInt (integrable_const (B*a)),integral_sub hs (hi.const_mul (B+a)),
      integral_const_mul,mean,integral_const,probReal_univ,one_smul]
    dsimp only [h,V] at Bu
    dsimp only [a]; nlinarith only [Bu,second]
  have outside {q} (hq : q ∉ E) : U q ≤ a := by
    have near : |q.1-q.2| ≤ d := (lt_of_not_ge hq).le
    simpa only [U,a,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) near 2
  have Foutside : 0 ≤ ∫ q in Eᶜ, F q ∂μ := by
    apply setIntegral_nonneg mh.compl
    intro q hq
    have near := outside hq
    have hprod := mul_nonneg_of_nonpos_of_nonpos (show U q-B ≤ 0 by linarith only [near,diff])
      (sub_nonpos.mpr near)
    dsimp only [F]; nlinarith only [hprod]
  have event : (∫ q in E, U q ∂μ) ≤ p*B := by
    have lin : Integrable (fun q => U q-B) (μ.restrict E) := hi.restrict.sub (integrable_const B)
    have cmp : (∫ q in E, (B-a)*(U q-B) ∂μ) ≤ ∫ q in E, F q ∂μ := by
      apply integral_mono (lin.const_mul _) hF.restrict
      intro q; dsimp only [F]; nlinarith only [sq_nonneg (U q-B)]
    rw [integral_const_mul,integral_sub hi.restrict (integrable_const B),setIntegral_const,smul_eq_mul] at cmp
    have plus := integral_add_compl mh hF
    apply le_of_not_gt
    intro bad
    have positive := mul_pos diff (sub_pos.mpr bad)
    change (B-a)*((∫ q in E, U q ∂μ)-p*B) ≤ _ at cmp
    linarith only [positive,cmp,plus,whole,Foutside]
  have complement : (∫ q in Eᶜ, U q ∂μ) ≤ (1-p)*a := by
    have hh := setIntegral_mono_on hi.restrict (integrable_const a) mh.compl (fun q hq => outside hq)
    simpa only [setIntegral_const,measureReal_compl mh,probReal_univ,smul_eq_mul,p] using hh
  have split := integral_add_compl mh hi
  rw [mean] at split
  have mass : h ≤ p*(B-a) := by dsimp [h,a] at *; linarith only [split,event,complement]
  refine ⟨(div_le_iff₀ (by positivity : 0 < V+h^2)).mpr ?_, (div_le_iff₀ prob).mpr ?_⟩
  · have times := mul_le_mul_of_nonneg_right mass h₀.le
    have form : (B-a)*h = V+h^2 := by
      rw [sub_mul,Bu]; dsimp [h,a]; ring
    rw [mul_assoc,form] at times; linarith only [times]
  · change (∫ q in E, U q ∂μ) ≤ B*p
    rw [mul_comm B p]
    exact event

/-- Common input to the estimate on a single period. -/
structure PairBounds (P : ProbabilityMeasure ℝ) (E : Set (ℝ × ℝ)) (α S d : ℚ) : Prop where
  measurable : MeasurableSet E
  positive : 0 < α
  mass : (α:ℝ) ≤ (pairLaw P).real E
  distance_pos : 0 < d
  separation : ∀ᵐ q ∂(pairLaw P).restrict E, (d:ℝ) ≤ |q.1-q.2|
  second : pairCondSqDist P E ≤ (S:ℝ)

theorem initial_pair {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x^4) (P:Measure ℝ)) {M : ℚ} (four : fourthMoment P ≤ (M:ℝ)) :
    let m := up M 40
    let d : ℚ := 3/4
    let h := 2-d^2
    let V := 2*m+2
    PairBounds P (separatedPairEvent (d:ℝ)) (h^2/(V+h^2)) (2+V/h) d := by
  intro m d h V
  have rounded : fourthMoment P ≤ (m:ℝ) := four.trans (by exact_mod_cast le_up M (by decide : 0 < 40))
  have num : d^2 < 2 := by norm_num [d]
  obtain ⟨prob,second⟩ := separated_pair law h4 rounded (d:=(d:ℝ)) (by exact_mod_cast num)
  have one : (1:ℚ) ≤ m := by exact_mod_cast (law.one_le_fourthMoment h4).trans rounded
  have vp : 0 < V := by dsimp [V]; linarith
  refine ⟨measurableSet_separatedPairEvent _,div_pos (sq_pos_of_pos (sub_pos.mpr num)) (by positivity),
    ?_,by norm_num [d],ae_separation_separatedPairEvent P _,?_⟩
  · dsimp [h,V]; push_cast; exact prob
  · dsimp [h,V]; push_cast; exact second

theorem gap_pair {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P) {L R : ℚ}
    (l : 0 < L) (r : 0 < R) (gap : ∀ᵐ x ∂(P:Measure ℝ), x ≤ -(L:ℝ) ∨ (R:ℝ) ≤ x)
    {band : RationalRange} (mass : band.Contains ((P:Measure ℝ).real (Ioi 0)))
    (interior : 0 < band.bernoulliVariance.lo) :
    let v := band.bernoulliVariance.lo
    PairBounds P {q | q.1*q.2 < 0} (2*v) (1/v) (L+R) := by
  intro v
  have l' : 0 < (L:ℝ) := by exact_mod_cast l
  have r' : 0 < (R:ℝ) := by exact_mod_cast r
  have v₀ : (0:ℝ) < v := by exact_mod_cast interior
  have prob := law.pairCondSqDist_strict_oppSign_of_no_zero_atom (no_zero_atom_of_central_gap l' r' gap)
  let E := {q : ℝ × ℝ | q.1*q.2 < 0}
  have enough : 2*(v:ℝ) ≤ (pairLaw P).real E := by
    rw [prob.1]
    linarith only [(RationalRange.bernoulli_sound mass).1]
  have sep := ae_dist_ge_of_central_gap_strict_oppSign l'.le r'.le gap
  have budget : (∫ q in E, (q.1-q.2)^2 ∂pairLaw P) ≤ 2 :=
    (integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall (fun _ => sq_nonneg _))
      law.integrable_pair_sub_sq).trans_eq law.integral_pair_sub_sq
  refine ⟨measurableSet_strict_oppSign,mul_pos (by decide) interior,by simpa using enough,
    add_pos l r,by simpa using sep,?_⟩
  push_cast
  change (∫ q in E, (q.1-q.2)^2 ∂pairLaw P)/(pairLaw P).real E ≤ 1/(v:ℝ)
  apply (div_le_div_of_nonneg_right budget prob.2.1.le).trans
  apply (div_le_div_iff₀ prob.2.1 v₀).mpr
  simpa using enough

end Sharp.HighFrequency
