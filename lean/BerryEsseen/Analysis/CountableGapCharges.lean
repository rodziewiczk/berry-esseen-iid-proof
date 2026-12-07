module

public import BerryEsseen.Analysis.CountableGapSums
public import BerryEsseen.Analysis.CountableGapPotential

/-!
# Signed gap-charge bounds for infinite families

The signed sums used here are absolutely convergent by the actual moment
theorems. Consequently the finite-family inequalities pass to their limits
with all signs and numerical constants preserved.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace BerryEsseen

/-- The negative-gap charge bound for arbitrary disjoint families. The
bounded-support hypothesis supplies all moment integrability needed to pass
the signed first and second gap moments to their sums. -/
theorem StandardizedLaw.countable_negative_gap_charge
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {R r Γ : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (hG_lo : ∀ i, -R ≤ G.u i)
    (hr_pos : 0 < r) (hr_rho : r ≤ thirdAbsoluteMoment P)
    (hΓ_nn : 0 ≤ Γ)
    (hΓ : ∀ v ∈ Set.Icc r R, max (negGapPrimitive R r v / v ^ 2) 0 ≤ Γ) :
    3 * (thirdAbsoluteMoment P * G.J1 - G.J2) ≤
      (3 / 8) * thirdAbsoluteMoment P ^ 2 * G.J +
        (3 / 2) * Γ * (thirdAbsoluteMoment P - thirdSignedMoment P) := by
  classical
  have h0 : Tendsto (fun s : Finset ι => ∑ i ∈ s, G.charge i)
      atTop (𝓝 G.J) := (G.summable_charge hP).hasSum
  have h1 : Tendsto (fun s : Finset ι => ∑ i ∈ s, G.charge1 i)
      atTop (𝓝 G.J1) :=
    (G.summable_charge1 hP (integrable_fourth_of_ae_abs_le hR)).hasSum
  have h2 : Tendsto (fun s : Finset ι => ∑ i ∈ s, G.charge2 i)
      atTop (𝓝 G.J2) :=
    (G.summable_charge2 hP (integrable_abs_pow_of_ae_abs_le hR 5)).hasSum
  have hlim := (((h1.const_mul (thirdAbsoluteMoment P)).sub h2).const_mul 3).sub
    (h0.const_mul ((3 / 8) * thirdAbsoluteMoment P ^ 2))
  have hbound := le_of_tendsto hlim (Filter.Eventually.of_forall fun s => by
    have hf := hP.negative_gap_charge (G.toFinite s) hR (fun i => hG_lo i)
      hr_pos hr_rho hΓ_nn hΓ
    rw [G.gapJ_toFinite, G.gapJ1_toFinite, G.gapJ2_toFinite] at hf
    exact sub_le_iff_le_add'.mpr hf)
  exact sub_le_iff_le_add'.mp hbound

/-- The same universal `5/2` negative-gap primitive estimate controls the full
infinite family when the actual law has support radius at most six. -/
theorem StandardizedLaw.countable_universal_negative_gap_charge_le_six
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {R : ℝ}
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R) (hR6 : R ≤ 6)
    (hG_lo : ∀ i, -R ≤ G.u i) :
    3 * (thirdAbsoluteMoment P * G.J1 - G.J2) ≤
      (3 / 8) * thirdAbsoluteMoment P ^ 2 * G.J +
        (15 / 4) * (thirdAbsoluteMoment P - thirdSignedMoment P) := by
  have h := hP.countable_negative_gap_charge G hR hG_lo zero_lt_one
    hP.one_le_thirdAbsoluteMoment (by norm_num : (0 : ℝ) ≤ 5 / 2)
    (fun v hv => max_negGapPrimitive_div_sq_le_five_halves le_rfl hR6 hv)
  linarith

private theorem bounded_charge_abs_le {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ i, -R ≤ G.u i ∧ G.v i ≤ R) (i : ι) :
    |G.charge1 i| ≤ (R / 2) * G.charge i ∧
      |G.charge2 i| ≤ (R ^ 2 / 2) * G.charge i := by
  classical
  have h := hP.compact_gap_bounds (G.toFinite {i}) hR (fun j => hG j)
  rw [G.gapJ_toFinite, G.gapJ1_toFinite, G.gapJ2_toFinite,
    Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton] at h
  constructor <;> nlinarith [h.2.1, h.2.2]

/-- Bounded gap endpoints imply absolute convergence of the first and second
gap moments using only the law's third absolute moment. The law itself need
not be bounded or have fourth and fifth moments. -/
theorem GapFamily.summable_abs_charges_of_bounded_intervals
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ i, -R ≤ G.u i ∧ G.v i ≤ R) :
    Summable (fun i => |G.charge1 i|) ∧ Summable (fun i => |G.charge2 i|) := by
  constructor
  · exact Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i =>
      (bounded_charge_abs_le hP G hR hG i).1) ((G.summable_charge hP).mul_left (R / 2))
  · exact Summable.of_nonneg_of_le (fun i => abs_nonneg _) (fun i =>
      (bounded_charge_abs_le hP G hR hG i).2) ((G.summable_charge hP).mul_left (R ^ 2 / 2))

/-- Full compact-interval gap bounds with no finite-index restriction and no
additional law moment assumptions. Absolute convergence follows from bounded
gap endpoints, not from an assumed compact support of the whole law. -/
theorem StandardizedLaw.countable_compact_gap_bounds
    {P : ProbabilityMeasure ℝ} {ι : Type*} (hP : StandardizedLaw P)
    (G : GapFamily P ι) {R : ℝ} (hR : 0 ≤ R)
    (hG : ∀ i, -R ≤ G.u i ∧ G.v i ≤ R) :
    G.J ≤ 2 * R ∧ |G.J1| ≤ R * G.J / 2 ∧ |G.J2| ≤ R ^ 2 * G.J / 2 := by
  have hJ : G.J ≤ 2 * R := by
    apply Real.tsum_le_of_sum_le (G.charge_nonneg hP)
    intro s
    simpa only [G.gapJ_toFinite] using (hP.compact_gap_bounds (G.toFinite s) hR
      (fun i => hG i)).1
  have hJ1 : |G.J1| ≤ (R / 2) * G.J := by
    have h := tsum_of_norm_bounded ((G.summable_charge hP).hasSum.mul_left (R / 2))
      (fun i => (show ‖G.charge1 i‖ ≤ (R / 2) * G.charge i by
        simpa only [Real.norm_eq_abs] using (bounded_charge_abs_le hP G hR hG i).1))
    simpa only [Real.norm_eq_abs, GapFamily.J, GapFamily.J1, GapFamily.J2] using h
  have hJ2 : |G.J2| ≤ (R ^ 2 / 2) * G.J := by
    have h := tsum_of_norm_bounded ((G.summable_charge hP).hasSum.mul_left (R ^ 2 / 2))
      (fun i => (show ‖G.charge2 i‖ ≤ (R ^ 2 / 2) * G.charge i by
        simpa only [Real.norm_eq_abs] using (bounded_charge_abs_le hP G hR hG i).2))
    simpa only [Real.norm_eq_abs, GapFamily.J, GapFamily.J1, GapFamily.J2] using h
  exact ⟨hJ, by linarith, by linarith⟩

private theorem le_of_two_finset_limits {ι κ : Type*}
    {f : Finset ι → ℝ} {g : Finset κ → ℝ} {a b C : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (h : ∀ s t, f s + g t ≤ C) : a + b ≤ C := by
  apply le_of_tendsto (hf.add_const b)
  apply Filter.Eventually.of_forall
  intro s
  exact le_of_tendsto (hg.const_add (f s)) (Filter.Eventually.of_forall (h s))

/-- The outer first-moment and completed-square bounds hold for all outer
support gaps, with absolutely convergent signed sums. Both families refer to
the same actual law and central gap. -/
theorem StandardizedLaw.countable_outer_gapJ1_and_completed_square_bounds
    {P : ProbabilityMeasure ℝ} {ι_pos ι_neg : Type*}
    (hP : StandardizedLaw P) {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hgap : (P : Measure ℝ) (Set.Ioo (-A) B) = 0)
    (hR : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ R)
    (G_pos : GapFamily P ι_pos) (hG_pos : ∀ i, B ≤ G_pos.u i ∧ G_pos.v i ≤ R)
    (G_neg : GapFamily P ι_neg) (hG_neg : ∀ j, -R ≤ G_neg.u j ∧ G_neg.v j ≤ -A) :
    let J1_o := G_pos.J1 + G_neg.J1
    let J2_o := G_pos.J2 + G_neg.J2
    let ρ := thirdAbsoluteMoment P
    (-R * centralTNeg P A / 2 ≤ J1_o ∧ J1_o ≤ R * centralTPos P B / 2) ∧
      (∀ d_o : ℝ, R ≤ 6 →
        (Real.sqrt 10 - 1) * centralTPos P B +
          (Real.sqrt 10 + 1) * centralTNeg P A ≤ d_o →
        -(75 / 104) * d_o ≤ J1_o ∧ J1_o ≤ (3 / 2) * d_o) ∧
      3 * (ρ * J1_o - J2_o) ≤
        (3 / 8) * ((max (ρ - B) 0) ^ 2 * centralTPos P B +
          (R - ρ) ^ 2 * centralTNeg P A) := by
  classical
  dsimp only
  have h4 := integrable_fourth_of_ae_abs_le hR
  have h5 := integrable_abs_pow_of_ae_abs_le hR 5
  have hp1 : Tendsto (fun s : Finset ι_pos => ∑ i ∈ s, G_pos.charge1 i)
      atTop (𝓝 G_pos.J1) := (G_pos.summable_charge1 hP h4).hasSum
  have hp2 : Tendsto (fun s : Finset ι_pos => ∑ i ∈ s, G_pos.charge2 i)
      atTop (𝓝 G_pos.J2) := (G_pos.summable_charge2 hP h5).hasSum
  have hn1 : Tendsto (fun s : Finset ι_neg => ∑ i ∈ s, G_neg.charge1 i)
      atTop (𝓝 G_neg.J1) := (G_neg.summable_charge1 hP h4).hasSum
  have hn2 : Tendsto (fun s : Finset ι_neg => ∑ i ∈ s, G_neg.charge2 i)
      atTop (𝓝 G_neg.J2) := (G_neg.summable_charge2 hP h5).hasSum
  have hpass (a b C : ℝ)
      (h : ∀ (s : Finset ι_pos) (t : Finset ι_neg),
        a * ((∑ i ∈ s, G_pos.charge1 i) + ∑ j ∈ t, G_neg.charge1 j) +
          b * ((∑ i ∈ s, G_pos.charge2 i) + ∑ j ∈ t, G_neg.charge2 j) ≤ C) :
      a * (G_pos.J1 + G_neg.J1) + b * (G_pos.J2 + G_neg.J2) ≤ C := by
    have hlim := le_of_two_finset_limits
      ((hp1.const_mul a).add (hp2.const_mul b))
      ((hn1.const_mul a).add (hn2.const_mul b)) (fun s t => by
        convert h s t using 1; ring)
    linarith
  have hf (s : Finset ι_pos) (t : Finset ι_neg) :=
    hP.outer_gapJ1_and_completed_square_bounds hA hB hgap hR
      (G_pos.toFinite s) (fun i => hG_pos i) (G_neg.toFinite t) (fun i => hG_neg i)
  have hlower : -R * centralTNeg P A / 2 ≤ G_pos.J1 + G_neg.J1 := by
    have h := hpass (-1) 0 (R * centralTNeg P A / 2) (fun s t => by
      have hst := (hf s t).1.1
      rw [G_pos.gapJ1_toFinite, G_neg.gapJ1_toFinite] at hst
      linarith)
    linarith
  have hupper : G_pos.J1 + G_neg.J1 ≤ R * centralTPos P B / 2 := by
    have h := hpass 1 0 (R * centralTPos P B / 2) (fun s t => by
      have hst := (hf s t).1.2
      rw [G_pos.gapJ1_toFinite, G_neg.gapJ1_toFinite] at hst
      linarith)
    linarith
  refine ⟨⟨hlower, hupper⟩, ?_, ?_⟩
  · intro d_o hR6 hd
    have hl := hpass (-1) 0 ((75 / 104) * d_o) (fun s t => by
      have hst := ((hf s t).2.1 d_o hR6 hd).1
      rw [G_pos.gapJ1_toFinite, G_neg.gapJ1_toFinite] at hst
      linarith)
    have hu := hpass 1 0 ((3 / 2) * d_o) (fun s t => by
      have hst := ((hf s t).2.1 d_o hR6 hd).2
      rw [G_pos.gapJ1_toFinite, G_neg.gapJ1_toFinite] at hst
      linarith)
    exact ⟨by linarith, by linarith⟩
  · have h := hpass (3 * thirdAbsoluteMoment P) (-3)
        ((3 / 8) * ((max (thirdAbsoluteMoment P - B) 0) ^ 2 * centralTPos P B +
          (R - thirdAbsoluteMoment P) ^ 2 * centralTNeg P A)) (fun s t => by
      have hst := (hf s t).2.2
      rw [G_pos.gapJ1_toFinite, G_neg.gapJ1_toFinite,
        G_pos.gapJ2_toFinite, G_neg.gapJ2_toFinite] at hst
      linarith)
    linarith

end BerryEsseen
