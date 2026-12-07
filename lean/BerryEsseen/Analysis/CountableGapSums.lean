module

public import BerryEsseen.Analysis.GapFamily
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Convergent gap sums for arbitrary disjoint families

The finite-family bounds give genuine convergence of the gap sums. In
particular no value of a totalized, divergent `tsum` is used as a gap charge.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace BerryEsseen

namespace GapFamily

@[simp] theorem gapJ_toFinite {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (s : Finset ι) :
    gapJ (G.toFinite s) = ∑ i ∈ s, G.charge i := by
  classical
  change (∑ i : s, G.charge i) = _
  exact Finset.sum_coe_sort s G.charge

@[simp] theorem gapJ1_toFinite {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (s : Finset ι) :
    gapJ1 (G.toFinite s) = ∑ i ∈ s, G.charge1 i := by
  classical
  change (∑ i : s, G.charge1 i) = _
  exact Finset.sum_coe_sort s G.charge1

@[simp] theorem gapJ2_toFinite {P : ProbabilityMeasure ℝ} {ι : Type*}
    (G : GapFamily P ι) (s : Finset ι) :
    gapJ2 (G.toFinite s) = ∑ i ∈ s, G.charge2 i := by
  classical
  change (∑ i : s, G.charge2 i) = _
  exact Finset.sum_coe_sort s G.charge2

theorem tau_nonneg {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) (i : ι) : 0 ≤ G.tau i :=
  hP.zeroBiasDensity_nonneg (G.v i)

theorem charge_nonneg {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) (i : ι) : 0 ≤ G.charge i :=
  mul_nonneg (G.tau_nonneg hP i) (sq_nonneg _)

theorem summable_charge {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) : Summable G.charge := by
  apply summable_of_sum_le (G.charge_nonneg hP)
  intro s
  simpa using (hP.gapJ_le_and_defect_nonneg (G.toFinite s)).1

theorem J_nonneg {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) : 0 ≤ G.J :=
  tsum_nonneg (G.charge_nonneg hP)

theorem J_le_rho_add_two_m {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) :
    G.J ≤ thirdAbsoluteMoment P + 2 * halfAbsMean P := by
  apply Real.tsum_le_of_sum_le (G.charge_nonneg hP)
  intro s
  simpa using (hP.gapJ_le_and_defect_nonneg (G.toFinite s)).1

theorem J_le_rho_add_one {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) :
    G.J ≤ thirdAbsoluteMoment P + 1 := by
  linarith [G.J_le_rho_add_two_m hP, hP.two_mul_halfAbsMean_le_one]

theorem defect_nonneg {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι) : 0 ≤ G.defect := by
  dsimp [defect]
  linarith [G.J_le_rho_add_two_m hP, hP.gamma_add_six_halfAbsMean_le_sqrt10_rho]

theorem J_le_rho_of_no_zero_crossing {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι)
    (hno : ∀ i, 0 ≤ G.u i ∨ G.v i ≤ 0) : G.J ≤ thirdAbsoluteMoment P := by
  apply Real.tsum_le_of_sum_le (G.charge_nonneg hP)
  intro s
  simpa using (hP.gapJ_le_rho_and_defect_ge_of_no_zero_crossing (G.toFinite s)
    (fun i => hno i)).1

theorem defect_ge_of_no_zero_crossing {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P) (G : GapFamily P ι)
    (hno : ∀ i, 0 ≤ G.u i ∨ G.v i ≤ 0) :
    (Real.sqrt 10 - 1) * thirdAbsoluteMoment P ≤ G.defect := by
  have hg := (abs_le.mp (abs_thirdSignedMoment_le_thirdAbsoluteMoment P)).2
  dsimp [defect]
  linarith [G.J_le_rho_of_no_zero_crossing hP hno]

/-- Uniform bounds on all finite signed subsums imply absolute convergence. -/
private theorem summable_abs_of_finite_bounds {ι : Type*} {f : ι → ℝ} {L U : ℝ}
    (h : ∀ s : Finset ι, L ≤ ∑ i ∈ s, f i ∧ ∑ i ∈ s, f i ≤ U) :
    Summable (fun i => |f i|) := by
  classical
  apply summable_of_sum_le (fun i => abs_nonneg (f i)) (c := 2 * U - L)
  intro s
  have hid : (∑ i ∈ s, |f i|) = 2 * (∑ i ∈ s.filter (fun i => 0 ≤ f i), f i) -
      ∑ i ∈ s, f i := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hfi : 0 ≤ f i
    · simp [hfi, abs_of_nonneg hfi]; ring
    · simp [hfi, abs_of_neg (lt_of_not_ge hfi)]
  rw [hid]
  linarith [(h s).1, (h (s.filter (fun i => 0 ≤ f i))).2]

/-- Finite fourth moment gives absolute convergence of the signed first gap moment. -/
theorem summable_abs_charge1 {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (G : GapFamily P ι) : Summable (fun i => |G.charge1 i|) := by
  apply summable_abs_of_finite_bounds (L := -fourthMoment P / 6) (U := fourthMoment P / 2)
  intro s
  simpa using hP.unlicensed_gapJ1_bounds h4 (G.toFinite s)

theorem summable_charge1 {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (G : GapFamily P ι) : Summable G.charge1 :=
  (G.summable_abs_charge1 hP h4).of_norm

theorem J1_bounds {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ))
    (G : GapFamily P ι) : -fourthMoment P / 6 ≤ G.J1 ∧ G.J1 ≤ fourthMoment P / 2 := by
  have hs := G.summable_charge1 hP h4
  constructor
  · exact le_of_tendsto_of_tendsto tendsto_const_nhds hs.hasSum (Filter.Eventually.of_forall fun s => by
      simpa using (hP.unlicensed_gapJ1_bounds h4 (G.toFinite s)).1)
  · exact hs.tsum_le_of_sum_le (fun s => by
      simpa using (hP.unlicensed_gapJ1_bounds h4 (G.toFinite s)).2)

/-- A global upper bound complementary to `C48`. The constant need not be
sharp: it ensures absolute convergence of the signed second gap moment. -/
theorem gapKernel2_le_two_abs_cube {u v : ℝ} (huv : u ≤ v) :
    (∫ t in u..v, (t - u) * t * |t|) ≤ 2 * ∫ t in u..v, |t| ^ 3 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => |t| ^ 3) volume a b :=
    fun a b => (show Continuous (fun t : ℝ => |t| ^ 3) by fun_prop).intervalIntegrable a b
  have hk : IntervalIntegrable (fun t : ℝ => (t - u) * t * |t|) volume u v :=
    (show Continuous (fun t : ℝ => (t - u) * t * |t|) by fun_prop).intervalIntegrable u v
  have ha : 0 ≤ ∫ t in u..v, |t| ^ 3 :=
    intervalIntegral.integral_nonneg huv (fun _ _ => by positivity)
  by_cases hu : 0 ≤ u
  · have hle : (∫ t in u..v, (t - u) * t * |t|) ≤ ∫ t in u..v, |t| ^ 3 := by
      apply intervalIntegral.integral_mono_on huv hk (hi u v)
      intro t ht
      rw [abs_of_nonneg (hu.trans ht.1)]
      nlinarith [mul_nonneg hu (sq_nonneg t)]
    linarith
  · have hu' : u < 0 := lt_of_not_ge hu
    by_cases hv : v ≤ 0
    · have hneg : 0 ≤ ∫ t in u..v, -((t - u) * t * |t|) := by
        apply intervalIntegral.integral_nonneg huv
        intro t ht
        exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.1) (ht.2.trans hv))
          (abs_nonneg t))
      rw [intervalIntegral.integral_neg] at hneg
      linarith
    · have hv' : 0 < v := lt_of_not_ge hv
      have hval : (∫ t in u..v, (t - u) * t * |t|) = centralGapP2 (-u) v := by
        simpa using integral_centralGap_P2 (neg_nonneg.mpr hu'.le) hv'.le
      have hsub : v ^ 4 / 4 ≤ ∫ t in u..v, |t| ^ 3 := by
        have h := intervalIntegral.integral_mono_interval hu'.le hv'.le le_rfl
          (Filter.Eventually.of_forall (fun t => show 0 ≤ |t| ^ 3 by positivity)) (hi u v)
        simpa [integral_abs_cube_of_nonneg (le_refl (0 : ℝ)) hv'.le] using h
      have hpoly : 0 ≤ ((-u) - v) ^ 2 * ((-u) ^ 2 + 2 * (-u) * v + 3 * v ^ 2) := by
        apply mul_nonneg (sq_nonneg _)
        have hua : 0 ≤ -u := neg_nonneg.mpr hu'.le
        positivity
      rw [hval]
      unfold centralGapP2
      nlinarith [hpoly]

private theorem finite_J2_upper {P : ProbabilityMeasure ℝ} {ι : Type*} [Fintype ι]
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    (G : FiniteGapFamily P ι) : gapJ2 G ≤ fifthAbsoluteMoment P / 2 := by
  obtain ⟨hi, hv⟩ := hP.integral_abs_cube_mul_zeroBiasDensity h5
  have hF : ∀ i, (∫ t in G.u i..G.v i, (t - G.u i) * t * |t|) ≤
      ∫ t in G.u i..G.v i, 2 * |t| ^ 3 := by
    intro i
    rw [intervalIntegral.integral_const_mul]
    exact gapKernel2_le_two_abs_cube (G.le i)
  have h := G.sum_tau_mul_le_integral hP (fun t => by positivity)
    ((hi.const_mul 2).congr (Filter.Eventually.of_forall fun t => by dsimp; ring)) hF
  have heq : (fun t : ℝ => zeroBiasDensity P t * (2 * |t| ^ 3)) =
      fun t => 2 * (zeroBiasDensity P t * |t| ^ 3) := by funext t; ring
  rw [heq, integral_const_mul] at h
  change gapJ2 G ≤ _ at h
  linarith

/-- Finite fifth absolute moment gives absolute convergence of the second gap moment. -/
theorem summable_abs_charge2 {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    (G : GapFamily P ι) : Summable (fun i => |G.charge2 i|) := by
  apply summable_abs_of_finite_bounds (L := -fifthAbsoluteMoment P / 12)
    (U := fifthAbsoluteMoment P / 2)
  intro s
  have hlo := hP.unlicensed_gapJ2_bound h5 (G.toFinite s)
  have hup := finite_J2_upper hP h5 (G.toFinite s)
  rw [gapJ2_toFinite] at hlo hup
  exact ⟨by linarith, hup⟩

theorem summable_charge2 {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    (G : GapFamily P ι) : Summable G.charge2 :=
  (G.summable_abs_charge2 hP h5).of_norm

theorem J2_bounds {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    (G : GapFamily P ι) :
    -fifthAbsoluteMoment P / 12 ≤ G.J2 ∧ G.J2 ≤ fifthAbsoluteMoment P / 2 := by
  have hs := G.summable_charge2 hP h5
  constructor
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds hs.hasSum
    apply Filter.Eventually.of_forall
    intro s
    have h := hP.unlicensed_gapJ2_bound h5 (G.toFinite s)
    rw [gapJ2_toFinite] at h
    linarith
  · exact hs.tsum_le_of_sum_le (fun s => by
      simpa using finite_J2_upper hP h5 (G.toFinite s))

theorem neg_three_mul_J2_le {P : ProbabilityMeasure ℝ} {ι : Type*}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ))
    (G : GapFamily P ι) : -3 * G.J2 ≤ fifthAbsoluteMoment P / 4 := by
  linarith [(G.J2_bounds hP h5).1]

end GapFamily
end BerryEsseen
