module

public import Sharp.FixedIndexSupport
public import BerryEsseen.Probability.CantelliBound
public import BerryEsseen.Certificates.Data.PrawitzN15To19Checks01
public import BerryEsseen.Certificates.Data.PrawitzN15To19Checks02
public import BerryEsseen.Certificates.Data.SupportTailN15To19Checks

/-! Any first violation in the five fixed sample sizes has small third
moment. Cantelli gives the outer cutoff; the two checked smoothing bounds
overlap at 19/10. Both are applied to the very same optimizing law. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.FixedIndex

private def upperMomentCover : PrawitzCoverSpec where
  ns := [15,16,17,18,19]
  rhoStart := ⟨169,125⟩
  rhoEnd := ⟨19,10⟩
  target := prawitzFourierTarget
  eps := prawitzDefaultEps
  strips := [
    prawitzN15To19Strip07,prawitzN15To19Strip08,prawitzN15To19Strip09,prawitzN15To19Strip10,
    prawitzN15To19Strip11,prawitzN15To19Strip12,prawitzN15To19Strip13,prawitzN15To19Strip14,
    prawitzN15To19Strip15,prawitzN15To19Strip16,prawitzN15To19Strip17,prawitzN15To19Strip18,
    prawitzN15To19Strip19,prawitzN15To19Strip20,prawitzN15To19Strip21,prawitzN15To19Strip22,
    prawitzN15To19Strip23,prawitzN15To19Strip24,prawitzN15To19Strip25,prawitzN15To19Strip26,
    prawitzN15To19Strip27,prawitzN15To19Strip28]

private theorem upperMomentCover_checked : checkCoverSpec upperMomentCover = true := by
  apply checkCoverSpec_of_strips (by prawitz_kernel_rfl)
  apply List.all_eq_true.mp
  simp only [upperMomentCover,List.all_cons,List.all_nil,Bool.true_and,
    prawitzN15To19Strip07_ok,prawitzN15To19Strip08_ok,prawitzN15To19Strip09_ok,prawitzN15To19Strip10_ok,
    prawitzN15To19Strip11_ok,prawitzN15To19Strip12_ok,prawitzN15To19Strip13_ok,prawitzN15To19Strip14_ok,
    prawitzN15To19Strip15_ok,prawitzN15To19Strip16_ok,prawitzN15To19Strip17_ok,prawitzN15To19Strip18_ok,
    prawitzN15To19Strip19_ok,prawitzN15To19Strip20_ok,prawitzN15To19Strip21_ok,prawitzN15To19Strip22_ok,
    prawitzN15To19Strip23_ok,prawitzN15To19Strip24_ok,prawitzN15To19Strip25_ok,prawitzN15To19Strip26_ok,
    prawitzN15To19Strip27_ok,prawitzN15To19Strip28_ok]

private def radiusOK (s : SupportStripSpec) : Bool :=
  s.rhoHi.valid && s.R.valid &&
    (s.R.den*(4*s.rhoHi.num+5*s.rhoHi.den) ≤ 2*s.rhoHi.den*s.R.num : Bool)

private theorem radius_ok : supTailN15To19Cover.strips.all radiusOK = true := by
  decide +kernel

private theorem physical_radius {s : SupportStripSpec} (h : radiusOK s = true) :
    2*s.rhoHi.toReal+5/2 ≤ s.R.toReal := by
  simp only [radiusOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨dh,dR⟩,le⟩ := h
  have hr := s.rhoHi.den_pos_of_valid dh
  have hR := s.R.den_pos_of_valid dR
  have scaled : (s.R.den:ℝ)*(4*(s.rhoHi.num:ℝ)+5*s.rhoHi.den) ≤
      2*(s.rhoHi.den:ℝ)*s.R.num := by exact_mod_cast le
  unfold URat.toReal
  field_simp
  nlinarith only [scaled]

private theorem indices {n : ℕ} (a : 15 ≤ n) (b : n ≤ 19) : n ∈ [15,16,17,18,19] := by
  simp only [List.mem_cons,List.not_mem_nil]
  omega

theorem near_moment_score {n : ℕ} (a : 15 ≤ n) (b : n ≤ 19)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (band : thirdAbsoluteMoment P ∈ Set.Icc (169/125 : ℝ) (19/10)) :
    normalizedScore P n < 4097/10000 :=
  law.normalizedScore_lt_of_checkCoverSpec upperMomentCover_checked (indices a b) band

theorem middle_moment_score {n : ℕ} (a : 15 ≤ n) (b : n ≤ 19)
    {P : ProbabilityMeasure ℝ} (law : StandardizedLaw P)
    (lo : 169/125 ≤ thirdAbsoluteMoment P) (hi : thirdAbsoluteMoment P ≤ 29/5)
    (support : ∀ᵐ x ∂(P : Measure ℝ), |x| ≤ 2*thirdAbsoluteMoment P+5/2) :
    normalizedScore P n < 4097/10000 := by
  by_cases near : thirdAbsoluteMoment P ≤ 19/10
  · exact near_moment_score a b law ⟨lo,near⟩
  apply law.normalizedScore_lt_of_checkSupportCoverSpec supTailN15To19Cover_ok (indices a b)
  · exact ⟨le_of_not_ge near,hi⟩
  · intro s hs hρ
    have bound := physical_radius (List.all_eq_true.mp radius_ok s hs)
    filter_upwards [support] with x hx
    linarith only [hx,hρ.2,bound]

theorem FirstViolation.small_moment {n : ℕ} (a : 15 ≤ n) (b : n ≤ 19)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FirstViolation n P H)
    (bad : esseenConstant < optimalConstant n) : thirdAbsoluteMoment P < 169/125 := by
  have hn : 0 < n := by omega
  have cantelli := closedCDF_sub_gaussianCDF_lt_271_div_500 (normalizedSumLaw P n)
    (integrable_id_normalizedSumLaw f.law _) (integrable_sq_normalizedSumLaw f.law _)
    (integral_id_normalizedSumLaw f.law _) (integral_sq_normalizedSumLaw f.law n hn).le (H/Real.sqrt n)
  have tail := (div_lt_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mp (f.violates.trans cantelli)
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)
  have r : Real.sqrt n ≤ 109/25 := by nlinarith only [sq,(show (n:ℝ) ≤ 19 by exact_mod_cast b)]
  have cap : thirdAbsoluteMoment P ≤ 29/5 := by
    linarith only [tail,r,mul_le_mul_of_nonneg_right esseen_enclosure.1 f.law.thirdAbsoluteMoment_pos.le]
  by_contra! lower
  have support : ∀ᵐ x ∂(P : Measure ℝ), x ∈ (P : Measure ℝ).support := by
    rw [ae_iff]; exact Measure.measure_compl_support
  have estimate := middle_moment_score a b f.law lower cap
    (support.mono fun x hx => (f.linear_support_radius a bad x hx).le)
  linarith only [f.score_le_normalized hn,estimate,bad,esseen_enclosure.1]

end Sharp.FixedIndex
