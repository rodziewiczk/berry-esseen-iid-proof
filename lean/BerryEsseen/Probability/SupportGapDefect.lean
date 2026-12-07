module

public import BerryEsseen.Probability.SupportGaps
public import BerryEsseen.Analysis.CountableGapCentral
public import BerryEsseen.Probability.CompactMoments

/-!
# The defect defined by all actual support gaps

The gap family is constructed from the law's closed support. Its convergence,
moment estimates and central-gap licensing require no supplied enumeration,
gap bound, or finite-support hypothesis. Higher moments enter only the signed
gap moments; for an attaining law they follow from proved compactness.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace BerryEsseen

/-- Sum over every bounded complementary gap of the actual support. -/
def supportGapJ (P : ProbabilityMeasure ℝ) : ℝ := (boundedSupportGaps P).J

def supportGapJ1 (P : ProbabilityMeasure ℝ) : ℝ := (boundedSupportGaps P).J1

def supportGapJ2 (P : ProbabilityMeasure ℝ) : ℝ := (boundedSupportGaps P).J2

/-- The manuscript's defect, with its gap term constructed from this law. -/
def supportGapDefect (P : ProbabilityMeasure ℝ) : ℝ := (boundedSupportGaps P).defect

theorem StandardizedLaw.supportGapJ_summable {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : Summable (boundedSupportGaps P).charge :=
  (boundedSupportGaps P).summable_charge hP

/-- The full gap sum is nonnegative and bounded using only the third moment. -/
theorem StandardizedLaw.supportGapJ_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) :
    0 ≤ supportGapJ P ∧
      supportGapJ P ≤ thirdAbsoluteMoment P + 2 * halfAbsMean P ∧
      supportGapJ P ≤ thirdAbsoluteMoment P + 1 :=
  ⟨(boundedSupportGaps P).J_nonneg hP, (boundedSupportGaps P).J_le_rho_add_two_m hP,
    (boundedSupportGaps P).J_le_rho_add_one hP⟩

theorem StandardizedLaw.supportGapDefect_nonneg {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P) : 0 ≤ supportGapDefect P :=
  (boundedSupportGaps P).defect_nonneg hP

/-- Zero in the support prevents any zero-crossing gap, including for laws
with infinitely many support components. -/
theorem StandardizedLaw.supportGapDefect_ge_of_zero_mem_support
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hzero : (0 : ℝ) ∈ (P : Measure ℝ).support) :
    supportGapJ P ≤ thirdAbsoluteMoment P ∧
      (Real.sqrt 10 - 1) * thirdAbsoluteMoment P ≤ supportGapDefect P :=
  ⟨(boundedSupportGaps P).J_le_rho_of_no_zero_crossing hP
      (boundedSupportGaps_no_zero_crossing hzero),
    (boundedSupportGaps P).defect_ge_of_no_zero_crossing hP
      (boundedSupportGaps_no_zero_crossing hzero)⟩

theorem StandardizedLaw.zero_not_mem_support_of_small_supportGapDefect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hD : supportGapDefect P < (Real.sqrt 10 - 1) * thirdAbsoluteMoment P) :
    (0 : ℝ) ∉ (P : Measure ℝ).support := by
  intro hzero
  exact not_lt_of_ge (hP.supportGapDefect_ge_of_zero_mem_support hzero).2 hD

/-- A genuinely small defect licenses the unique actual central support gap. -/
theorem StandardizedLaw.existsUnique_central_gap_of_small_supportGapDefect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hD : supportGapDefect P < (Real.sqrt 10 - 1) * thirdAbsoluteMoment P) :
    ∃! g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right :=
  hP.existsUnique_boundedSupportGap_at_zero
    (hP.zero_not_mem_support_of_small_supportGapDefect hD)

/-- The no-zero-atom condition used by the strict opposite-sign formula is
derived once the actual defect licenses a central support gap. -/
theorem StandardizedLaw.measure_zero_atom_of_small_supportGapDefect
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hD : supportGapDefect P < (Real.sqrt 10 - 1) * thirdAbsoluteMoment P) :
    (P : Measure ℝ) ({0} : Set ℝ) = 0 := by
  apply measure_mono_null ?_ Measure.measure_compl_support
  intro x hx
  change x ∉ (P : Measure ℝ).support
  rw [Set.mem_singleton_iff.mp hx]
  exact hP.zero_not_mem_support_of_small_supportGapDefect hD

/-- Full countable outer-charge control gives the manuscript's width bound
for an actual central gap, without an assumed outer remainder estimate. -/
theorem StandardizedLaw.central_support_gap_defect_bounds
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (g : BoundedSupportGap P) (hu : g.left < 0) (hv : 0 < g.right) :
    centralTPos P g.right + centralTNeg P (-g.left) ≤ supportGapDefect P / 2 ∧
      (supportGapDefect P ≤ 2 → Real.sqrt (2 - supportGapDefect P) ≤ g.right - g.left) := by
  have h := (boundedSupportGaps P).central_defect_bounds hP
    (fun i => i.left_lt_right) g hu hv
  have h := h.2
  change centralTPos P g.right + centralTNeg P (-g.left) ≤ supportGapDefect P / 2 ∧
    (supportGapDefect P ≤ 2 → Real.sqrt (2 - supportGapDefect P) ≤ -g.left + g.right) at h
  simpa only [sub_eq_add_neg, add_comm] using h

/-- At defect at most two, the gap is constructed as well as bounded. -/
theorem StandardizedLaw.exists_central_gap_of_supportGapDefect_le_two
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hD : supportGapDefect P ≤ 2) :
    ∃ g : BoundedSupportGap P, g.left < 0 ∧ 0 < g.right ∧
      Real.sqrt (2 - supportGapDefect P) ≤ g.right - g.left ∧
      centralTPos P g.right + centralTNeg P (-g.left) ≤ supportGapDefect P / 2 := by
  have hs : (3 : ℝ) < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hr := hP.thirdAbsoluteMoment_ge_one
  have hsmall : supportGapDefect P < (Real.sqrt 10 - 1) * thirdAbsoluteMoment P := by
    nlinarith
  obtain ⟨g, hg, _⟩ := hP.existsUnique_central_gap_of_small_supportGapDefect hsmall
  have hb := hP.central_support_gap_defect_bounds g hg.1 hg.2
  exact ⟨g, hg.1, hg.2, hb.2 hD, hb.1⟩

theorem StandardizedLaw.supportGapJ1_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h4 : Integrable (fun x : ℝ => x ^ 4) (P : Measure ℝ)) :
    -fourthMoment P / 6 ≤ supportGapJ1 P ∧ supportGapJ1 P ≤ fourthMoment P / 2 :=
  (boundedSupportGaps P).J1_bounds hP h4

theorem StandardizedLaw.supportGapJ2_bounds {P : ProbabilityMeasure ℝ}
    (hP : StandardizedLaw P)
    (h5 : Integrable (fun x : ℝ => |x| ^ 5) (P : Measure ℝ)) :
    -fifthAbsoluteMoment P / 12 ≤ supportGapJ2 P ∧
      supportGapJ2 P ≤ fifthAbsoluteMoment P / 2 :=
  (boundedSupportGaps P).J2_bounds hP h5

/-- For an actual attaining law, convergence of both signed support-gap sums
follows from the previously proved compactness theorem. -/
theorem supportGapMoments_summable_of_attains
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (n : ℕ) (hn : 0 < n) (H : ℝ)
    (hmax : Real.sqrt (n : ℝ) / thirdAbsoluteMoment P *
      (rawSumCDF P n H - gaussianCDF (H / Real.sqrt (n : ℝ))) = optimalConstant n) :
    Summable (fun g => |(boundedSupportGaps P).charge1 g|) ∧
      Summable (fun g => |(boundedSupportGaps P).charge2 g|) :=
  ⟨(boundedSupportGaps P).summable_abs_charge1 hP
      (integrable_pow_of_attains hP n hn H hmax 4),
    (boundedSupportGaps P).summable_abs_charge2 hP
      (integrable_abs_pow_of_attains hP n hn H hmax 5)⟩

end BerryEsseen
