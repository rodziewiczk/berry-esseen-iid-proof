module

public import Sharp.FixedIndexContact
public import Sharp.EsseenConstant
public import BerryEsseen.Probability.CantelliBound
public import BerryEsseen.Certificates.Data.PrawitzN10To14Checks03
public import BerryEsseen.Certificates.Data.SupportTailN10To14AChecks
public import BerryEsseen.Certificates.Data.SupportTailN10To14BChecks

/-! The manuscript uses the affine Berry–Esseen bound to obtain the moment
ceiling in E.4. Here the last two unconditional smoothing strips, followed by
bounded-support smoothing and Cantelli, give the needed consequence at 10–12. -/

@[expose] public section
noncomputable section
open BerryEsseen MeasureTheory
namespace Sharp.SmallMoments.Compact

private def nearCover : PrawitzCoverSpec where
  ns := [10,11,12,13,14]
  rhoStart := ⟨367,200⟩
  rhoEnd := ⟨15,8⟩
  eps := prawitzDefaultEps
  target := prawitzFourierTarget
  strips := [prawitzN10To14Strip32,prawitzN10To14Strip33]

private theorem near_checked : checkCoverSpec nearCover = true := by
  apply checkCoverSpec_of_strips (by prawitz_kernel_rfl)
  apply List.all_eq_true.mp
  simp only [nearCover,List.all_cons,List.all_nil,Bool.true_and,
    prawitzN10To14Strip32_ok,prawitzN10To14Strip33_ok]

/-- Every strip allows the support radius obtained from predecessor contact. -/
private def acceptsRadius (s : SupportStripSpec) : Bool :=
  s.rhoHi.valid && s.R.valid &&
    decide (s.R.den*(4*s.rhoHi.num+5*s.rhoHi.den) ≤ 2*s.rhoHi.den*s.R.num)

private theorem score_on_cover {c : SupportCoverSpec} (checked : checkSupportCoverSpec c = true)
    (radii : c.strips.all acceptsRadius = true) {n : ℕ} (hn : 4 ≤ n) (member : n ∈ c.ns)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FixedIndex.FirstViolation n P H)
    (pred : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n)
    (moment : thirdAbsoluteMoment P ∈ Set.Icc c.rhoStart.toReal c.rhoEnd.toReal) :
    normalizedScore P n < c.target.toReal := by
  apply f.law.normalizedScore_lt_of_checkSupportCoverSpec checked member moment
  intro s hs band
  have ok := List.all_eq_true.mp radii s hs
  simp only [acceptsRadius,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨dh,dR⟩,le⟩ := ok
  have hr := s.rhoHi.den_pos_of_valid dh
  have hR := s.R.den_pos_of_valid dR
  have scaled : (s.R.den:ℝ)*(4*(s.rhoHi.num:ℝ)+5*s.rhoHi.den) ≤
      2*(s.rhoHi.den:ℝ)*s.R.num := by exact_mod_cast le
  have allowed : 2*s.rhoHi.toReal+5/2 ≤ s.R.toReal := by
    unfold URat.toReal
    field_simp
    nlinarith only [scaled]
  have support := ae_abs_le_two_mul_add_five_halves_of_attains f.law hn pred bad.le
    (by linarith only [esseen_enclosure.1,bad]) f.attains band.2
  exact support.mono fun _ hx => hx.trans allowed

theorem first_violation_moment_ceiling {n : ℕ} (idx : n=10 ∨ n=11 ∨ n=12)
    {P : ProbabilityMeasure ℝ} {H : ℝ} (f : FixedIndex.FirstViolation n P H)
    (pred : optimalConstant (n-1) ≤ esseenConstant) (bad : esseenConstant < optimalConstant n) :
    thirdAbsoluteMoment P < 7361/4000 := by
  by_contra! lower
  have hn : 0 < n := by omega
  have ns : n ∈ [10,11,12,13,14] := by rcases idx with rfl|rfl|rfl <;> decide
  suffices score : normalizedScore P n < 4097/10000 by
    linarith only [score,f.score_le_normalized hn,esseen_enclosure.1,bad]
  by_cases near : thirdAbsoluteMoment P ≤ 15/8
  · exact f.law.normalizedScore_lt_of_checkCoverSpec near_checked ns
      ⟨(by norm_num : (367/200:ℝ) ≤ 7361/4000).trans lower,near⟩
  by_cases middle : thirdAbsoluteMoment P ≤ 21/5
  · exact score_on_cover supTailN10To14ACover_ok (by decide +kernel) (by omega) ns f pred bad
      ⟨le_of_not_ge near,middle⟩
  by_cases ten : n = 10
  · subst n
    apply f.law.normalizedScore_lt_fourier_cap_of_cantelli (by decide)
    have root : Real.sqrt (10:ℝ) < 317/100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith only [root,middle]
  by_cases far : thirdAbsoluteMoment P ≤ 5
  · have member : n ∈ [11,12,13,14] := by
      rcases idx with rfl|rfl|rfl <;> first | contradiction | decide
    have endpoint : supTailN10To14BCover.rhoEnd.toReal = (5:ℝ) := by
      change (URat.mk 5 1).toReal = _
      norm_num [URat.toReal]
    exact score_on_cover supTailN10To14BCover_ok (by decide +kernel) (by omega) member f pred bad
      ⟨le_of_not_ge middle,endpoint.symm ▸ far⟩
  apply f.law.normalizedScore_lt_fourier_cap_of_cantelli hn
  have small : (n:ℝ) ≤ 12 := by exact_mod_cast (show n ≤ 12 by omega)
  have root : Real.sqrt (n:ℝ) < 7/2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  linarith only [root,far]

end Sharp.SmallMoments.Compact
#print axioms Sharp.SmallMoments.Compact.first_violation_moment_ceiling
