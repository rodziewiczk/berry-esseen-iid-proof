module

public import Sharp.MomentFile

/-! Initial ρ, β, γ coverage for the seventeen-summand optimizer. -/

@[expose] public section
open BerryEsseen MeasureTheory
namespace Sharp.Seventeen.Seed

set_option maxRecDepth 8192
set_option maxHeartbeats 0

checked_moment_band band00 "../data/seed17.txt" 0
checked_moment_band band01 "../data/seed17.txt" 1
checked_moment_band band02 "../data/seed17.txt" 2
checked_moment_band band03 "../data/seed17.txt" 3
checked_moment_band band04 "../data/seed17.txt" 4
checked_moment_band band05 "../data/seed17.txt" 5
checked_moment_band band06 "../data/seed17.txt" 6
checked_moment_band band07 "../data/seed17.txt" 7
checked_moment_band band08 "../data/seed17.txt" 8
checked_moment_band band09 "../data/seed17.txt" 9
checked_moment_band band10 "../data/seed17.txt" 10
checked_moment_band band11 "../data/seed17.txt" 11
checked_moment_band band12 "../data/seed17.txt" 12
checked_moment_band band13 "../data/seed17.txt" 13
checked_moment_band band14 "../data/seed17.txt" 14
checked_moment_band band15 "../data/seed17.txt" 15
checked_moment_band band16 "../data/seed17.txt" 16
checked_moment_band band17 "../data/seed17.txt" 17
checked_moment_band band18 "../data/seed17.txt" 18
checked_moment_band band19 "../data/seed17.txt" 19
checked_moment_band band20 "../data/seed17.txt" 20
checked_moment_band band21 "../data/seed17.txt" 21
checked_moment_band band22 "../data/seed17.txt" 22
checked_moment_band band23 "../data/seed17.txt" 23

noncomputable def bands : List {m : MomentBand // m.check = true} :=
  [band00, band01, band02, band03, band04, band05, band06, band07,
   band08, band09, band10, band11, band12, band13, band14, band15,
   band16, band17, band18, band19, band20, band21, band22, band23]

theorem covers_rho : coversRange (fun m => m.val.rho) 1 (7361/4000) bands = true := by
  decide +kernel

theorem starting_box_count : (bands.map (fun m => 14*m.val.signs.length)).sum = 10752 := by
  decide +kernel

/-- All three moments belong to one and the same original Python box. -/
theorem placement {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (cap : thirdAbsoluteMoment P ≤ 7361/4000) :
    ∃ m ∈ bands, ∃ s ∈ m.val.signs, ∃ i : Fin 14,
      m.val.rho.Contains (thirdAbsoluteMoment P) ∧ s.beta.Contains (signedSecondMoment P) ∧
      (s.gamma.fourteenth i).Contains (thirdSignedMoment P) :=
  momentGrid_placement covers_rho hP cap

end Sharp.Seventeen.Seed
