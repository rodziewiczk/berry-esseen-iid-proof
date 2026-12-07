module

public import BerryEsseen.Certificates.PrawitzQuadrature
public import BerryEsseen.Certificates.Data.PrawitzN10To14
public import BerryEsseen.Certificates.Data.PrawitzN10To14Checks00
public import BerryEsseen.Certificates.Data.PrawitzN10To14Checks01
public import BerryEsseen.Certificates.Data.PrawitzN10To14Checks02
public import BerryEsseen.Certificates.Data.PrawitzN10To14Checks03
public import BerryEsseen.Certificates.Data.PrawitzN15To19
public import BerryEsseen.Certificates.Data.PrawitzN15To19Checks00
public import BerryEsseen.Certificates.Data.PrawitzN15To19Checks01
public import BerryEsseen.Certificates.Data.PrawitzN15To19Checks02
public import BerryEsseen.Certificates.Data.PrawitzN20
public import BerryEsseen.Certificates.Data.PrawitzN20Checks00
public import BerryEsseen.Certificates.Data.PrawitzN20Checks01
public import BerryEsseen.Certificates.Data.PrawitzN20Checks02
public import BerryEsseen.Certificates.Data.PrawitzN20Checks03
public import BerryEsseen.Certificates.Data.PrawitzN20Checks04
public import BerryEsseen.Certificates.Data.PrawitzN20Checks05
public import BerryEsseen.Certificates.Data.PrawitzN20Checks06
public import BerryEsseen.Certificates.Data.PrawitzN20Checks07
public import BerryEsseen.Certificates.Data.PrawitzN20Checks08
public import BerryEsseen.Certificates.Data.PrawitzN20Checks09
public import BerryEsseen.Certificates.Data.PrawitzN20Checks10
public import BerryEsseen.Certificates.Data.PrawitzN20Checks11
public import BerryEsseen.Certificates.FourierAndPearsonCerts

/-!
# Finite Fourier Numerical Exclusions on Actual Standardized Laws (`j:finite:region-table`)

This module assembles the kernel-checked Prawitz quadrature covers across all
unrestricted literal-`n` Fourier rows of manuscript Table `j:finite:region-table`
(`sections/finite.tex`, `n = 10..39`):

- `n = 10..14` on `thirdAbsoluteMoment P ∈ Set.Icc (71 / 50) (15 / 8)`
  (`PrawitzN10To14`, `34` strips, `34` cells, `2,590` panels)
- `n = 15..19` on `thirdAbsoluteMoment P ∈ Set.Icc (33 / 25) (19 / 10)`
  (`PrawitzN15To19`, `29` strips, `29` cells, `1,936` panels)
- `n = 20..39` (`20..24`, `25..34`, `35..39`) on `thirdAbsoluteMoment P ∈ Set.Icc (6 / 5) (19 / 10)`
  (`PrawitzN20`, `31` strips, `105` cells, `5,900` panels)

Every regional exclusion theorem takes **only** `(hP : StandardizedLaw P)` and
the closed `thirdAbsoluteMoment P` interval membership `hρ` (plus index membership
for batch theorems), proving both `normalizedScore P n < 4097 / 10000` and
`normalizedScore P n < esseenConstant` via `certConstCE_lower`. No bounded-support,
higher-moment, no-zero-atom (`P {0} = 0`), optimizer, or external oracle assumption
enters any theorem.

**Scope note:** These theorems establish regional exclusions strictly on their stated
closed `ρ` intervals (the unrestricted Fourier complements in Table `j:finite:region-table`).
Smaller-`ρ` count/support-assisted regimes and larger-`ρ` affine tails lie outside these
intervals, so this module does **not** claim `optimalConstant n ≤ esseenConstant`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace BerryEsseen

/-! ## 1. Pilot Substrip Exclusion (`n = 20`, `ρ ∈ [6/5, 601/500]`) -/

/-- Support-free `n = 20` Prawitz Fourier score exclusion on the first closed
substrip `thirdAbsoluteMoment P ∈ [6/5, 601/500]`: `normalizedScore P 20 < 4097 / 10000`
for every `StandardizedLaw P` with `thirdAbsoluteMoment P ∈ [6/5, 601/500]`
(with no bounded-support, higher-moment, or no-zero-atom assumption). -/
theorem StandardizedLaw.normalizedScore_twenty_lt_fourier_cap_substrip
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (601 / 500)) :
    normalizedScore P 20 < (4097 / 10000 : ℝ) := by
  have hn : (20 : ℕ) ∈ ([20] : List Nat) := List.Mem.head []
  have hlo : prawitzN20Strip00.rhoLo.toReal = (6 / 5 : ℝ) := by
    change (URat.mk 6 5).toReal = (6 / 5 : ℝ)
    norm_num [URat.toReal]
  have hhi : prawitzN20Strip00.rhoHi.toReal = (601 / 500 : ℝ) := by
    change (URat.mk 601 500).toReal = (601 / 500 : ℝ)
    norm_num [URat.toReal]
  have htgt : prawitzFourierTarget.toReal = (4097 / 10000 : ℝ) := by
    norm_num [prawitzFourierTarget, URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc prawitzN20Strip00.rhoLo.toReal prawitzN20Strip00.rhoHi.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkRhoStripSpec prawitzN20Strip00_ok hn hρ'

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_lt_fourier_cap_substrip`. -/
theorem normalizedScore_twenty_lt_fourier_cap_substrip
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (601 / 500)) :
    normalizedScore P 20 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_lt_fourier_cap_substrip hρ

/-- Support-free `n = 20` Esseen-constant regional exclusion on the pilot substrip
`thirdAbsoluteMoment P ∈ [6/5, 601/500]` (`normalizedScore P 20 < esseenConstant`,
with no bounded-support, higher-moment, or no-zero-atom assumption). -/
theorem StandardizedLaw.normalizedScore_twenty_lt_esseenConstant_substrip
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (601 / 500)) :
    normalizedScore P 20 < esseenConstant :=
  (hP.normalizedScore_twenty_lt_fourier_cap_substrip hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_lt_esseenConstant_substrip`. -/
theorem normalizedScore_twenty_lt_esseenConstant_substrip
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (601 / 500)) :
    normalizedScore P 20 < esseenConstant :=
  hP.normalizedScore_twenty_lt_esseenConstant_substrip hρ

/-! ## 2. Cover Verification Theorems (`n = 20`, `n = 20..39`, `n = 15..19`, `n = 10..14`) -/

/-- Kernel verification of the 31-strip contiguous cover header on `[6/5, 19/10]` at `n = 20`. -/
theorem prawitzN20Cover_header_ok :
    checkCoverHeader prawitzN20Cover = true := by
  prawitz_kernel_rfl

/-- Complete kernel-verified `checkCoverSpec` certificate for `prawitzN20Cover`
(`31` strips, `105` cells, `5,900` panels across `ρ ∈ [6/5, 19/10]` at `n = 20`). -/
theorem prawitzN20Cover_ok :
    checkCoverSpec prawitzN20Cover = true := by
  refine checkCoverSpec_of_strips prawitzN20Cover_header_ok ?_
  intro strip hstrip
  change strip ∈ [prawitzN20Strip00, prawitzN20Strip01, prawitzN20Strip02, prawitzN20Strip03, prawitzN20Strip04, prawitzN20Strip05, prawitzN20Strip06, prawitzN20Strip07, prawitzN20Strip08, prawitzN20Strip09, prawitzN20Strip10, prawitzN20Strip11, prawitzN20Strip12, prawitzN20Strip13, prawitzN20Strip14, prawitzN20Strip15, prawitzN20Strip16, prawitzN20Strip17, prawitzN20Strip18, prawitzN20Strip19, prawitzN20Strip20, prawitzN20Strip21, prawitzN20Strip22, prawitzN20Strip23, prawitzN20Strip24, prawitzN20Strip25, prawitzN20Strip26, prawitzN20Strip27, prawitzN20Strip28, prawitzN20Strip29, prawitzN20Strip30] at hstrip
  cases hstrip with
  | head => exact prawitzN20Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact prawitzN20Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact prawitzN20Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact prawitzN20Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact prawitzN20Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact prawitzN20Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact prawitzN20Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact prawitzN20Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact prawitzN20Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact prawitzN20Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact prawitzN20Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact prawitzN20Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact prawitzN20Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact prawitzN20Strip13_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact prawitzN20Strip14_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact prawitzN20Strip15_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact prawitzN20Strip16_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact prawitzN20Strip17_ok
                                    | tail _ hstrip =>
                                      cases hstrip with
                                      | head => exact prawitzN20Strip18_ok
                                      | tail _ hstrip =>
                                        cases hstrip with
                                        | head => exact prawitzN20Strip19_ok
                                        | tail _ hstrip =>
                                          cases hstrip with
                                          | head => exact prawitzN20Strip20_ok
                                          | tail _ hstrip =>
                                            cases hstrip with
                                            | head => exact prawitzN20Strip21_ok
                                            | tail _ hstrip =>
                                              cases hstrip with
                                              | head => exact prawitzN20Strip22_ok
                                              | tail _ hstrip =>
                                                cases hstrip with
                                                | head => exact prawitzN20Strip23_ok
                                                | tail _ hstrip =>
                                                  cases hstrip with
                                                  | head => exact prawitzN20Strip24_ok
                                                  | tail _ hstrip =>
                                                    cases hstrip with
                                                    | head => exact prawitzN20Strip25_ok
                                                    | tail _ hstrip =>
                                                      cases hstrip with
                                                      | head => exact prawitzN20Strip26_ok
                                                      | tail _ hstrip =>
                                                        cases hstrip with
                                                        | head => exact prawitzN20Strip27_ok
                                                        | tail _ hstrip =>
                                                          cases hstrip with
                                                          | head => exact prawitzN20Strip28_ok
                                                          | tail _ hstrip =>
                                                            cases hstrip with
                                                            | head => exact prawitzN20Strip29_ok
                                                            | tail _ hstrip =>
                                                              cases hstrip with
                                                              | head => exact prawitzN20Strip30_ok
                                                              | tail _ hstrip =>
                                                                nomatch hstrip

/-- Kernel verification of the 31-strip contiguous cover header on `[6/5, 19/10]` across `n = 20..39`. -/
theorem prawitzN20To39Cover_header_ok :
    checkCoverHeader prawitzN20To39Cover = true := by
  prawitz_kernel_rfl

/-- Complete kernel-verified `checkCoverSpec` certificate for `prawitzN20To39Cover`
(`31` strips, `105` cells, `5,900` panels across `ρ ∈ [6/5, 19/10]` for `n = 20..39`). -/
theorem prawitzN20To39Cover_ok :
    checkCoverSpec prawitzN20To39Cover = true := by
  refine checkCoverSpec_of_strips prawitzN20To39Cover_header_ok ?_
  intro strip hstrip
  change strip ∈ [prawitzN20Strip00, prawitzN20Strip01, prawitzN20Strip02, prawitzN20Strip03, prawitzN20Strip04, prawitzN20Strip05, prawitzN20Strip06, prawitzN20Strip07, prawitzN20Strip08, prawitzN20Strip09, prawitzN20Strip10, prawitzN20Strip11, prawitzN20Strip12, prawitzN20Strip13, prawitzN20Strip14, prawitzN20Strip15, prawitzN20Strip16, prawitzN20Strip17, prawitzN20Strip18, prawitzN20Strip19, prawitzN20Strip20, prawitzN20Strip21, prawitzN20Strip22, prawitzN20Strip23, prawitzN20Strip24, prawitzN20Strip25, prawitzN20Strip26, prawitzN20Strip27, prawitzN20Strip28, prawitzN20Strip29, prawitzN20Strip30] at hstrip
  cases hstrip with
  | head => exact prawitzN20Strip00_20To39_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact prawitzN20Strip01_20To39_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact prawitzN20Strip02_20To39_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact prawitzN20Strip03_20To39_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact prawitzN20Strip04_20To39_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact prawitzN20Strip05_20To39_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact prawitzN20Strip06_20To39_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact prawitzN20Strip07_20To39_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact prawitzN20Strip08_20To39_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact prawitzN20Strip09_20To39_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact prawitzN20Strip10_20To39_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact prawitzN20Strip11_20To39_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact prawitzN20Strip12_20To39_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact prawitzN20Strip13_20To39_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact prawitzN20Strip14_20To39_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact prawitzN20Strip15_20To39_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact prawitzN20Strip16_20To39_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact prawitzN20Strip17_20To39_ok
                                    | tail _ hstrip =>
                                      cases hstrip with
                                      | head => exact prawitzN20Strip18_20To39_ok
                                      | tail _ hstrip =>
                                        cases hstrip with
                                        | head => exact prawitzN20Strip19_20To39_ok
                                        | tail _ hstrip =>
                                          cases hstrip with
                                          | head => exact prawitzN20Strip20_20To39_ok
                                          | tail _ hstrip =>
                                            cases hstrip with
                                            | head => exact prawitzN20Strip21_20To39_ok
                                            | tail _ hstrip =>
                                              cases hstrip with
                                              | head => exact prawitzN20Strip22_20To39_ok
                                              | tail _ hstrip =>
                                                cases hstrip with
                                                | head => exact prawitzN20Strip23_20To39_ok
                                                | tail _ hstrip =>
                                                  cases hstrip with
                                                  | head => exact prawitzN20Strip24_20To39_ok
                                                  | tail _ hstrip =>
                                                    cases hstrip with
                                                    | head => exact prawitzN20Strip25_20To39_ok
                                                    | tail _ hstrip =>
                                                      cases hstrip with
                                                      | head => exact prawitzN20Strip26_20To39_ok
                                                      | tail _ hstrip =>
                                                        cases hstrip with
                                                        | head => exact prawitzN20Strip27_20To39_ok
                                                        | tail _ hstrip =>
                                                          cases hstrip with
                                                          | head => exact prawitzN20Strip28_20To39_ok
                                                          | tail _ hstrip =>
                                                            cases hstrip with
                                                            | head => exact prawitzN20Strip29_20To39_ok
                                                            | tail _ hstrip =>
                                                              cases hstrip with
                                                              | head => exact prawitzN20Strip30_20To39_ok
                                                              | tail _ hstrip =>
                                                                nomatch hstrip

/-- Kernel verification of the 29-strip contiguous cover header on `[33/25, 19/10]` across `n = 15..19`. -/
theorem prawitzN15To19Cover_header_ok :
    checkCoverHeader prawitzN15To19Cover = true := by
  prawitz_kernel_rfl

/-- Complete kernel-verified `checkCoverSpec` certificate for `prawitzN15To19Cover`
(`29` strips, `29` cells, `1,936` panels across `ρ ∈ [33/25, 19/10]` for `n = 15..19`). -/
theorem prawitzN15To19Cover_ok :
    checkCoverSpec prawitzN15To19Cover = true := by
  refine checkCoverSpec_of_strips prawitzN15To19Cover_header_ok ?_
  intro strip hstrip
  change strip ∈ [prawitzN15To19Strip00, prawitzN15To19Strip01, prawitzN15To19Strip02, prawitzN15To19Strip03, prawitzN15To19Strip04, prawitzN15To19Strip05, prawitzN15To19Strip06, prawitzN15To19Strip07, prawitzN15To19Strip08, prawitzN15To19Strip09, prawitzN15To19Strip10, prawitzN15To19Strip11, prawitzN15To19Strip12, prawitzN15To19Strip13, prawitzN15To19Strip14, prawitzN15To19Strip15, prawitzN15To19Strip16, prawitzN15To19Strip17, prawitzN15To19Strip18, prawitzN15To19Strip19, prawitzN15To19Strip20, prawitzN15To19Strip21, prawitzN15To19Strip22, prawitzN15To19Strip23, prawitzN15To19Strip24, prawitzN15To19Strip25, prawitzN15To19Strip26, prawitzN15To19Strip27, prawitzN15To19Strip28] at hstrip
  cases hstrip with
  | head => exact prawitzN15To19Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact prawitzN15To19Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact prawitzN15To19Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact prawitzN15To19Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact prawitzN15To19Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact prawitzN15To19Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact prawitzN15To19Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact prawitzN15To19Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact prawitzN15To19Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact prawitzN15To19Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact prawitzN15To19Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact prawitzN15To19Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact prawitzN15To19Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact prawitzN15To19Strip13_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact prawitzN15To19Strip14_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact prawitzN15To19Strip15_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact prawitzN15To19Strip16_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact prawitzN15To19Strip17_ok
                                    | tail _ hstrip =>
                                      cases hstrip with
                                      | head => exact prawitzN15To19Strip18_ok
                                      | tail _ hstrip =>
                                        cases hstrip with
                                        | head => exact prawitzN15To19Strip19_ok
                                        | tail _ hstrip =>
                                          cases hstrip with
                                          | head => exact prawitzN15To19Strip20_ok
                                          | tail _ hstrip =>
                                            cases hstrip with
                                            | head => exact prawitzN15To19Strip21_ok
                                            | tail _ hstrip =>
                                              cases hstrip with
                                              | head => exact prawitzN15To19Strip22_ok
                                              | tail _ hstrip =>
                                                cases hstrip with
                                                | head => exact prawitzN15To19Strip23_ok
                                                | tail _ hstrip =>
                                                  cases hstrip with
                                                  | head => exact prawitzN15To19Strip24_ok
                                                  | tail _ hstrip =>
                                                    cases hstrip with
                                                    | head => exact prawitzN15To19Strip25_ok
                                                    | tail _ hstrip =>
                                                      cases hstrip with
                                                      | head => exact prawitzN15To19Strip26_ok
                                                      | tail _ hstrip =>
                                                        cases hstrip with
                                                        | head => exact prawitzN15To19Strip27_ok
                                                        | tail _ hstrip =>
                                                          cases hstrip with
                                                          | head => exact prawitzN15To19Strip28_ok
                                                          | tail _ hstrip =>
                                                            nomatch hstrip

/-- Kernel verification of the 34-strip contiguous cover header on `[71/50, 15/8]` across `n = 10..14`. -/
theorem prawitzN10To14Cover_header_ok :
    checkCoverHeader prawitzN10To14Cover = true := by
  prawitz_kernel_rfl

/-- Complete kernel-verified `checkCoverSpec` certificate for `prawitzN10To14Cover`
(`34` strips, `34` cells, `2,590` panels across `ρ ∈ [71/50, 15/8]` for `n = 10..14`). -/
theorem prawitzN10To14Cover_ok :
    checkCoverSpec prawitzN10To14Cover = true := by
  refine checkCoverSpec_of_strips prawitzN10To14Cover_header_ok ?_
  intro strip hstrip
  change strip ∈ [prawitzN10To14Strip00, prawitzN10To14Strip01, prawitzN10To14Strip02, prawitzN10To14Strip03, prawitzN10To14Strip04, prawitzN10To14Strip05, prawitzN10To14Strip06, prawitzN10To14Strip07, prawitzN10To14Strip08, prawitzN10To14Strip09, prawitzN10To14Strip10, prawitzN10To14Strip11, prawitzN10To14Strip12, prawitzN10To14Strip13, prawitzN10To14Strip14, prawitzN10To14Strip15, prawitzN10To14Strip16, prawitzN10To14Strip17, prawitzN10To14Strip18, prawitzN10To14Strip19, prawitzN10To14Strip20, prawitzN10To14Strip21, prawitzN10To14Strip22, prawitzN10To14Strip23, prawitzN10To14Strip24, prawitzN10To14Strip25, prawitzN10To14Strip26, prawitzN10To14Strip27, prawitzN10To14Strip28, prawitzN10To14Strip29, prawitzN10To14Strip30, prawitzN10To14Strip31, prawitzN10To14Strip32, prawitzN10To14Strip33] at hstrip
  cases hstrip with
  | head => exact prawitzN10To14Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact prawitzN10To14Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact prawitzN10To14Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact prawitzN10To14Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact prawitzN10To14Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact prawitzN10To14Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact prawitzN10To14Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact prawitzN10To14Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact prawitzN10To14Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact prawitzN10To14Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact prawitzN10To14Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact prawitzN10To14Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact prawitzN10To14Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact prawitzN10To14Strip13_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact prawitzN10To14Strip14_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact prawitzN10To14Strip15_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact prawitzN10To14Strip16_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact prawitzN10To14Strip17_ok
                                    | tail _ hstrip =>
                                      cases hstrip with
                                      | head => exact prawitzN10To14Strip18_ok
                                      | tail _ hstrip =>
                                        cases hstrip with
                                        | head => exact prawitzN10To14Strip19_ok
                                        | tail _ hstrip =>
                                          cases hstrip with
                                          | head => exact prawitzN10To14Strip20_ok
                                          | tail _ hstrip =>
                                            cases hstrip with
                                            | head => exact prawitzN10To14Strip21_ok
                                            | tail _ hstrip =>
                                              cases hstrip with
                                              | head => exact prawitzN10To14Strip22_ok
                                              | tail _ hstrip =>
                                                cases hstrip with
                                                | head => exact prawitzN10To14Strip23_ok
                                                | tail _ hstrip =>
                                                  cases hstrip with
                                                  | head => exact prawitzN10To14Strip24_ok
                                                  | tail _ hstrip =>
                                                    cases hstrip with
                                                    | head => exact prawitzN10To14Strip25_ok
                                                    | tail _ hstrip =>
                                                      cases hstrip with
                                                      | head => exact prawitzN10To14Strip26_ok
                                                      | tail _ hstrip =>
                                                        cases hstrip with
                                                        | head => exact prawitzN10To14Strip27_ok
                                                        | tail _ hstrip =>
                                                          cases hstrip with
                                                          | head => exact prawitzN10To14Strip28_ok
                                                          | tail _ hstrip =>
                                                            cases hstrip with
                                                            | head => exact prawitzN10To14Strip29_ok
                                                            | tail _ hstrip =>
                                                              cases hstrip with
                                                              | head => exact prawitzN10To14Strip30_ok
                                                              | tail _ hstrip =>
                                                                cases hstrip with
                                                                | head => exact prawitzN10To14Strip31_ok
                                                                | tail _ hstrip =>
                                                                  cases hstrip with
                                                                  | head => exact prawitzN10To14Strip32_ok
                                                                  | tail _ hstrip =>
                                                                    cases hstrip with
                                                                    | head => exact prawitzN10To14Strip33_ok
                                                                    | tail _ hstrip =>
                                                                      nomatch hstrip

/-! ## 3. Primary `n = 20` and Batch Regional Exclusions (`j:finite:region-table`) -/

/-- **Primary `n = 20` Fourier regional exclusion (`sections/finite.tex`,
Table `j:finite:region-table`):** for every `StandardizedLaw P` satisfying
`thirdAbsoluteMoment P ∈ Set.Icc (6 / 5) (19 / 10)` (with zero support,
higher-moment, or no-zero-atom assumptions),
`normalizedScore P 20 < 4097 / 10000`. -/
theorem StandardizedLaw.normalizedScore_twenty_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 20 < (4097 / 10000 : ℝ) := by
  have hn : (20 : ℕ) ∈ prawitzN20Cover.ns := List.Mem.head []
  have hlo : prawitzN20Cover.rhoStart.toReal = (6 / 5 : ℝ) := by
    change (URat.mk 6 5).toReal = (6 / 5 : ℝ)
    norm_num [URat.toReal]
  have hhi : prawitzN20Cover.rhoEnd.toReal = (19 / 10 : ℝ) := by
    change (URat.mk 19 10).toReal = (19 / 10 : ℝ)
    norm_num [URat.toReal]
  have htgt : prawitzN20Cover.target.toReal = (4097 / 10000 : ℝ) := by
    change prawitzFourierTarget.toReal = (4097 / 10000 : ℝ)
    norm_num [prawitzFourierTarget, URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc prawitzN20Cover.rhoStart.toReal prawitzN20Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkCoverSpec prawitzN20Cover_ok hn hρ'

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_lt_fourier_cap`. -/
theorem normalizedScore_twenty_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 20 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_lt_fourier_cap hρ

/-- **Regional Esseen-constant exclusion at `n = 20` on `ρ ∈ [6/5, 19/10]`:**
combines `StandardizedLaw.normalizedScore_twenty_lt_fourier_cap` with
`certConstCE_lower` (`4097 / 10000 < esseenConstant`). -/
theorem StandardizedLaw.normalizedScore_twenty_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 20 < esseenConstant :=
  (hP.normalizedScore_twenty_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_lt_esseenConstant`. -/
theorem normalizedScore_twenty_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 20 < esseenConstant :=
  hP.normalizedScore_twenty_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion across `n ∈ [10, 14]` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]` (Table `j:finite:region-table`, row `10--14`). -/
theorem StandardizedLaw.normalizedScore_ten_to_fourteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 10 14)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  have hn_mem : n ∈ prawitzN10To14Cover.ns := by
    rcases hn with ⟨h1, h2⟩
    have hcases : n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [prawitzN10To14Cover]
  have hlo : prawitzN10To14Cover.rhoStart.toReal = (71 / 50 : ℝ) := by
    change (URat.mk 71 50).toReal = (71 / 50 : ℝ)
    norm_num [URat.toReal]
  have hhi : prawitzN10To14Cover.rhoEnd.toReal = (15 / 8 : ℝ) := by
    change (URat.mk 15 8).toReal = (15 / 8 : ℝ)
    norm_num [URat.toReal]
  have htgt : prawitzN10To14Cover.target.toReal = (4097 / 10000 : ℝ) := by
    change prawitzFourierTarget.toReal = (4097 / 10000 : ℝ)
    norm_num [prawitzFourierTarget, URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc prawitzN10To14Cover.rhoStart.toReal prawitzN10To14Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkCoverSpec prawitzN10To14Cover_ok hn_mem hρ'

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_ten_to_fourteen_lt_fourier_cap`. -/
theorem normalizedScore_ten_to_fourteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 10 14)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_ten_to_fourteen_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [10, 14]` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]` (Table `j:finite:region-table`, row `10--14`). -/
theorem StandardizedLaw.normalizedScore_ten_to_fourteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 10 14)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_ten_to_fourteen_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_ten_to_fourteen_lt_esseenConstant`. -/
theorem normalizedScore_ten_to_fourteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 10 14)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_ten_to_fourteen_lt_esseenConstant hn hρ

/-- Support-free Fourier regional exclusion across `n ∈ [15, 19]` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]` (Table `j:finite:region-table`, row `15--19`). -/
theorem StandardizedLaw.normalizedScore_fifteen_to_nineteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 15 19)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  have hn_mem : n ∈ prawitzN15To19Cover.ns := by
    rcases hn with ⟨h1, h2⟩
    have hcases : n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> simp [prawitzN15To19Cover]
  have hlo : prawitzN15To19Cover.rhoStart.toReal = (33 / 25 : ℝ) := by
    change (URat.mk 33 25).toReal = (33 / 25 : ℝ)
    norm_num [URat.toReal]
  have hhi : prawitzN15To19Cover.rhoEnd.toReal = (19 / 10 : ℝ) := by
    change (URat.mk 19 10).toReal = (19 / 10 : ℝ)
    norm_num [URat.toReal]
  have htgt : prawitzN15To19Cover.target.toReal = (4097 / 10000 : ℝ) := by
    change prawitzFourierTarget.toReal = (4097 / 10000 : ℝ)
    norm_num [prawitzFourierTarget, URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc prawitzN15To19Cover.rhoStart.toReal prawitzN15To19Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkCoverSpec prawitzN15To19Cover_ok hn_mem hρ'

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_fifteen_to_nineteen_lt_fourier_cap`. -/
theorem normalizedScore_fifteen_to_nineteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 15 19)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [15, 19]` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]` (Table `j:finite:region-table`, row `15--19`). -/
theorem StandardizedLaw.normalizedScore_fifteen_to_nineteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 15 19)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_fifteen_to_nineteen_lt_esseenConstant`. -/
theorem normalizedScore_fifteen_to_nineteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 15 19)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_fifteen_to_nineteen_lt_esseenConstant hn hρ

/-- Support-free Fourier regional exclusion across `n ∈ [20, 39]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, combined rows `20--24`, `25--34`, and `35--39`). -/
theorem StandardizedLaw.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) := by
  have hn_mem : n ∈ prawitzN20To39Cover.ns := by
    rcases hn with ⟨h1, h2⟩
    have hcases : n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 ∨ n = 29 ∨ n = 30 ∨ n = 31 ∨ n = 32 ∨ n = 33 ∨ n = 34 ∨ n = 35 ∨ n = 36 ∨ n = 37 ∨ n = 38 ∨ n = 39 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [prawitzN20To39Cover]
  have hlo : prawitzN20To39Cover.rhoStart.toReal = (6 / 5 : ℝ) := by
    change (URat.mk 6 5).toReal = (6 / 5 : ℝ)
    norm_num [URat.toReal]
  have hhi : prawitzN20To39Cover.rhoEnd.toReal = (19 / 10 : ℝ) := by
    change (URat.mk 19 10).toReal = (19 / 10 : ℝ)
    norm_num [URat.toReal]
  have htgt : prawitzN20To39Cover.target.toReal = (4097 / 10000 : ℝ) := by
    change prawitzFourierTarget.toReal = (4097 / 10000 : ℝ)
    norm_num [prawitzFourierTarget, URat.toReal]
  have hρ' : thirdAbsoluteMoment P ∈
      Set.Icc prawitzN20To39Cover.rhoStart.toReal prawitzN20To39Cover.rhoEnd.toReal := by
    rwa [hlo, hhi]
  rw [← htgt]
  exact hP.normalizedScore_lt_of_checkCoverSpec prawitzN20To39Cover_ok hn_mem hρ'

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap`. -/
theorem normalizedScore_twenty_to_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [20, 39]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, combined rows `20--24`, `25--34`, and `35--39`). -/
theorem StandardizedLaw.normalizedScore_twenty_to_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_to_thirty_nine_lt_esseenConstant`. -/
theorem normalizedScore_twenty_to_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_esseenConstant hn hρ

/-- Support-free Fourier regional exclusion across `n ∈ [20, 24]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, row `20--24`). -/
theorem StandardizedLaw.normalizedScore_twenty_to_twenty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 24)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap
    ⟨le_trans (by decide : 20 ≤ 20) hn.1, le_trans hn.2 (by decide : 24 ≤ 39)⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_to_twenty_four_lt_fourier_cap`. -/
theorem normalizedScore_twenty_to_twenty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 24)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_twenty_four_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [20, 24]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, row `20--24`). -/
theorem StandardizedLaw.normalizedScore_twenty_to_twenty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 24)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_twenty_to_twenty_four_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_to_twenty_four_lt_esseenConstant`. -/
theorem normalizedScore_twenty_to_twenty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 20 24)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_twenty_to_twenty_four_lt_esseenConstant hn hρ

/-- Support-free Fourier regional exclusion across `n ∈ [21, 24]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, row `20--24` (`n = 21..24`)). -/
theorem StandardizedLaw.normalizedScore_twenty_one_to_twenty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 21 24)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap
    ⟨le_trans (by decide : 20 ≤ 21) hn.1, le_trans hn.2 (by decide : 24 ≤ 39)⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_one_to_twenty_four_lt_fourier_cap`. -/
theorem normalizedScore_twenty_one_to_twenty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 21 24)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_one_to_twenty_four_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [21, 24]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, row `20--24` (`n = 21..24`)). -/
theorem StandardizedLaw.normalizedScore_twenty_one_to_twenty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 21 24)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_twenty_one_to_twenty_four_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_one_to_twenty_four_lt_esseenConstant`. -/
theorem normalizedScore_twenty_one_to_twenty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 21 24)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_twenty_one_to_twenty_four_lt_esseenConstant hn hρ

/-- Support-free Fourier regional exclusion across `n ∈ [25, 34]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, row `25--34`). -/
theorem StandardizedLaw.normalizedScore_twenty_five_to_thirty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 25 34)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap
    ⟨le_trans (by decide : 20 ≤ 25) hn.1, le_trans hn.2 (by decide : 34 ≤ 39)⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_five_to_thirty_four_lt_fourier_cap`. -/
theorem normalizedScore_twenty_five_to_thirty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 25 34)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_five_to_thirty_four_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [25, 34]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, row `25--34`). -/
theorem StandardizedLaw.normalizedScore_twenty_five_to_thirty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 25 34)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_twenty_five_to_thirty_four_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_five_to_thirty_four_lt_esseenConstant`. -/
theorem normalizedScore_twenty_five_to_thirty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 25 34)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_twenty_five_to_thirty_four_lt_esseenConstant hn hρ

/-- Support-free Fourier regional exclusion across `n ∈ [35, 39]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, row `35--39`). -/
theorem StandardizedLaw.normalizedScore_thirty_five_to_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 35 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap
    ⟨le_trans (by decide : 20 ≤ 35) hn.1, le_trans hn.2 (by decide : 39 ≤ 39)⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_five_to_thirty_nine_lt_fourier_cap`. -/
theorem normalizedScore_thirty_five_to_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 35 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_five_to_thirty_nine_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [35, 39]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, row `35--39`). -/
theorem StandardizedLaw.normalizedScore_thirty_five_to_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 35 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_thirty_five_to_thirty_nine_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_five_to_thirty_nine_lt_esseenConstant`. -/
theorem normalizedScore_thirty_five_to_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 35 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_thirty_five_to_thirty_nine_lt_esseenConstant hn hρ

/-- Support-free Fourier regional exclusion across `n ∈ [25, 39]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, rows `25--34` and `35--39`). -/
theorem StandardizedLaw.normalizedScore_twenty_five_to_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 25 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap
    ⟨le_trans (by decide : 20 ≤ 25) hn.1, le_trans hn.2 (by decide : 39 ≤ 39)⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_five_to_thirty_nine_lt_fourier_cap`. -/
theorem normalizedScore_twenty_five_to_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 25 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_five_to_thirty_nine_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [25, 39]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, rows `25--34` and `35--39`). -/
theorem StandardizedLaw.normalizedScore_twenty_five_to_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 25 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_twenty_five_to_thirty_nine_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_five_to_thirty_nine_lt_esseenConstant`. -/
theorem normalizedScore_twenty_five_to_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 25 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_twenty_five_to_thirty_nine_lt_esseenConstant hn hρ

/-- Support-free Fourier regional exclusion across `n ∈ [21, 39]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, `n = 21..39`). -/
theorem StandardizedLaw.normalizedScore_twenty_one_to_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 21 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap
    ⟨le_trans (by decide : 20 ≤ 21) hn.1, le_trans hn.2 (by decide : 39 ≤ 39)⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_one_to_thirty_nine_lt_fourier_cap`. -/
theorem normalizedScore_twenty_one_to_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 21 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_one_to_thirty_nine_lt_fourier_cap hn hρ

/-- Support-free Esseen-constant regional exclusion across `n ∈ [21, 39]` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]` (Table `j:finite:region-table`, `n = 21..39`). -/
theorem StandardizedLaw.normalizedScore_twenty_one_to_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 21 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  (hP.normalizedScore_twenty_one_to_thirty_nine_lt_fourier_cap hn hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_one_to_thirty_nine_lt_esseenConstant`. -/
theorem normalizedScore_twenty_one_to_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    {n : ℕ} (hn : n ∈ Set.Icc 21 39)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P n < esseenConstant :=
  hP.normalizedScore_twenty_one_to_thirty_nine_lt_esseenConstant hn hρ

/-! ## 4. Explicit Literal-`n` Regional Exclusions (`n = 10..19` and `n = 21..39`) -/

/-- Support-free Fourier regional exclusion at `n = 10` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_ten_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 10 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_ten_to_fourteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_ten_lt_fourier_cap`. -/
theorem normalizedScore_ten_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 10 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_ten_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 10` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_ten_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 10 < esseenConstant :=
  (hP.normalizedScore_ten_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_ten_lt_esseenConstant`. -/
theorem normalizedScore_ten_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 10 < esseenConstant :=
  hP.normalizedScore_ten_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 11` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_eleven_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 11 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_ten_to_fourteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_eleven_lt_fourier_cap`. -/
theorem normalizedScore_eleven_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 11 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_eleven_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 11` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_eleven_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 11 < esseenConstant :=
  (hP.normalizedScore_eleven_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_eleven_lt_esseenConstant`. -/
theorem normalizedScore_eleven_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 11 < esseenConstant :=
  hP.normalizedScore_eleven_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 12` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_twelve_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 12 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_ten_to_fourteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twelve_lt_fourier_cap`. -/
theorem normalizedScore_twelve_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 12 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twelve_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 12` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_twelve_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 12 < esseenConstant :=
  (hP.normalizedScore_twelve_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twelve_lt_esseenConstant`. -/
theorem normalizedScore_twelve_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 12 < esseenConstant :=
  hP.normalizedScore_twelve_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 13` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_thirteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 13 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_ten_to_fourteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirteen_lt_fourier_cap`. -/
theorem normalizedScore_thirteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 13 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirteen_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 13` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_thirteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 13 < esseenConstant :=
  (hP.normalizedScore_thirteen_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirteen_lt_esseenConstant`. -/
theorem normalizedScore_thirteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 13 < esseenConstant :=
  hP.normalizedScore_thirteen_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 14` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_fourteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 14 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_ten_to_fourteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_fourteen_lt_fourier_cap`. -/
theorem normalizedScore_fourteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 14 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_fourteen_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 14` on
`thirdAbsoluteMoment P ∈ [71/50, 15/8]`. -/
theorem StandardizedLaw.normalizedScore_fourteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 14 < esseenConstant :=
  (hP.normalizedScore_fourteen_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_fourteen_lt_esseenConstant`. -/
theorem normalizedScore_fourteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (71 / 50 : ℝ) (15 / 8)) :
    normalizedScore P 14 < esseenConstant :=
  hP.normalizedScore_fourteen_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 15` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_fifteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 15 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_fifteen_lt_fourier_cap`. -/
theorem normalizedScore_fifteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 15 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_fifteen_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 15` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_fifteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 15 < esseenConstant :=
  (hP.normalizedScore_fifteen_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_fifteen_lt_esseenConstant`. -/
theorem normalizedScore_fifteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 15 < esseenConstant :=
  hP.normalizedScore_fifteen_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 16` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_sixteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 16 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_sixteen_lt_fourier_cap`. -/
theorem normalizedScore_sixteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 16 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_sixteen_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 16` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_sixteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 16 < esseenConstant :=
  (hP.normalizedScore_sixteen_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_sixteen_lt_esseenConstant`. -/
theorem normalizedScore_sixteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 16 < esseenConstant :=
  hP.normalizedScore_sixteen_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 17` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_seventeen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 17 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_seventeen_lt_fourier_cap`. -/
theorem normalizedScore_seventeen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 17 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_seventeen_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 17` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_seventeen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 17 < esseenConstant :=
  (hP.normalizedScore_seventeen_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_seventeen_lt_esseenConstant`. -/
theorem normalizedScore_seventeen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 17 < esseenConstant :=
  hP.normalizedScore_seventeen_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 18` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_eighteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 18 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_eighteen_lt_fourier_cap`. -/
theorem normalizedScore_eighteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 18 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_eighteen_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 18` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_eighteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 18 < esseenConstant :=
  (hP.normalizedScore_eighteen_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_eighteen_lt_esseenConstant`. -/
theorem normalizedScore_eighteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 18 < esseenConstant :=
  hP.normalizedScore_eighteen_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 19` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_nineteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 19 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_fifteen_to_nineteen_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_nineteen_lt_fourier_cap`. -/
theorem normalizedScore_nineteen_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 19 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_nineteen_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 19` on
`thirdAbsoluteMoment P ∈ [33/25, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_nineteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 19 < esseenConstant :=
  (hP.normalizedScore_nineteen_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_nineteen_lt_esseenConstant`. -/
theorem normalizedScore_nineteen_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (33 / 25 : ℝ) (19 / 10)) :
    normalizedScore P 19 < esseenConstant :=
  hP.normalizedScore_nineteen_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 21` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_one_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 21 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_one_lt_fourier_cap`. -/
theorem normalizedScore_twenty_one_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 21 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_one_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 21` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_one_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 21 < esseenConstant :=
  (hP.normalizedScore_twenty_one_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_one_lt_esseenConstant`. -/
theorem normalizedScore_twenty_one_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 21 < esseenConstant :=
  hP.normalizedScore_twenty_one_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 22` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_two_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 22 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_two_lt_fourier_cap`. -/
theorem normalizedScore_twenty_two_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 22 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_two_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 22` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_two_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 22 < esseenConstant :=
  (hP.normalizedScore_twenty_two_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_two_lt_esseenConstant`. -/
theorem normalizedScore_twenty_two_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 22 < esseenConstant :=
  hP.normalizedScore_twenty_two_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 23` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_three_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 23 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_three_lt_fourier_cap`. -/
theorem normalizedScore_twenty_three_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 23 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_three_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 23` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_three_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 23 < esseenConstant :=
  (hP.normalizedScore_twenty_three_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_three_lt_esseenConstant`. -/
theorem normalizedScore_twenty_three_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 23 < esseenConstant :=
  hP.normalizedScore_twenty_three_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 24` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 24 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_four_lt_fourier_cap`. -/
theorem normalizedScore_twenty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 24 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_four_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 24` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 24 < esseenConstant :=
  (hP.normalizedScore_twenty_four_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_four_lt_esseenConstant`. -/
theorem normalizedScore_twenty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 24 < esseenConstant :=
  hP.normalizedScore_twenty_four_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 25` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_five_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 25 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_five_lt_fourier_cap`. -/
theorem normalizedScore_twenty_five_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 25 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_five_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 25` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_five_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 25 < esseenConstant :=
  (hP.normalizedScore_twenty_five_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_five_lt_esseenConstant`. -/
theorem normalizedScore_twenty_five_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 25 < esseenConstant :=
  hP.normalizedScore_twenty_five_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 26` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_six_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 26 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_six_lt_fourier_cap`. -/
theorem normalizedScore_twenty_six_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 26 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_six_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 26` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_six_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 26 < esseenConstant :=
  (hP.normalizedScore_twenty_six_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_six_lt_esseenConstant`. -/
theorem normalizedScore_twenty_six_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 26 < esseenConstant :=
  hP.normalizedScore_twenty_six_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 27` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_seven_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 27 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_seven_lt_fourier_cap`. -/
theorem normalizedScore_twenty_seven_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 27 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_seven_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 27` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_seven_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 27 < esseenConstant :=
  (hP.normalizedScore_twenty_seven_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_seven_lt_esseenConstant`. -/
theorem normalizedScore_twenty_seven_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 27 < esseenConstant :=
  hP.normalizedScore_twenty_seven_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 28` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_eight_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 28 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_eight_lt_fourier_cap`. -/
theorem normalizedScore_twenty_eight_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 28 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_eight_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 28` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_eight_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 28 < esseenConstant :=
  (hP.normalizedScore_twenty_eight_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_eight_lt_esseenConstant`. -/
theorem normalizedScore_twenty_eight_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 28 < esseenConstant :=
  hP.normalizedScore_twenty_eight_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 29` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 29 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_nine_lt_fourier_cap`. -/
theorem normalizedScore_twenty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 29 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_nine_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 29` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_twenty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 29 < esseenConstant :=
  (hP.normalizedScore_twenty_nine_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_twenty_nine_lt_esseenConstant`. -/
theorem normalizedScore_twenty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 29 < esseenConstant :=
  hP.normalizedScore_twenty_nine_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 30` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 30 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_lt_fourier_cap`. -/
theorem normalizedScore_thirty_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 30 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 30` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 30 < esseenConstant :=
  (hP.normalizedScore_thirty_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_lt_esseenConstant`. -/
theorem normalizedScore_thirty_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 30 < esseenConstant :=
  hP.normalizedScore_thirty_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 31` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_one_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 31 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_one_lt_fourier_cap`. -/
theorem normalizedScore_thirty_one_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 31 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_one_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 31` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_one_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 31 < esseenConstant :=
  (hP.normalizedScore_thirty_one_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_one_lt_esseenConstant`. -/
theorem normalizedScore_thirty_one_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 31 < esseenConstant :=
  hP.normalizedScore_thirty_one_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 32` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_two_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 32 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_two_lt_fourier_cap`. -/
theorem normalizedScore_thirty_two_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 32 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_two_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 32` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_two_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 32 < esseenConstant :=
  (hP.normalizedScore_thirty_two_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_two_lt_esseenConstant`. -/
theorem normalizedScore_thirty_two_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 32 < esseenConstant :=
  hP.normalizedScore_thirty_two_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 33` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_three_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 33 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_three_lt_fourier_cap`. -/
theorem normalizedScore_thirty_three_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 33 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_three_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 33` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_three_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 33 < esseenConstant :=
  (hP.normalizedScore_thirty_three_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_three_lt_esseenConstant`. -/
theorem normalizedScore_thirty_three_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 33 < esseenConstant :=
  hP.normalizedScore_thirty_three_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 34` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 34 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_four_lt_fourier_cap`. -/
theorem normalizedScore_thirty_four_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 34 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_four_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 34` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 34 < esseenConstant :=
  (hP.normalizedScore_thirty_four_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_four_lt_esseenConstant`. -/
theorem normalizedScore_thirty_four_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 34 < esseenConstant :=
  hP.normalizedScore_thirty_four_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 35` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_five_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 35 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_five_lt_fourier_cap`. -/
theorem normalizedScore_thirty_five_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 35 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_five_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 35` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_five_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 35 < esseenConstant :=
  (hP.normalizedScore_thirty_five_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_five_lt_esseenConstant`. -/
theorem normalizedScore_thirty_five_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 35 < esseenConstant :=
  hP.normalizedScore_thirty_five_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 36` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_six_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 36 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_six_lt_fourier_cap`. -/
theorem normalizedScore_thirty_six_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 36 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_six_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 36` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_six_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 36 < esseenConstant :=
  (hP.normalizedScore_thirty_six_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_six_lt_esseenConstant`. -/
theorem normalizedScore_thirty_six_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 36 < esseenConstant :=
  hP.normalizedScore_thirty_six_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 37` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_seven_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 37 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_seven_lt_fourier_cap`. -/
theorem normalizedScore_thirty_seven_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 37 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_seven_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 37` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_seven_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 37 < esseenConstant :=
  (hP.normalizedScore_thirty_seven_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_seven_lt_esseenConstant`. -/
theorem normalizedScore_thirty_seven_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 37 < esseenConstant :=
  hP.normalizedScore_thirty_seven_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 38` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_eight_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 38 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_eight_lt_fourier_cap`. -/
theorem normalizedScore_thirty_eight_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 38 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_eight_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 38` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_eight_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 38 < esseenConstant :=
  (hP.normalizedScore_thirty_eight_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_eight_lt_esseenConstant`. -/
theorem normalizedScore_thirty_eight_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 38 < esseenConstant :=
  hP.normalizedScore_thirty_eight_lt_esseenConstant hρ

/-- Support-free Fourier regional exclusion at `n = 39` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 39 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_twenty_to_thirty_nine_lt_fourier_cap ⟨by decide, by decide⟩ hρ

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_nine_lt_fourier_cap`. -/
theorem normalizedScore_thirty_nine_lt_fourier_cap
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 39 < (4097 / 10000 : ℝ) :=
  hP.normalizedScore_thirty_nine_lt_fourier_cap hρ

/-- Support-free Esseen-constant regional exclusion at `n = 39` on
`thirdAbsoluteMoment P ∈ [6/5, 19/10]`. -/
theorem StandardizedLaw.normalizedScore_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 39 < esseenConstant :=
  (hP.normalizedScore_thirty_nine_lt_fourier_cap hρ).trans certConstCE_lower

/-- Root-namespace alias of `StandardizedLaw.normalizedScore_thirty_nine_lt_esseenConstant`. -/
theorem normalizedScore_thirty_nine_lt_esseenConstant
    {P : ProbabilityMeasure ℝ} (hP : StandardizedLaw P)
    (hρ : thirdAbsoluteMoment P ∈ Set.Icc (6 / 5 : ℝ) (19 / 10)) :
    normalizedScore P 39 < esseenConstant :=
  hP.normalizedScore_thirty_nine_lt_esseenConstant hρ

end BerryEsseen
