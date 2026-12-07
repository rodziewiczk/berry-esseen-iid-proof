module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN10To14AData
public import BerryEsseen.Certificates.Data.SupportTailN10To14AChecks00
public import BerryEsseen.Certificates.Data.SupportTailN10To14AChecks01
public import BerryEsseen.Certificates.Data.SupportTailN10To14AChecks02
public import BerryEsseen.Certificates.Data.SupportTailN10To14AChecks03
public import BerryEsseen.Certificates.Data.SupportTailN10To14AChecks04

/-!
# Bounded-Support Prawitz Upper-Tail Cover `10 ≤ n ≤ 14` on `[15/8, 21/5]` (`R = 2r + 5/2`) — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN10To14ACover_head :
    checkSupportCoverHeader supTailN10To14ACover = true := by
  prawitz_kernel_rfl

theorem supTailN10To14ACover_ok :
    checkSupportCoverSpec supTailN10To14ACover = true := by
  refine checkSupportCoverSpec_of_strips supTailN10To14ACover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN10To14AStrip00, supTailN10To14AStrip01, supTailN10To14AStrip02, supTailN10To14AStrip03, supTailN10To14AStrip04, supTailN10To14AStrip05, supTailN10To14AStrip06, supTailN10To14AStrip07, supTailN10To14AStrip08, supTailN10To14AStrip09, supTailN10To14AStrip10] at hstrip
  cases hstrip with
  | head => exact supTailN10To14AStrip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supTailN10To14AStrip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supTailN10To14AStrip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supTailN10To14AStrip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supTailN10To14AStrip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supTailN10To14AStrip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supTailN10To14AStrip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supTailN10To14AStrip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supTailN10To14AStrip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supTailN10To14AStrip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supTailN10To14AStrip10_ok
                      | tail _ hstrip =>
                        nomatch hstrip

end BerryEsseen
