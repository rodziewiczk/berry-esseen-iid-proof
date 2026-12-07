module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN20To24Data
public import BerryEsseen.Certificates.Data.SupportTailN20To24Checks00
public import BerryEsseen.Certificates.Data.SupportTailN20To24Checks01
public import BerryEsseen.Certificates.Data.SupportTailN20To24Checks02

/-!
# Bounded-Support Prawitz Upper-Tail Cover `20 ≤ n ≤ 24` on `[19/10, 13/2]` (`R = 2r + 5/2`) — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN20To24Cover_head :
    checkSupportCoverHeader supTailN20To24Cover = true := by
  prawitz_kernel_rfl

theorem supTailN20To24Cover_ok :
    checkSupportCoverSpec supTailN20To24Cover = true := by
  refine checkSupportCoverSpec_of_strips supTailN20To24Cover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN20To24Strip00, supTailN20To24Strip01, supTailN20To24Strip02, supTailN20To24Strip03, supTailN20To24Strip04, supTailN20To24Strip05, supTailN20To24Strip06, supTailN20To24Strip07, supTailN20To24Strip08, supTailN20To24Strip09, supTailN20To24Strip10, supTailN20To24Strip11, supTailN20To24Strip12] at hstrip
  cases hstrip with
  | head => exact supTailN20To24Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supTailN20To24Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supTailN20To24Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supTailN20To24Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supTailN20To24Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supTailN20To24Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supTailN20To24Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supTailN20To24Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supTailN20To24Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supTailN20To24Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supTailN20To24Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supTailN20To24Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supTailN20To24Strip12_ok
                          | tail _ hstrip =>
                            nomatch hstrip

end BerryEsseen
