module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N20To24Data
public import BerryEsseen.Certificates.Data.SupportCol3N20To24Checks00
public import BerryEsseen.Certificates.Data.SupportCol3N20To24Checks01

/-!
# Bounded-Support Prawitz Cover `20 ≤ n ≤ 24` on `[9/8, 6/5]` (`R = 3`) — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N20To24Cover_head :
    checkSupportCoverHeader supCol3N20To24Cover = true := by
  prawitz_kernel_rfl

theorem supCol3N20To24Cover_ok :
    checkSupportCoverSpec supCol3N20To24Cover = true := by
  refine checkSupportCoverSpec_of_strips supCol3N20To24Cover_head ?_
  intro strip hstrip
  change strip ∈ [supCol3N20To24Strip00, supCol3N20To24Strip01, supCol3N20To24Strip02, supCol3N20To24Strip03, supCol3N20To24Strip04, supCol3N20To24Strip05, supCol3N20To24Strip06, supCol3N20To24Strip07, supCol3N20To24Strip08, supCol3N20To24Strip09, supCol3N20To24Strip10, supCol3N20To24Strip11, supCol3N20To24Strip12, supCol3N20To24Strip13] at hstrip
  cases hstrip with
  | head => exact supCol3N20To24Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supCol3N20To24Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supCol3N20To24Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supCol3N20To24Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supCol3N20To24Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supCol3N20To24Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supCol3N20To24Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supCol3N20To24Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supCol3N20To24Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supCol3N20To24Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supCol3N20To24Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supCol3N20To24Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supCol3N20To24Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact supCol3N20To24Strip13_ok
                            | tail _ hstrip =>
                              nomatch hstrip

end BerryEsseen
