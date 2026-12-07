module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN25To31Data
public import BerryEsseen.Certificates.Data.SupportTailN25To31Checks00
public import BerryEsseen.Certificates.Data.SupportTailN25To31Checks01
public import BerryEsseen.Certificates.Data.SupportTailN25To31Checks02
public import BerryEsseen.Certificates.Data.SupportTailN25To31Checks03

/-!
# Bounded-Support Prawitz Upper-Tail Cover `25 ≤ n ≤ 31` on `[19/10, 37/5]` (`R = 2r + 5/2`) — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN25To31Cover_head :
    checkSupportCoverHeader supTailN25To31Cover = true := by
  prawitz_kernel_rfl

theorem supTailN25To31Cover_ok :
    checkSupportCoverSpec supTailN25To31Cover = true := by
  refine checkSupportCoverSpec_of_strips supTailN25To31Cover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN25To31Strip00, supTailN25To31Strip01, supTailN25To31Strip02, supTailN25To31Strip03, supTailN25To31Strip04, supTailN25To31Strip05, supTailN25To31Strip06, supTailN25To31Strip07, supTailN25To31Strip08, supTailN25To31Strip09, supTailN25To31Strip10, supTailN25To31Strip11, supTailN25To31Strip12] at hstrip
  cases hstrip with
  | head => exact supTailN25To31Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supTailN25To31Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supTailN25To31Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supTailN25To31Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supTailN25To31Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supTailN25To31Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supTailN25To31Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supTailN25To31Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supTailN25To31Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supTailN25To31Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supTailN25To31Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supTailN25To31Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supTailN25To31Strip12_ok
                          | tail _ hstrip =>
                            nomatch hstrip

end BerryEsseen
