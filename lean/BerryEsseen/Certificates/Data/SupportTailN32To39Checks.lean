module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN32To39Data
public import BerryEsseen.Certificates.Data.SupportTailN32To39Checks00
public import BerryEsseen.Certificates.Data.SupportTailN32To39Checks01
public import BerryEsseen.Certificates.Data.SupportTailN32To39Checks02

/-!
# Bounded-Support Prawitz Upper-Tail Cover `32 ≤ n ≤ 39` on `[19/10, 83/10]` (`R = 2r + 5/2`) — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN32To39Cover_head :
    checkSupportCoverHeader supTailN32To39Cover = true := by
  prawitz_kernel_rfl

theorem supTailN32To39Cover_ok :
    checkSupportCoverSpec supTailN32To39Cover = true := by
  refine checkSupportCoverSpec_of_strips supTailN32To39Cover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN32To39Strip00, supTailN32To39Strip01, supTailN32To39Strip02, supTailN32To39Strip03, supTailN32To39Strip04, supTailN32To39Strip05, supTailN32To39Strip06, supTailN32To39Strip07, supTailN32To39Strip08, supTailN32To39Strip09, supTailN32To39Strip10, supTailN32To39Strip11, supTailN32To39Strip12] at hstrip
  cases hstrip with
  | head => exact supTailN32To39Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supTailN32To39Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supTailN32To39Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supTailN32To39Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supTailN32To39Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supTailN32To39Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supTailN32To39Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supTailN32To39Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supTailN32To39Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supTailN32To39Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supTailN32To39Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supTailN32To39Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supTailN32To39Strip12_ok
                          | tail _ hstrip =>
                            nomatch hstrip

end BerryEsseen
