module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportTailN15To19Data
public import BerryEsseen.Certificates.Data.SupportTailN15To19Checks00
public import BerryEsseen.Certificates.Data.SupportTailN15To19Checks01
public import BerryEsseen.Certificates.Data.SupportTailN15To19Checks02
public import BerryEsseen.Certificates.Data.SupportTailN15To19Checks03

/-!
# Bounded-Support Prawitz Upper-Tail Cover `15 ≤ n ≤ 19` on `[19/10, 29/5]` (`R = 2r + 5/2`) — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supTailN15To19Cover_head :
    checkSupportCoverHeader supTailN15To19Cover = true := by
  prawitz_kernel_rfl

theorem supTailN15To19Cover_ok :
    checkSupportCoverSpec supTailN15To19Cover = true := by
  refine checkSupportCoverSpec_of_strips supTailN15To19Cover_head ?_
  intro strip hstrip
  change strip ∈ [supTailN15To19Strip00, supTailN15To19Strip01, supTailN15To19Strip02, supTailN15To19Strip03, supTailN15To19Strip04, supTailN15To19Strip05, supTailN15To19Strip06, supTailN15To19Strip07, supTailN15To19Strip08, supTailN15To19Strip09, supTailN15To19Strip10, supTailN15To19Strip11, supTailN15To19Strip12] at hstrip
  cases hstrip with
  | head => exact supTailN15To19Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supTailN15To19Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supTailN15To19Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supTailN15To19Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supTailN15To19Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supTailN15To19Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supTailN15To19Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supTailN15To19Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supTailN15To19Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supTailN15To19Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supTailN15To19Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supTailN15To19Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supTailN15To19Strip12_ok
                          | tail _ hstrip =>
                            nomatch hstrip

end BerryEsseen
