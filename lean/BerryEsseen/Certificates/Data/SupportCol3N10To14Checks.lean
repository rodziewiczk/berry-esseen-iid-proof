module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N10To14Data
public import BerryEsseen.Certificates.Data.SupportCol3N10To14Checks00
public import BerryEsseen.Certificates.Data.SupportCol3N10To14Checks01
public import BerryEsseen.Certificates.Data.SupportCol3N10To14Checks02
public import BerryEsseen.Certificates.Data.SupportCol3N10To14Checks03

/-!
# Bounded-Support Prawitz Cover `10 ≤ n ≤ 14` on `[23/20, 71/50]` (`R = 3`) — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N10To14Cover_head :
    checkSupportCoverHeader supCol3N10To14Cover = true := by
  prawitz_kernel_rfl

theorem supCol3N10To14Cover_ok :
    checkSupportCoverSpec supCol3N10To14Cover = true := by
  refine checkSupportCoverSpec_of_strips supCol3N10To14Cover_head ?_
  intro strip hstrip
  change strip ∈ [supCol3N10To14Strip00, supCol3N10To14Strip01, supCol3N10To14Strip02, supCol3N10To14Strip03, supCol3N10To14Strip04, supCol3N10To14Strip05, supCol3N10To14Strip06, supCol3N10To14Strip07, supCol3N10To14Strip08, supCol3N10To14Strip09, supCol3N10To14Strip10, supCol3N10To14Strip11, supCol3N10To14Strip12, supCol3N10To14Strip13, supCol3N10To14Strip14, supCol3N10To14Strip15, supCol3N10To14Strip16] at hstrip
  cases hstrip with
  | head => exact supCol3N10To14Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supCol3N10To14Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supCol3N10To14Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supCol3N10To14Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supCol3N10To14Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supCol3N10To14Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supCol3N10To14Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supCol3N10To14Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supCol3N10To14Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supCol3N10To14Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supCol3N10To14Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supCol3N10To14Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supCol3N10To14Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact supCol3N10To14Strip13_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact supCol3N10To14Strip14_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact supCol3N10To14Strip15_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact supCol3N10To14Strip16_ok
                                  | tail _ hstrip =>
                                    nomatch hstrip

end BerryEsseen
