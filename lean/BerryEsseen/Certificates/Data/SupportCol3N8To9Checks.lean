module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Data
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Checks00
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Checks01
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Checks02
public import BerryEsseen.Certificates.Data.SupportCol3N8To9Checks03

/-!
# Bounded-Support Prawitz Cover `8 ≤ n ≤ 9` on `[237/200, 7361/4000]` — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N8To9Cover_head :
    checkSupportCoverHeader supCol3N8To9Cover = true := by
  prawitz_kernel_rfl

theorem supCol3N8To9Cover_ok :
    checkSupportCoverSpec supCol3N8To9Cover = true := by
  refine checkSupportCoverSpec_of_strips supCol3N8To9Cover_head ?_
  intro strip hstrip
  change strip ∈ [supCol3N8To9Strip00, supCol3N8To9Strip01, supCol3N8To9Strip02, supCol3N8To9Strip03, supCol3N8To9Strip04, supCol3N8To9Strip05, supCol3N8To9Strip06, supCol3N8To9Strip07, supCol3N8To9Strip08, supCol3N8To9Strip09, supCol3N8To9Strip10, supCol3N8To9Strip11, supCol3N8To9Strip12, supCol3N8To9Strip13, supCol3N8To9Strip14, supCol3N8To9Strip15, supCol3N8To9Strip16, supCol3N8To9Strip17] at hstrip
  cases hstrip with
  | head => exact supCol3N8To9Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supCol3N8To9Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supCol3N8To9Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supCol3N8To9Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supCol3N8To9Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supCol3N8To9Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supCol3N8To9Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supCol3N8To9Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supCol3N8To9Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supCol3N8To9Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supCol3N8To9Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supCol3N8To9Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supCol3N8To9Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact supCol3N8To9Strip13_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact supCol3N8To9Strip14_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact supCol3N8To9Strip15_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact supCol3N8To9Strip16_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact supCol3N8To9Strip17_ok
                                    | tail _ hstrip =>
                                      nomatch hstrip

end BerryEsseen
