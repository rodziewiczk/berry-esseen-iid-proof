module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Data
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks00
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks01
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks02
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks03
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks04
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks05
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks06
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks07
public import BerryEsseen.Certificates.Data.SupportCol3N6To7Checks08

/-!
# Bounded-Support Prawitz Cover `6 ≤ n ≤ 7` on `[237/200, 7361/4000]` — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N6To7Cover_head :
    checkSupportCoverHeader supCol3N6To7Cover = true := by
  prawitz_kernel_rfl

theorem supCol3N6To7Cover_ok :
    checkSupportCoverSpec supCol3N6To7Cover = true := by
  refine checkSupportCoverSpec_of_strips supCol3N6To7Cover_head ?_
  intro strip hstrip
  change strip ∈ [supCol3N6To7Strip00, supCol3N6To7Strip01, supCol3N6To7Strip02, supCol3N6To7Strip03, supCol3N6To7Strip04, supCol3N6To7Strip05, supCol3N6To7Strip06, supCol3N6To7Strip07, supCol3N6To7Strip08, supCol3N6To7Strip09, supCol3N6To7Strip10, supCol3N6To7Strip11, supCol3N6To7Strip12, supCol3N6To7Strip13, supCol3N6To7Strip14, supCol3N6To7Strip15, supCol3N6To7Strip16, supCol3N6To7Strip17, supCol3N6To7Strip18, supCol3N6To7Strip19, supCol3N6To7Strip20, supCol3N6To7Strip21, supCol3N6To7Strip22, supCol3N6To7Strip23, supCol3N6To7Strip24, supCol3N6To7Strip25, supCol3N6To7Strip26] at hstrip
  cases hstrip with
  | head => exact supCol3N6To7Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supCol3N6To7Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supCol3N6To7Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supCol3N6To7Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supCol3N6To7Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supCol3N6To7Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supCol3N6To7Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supCol3N6To7Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supCol3N6To7Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supCol3N6To7Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supCol3N6To7Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supCol3N6To7Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supCol3N6To7Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact supCol3N6To7Strip13_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact supCol3N6To7Strip14_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact supCol3N6To7Strip15_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact supCol3N6To7Strip16_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact supCol3N6To7Strip17_ok
                                    | tail _ hstrip =>
                                      cases hstrip with
                                      | head => exact supCol3N6To7Strip18_ok
                                      | tail _ hstrip =>
                                        cases hstrip with
                                        | head => exact supCol3N6To7Strip19_ok
                                        | tail _ hstrip =>
                                          cases hstrip with
                                          | head => exact supCol3N6To7Strip20_ok
                                          | tail _ hstrip =>
                                            cases hstrip with
                                            | head => exact supCol3N6To7Strip21_ok
                                            | tail _ hstrip =>
                                              cases hstrip with
                                              | head => exact supCol3N6To7Strip22_ok
                                              | tail _ hstrip =>
                                                cases hstrip with
                                                | head => exact supCol3N6To7Strip23_ok
                                                | tail _ hstrip =>
                                                  cases hstrip with
                                                  | head => exact supCol3N6To7Strip24_ok
                                                  | tail _ hstrip =>
                                                    cases hstrip with
                                                    | head => exact supCol3N6To7Strip25_ok
                                                    | tail _ hstrip =>
                                                      cases hstrip with
                                                      | head => exact supCol3N6To7Strip26_ok
                                                      | tail _ hstrip =>
                                                        nomatch hstrip

end BerryEsseen
