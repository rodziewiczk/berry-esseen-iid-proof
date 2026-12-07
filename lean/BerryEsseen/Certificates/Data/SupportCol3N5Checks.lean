module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.SupportCol3N5Data
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks00
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks01
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks02
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks03
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks04
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks05
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks06
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks07
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks08
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks09
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks10
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks11
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks12
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks13
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks14
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks15
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks16
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks17
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks18
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks19
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks20
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks21
public import BerryEsseen.Certificates.Data.SupportCol3N5Checks22

/-!
# Bounded-Support Prawitz Cover `n = 5` on `[6/5, 7361/4000]` — Full Cover Assembly
-/

@[expose] public section

namespace BerryEsseen

private theorem supCol3N5Cover_head :
    checkSupportCoverHeader supCol3N5Cover = true := by
  prawitz_kernel_rfl

theorem supCol3N5Cover_ok :
    checkSupportCoverSpec supCol3N5Cover = true := by
  refine checkSupportCoverSpec_of_strips supCol3N5Cover_head ?_
  intro strip hstrip
  change strip ∈ [supCol3N5Strip00, supCol3N5Strip01, supCol3N5Strip02, supCol3N5Strip03, supCol3N5Strip04, supCol3N5Strip05, supCol3N5Strip06, supCol3N5Strip07, supCol3N5Strip08, supCol3N5Strip09, supCol3N5Strip10, supCol3N5Strip11, supCol3N5Strip12, supCol3N5Strip13, supCol3N5Strip14, supCol3N5Strip15, supCol3N5Strip16, supCol3N5Strip17, supCol3N5Strip18, supCol3N5Strip19, supCol3N5Strip20, supCol3N5Strip21, supCol3N5Strip22, supCol3N5Strip23, supCol3N5Strip24, supCol3N5Strip25, supCol3N5Strip26, supCol3N5Strip27, supCol3N5Strip28, supCol3N5Strip29, supCol3N5Strip30, supCol3N5Strip31, supCol3N5Strip32, supCol3N5Strip33, supCol3N5Strip34, supCol3N5Strip35, supCol3N5Strip36, supCol3N5Strip37, supCol3N5Strip38, supCol3N5Strip39] at hstrip
  cases hstrip with
  | head => exact supCol3N5Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supCol3N5Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supCol3N5Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supCol3N5Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supCol3N5Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supCol3N5Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supCol3N5Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supCol3N5Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supCol3N5Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supCol3N5Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supCol3N5Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supCol3N5Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supCol3N5Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact supCol3N5Strip13_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact supCol3N5Strip14_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact supCol3N5Strip15_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact supCol3N5Strip16_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact supCol3N5Strip17_ok
                                    | tail _ hstrip =>
                                      cases hstrip with
                                      | head => exact supCol3N5Strip18_ok
                                      | tail _ hstrip =>
                                        cases hstrip with
                                        | head => exact supCol3N5Strip19_ok
                                        | tail _ hstrip =>
                                          cases hstrip with
                                          | head => exact supCol3N5Strip20_ok
                                          | tail _ hstrip =>
                                            cases hstrip with
                                            | head => exact supCol3N5Strip21_ok
                                            | tail _ hstrip =>
                                              cases hstrip with
                                              | head => exact supCol3N5Strip22_ok
                                              | tail _ hstrip =>
                                                cases hstrip with
                                                | head => exact supCol3N5Strip23_ok
                                                | tail _ hstrip =>
                                                  cases hstrip with
                                                  | head => exact supCol3N5Strip24_ok
                                                  | tail _ hstrip =>
                                                    cases hstrip with
                                                    | head => exact supCol3N5Strip25_ok
                                                    | tail _ hstrip =>
                                                      cases hstrip with
                                                      | head => exact supCol3N5Strip26_ok
                                                      | tail _ hstrip =>
                                                        cases hstrip with
                                                        | head => exact supCol3N5Strip27_ok
                                                        | tail _ hstrip =>
                                                          cases hstrip with
                                                          | head => exact supCol3N5Strip28_ok
                                                          | tail _ hstrip =>
                                                            cases hstrip with
                                                            | head => exact supCol3N5Strip29_ok
                                                            | tail _ hstrip =>
                                                              cases hstrip with
                                                              | head => exact supCol3N5Strip30_ok
                                                              | tail _ hstrip =>
                                                                cases hstrip with
                                                                | head => exact supCol3N5Strip31_ok
                                                                | tail _ hstrip =>
                                                                  cases hstrip with
                                                                  | head => exact supCol3N5Strip32_ok
                                                                  | tail _ hstrip =>
                                                                    cases hstrip with
                                                                    | head => exact supCol3N5Strip33_ok
                                                                    | tail _ hstrip =>
                                                                      cases hstrip with
                                                                      | head => exact supCol3N5Strip34_ok
                                                                      | tail _ hstrip =>
                                                                        cases hstrip with
                                                                        | head => exact supCol3N5Strip35_ok
                                                                        | tail _ hstrip =>
                                                                          cases hstrip with
                                                                          | head => exact supCol3N5Strip36_ok
                                                                          | tail _ hstrip =>
                                                                            cases hstrip with
                                                                            | head => exact supCol3N5Strip37_ok
                                                                            | tail _ hstrip =>
                                                                              cases hstrip with
                                                                              | head => exact supCol3N5Strip38_ok
                                                                              | tail _ hstrip =>
                                                                                cases hstrip with
                                                                                | head => exact supCol3N5Strip39_ok
                                                                                | tail _ hstrip =>
                                                                                  nomatch hstrip

end BerryEsseen
