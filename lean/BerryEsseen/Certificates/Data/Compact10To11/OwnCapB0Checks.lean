module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Data
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Checks00
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Checks01
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Checks02
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapB0Checks03

@[expose] public section

namespace BerryEsseen

private theorem ownCap1011B0Cover_head :
    checkSupportCoverHeader ownCap1011B0Cover = true := by
  prawitz_kernel_rfl

theorem ownCap1011B0Cover_ok :
    checkSupportCoverSpec ownCap1011B0Cover = true := by
  refine checkSupportCoverSpec_of_strips ownCap1011B0Cover_head ?_
  intro strip hstrip
  change strip ∈ [ownCap1011B0Strip00, ownCap1011B0Strip01, ownCap1011B0Strip02, ownCap1011B0Strip03, ownCap1011B0Strip04, ownCap1011B0Strip05, ownCap1011B0Strip06, ownCap1011B0Strip07, ownCap1011B0Strip08, ownCap1011B0Strip09, ownCap1011B0Strip10, ownCap1011B0Strip11, ownCap1011B0Strip12, ownCap1011B0Strip13, ownCap1011B0Strip14, ownCap1011B0Strip15, ownCap1011B0Strip16, ownCap1011B0Strip17, ownCap1011B0Strip18, ownCap1011B0Strip19, ownCap1011B0Strip20, ownCap1011B0Strip21, ownCap1011B0Strip22, ownCap1011B0Strip23, ownCap1011B0Strip24, ownCap1011B0Strip25, ownCap1011B0Strip26, ownCap1011B0Strip27, ownCap1011B0Strip28, ownCap1011B0Strip29, ownCap1011B0Strip30, ownCap1011B0Strip31, ownCap1011B0Strip32, ownCap1011B0Strip33, ownCap1011B0Strip34, ownCap1011B0Strip35, ownCap1011B0Strip36, ownCap1011B0Strip37, ownCap1011B0Strip38, ownCap1011B0Strip39, ownCap1011B0Strip40, ownCap1011B0Strip41, ownCap1011B0Strip42, ownCap1011B0Strip43, ownCap1011B0Strip44, ownCap1011B0Strip45, ownCap1011B0Strip46, ownCap1011B0Strip47, ownCap1011B0Strip48, ownCap1011B0Strip49, ownCap1011B0Strip50, ownCap1011B0Strip51, ownCap1011B0Strip52, ownCap1011B0Strip53, ownCap1011B0Strip54] at hstrip
  cases hstrip with
  | head => exact ownCap1011B0Strip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact ownCap1011B0Strip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact ownCap1011B0Strip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact ownCap1011B0Strip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact ownCap1011B0Strip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact ownCap1011B0Strip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact ownCap1011B0Strip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact ownCap1011B0Strip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact ownCap1011B0Strip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact ownCap1011B0Strip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact ownCap1011B0Strip10_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact ownCap1011B0Strip11_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact ownCap1011B0Strip12_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact ownCap1011B0Strip13_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact ownCap1011B0Strip14_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact ownCap1011B0Strip15_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact ownCap1011B0Strip16_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact ownCap1011B0Strip17_ok
                                    | tail _ hstrip =>
                                      cases hstrip with
                                      | head => exact ownCap1011B0Strip18_ok
                                      | tail _ hstrip =>
                                        cases hstrip with
                                        | head => exact ownCap1011B0Strip19_ok
                                        | tail _ hstrip =>
                                          cases hstrip with
                                          | head => exact ownCap1011B0Strip20_ok
                                          | tail _ hstrip =>
                                            cases hstrip with
                                            | head => exact ownCap1011B0Strip21_ok
                                            | tail _ hstrip =>
                                              cases hstrip with
                                              | head => exact ownCap1011B0Strip22_ok
                                              | tail _ hstrip =>
                                                cases hstrip with
                                                | head => exact ownCap1011B0Strip23_ok
                                                | tail _ hstrip =>
                                                  cases hstrip with
                                                  | head => exact ownCap1011B0Strip24_ok
                                                  | tail _ hstrip =>
                                                    cases hstrip with
                                                    | head => exact ownCap1011B0Strip25_ok
                                                    | tail _ hstrip =>
                                                      cases hstrip with
                                                      | head => exact ownCap1011B0Strip26_ok
                                                      | tail _ hstrip =>
                                                        cases hstrip with
                                                        | head => exact ownCap1011B0Strip27_ok
                                                        | tail _ hstrip =>
                                                          cases hstrip with
                                                          | head => exact ownCap1011B0Strip28_ok
                                                          | tail _ hstrip =>
                                                            cases hstrip with
                                                            | head => exact ownCap1011B0Strip29_ok
                                                            | tail _ hstrip =>
                                                              cases hstrip with
                                                              | head => exact ownCap1011B0Strip30_ok
                                                              | tail _ hstrip =>
                                                                cases hstrip with
                                                                | head => exact ownCap1011B0Strip31_ok
                                                                | tail _ hstrip =>
                                                                  cases hstrip with
                                                                  | head => exact ownCap1011B0Strip32_ok
                                                                  | tail _ hstrip =>
                                                                    cases hstrip with
                                                                    | head => exact ownCap1011B0Strip33_ok
                                                                    | tail _ hstrip =>
                                                                      cases hstrip with
                                                                      | head => exact ownCap1011B0Strip34_ok
                                                                      | tail _ hstrip =>
                                                                        cases hstrip with
                                                                        | head => exact ownCap1011B0Strip35_ok
                                                                        | tail _ hstrip =>
                                                                          cases hstrip with
                                                                          | head => exact ownCap1011B0Strip36_ok
                                                                          | tail _ hstrip =>
                                                                            cases hstrip with
                                                                            | head => exact ownCap1011B0Strip37_ok
                                                                            | tail _ hstrip =>
                                                                              cases hstrip with
                                                                              | head => exact ownCap1011B0Strip38_ok
                                                                              | tail _ hstrip =>
                                                                                cases hstrip with
                                                                                | head => exact ownCap1011B0Strip39_ok
                                                                                | tail _ hstrip =>
                                                                                  cases hstrip with
                                                                                  | head => exact ownCap1011B0Strip40_ok
                                                                                  | tail _ hstrip =>
                                                                                    cases hstrip with
                                                                                    | head => exact ownCap1011B0Strip41_ok
                                                                                    | tail _ hstrip =>
                                                                                      cases hstrip with
                                                                                      | head => exact ownCap1011B0Strip42_ok
                                                                                      | tail _ hstrip =>
                                                                                        cases hstrip with
                                                                                        | head => exact ownCap1011B0Strip43_ok
                                                                                        | tail _ hstrip =>
                                                                                          cases hstrip with
                                                                                          | head => exact ownCap1011B0Strip44_ok
                                                                                          | tail _ hstrip =>
                                                                                            cases hstrip with
                                                                                            | head => exact ownCap1011B0Strip45_ok
                                                                                            | tail _ hstrip =>
                                                                                              cases hstrip with
                                                                                              | head => exact ownCap1011B0Strip46_ok
                                                                                              | tail _ hstrip =>
                                                                                                cases hstrip with
                                                                                                | head => exact ownCap1011B0Strip47_ok
                                                                                                | tail _ hstrip =>
                                                                                                  cases hstrip with
                                                                                                  | head => exact ownCap1011B0Strip48_ok
                                                                                                  | tail _ hstrip =>
                                                                                                    cases hstrip with
                                                                                                    | head => exact ownCap1011B0Strip49_ok
                                                                                                    | tail _ hstrip =>
                                                                                                      cases hstrip with
                                                                                                      | head => exact ownCap1011B0Strip50_ok
                                                                                                      | tail _ hstrip =>
                                                                                                        cases hstrip with
                                                                                                        | head => exact ownCap1011B0Strip51_ok
                                                                                                        | tail _ hstrip =>
                                                                                                          cases hstrip with
                                                                                                          | head => exact ownCap1011B0Strip52_ok
                                                                                                          | tail _ hstrip =>
                                                                                                            cases hstrip with
                                                                                                            | head => exact ownCap1011B0Strip53_ok
                                                                                                            | tail _ hstrip =>
                                                                                                              cases hstrip with
                                                                                                              | head => exact ownCap1011B0Strip54_ok
                                                                                                              | tail _ hstrip =>
                                                                                                                nomatch hstrip
end BerryEsseen
