module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapBNData
public import BerryEsseen.Certificates.Data.Compact10To11.OwnCapBNChecks00

@[expose] public section

namespace BerryEsseen

private theorem ownCap1011BNCover_head :
    checkSupportCoverHeader ownCap1011BNCover = true := by
  prawitz_kernel_rfl

theorem ownCap1011BNCover_ok :
    checkSupportCoverSpec ownCap1011BNCover = true := by
  refine checkSupportCoverSpec_of_strips ownCap1011BNCover_head ?_
  intro strip hstrip
  change strip ∈ [ownCap1011BNStrip00, ownCap1011BNStrip01, ownCap1011BNStrip02, ownCap1011BNStrip03, ownCap1011BNStrip04, ownCap1011BNStrip05, ownCap1011BNStrip06, ownCap1011BNStrip07, ownCap1011BNStrip08, ownCap1011BNStrip09, ownCap1011BNStrip10] at hstrip
  cases hstrip with
  | head => exact ownCap1011BNStrip00_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact ownCap1011BNStrip01_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact ownCap1011BNStrip02_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact ownCap1011BNStrip03_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact ownCap1011BNStrip04_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact ownCap1011BNStrip05_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact ownCap1011BNStrip06_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact ownCap1011BNStrip07_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact ownCap1011BNStrip08_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact ownCap1011BNStrip09_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact ownCap1011BNStrip10_ok
                      | tail _ hstrip =>
                        nomatch hstrip
end BerryEsseen
