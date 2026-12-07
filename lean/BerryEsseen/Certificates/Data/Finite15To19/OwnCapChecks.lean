module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapData
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapChecks00
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapChecks01
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapChecks02
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapChecks03
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapChecks04
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapChecks05
public import BerryEsseen.Certificates.Data.Finite15To19.OwnCapChecks06

/-!
# Bounded-Support Own-Score Covers for `15 ≤ n ≤ 19` (`417 / 1000` on `B0`, `827 / 2000` on `BN`)
-/

@[expose] public section

namespace BerryEsseen.Data.Finite15To19

private theorem supOwnCapB0N15To19Cover_head :
    checkSupportCoverHeader supOwnCapB0N15To19Cover = true := by
  prawitz_kernel_rfl

theorem supOwnCapB0N15To19Cover_ok :
    checkSupportCoverSpec supOwnCapB0N15To19Cover = true := by
  refine checkSupportCoverSpec_of_strips supOwnCapB0N15To19Cover_head ?_
  intro strip hstrip
  change strip ∈ [supOwnB0_00Strip, supOwnB0_01Strip, supOwnB0_02Strip, supOwnB0_03Strip, supOwnB0_04Strip, supOwnB0_05Strip, supOwnB0_06Strip, supOwnB0_07Strip, supOwnB0_08Strip, supOwnB0_09Strip, supOwnB0_10Strip, supOwnB0_11Strip, supOwnB0_12Strip, supOwnB0_13Strip, supOwnB0_14Strip, supOwnB0_15Strip, supOwnB0_16Strip, supOwnB0_17Strip, supOwnB0_18Strip, supOwnB0_19Strip, supOwnB0_20Strip, supOwnB0_21Strip, supOwnB0_22Strip, supOwnB0_23Strip, supOwnB0_24Strip, supOwnB0_25Strip, supOwnB0_26Strip, supOwnB0_27Strip, supOwnB0_28Strip, supOwnB0_29Strip, supOwnB0_30Strip, supOwnB0_31Strip, supOwnB0_32Strip, supOwnB0_33Strip, supOwnB0_34Strip, supOwnB0_35Strip, supOwnB0_36Strip, supOwnB0_37Strip, supOwnB0_38Strip, supOwnB0_39Strip, supOwnB0_40Strip, supOwnB0_41Strip] at hstrip
  cases hstrip with
  | head => exact supOwnB0_00Strip_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supOwnB0_01Strip_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supOwnB0_02Strip_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supOwnB0_03Strip_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supOwnB0_04Strip_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supOwnB0_05Strip_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supOwnB0_06Strip_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supOwnB0_07Strip_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supOwnB0_08Strip_ok
                  | tail _ hstrip =>
                    cases hstrip with
                    | head => exact supOwnB0_09Strip_ok
                    | tail _ hstrip =>
                      cases hstrip with
                      | head => exact supOwnB0_10Strip_ok
                      | tail _ hstrip =>
                        cases hstrip with
                        | head => exact supOwnB0_11Strip_ok
                        | tail _ hstrip =>
                          cases hstrip with
                          | head => exact supOwnB0_12Strip_ok
                          | tail _ hstrip =>
                            cases hstrip with
                            | head => exact supOwnB0_13Strip_ok
                            | tail _ hstrip =>
                              cases hstrip with
                              | head => exact supOwnB0_14Strip_ok
                              | tail _ hstrip =>
                                cases hstrip with
                                | head => exact supOwnB0_15Strip_ok
                                | tail _ hstrip =>
                                  cases hstrip with
                                  | head => exact supOwnB0_16Strip_ok
                                  | tail _ hstrip =>
                                    cases hstrip with
                                    | head => exact supOwnB0_17Strip_ok
                                    | tail _ hstrip =>
                                      cases hstrip with
                                      | head => exact supOwnB0_18Strip_ok
                                      | tail _ hstrip =>
                                        cases hstrip with
                                        | head => exact supOwnB0_19Strip_ok
                                        | tail _ hstrip =>
                                          cases hstrip with
                                          | head => exact supOwnB0_20Strip_ok
                                          | tail _ hstrip =>
                                            cases hstrip with
                                            | head => exact supOwnB0_21Strip_ok
                                            | tail _ hstrip =>
                                              cases hstrip with
                                              | head => exact supOwnB0_22Strip_ok
                                              | tail _ hstrip =>
                                                cases hstrip with
                                                | head => exact supOwnB0_23Strip_ok
                                                | tail _ hstrip =>
                                                  cases hstrip with
                                                  | head => exact supOwnB0_24Strip_ok
                                                  | tail _ hstrip =>
                                                    cases hstrip with
                                                    | head => exact supOwnB0_25Strip_ok
                                                    | tail _ hstrip =>
                                                      cases hstrip with
                                                      | head => exact supOwnB0_26Strip_ok
                                                      | tail _ hstrip =>
                                                        cases hstrip with
                                                        | head => exact supOwnB0_27Strip_ok
                                                        | tail _ hstrip =>
                                                          cases hstrip with
                                                          | head => exact supOwnB0_28Strip_ok
                                                          | tail _ hstrip =>
                                                            cases hstrip with
                                                            | head => exact supOwnB0_29Strip_ok
                                                            | tail _ hstrip =>
                                                              cases hstrip with
                                                              | head => exact supOwnB0_30Strip_ok
                                                              | tail _ hstrip =>
                                                                cases hstrip with
                                                                | head => exact supOwnB0_31Strip_ok
                                                                | tail _ hstrip =>
                                                                  cases hstrip with
                                                                  | head => exact supOwnB0_32Strip_ok
                                                                  | tail _ hstrip =>
                                                                    cases hstrip with
                                                                    | head => exact supOwnB0_33Strip_ok
                                                                    | tail _ hstrip =>
                                                                      cases hstrip with
                                                                      | head => exact supOwnB0_34Strip_ok
                                                                      | tail _ hstrip =>
                                                                        cases hstrip with
                                                                        | head => exact supOwnB0_35Strip_ok
                                                                        | tail _ hstrip =>
                                                                          cases hstrip with
                                                                          | head => exact supOwnB0_36Strip_ok
                                                                          | tail _ hstrip =>
                                                                            cases hstrip with
                                                                            | head => exact supOwnB0_37Strip_ok
                                                                            | tail _ hstrip =>
                                                                              cases hstrip with
                                                                              | head => exact supOwnB0_38Strip_ok
                                                                              | tail _ hstrip =>
                                                                                cases hstrip with
                                                                                | head => exact supOwnB0_39Strip_ok
                                                                                | tail _ hstrip =>
                                                                                  cases hstrip with
                                                                                  | head => exact supOwnB0_40Strip_ok
                                                                                  | tail _ hstrip =>
                                                                                    cases hstrip with
                                                                                    | head => exact supOwnB0_41Strip_ok
                                                                                    | tail _ hstrip =>
                                                                                      nomatch hstrip

theorem supOwnCapB0N15To19_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨3, 1⟩ s.R) supOwnCapB0N15To19Cover.strips = true := by
  prawitz_kernel_rfl

private theorem supOwnCapBNN15To19Cover_head :
    checkSupportCoverHeader supOwnCapBNN15To19Cover = true := by
  prawitz_kernel_rfl

theorem supOwnCapBNN15To19Cover_ok :
    checkSupportCoverSpec supOwnCapBNN15To19Cover = true := by
  refine checkSupportCoverSpec_of_strips supOwnCapBNN15To19Cover_head ?_
  intro strip hstrip
  change strip ∈ [supOwnBN_00Strip, supOwnBN_01Strip, supOwnBN_02Strip, supOwnBN_03Strip, supOwnBN_04Strip, supOwnBN_05Strip, supOwnBN_06Strip, supOwnBN_07Strip, supOwnBN_08Strip] at hstrip
  cases hstrip with
  | head => exact supOwnBN_00Strip_ok
  | tail _ hstrip =>
    cases hstrip with
    | head => exact supOwnBN_01Strip_ok
    | tail _ hstrip =>
      cases hstrip with
      | head => exact supOwnBN_02Strip_ok
      | tail _ hstrip =>
        cases hstrip with
        | head => exact supOwnBN_03Strip_ok
        | tail _ hstrip =>
          cases hstrip with
          | head => exact supOwnBN_04Strip_ok
          | tail _ hstrip =>
            cases hstrip with
            | head => exact supOwnBN_05Strip_ok
            | tail _ hstrip =>
              cases hstrip with
              | head => exact supOwnBN_06Strip_ok
              | tail _ hstrip =>
                cases hstrip with
                | head => exact supOwnBN_07Strip_ok
                | tail _ hstrip =>
                  cases hstrip with
                  | head => exact supOwnBN_08Strip_ok
                  | tail _ hstrip =>
                    nomatch hstrip

theorem supOwnCapBNN15To19_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨3, 1⟩ s.R) supOwnCapBNN15To19Cover.strips = true := by
  prawitz_kernel_rfl

/-- Corrupted-cover rejection control: dropping the leading strip breaks contiguity from `1`. -/
theorem supOwnCapB0N15To19Cover_rejects_gap :
    checkSupportCoverHeader { supOwnCapB0N15To19Cover with strips := supOwnCapB0N15To19Cover.strips.tail } = false := by
  prawitz_kernel_eq_rfl

end BerryEsseen.Data.Finite15To19
