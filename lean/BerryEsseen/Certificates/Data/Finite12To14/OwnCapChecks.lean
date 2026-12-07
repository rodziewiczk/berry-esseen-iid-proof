module

public import BerryEsseen.Certificates.SupportPrawitzChecker
public import BerryEsseen.Certificates.Data.Finite12To14.OwnCapData
public import BerryEsseen.Certificates.Data.Finite12To14.OwnCapChecks00
public import BerryEsseen.Certificates.Data.Finite12To14.OwnCapChecks01
public import BerryEsseen.Certificates.Data.Finite12To14.OwnCapChecks02
public import BerryEsseen.Certificates.Data.Finite12To14.OwnCapChecks03
public import BerryEsseen.Certificates.Data.Finite12To14.OwnCapChecks04

/-!
# Bounded-Support Own-Score Covers for `12 ≤ n ≤ 14` (`1047 / 2500` on `B0`, `519 / 1250` on `BN`)
-/

@[expose] public section

namespace BerryEsseen.Data.Finite12To14

private theorem supOwnCapB0N12To14Cover_head :
    checkSupportCoverHeader supOwnCapB0N12To14Cover = true := by
  prawitz_kernel_rfl

theorem supOwnCapB0N12To14Cover_ok :
    checkSupportCoverSpec supOwnCapB0N12To14Cover = true := by
  refine checkSupportCoverSpec_of_strips supOwnCapB0N12To14Cover_head ?_
  intro strip hstrip
  change strip ∈ [supOwnB0_00Strip, supOwnB0_01Strip, supOwnB0_02Strip, supOwnB0_03Strip, supOwnB0_04Strip, supOwnB0_05Strip, supOwnB0_06Strip, supOwnB0_07Strip, supOwnB0_08Strip, supOwnB0_09Strip, supOwnB0_10Strip, supOwnB0_11Strip, supOwnB0_12Strip, supOwnB0_13Strip, supOwnB0_14Strip, supOwnB0_15Strip, supOwnB0_16Strip, supOwnB0_17Strip, supOwnB0_18Strip, supOwnB0_19Strip, supOwnB0_20Strip, supOwnB0_21Strip, supOwnB0_22Strip, supOwnB0_23Strip, supOwnB0_24Strip] at hstrip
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
                                                    nomatch hstrip

theorem supOwnCapB0N12To14_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨23, 10⟩ s.R) supOwnCapB0N12To14Cover.strips = true := by
  prawitz_kernel_rfl

private theorem supOwnCapBNN12To14Cover_head :
    checkSupportCoverHeader supOwnCapBNN12To14Cover = true := by
  prawitz_kernel_rfl

theorem supOwnCapBNN12To14Cover_ok :
    checkSupportCoverSpec supOwnCapBNN12To14Cover = true := by
  refine checkSupportCoverSpec_of_strips supOwnCapBNN12To14Cover_head ?_
  intro strip hstrip
  change strip ∈ [supOwnBN_00Strip, supOwnBN_01Strip, supOwnBN_02Strip, supOwnBN_03Strip, supOwnBN_04Strip, supOwnBN_05Strip, supOwnBN_06Strip, supOwnBN_07Strip] at hstrip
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
                  nomatch hstrip

theorem supOwnCapBNN12To14_constR :
    allBoolList (fun s => s.R.valid && URat.leVal ⟨12, 5⟩ s.R) supOwnCapBNN12To14Cover.strips = true := by
  prawitz_kernel_rfl

/-- Corrupted-cover rejection control: dropping the leading strip breaks contiguity from `1`. -/
theorem supOwnCapB0N12To14Cover_rejects_gap :
    checkSupportCoverHeader { supOwnCapB0N12To14Cover with strips := supOwnCapB0N12To14Cover.strips.tail } = false := by
  prawitz_kernel_eq_rfl

/-- Corrupted-cover rejection control: dropping the leading strip of `BN` breaks contiguity from `11 / 10`. -/
theorem supOwnCapBNN12To14Cover_rejects_gap :
    checkSupportCoverHeader { supOwnCapBNN12To14Cover with strips := supOwnCapBNN12To14Cover.strips.tail } = false := by
  prawitz_kernel_eq_rfl

end BerryEsseen.Data.Finite12To14
