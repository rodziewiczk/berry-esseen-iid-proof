module

public import BerryEsseen.Certificates.DirectSupportChecker

/-!
# `n = 6` Direct Gaussian Support Row Checks with `esseenConstant → 4097 / 10000` Predecessor Slack

Provides the 14 kernel-verified `n = 6` support-row checks incorporating the predecessor slack
`6 * supportScale 6 * (esseenConstant - 4097 / 10000) < 1 / 1000` so that
`optimalConstant 6 < 4097 / 10000` follows unconditionally from `optimalConstant 5 ≤ esseenConstant`
(`FiveComplete.lean`) without requiring `optimalConstant 5 ≤ 4097 / 10000`.
-/

@[expose] public section

namespace BerryEsseen

/-- `n = 6` mesh support-row checker adding `r * (1 / 1000)` predecessor slack to `(Upos, Uneg)`. -/
def checkDirectSupportRowMeshN6Slack (m : Nat) (r b : URat) (R40 H0 : Nat) : Bool :=
  match evalDirectSupportBoundsMesh m 6 R40 H0 with
  | none => false
  | some (Upos, Uneg) =>
    let slackHi := (DInterval.mul (DInterval.ofURat r) (DInterval.ofURat ⟨1, 1000⟩)).hi
    checkDirectSupportRowWithBounds 6 r b R40 (SInt.add Upos slackHi) (SInt.add Uneg slackHi)

theorem directSupportRowSlack_n6_11_10_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_23_20_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨23, 20⟩ ⟨153611, 500000⟩ 96 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_237_200_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨237, 200⟩ ⟨338921, 1000000⟩ 100 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_6_5_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨6, 5⟩ ⟨10981, 31250⟩ 104 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_7_5_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨7, 5⟩ ⟨478711, 1000000⟩ 120 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_3_2_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨3, 2⟩ ⟨262761, 500000⟩ 128 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_8_5_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨8, 5⟩ ⟨113083, 200000⟩ 136 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_17_10_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨17, 10⟩ ⟨600001, 1000000⟩ 144 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_7361_4000_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨7361, 4000⟩ ⟨160391, 250000⟩ 152 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_2_1_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨2, 1⟩ ⟨170313, 250000⟩ 164 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_9_4_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨9, 4⟩ ⟨182814, 250000⟩ 180 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_5_2_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨5, 2⟩ ⟨192622, 250000⟩ 196 17 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_3_1_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨3, 1⟩ ⟨206861, 250000⟩ 228 17 = true := by
  prawitz_kernel_rfl

theorem directSupportRowSlack_n6_33_10_ok :
    checkDirectSupportRowMeshN6Slack 2 ⟨33, 10⟩ ⟨213064, 250000⟩ 248 18 = true := by
  prawitz_kernel_rfl

/-- Corrupted-parameter negative control: claiming support radius `R40 = 40` (`R = 1`) at `r = 6 / 5`
is rejected by `checkDirectSupportRowMeshN6Slack`. -/
theorem checkDirectSupportRowMeshN6Slack_rejects_bad_R :
    checkDirectSupportRowMeshN6Slack 2 ⟨6, 5⟩ ⟨10981, 31250⟩ 40 18 = false := by
  prawitz_kernel_eq_rfl

end BerryEsseen
