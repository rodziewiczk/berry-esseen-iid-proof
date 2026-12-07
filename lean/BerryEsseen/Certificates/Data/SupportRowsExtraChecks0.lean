module

public import BerryEsseen.Certificates.DirectSupportChecker

/-!
# Extra Direct Gaussian Support Row Checks (Slice 0)

Kernel-verified direct Gaussian support rows for `15 ≤ n ≤ 24` (Table `j:finite:region-table`
Column 3) and `5 ≤ n ≤ 9` Shevtsova-free upper-tail strips.
-/

@[expose] public section

namespace BerryEsseen

theorem directSupportRowExtra_n15_19_33_25_n15_ok :
    checkDirectSupportRowMesh 2 15 ⟨33, 25⟩ ⟨108642, 250000⟩ 120 22 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n15_19_33_25_n16_ok :
    checkDirectSupportRowMesh 2 16 ⟨33, 25⟩ ⟨108642, 250000⟩ 120 23 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n15_19_33_25_n17_ok :
    checkDirectSupportRowMesh 2 17 ⟨33, 25⟩ ⟨108642, 250000⟩ 120 23 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n15_19_33_25_n18_ok :
    checkDirectSupportRowMesh 2 18 ⟨33, 25⟩ ⟨108642, 250000⟩ 120 24 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n15_19_33_25_n19_ok :
    checkDirectSupportRowMesh 2 19 ⟨33, 25⟩ ⟨108642, 250000⟩ 120 25 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n20_24_6_5_n20_ok :
    checkDirectSupportRowMesh 2 20 ⟨6, 5⟩ ⟨87848, 250000⟩ 120 25 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n20_24_6_5_n21_ok :
    checkDirectSupportRowMesh 2 21 ⟨6, 5⟩ ⟨87848, 250000⟩ 120 26 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n20_24_6_5_n22_ok :
    checkDirectSupportRowMesh 2 22 ⟨6, 5⟩ ⟨87848, 250000⟩ 120 26 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n20_24_6_5_n23_ok :
    checkDirectSupportRowMesh 2 23 ⟨6, 5⟩ ⟨87848, 250000⟩ 120 27 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n20_24_6_5_n24_ok :
    checkDirectSupportRowMesh 2 24 ⟨6, 5⟩ ⟨87848, 250000⟩ 120 27 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_2_1_n5_ok :
    checkDirectSupportRowMesh 2 5 ⟨2, 1⟩ ⟨170313, 250000⟩ 164 15 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_2_1_n6_ok :
    checkDirectSupportRowMesh 2 6 ⟨2, 1⟩ ⟨170313, 250000⟩ 164 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_2_1_n7_ok :
    checkDirectSupportRowMesh 2 7 ⟨2, 1⟩ ⟨170313, 250000⟩ 164 17 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_2_1_n8_ok :
    checkDirectSupportRowMesh 2 8 ⟨2, 1⟩ ⟨170313, 250000⟩ 164 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_2_1_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨2, 1⟩ ⟨170313, 250000⟩ 164 19 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_9_4_n5_ok :
    checkDirectSupportRowMesh 2 5 ⟨9, 4⟩ ⟨182814, 250000⟩ 180 15 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_9_4_n6_ok :
    checkDirectSupportRowMesh 2 6 ⟨9, 4⟩ ⟨182814, 250000⟩ 180 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_9_4_n7_ok :
    checkDirectSupportRowMesh 2 7 ⟨9, 4⟩ ⟨182814, 250000⟩ 180 17 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_9_4_n8_ok :
    checkDirectSupportRowMesh 2 8 ⟨9, 4⟩ ⟨182814, 250000⟩ 180 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_9_4_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨9, 4⟩ ⟨182814, 250000⟩ 180 19 = true := by
  prawitz_kernel_rfl

end BerryEsseen
