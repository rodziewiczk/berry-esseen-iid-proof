module

public import BerryEsseen.Certificates.DirectSupportChecker

/-!
# Extra Direct Gaussian Support Row Checks (Slice 1)

Kernel-verified direct Gaussian support rows for `15 ≤ n ≤ 24` (Table `j:finite:region-table`
Column 3) and `5 ≤ n ≤ 9` Shevtsova-free upper-tail strips.
-/

@[expose] public section

namespace BerryEsseen

theorem directSupportRowExtra_n5_9_5_2_n5_ok :
    checkDirectSupportRowMesh 2 5 ⟨5, 2⟩ ⟨192622, 250000⟩ 196 15 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_5_2_n6_ok :
    checkDirectSupportRowMesh 2 6 ⟨5, 2⟩ ⟨192622, 250000⟩ 196 17 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_5_2_n7_ok :
    checkDirectSupportRowMesh 2 7 ⟨5, 2⟩ ⟨192622, 250000⟩ 196 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_5_2_n8_ok :
    checkDirectSupportRowMesh 2 8 ⟨5, 2⟩ ⟨192622, 250000⟩ 196 19 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_5_2_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨5, 2⟩ ⟨192622, 250000⟩ 196 20 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_3_1_n5_ok :
    checkDirectSupportRowMesh 2 5 ⟨3, 1⟩ ⟨206861, 250000⟩ 228 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_3_1_n6_ok :
    checkDirectSupportRowMesh 2 6 ⟨3, 1⟩ ⟨206861, 250000⟩ 228 17 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_3_1_n7_ok :
    checkDirectSupportRowMesh 2 7 ⟨3, 1⟩ ⟨206861, 250000⟩ 228 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_3_1_n8_ok :
    checkDirectSupportRowMesh 2 8 ⟨3, 1⟩ ⟨206861, 250000⟩ 228 19 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n5_9_3_1_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨3, 1⟩ ⟨206861, 250000⟩ 228 20 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n6_9_33_10_n6_ok :
    checkDirectSupportRowMesh 2 6 ⟨33, 10⟩ ⟨213064, 250000⟩ 248 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n6_9_33_10_n7_ok :
    checkDirectSupportRowMesh 2 7 ⟨33, 10⟩ ⟨213064, 250000⟩ 248 19 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n6_9_33_10_n8_ok :
    checkDirectSupportRowMesh 2 8 ⟨33, 10⟩ ⟨213064, 250000⟩ 248 20 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n6_9_33_10_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨33, 10⟩ ⟨213064, 250000⟩ 248 21 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n7_9_71_20_n7_ok :
    checkDirectSupportRowMesh 2 7 ⟨71, 20⟩ ⟨217295, 250000⟩ 264 19 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n7_9_71_20_n8_ok :
    checkDirectSupportRowMesh 2 8 ⟨71, 20⟩ ⟨217295, 250000⟩ 264 20 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n7_9_71_20_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨71, 20⟩ ⟨217295, 250000⟩ 264 21 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n8_9_19_5_n8_ok :
    checkDirectSupportRowMesh 2 8 ⟨19, 5⟩ ⟨220861, 250000⟩ 280 21 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n8_9_19_5_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨19, 5⟩ ⟨220861, 250000⟩ 280 22 = true := by
  prawitz_kernel_rfl

theorem directSupportRowExtra_n9_4_1_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨4, 1⟩ ⟨223322, 250000⟩ 292 22 = true := by
  prawitz_kernel_rfl

end BerryEsseen
