module

public import BerryEsseen.Certificates.DirectSupportChecker

/-!
# Direct Gaussian Support Row Checks (Slice 0)

Kernel-verified slices of Proposition `j:finite:supportrows` (`main.tex`, lines 2799–2824).
-/

@[expose] public section

namespace BerryEsseen

theorem directSupportRow_n5_11_10_n5_ok :
    checkDirectSupportRowMesh 4 5 ⟨11, 10⟩ ⟨126629, 500000⟩ 88 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_23_20_n5_ok :
    checkDirectSupportRowMesh 4 5 ⟨23, 20⟩ ⟨153611, 500000⟩ 94 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_237_200_n5_ok :
    checkDirectSupportRowMesh 4 5 ⟨237, 200⟩ ⟨338921, 1000000⟩ 98 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_6_5_n5_ok :
    checkDirectSupportRowMesh 5 5 ⟨6, 5⟩ ⟨10981, 31250⟩ 99 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_5_4_n5_ok :
    checkDirectSupportRowMesh 5 5 ⟨5, 4⟩ ⟨15567, 40000⟩ 104 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_7_5_n5_ok :
    checkDirectSupportRowMesh 10 5 ⟨7, 5⟩ ⟨478711, 1000000⟩ 117 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_3_2_n5_ok :
    checkDirectSupportRowMesh 10 5 ⟨3, 2⟩ ⟨262761, 500000⟩ 125 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_8_5_n5_ok :
    checkDirectSupportRowMesh 4 5 ⟨8, 5⟩ ⟨113083, 200000⟩ 133 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_17_10_n5_ok :
    checkDirectSupportRowMesh 4 5 ⟨17, 10⟩ ⟨600001, 1000000⟩ 140 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n5_7361_4000_n5_ok :
    checkDirectSupportRowMesh 4 5 ⟨7361, 4000⟩ ⟨160391, 250000⟩ 150 16 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n6_ok :
    checkDirectSupportRowMesh 2 6 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n7_ok :
    checkDirectSupportRowMesh 2 7 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n8_ok :
    checkDirectSupportRowMesh 2 8 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n9_ok :
    checkDirectSupportRowMesh 2 9 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 18 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n10_ok :
    checkDirectSupportRowMesh 2 10 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 22 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n11_ok :
    checkDirectSupportRowMesh 2 11 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 22 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n12_ok :
    checkDirectSupportRowMesh 2 12 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 22 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n13_ok :
    checkDirectSupportRowMesh 2 13 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 22 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_11_10_n14_ok :
    checkDirectSupportRowMesh 2 14 ⟨11, 10⟩ ⟨126629, 500000⟩ 92 22 = true := by
  prawitz_kernel_rfl

theorem directSupportRow_n6_14_23_20_n6_ok :
    checkDirectSupportRowMesh 2 6 ⟨23, 20⟩ ⟨153611, 500000⟩ 96 18 = true := by
  prawitz_kernel_rfl

end BerryEsseen
