module

public import BerryEsseen.Certificates.CompactSlabChecker
public import BerryEsseen.Certificates.PrawitzQuadrature

/-! Compact Prawitz parameter ticks 1871 through 4263, with denominator 60000. -/

@[expose] public section
namespace BerryEsseen

private theorem check1871 : compactSlabCheck 1871 1927 40 214 6 16 = true := by
  prawitz_kernel_rfl

private theorem check1927 : compactSlabCheck 1927 1984 40 213 6 16 = true := by
  prawitz_kernel_rfl

private theorem check1984 : compactSlabCheck 1984 2043 40 213 6 16 = true := by
  prawitz_kernel_rfl

private theorem check2043 : compactSlabCheck 2043 2104 40 212 3 9 = true := by
  prawitz_kernel_rfl

private theorem check2104 : compactSlabCheck 2104 2167 40 211 16 39 = true := by
  prawitz_kernel_rfl

private theorem check2167 : compactSlabCheck 2167 2232 40 210 16 39 = true := by
  prawitz_kernel_rfl

private theorem check2232 : compactSlabCheck 2232 2298 40 209 10 25 = true := by
  prawitz_kernel_rfl

private theorem check2298 : compactSlabCheck 2298 2366 40 208 10 25 = true := by
  prawitz_kernel_rfl

private theorem check2366 : compactSlabCheck 2366 2436 40 207 10 25 = true := by
  prawitz_kernel_rfl

private theorem check2436 : compactSlabCheck 2436 2509 40 206 24 57 = true := by
  prawitz_kernel_rfl

private theorem check2509 : compactSlabCheck 2509 2584 40 205 24 57 = true := by
  prawitz_kernel_rfl

private theorem check2584 : compactSlabCheck 2584 2661 40 204 32 75 = true := by
  prawitz_kernel_rfl

private theorem check2661 : compactSlabCheck 2661 2740 40 203 40 93 = true := by
  prawitz_kernel_rfl

private theorem check2740 : compactSlabCheck 2740 2822 40 202 40 93 = true := by
  prawitz_kernel_rfl

private theorem check2822 : compactSlabCheck 2822 2906 50 251 12 29 = true := by
  prawitz_kernel_rfl

private theorem check2906 : compactSlabCheck 2906 2993 40 200 24 56 = true := by
  prawitz_kernel_rfl

private theorem check2993 : compactSlabCheck 2993 3082 40 199 40 92 = true := by
  prawitz_kernel_rfl

private theorem check3082 : compactSlabCheck 3082 3174 40 198 50 114 = true := by
  prawitz_kernel_rfl

private theorem check3174 : compactSlabCheck 3174 3269 40 198 50 114 = true := by
  prawitz_kernel_rfl

private theorem check3269 : compactSlabCheck 3269 3367 40 197 40 91 = true := by
  prawitz_kernel_rfl

private theorem check3367 : compactSlabCheck 3367 3468 50 244 24 55 = true := by
  prawitz_kernel_rfl

private theorem check3468 : compactSlabCheck 3468 3572 50 243 40 90 = true := by
  prawitz_kernel_rfl

private theorem check3572 : compactSlabCheck 3572 3679 50 242 40 90 = true := by
  prawitz_kernel_rfl

private theorem check3679 : compactSlabCheck 3679 3789 50 241 32 72 = true := by
  prawitz_kernel_rfl

private theorem check3789 : compactSlabCheck 3789 3902 50 240 40 89 = true := by
  prawitz_kernel_rfl

private theorem check3902 : compactSlabCheck 3902 4019 50 239 40 89 = true := by
  prawitz_kernel_rfl

private theorem check4019 : compactSlabCheck 4019 4139 50 238 50 110 = true := by
  prawitz_kernel_rfl

private theorem check4139 : compactSlabCheck 4139 4263 50 237 50 110 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows01 : CompactCapOn 1871 4263 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check1871) (CompactCapOn.join (compactSlabCheck_sound check1927) (compactSlabCheck_sound check1984))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check2043) (compactSlabCheck_sound check2104)) (CompactCapOn.join (compactSlabCheck_sound check2167) (compactSlabCheck_sound check2232)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check2298) (CompactCapOn.join (compactSlabCheck_sound check2366) (compactSlabCheck_sound check2436))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check2509) (compactSlabCheck_sound check2584)) (CompactCapOn.join (compactSlabCheck_sound check2661) (compactSlabCheck_sound check2740))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check2822) (CompactCapOn.join (compactSlabCheck_sound check2906) (compactSlabCheck_sound check2993))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check3082) (compactSlabCheck_sound check3174)) (CompactCapOn.join (compactSlabCheck_sound check3269) (compactSlabCheck_sound check3367)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check3468) (CompactCapOn.join (compactSlabCheck_sound check3572) (compactSlabCheck_sound check3679))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check3789) (compactSlabCheck_sound check3902)) (CompactCapOn.join (compactSlabCheck_sound check4019) (compactSlabCheck_sound check4139))))))

end BerryEsseen
