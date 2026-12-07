module

public import BerryEsseen.Certificates.CompactSlabChecker
public import BerryEsseen.Certificates.PrawitzQuadrature

/-! Compact Prawitz parameter ticks 4263 through 7460, with denominator 60000. -/

@[expose] public section
namespace BerryEsseen

private theorem check4263 : compactSlabCheck 4263 4390 50 236 40 88 = true := by
  prawitz_kernel_rfl

private theorem check4390 : compactSlabCheck 4390 4521 50 235 50 109 = true := by
  prawitz_kernel_rfl

private theorem check4521 : compactSlabCheck 4521 4656 64 298 32 70 = true := by
  prawitz_kernel_rfl

private theorem check4656 : compactSlabCheck 4656 4795 50 233 50 108 = true := by
  prawitz_kernel_rfl

private theorem check4795 : compactSlabCheck 4795 4938 50 232 64 137 = true := by
  prawitz_kernel_rfl

private theorem check4938 : compactSlabCheck 4938 5086 50 231 64 137 = true := by
  prawitz_kernel_rfl

private theorem check5086 : compactSlabCheck 5086 5238 50 230 64 136 = true := by
  prawitz_kernel_rfl

private theorem check5238 : compactSlabCheck 5238 5395 64 292 50 106 = true := by
  prawitz_kernel_rfl

private theorem check5395 : compactSlabCheck 5395 5556 50 228 80 168 = true := by
  prawitz_kernel_rfl

private theorem check5556 : compactSlabCheck 5556 5722 64 289 50 105 = true := by
  prawitz_kernel_rfl

private theorem check5722 : compactSlabCheck 5722 5893 64 288 64 133 = true := by
  prawitz_kernel_rfl

private theorem check5893 : compactSlabCheck 5893 6069 64 287 64 133 = true := by
  prawitz_kernel_rfl

private theorem check6069 : compactSlabCheck 6069 6251 64 286 64 132 = true := by
  prawitz_kernel_rfl

private theorem check6251 : compactSlabCheck 6251 6438 64 285 64 131 = true := by
  prawitz_kernel_rfl

private theorem check6438 : compactSlabCheck 6438 6631 64 284 80 163 = true := by
  prawitz_kernel_rfl

private theorem check6631 : compactSlabCheck 6631 6829 80 353 64 130 = true := by
  prawitz_kernel_rfl

private theorem check6829 : compactSlabCheck 6829 7033 80 351 64 129 = true := by
  prawitz_kernel_rfl

private theorem check7033 : compactSlabCheck 7033 7243 80 350 64 128 = true := by
  prawitz_kernel_rfl

private theorem check7243 : compactSlabCheck 7243 7460 80 348 80 159 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows02 : CompactCapOn 4263 7460 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check4263) (compactSlabCheck_sound check4390)) (CompactCapOn.join (compactSlabCheck_sound check4521) (compactSlabCheck_sound check4656))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check4795) (compactSlabCheck_sound check4938)) (CompactCapOn.join (compactSlabCheck_sound check5086) (CompactCapOn.join (compactSlabCheck_sound check5238) (compactSlabCheck_sound check5395))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check5556) (compactSlabCheck_sound check5722)) (CompactCapOn.join (compactSlabCheck_sound check5893) (CompactCapOn.join (compactSlabCheck_sound check6069) (compactSlabCheck_sound check6251)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check6438) (compactSlabCheck_sound check6631)) (CompactCapOn.join (compactSlabCheck_sound check6829) (CompactCapOn.join (compactSlabCheck_sound check7033) (compactSlabCheck_sound check7243))))))

end BerryEsseen
