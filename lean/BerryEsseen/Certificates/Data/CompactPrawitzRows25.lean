module

public import BerryEsseen.Certificates.CompactSlabChecker
public import BerryEsseen.Certificates.PrawitzQuadrature

/-! Compact Prawitz parameter ticks 22072 through 25424, with denominator 60000. -/

@[expose] public section
namespace BerryEsseen

private theorem check22072 : compactSlabCheck 22072 22403 256 985 320 427 = true := by
  prawitz_kernel_rfl

private theorem check22403 : compactSlabCheck 22403 22571 80 309 100 133 = true := by
  prawitz_kernel_rfl

private theorem check22571 : compactSlabCheck 22571 22740 80 308 100 133 = true := by
  prawitz_kernel_rfl

private theorem check22740 : compactSlabCheck 22740 22910 80 308 80 106 = true := by
  prawitz_kernel_rfl

private theorem check22910 : compactSlabCheck 22910 23081 80 308 80 106 = true := by
  prawitz_kernel_rfl

private theorem check23081 : compactSlabCheck 23081 23254 80 308 80 105 = true := by
  prawitz_kernel_rfl

private theorem check23254 : compactSlabCheck 23254 23602 160 614 200 260 = true := by
  prawitz_kernel_rfl

private theorem check23602 : compactSlabCheck 23602 23956 160 613 160 207 = true := by
  prawitz_kernel_rfl

private theorem check23956 : compactSlabCheck 23956 24315 128 491 200 256 = true := by
  prawitz_kernel_rfl

private theorem check24315 : compactSlabCheck 24315 24679 128 490 160 203 = true := by
  prawitz_kernel_rfl

private theorem check24679 : compactSlabCheck 24679 25049 128 489 128 162 = true := by
  prawitz_kernel_rfl

private theorem check25049 : compactSlabCheck 25049 25424 128 489 100 125 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows25 : CompactCapOn 22072 25424 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check22072) (CompactCapOn.join (compactSlabCheck_sound check22403) (compactSlabCheck_sound check22571))) (CompactCapOn.join (compactSlabCheck_sound check22740) (CompactCapOn.join (compactSlabCheck_sound check22910) (compactSlabCheck_sound check23081)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check23254) (CompactCapOn.join (compactSlabCheck_sound check23602) (compactSlabCheck_sound check23956))) (CompactCapOn.join (compactSlabCheck_sound check24315) (CompactCapOn.join (compactSlabCheck_sound check24679) (compactSlabCheck_sound check25049)))))

end BerryEsseen
