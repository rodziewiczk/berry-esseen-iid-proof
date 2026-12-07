module

public import BerryEsseen.Certificates.CompactSlabChecker
public import BerryEsseen.Certificates.PrawitzQuadrature

/-! Compact Prawitz parameter ticks 78113 through 80000, with denominator 60000. -/

@[expose] public section
namespace BerryEsseen

private theorem check78113 : compactSlabCheck 78113 79313 6 24 10 4 = true := by
  prawitz_kernel_rfl

private theorem check79313 : compactSlabCheck 79313 80000 6 24 6 2 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows28 : CompactCapOn 78113 80000 :=
  (CompactCapOn.join (compactSlabCheck_sound check78113) (compactSlabCheck_sound check79313))

end BerryEsseen
