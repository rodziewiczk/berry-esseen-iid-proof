module

public import BerryEsseen.Certificates.CompactGridPieces
public import BerryEsseen.Certificates.PrawitzQuadrature

@[expose] public section
namespace BerryEsseen

private theorem check10324 : compactSlabCheck 10324 10478 64 267 64 116 = true := by
  prawitz_kernel_rfl

private theorem check10478 : compactSlabCheck 10478 10635 64 266 64 116 = true := by
  prawitz_kernel_rfl

private theorem check10635 : compactSlabCheck 10635 10794 64 266 80 144 = true := by
  prawitz_kernel_rfl

private theorem check10794 : compactSlabCheck 10794 10955 64 266 80 143 = true := by
  prawitz_kernel_rfl

private theorem check10955 : compactSlabCheck 10955 11119 64 265 100 178 = true := by
  prawitz_kernel_rfl

private theorem check11119 : compactSlabCheck 11119 11285 64 265 100 177 = true := by
  prawitz_kernel_rfl

private theorem check11285 : compactSlabCheck 11285 11454 80 330 80 141 = true := by
  prawitz_kernel_rfl

private theorem check11454 : compactSlabCheck 11454 11625 80 329 80 141 = true := by
  prawitz_kernel_rfl

private theorem check11625 : compactSlabCheck 11625 11799 80 329 100 175 = true := by
  prawitz_kernel_rfl

private theorem check11799 : compactSlabCheck 11799 11975 80 328 100 174 = true := by
  prawitz_kernel_rfl

private theorem check11975 : compactSlabCheck 11975 12154 100 409 80 139 = true := by
  prawitz_kernel_rfl

private theorem check12154 : compactSlabCheck 12154 12336 80 327 128 220 = true := by
  prawitz_kernel_rfl

private theorem check12336 : compactSlabCheck 12336 12521 100 407 100 171 = true := by
  prawitz_kernel_rfl

private theorem check12521 : compactSlabCheck 12521 12708 100 407 128 218 = true := by
  prawitz_kernel_rfl

private theorem check12708 : compactSlabCheck 12708 12898 100 406 160 271 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows04 : CompactCapOn 10324 12898 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check10324) (CompactCapOn.join (compactSlabCheck_sound check10478) (compactSlabCheck_sound check10635))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check10794) (compactSlabCheck_sound check10955)) (CompactCapOn.join (compactSlabCheck_sound check11119) (compactSlabCheck_sound check11285)))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check11454) (compactSlabCheck_sound check11625)) (CompactCapOn.join (compactSlabCheck_sound check11799) (compactSlabCheck_sound check11975))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check12154) (compactSlabCheck_sound check12336)) (CompactCapOn.join (compactSlabCheck_sound check12521) (compactSlabCheck_sound check12708)))))

end BerryEsseen
