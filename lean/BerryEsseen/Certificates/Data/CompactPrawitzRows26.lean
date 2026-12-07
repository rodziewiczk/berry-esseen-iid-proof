module

public import BerryEsseen.Certificates.CompactSlabChecker
public import BerryEsseen.Certificates.PrawitzQuadrature

/-! Compact Prawitz parameter ticks 25424 through 33226, with denominator 60000. -/

@[expose] public section
namespace BerryEsseen

private theorem check25424 : compactSlabCheck 25424 25805 100 382 160 198 = true := by
  prawitz_kernel_rfl

private theorem check25805 : compactSlabCheck 25805 26192 100 382 128 157 = true := by
  prawitz_kernel_rfl

private theorem check26192 : compactSlabCheck 26192 26584 100 381 128 156 = true := by
  prawitz_kernel_rfl

private theorem check26584 : compactSlabCheck 26584 26982 100 381 100 121 = true := by
  prawitz_kernel_rfl

private theorem check26982 : compactSlabCheck 26982 27386 100 380 100 120 = true := by
  prawitz_kernel_rfl

private theorem check27386 : compactSlabCheck 27386 27796 100 380 80 95 = true := by
  prawitz_kernel_rfl

private theorem check27796 : compactSlabCheck 27796 28212 80 304 128 150 = true := by
  prawitz_kernel_rfl

private theorem check28212 : compactSlabCheck 28212 28635 80 304 128 149 = true := by
  prawitz_kernel_rfl

private theorem check28635 : compactSlabCheck 28635 29064 80 304 128 147 = true := by
  prawitz_kernel_rfl

private theorem check29064 : compactSlabCheck 29064 29499 80 303 100 114 = true := by
  prawitz_kernel_rfl

private theorem check29499 : compactSlabCheck 29499 29941 80 303 100 113 = true := by
  prawitz_kernel_rfl

private theorem check29941 : compactSlabCheck 29941 30390 80 303 100 112 = true := by
  prawitz_kernel_rfl

private theorem check30390 : compactSlabCheck 30390 30845 80 302 80 89 = true := by
  prawitz_kernel_rfl

private theorem check30845 : compactSlabCheck 30845 31307 80 302 80 88 = true := by
  prawitz_kernel_rfl

private theorem check31307 : compactSlabCheck 31307 31776 64 242 128 139 = true := by
  prawitz_kernel_rfl

private theorem check31776 : compactSlabCheck 31776 32252 80 302 64 69 = true := by
  prawitz_kernel_rfl

private theorem check32252 : compactSlabCheck 32252 32735 80 301 64 68 = true := by
  prawitz_kernel_rfl

private theorem check32735 : compactSlabCheck 32735 33226 64 241 100 105 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows26 : CompactCapOn 25424 33226 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check25424) (compactSlabCheck_sound check25805)) (CompactCapOn.join (compactSlabCheck_sound check26192) (compactSlabCheck_sound check26584))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check26982) (compactSlabCheck_sound check27386)) (CompactCapOn.join (compactSlabCheck_sound check27796) (CompactCapOn.join (compactSlabCheck_sound check28212) (compactSlabCheck_sound check28635))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check29064) (compactSlabCheck_sound check29499)) (CompactCapOn.join (compactSlabCheck_sound check29941) (compactSlabCheck_sound check30390))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check30845) (compactSlabCheck_sound check31307)) (CompactCapOn.join (compactSlabCheck_sound check31776) (CompactCapOn.join (compactSlabCheck_sound check32252) (compactSlabCheck_sound check32735))))))

end BerryEsseen
