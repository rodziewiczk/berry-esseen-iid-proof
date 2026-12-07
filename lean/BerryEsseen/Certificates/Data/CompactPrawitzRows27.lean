module

public import BerryEsseen.Certificates.CompactSlabChecker
public import BerryEsseen.Certificates.PrawitzQuadrature

/-! Compact Prawitz parameter ticks 33226 through 78113, with denominator 60000. -/

@[expose] public section
namespace BerryEsseen

private theorem check33226 : compactSlabCheck 33226 33724 64 241 100 104 = true := by
  prawitz_kernel_rfl

private theorem check33724 : compactSlabCheck 33724 34229 64 241 80 83 = true := by
  prawitz_kernel_rfl

private theorem check34229 : compactSlabCheck 34229 34742 64 241 80 82 = true := by
  prawitz_kernel_rfl

private theorem check34742 : compactSlabCheck 34742 35263 64 241 80 81 = true := by
  prawitz_kernel_rfl

private theorem check35263 : compactSlabCheck 35263 35791 64 240 64 64 = true := by
  prawitz_kernel_rfl

private theorem check35791 : compactSlabCheck 35791 36327 64 240 64 63 = true := by
  prawitz_kernel_rfl

private theorem check36327 : compactSlabCheck 36327 36871 50 188 100 97 = true := by
  prawitz_kernel_rfl

private theorem check36871 : compactSlabCheck 36871 37424 50 188 100 96 = true := by
  prawitz_kernel_rfl

private theorem check37424 : compactSlabCheck 37424 37985 50 188 80 76 = true := by
  prawitz_kernel_rfl

private theorem check37985 : compactSlabCheck 37985 38554 50 187 80 75 = true := by
  prawitz_kernel_rfl

private theorem check38554 : compactSlabCheck 38554 39132 50 187 64 59 = true := by
  prawitz_kernel_rfl

private theorem check39132 : compactSlabCheck 39132 39718 50 187 64 59 = true := by
  prawitz_kernel_rfl

private theorem check39718 : compactSlabCheck 39718 40313 50 187 50 45 = true := by
  prawitz_kernel_rfl

private theorem check40313 : compactSlabCheck 40313 40913 40 150 80 71 = true := by
  prawitz_kernel_rfl

private theorem check40913 : compactSlabCheck 40913 42113 128 476 256 222 = true := by
  prawitz_kernel_rfl

private theorem check42113 : compactSlabCheck 42113 42713 40 150 50 43 = true := by
  prawitz_kernel_rfl

private theorem check42713 : compactSlabCheck 42713 43313 40 150 40 34 = true := by
  prawitz_kernel_rfl

private theorem check43313 : compactSlabCheck 43313 44513 80 297 100 83 = true := by
  prawitz_kernel_rfl

private theorem check44513 : compactSlabCheck 44513 45713 64 238 80 65 = true := by
  prawitz_kernel_rfl

private theorem check45713 : compactSlabCheck 45713 46913 50 186 80 63 = true := by
  prawitz_kernel_rfl

private theorem check46913 : compactSlabCheck 46913 48113 40 149 80 61 = true := by
  prawitz_kernel_rfl

private theorem check48113 : compactSlabCheck 48113 49313 40 149 40 30 = true := by
  prawitz_kernel_rfl

private theorem check49313 : compactSlabCheck 49313 50513 32 120 50 36 = true := by
  prawitz_kernel_rfl

private theorem check50513 : compactSlabCheck 50513 51713 32 119 32 23 = true := by
  prawitz_kernel_rfl

private theorem check51713 : compactSlabCheck 51713 52913 24 90 50 34 = true := by
  prawitz_kernel_rfl

private theorem check52913 : compactSlabCheck 52913 54113 24 90 32 22 = true := by
  prawitz_kernel_rfl

private theorem check54113 : compactSlabCheck 54113 55313 20 75 40 26 = true := by
  prawitz_kernel_rfl

private theorem check55313 : compactSlabCheck 55313 56513 20 75 24 16 = true := by
  prawitz_kernel_rfl

private theorem check56513 : compactSlabCheck 56513 57713 16 61 40 25 = true := by
  prawitz_kernel_rfl

private theorem check57713 : compactSlabCheck 57713 58913 16 60 24 15 = true := by
  prawitz_kernel_rfl

private theorem check58913 : compactSlabCheck 58913 60113 16 60 16 10 = true := by
  prawitz_kernel_rfl

private theorem check60113 : compactSlabCheck 60113 61313 16 60 16 9 = true := by
  prawitz_kernel_rfl

private theorem check61313 : compactSlabCheck 61313 62513 12 46 32 18 = true := by
  prawitz_kernel_rfl

private theorem check62513 : compactSlabCheck 62513 63713 12 46 16 9 = true := by
  prawitz_kernel_rfl

private theorem check63713 : compactSlabCheck 63713 64913 12 46 12 7 = true := by
  prawitz_kernel_rfl

private theorem check64913 : compactSlabCheck 64913 66113 10 38 24 12 = true := by
  prawitz_kernel_rfl

private theorem check66113 : compactSlabCheck 66113 67313 10 38 16 8 = true := by
  prawitz_kernel_rfl

private theorem check67313 : compactSlabCheck 67313 68513 10 38 12 6 = true := by
  prawitz_kernel_rfl

private theorem check68513 : compactSlabCheck 68513 69713 10 38 8 4 = true := by
  prawitz_kernel_rfl

private theorem check69713 : compactSlabCheck 69713 70913 8 31 20 9 = true := by
  prawitz_kernel_rfl

private theorem check70913 : compactSlabCheck 70913 72113 8 31 12 5 = true := by
  prawitz_kernel_rfl

private theorem check72113 : compactSlabCheck 72113 73313 8 31 10 5 = true := by
  prawitz_kernel_rfl

private theorem check73313 : compactSlabCheck 73313 74513 8 31 6 3 = true := by
  prawitz_kernel_rfl

private theorem check74513 : compactSlabCheck 74513 75713 8 31 6 3 = true := by
  prawitz_kernel_rfl

private theorem check75713 : compactSlabCheck 75713 76913 8 31 5 2 = true := by
  prawitz_kernel_rfl

private theorem check76913 : compactSlabCheck 76913 78113 6 24 16 6 = true := by
  prawitz_kernel_rfl

theorem compactPrawitzRows27 : CompactCapOn 33226 78113 :=
  (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check33226) (compactSlabCheck_sound check33724)) (CompactCapOn.join (compactSlabCheck_sound check34229) (CompactCapOn.join (compactSlabCheck_sound check34742) (compactSlabCheck_sound check35263)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check35791) (CompactCapOn.join (compactSlabCheck_sound check36327) (compactSlabCheck_sound check36871))) (CompactCapOn.join (compactSlabCheck_sound check37424) (CompactCapOn.join (compactSlabCheck_sound check37985) (compactSlabCheck_sound check38554))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check39132) (CompactCapOn.join (compactSlabCheck_sound check39718) (compactSlabCheck_sound check40313))) (CompactCapOn.join (compactSlabCheck_sound check40913) (CompactCapOn.join (compactSlabCheck_sound check42113) (compactSlabCheck_sound check42713)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check43313) (CompactCapOn.join (compactSlabCheck_sound check44513) (compactSlabCheck_sound check45713))) (CompactCapOn.join (compactSlabCheck_sound check46913) (CompactCapOn.join (compactSlabCheck_sound check48113) (compactSlabCheck_sound check49313)))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check50513) (compactSlabCheck_sound check51713)) (CompactCapOn.join (compactSlabCheck_sound check52913) (CompactCapOn.join (compactSlabCheck_sound check54113) (compactSlabCheck_sound check55313)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check56513) (CompactCapOn.join (compactSlabCheck_sound check57713) (compactSlabCheck_sound check58913))) (CompactCapOn.join (compactSlabCheck_sound check60113) (CompactCapOn.join (compactSlabCheck_sound check61313) (compactSlabCheck_sound check62513))))) (CompactCapOn.join (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check63713) (CompactCapOn.join (compactSlabCheck_sound check64913) (compactSlabCheck_sound check66113))) (CompactCapOn.join (compactSlabCheck_sound check67313) (CompactCapOn.join (compactSlabCheck_sound check68513) (compactSlabCheck_sound check69713)))) (CompactCapOn.join (CompactCapOn.join (compactSlabCheck_sound check70913) (CompactCapOn.join (compactSlabCheck_sound check72113) (compactSlabCheck_sound check73313))) (CompactCapOn.join (compactSlabCheck_sound check74513) (CompactCapOn.join (compactSlabCheck_sound check75713) (compactSlabCheck_sound check76913)))))))

end BerryEsseen
