module

public import Eighteen.CountPlacement.Strip391

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Eighteen.Leaves.Strip391

open Sharp.Eighteen.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input0 : CountLeafInput :=
  ⟨(63/64),
   [],
   [⟨8, (391/840), (313/672), 0, 0, (1322715339/625000000), (-6718750000000000000000/37036029490557608257173), 2⟩, ⟨8, (313/672), (261/560), 0, 0, (10582154007/5000000000), (-13625000000000000000000/74075078039985529707627), 2⟩, ⟨8, (261/560), (1567/3360), 0, 0, (4233032607/2000000000), (-863281250000000000000/4629879412987962033117), 2⟩, ⟨8, (1567/3360), (7/15), 0, 0, (21166010489/10000000000), (-800000000000000000000/4233202097110288422057), 2⟩],
   [⟨8, (391/840), (7/15), (1/2), (4960597007/10000000000), (21166010489/10000000000), (3125000000000000000/66143782780622098981), 2⟩],
   (57448800000/294352949153)⟩

theorem checked0 : input0.check 18 strip391Cell0 strip391Box0.domain := by decide +kernel

def input1 : CountLeafInput :=
  ⟨(51/64),
   [1],
   [⟨9, (391/840), (7/15), (-1/2), (-2436601981/5000000000), (21166010489/10000000000), (3125000000000000000/66143782780622098981), 2⟩],
   [⟨9, (391/840), (7/15), 0, (346454869/10000000000), (21166010489/10000000000), (18750000000000000000/66143782780622098981), 3⟩],
   (76311366723361187649/156375004237531250000)⟩

theorem checked1 : input1.check 18 strip391Cell1 strip391Box0.domain := by decide +kernel

def lookup0 : ℕ → Option (CertifiedRectangle strip391Box0.domain 18)
  | 0 => some ⟨strip391Cell0, input0.certify checked0⟩
  | 1 => some ⟨strip391Cell1, input1.certify checked1⟩
  | _ => none

theorem covers0 : strip391Box0.checkLeaves lookup0 := by decide +kernel

end Sharp.Eighteen.Leaves.Strip391
