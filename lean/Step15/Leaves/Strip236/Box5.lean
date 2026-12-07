module

public import Step15.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip236

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input27 : CountLeafInput :=
  ⟨(21/32),
   [1],
   [⟨5, (59/210), (79/280), (-5/8), (-2651021257/5000000000), (17430071657/10000000000), (6250000000000000000/76256563498524676449), 2⟩],
   [⟨5, (59/210), (79/280), (-1/2), (-959865761/2500000000), (17430071657/10000000000), (3906250000000000000/25418854499508225483), 2⟩],
   (3590550000000/5720396122379)⟩

theorem checked27 : input27.check 15 strip236Cell27 strip236Box5.domain := by decide +kernel

def input28 : CountLeafInput :=
  ⟨(21/32),
   [(7/4)],
   [⟨5, (59/210), (79/280), (-1/2), (-959865761/2500000000), (17430071657/10000000000), (3906250000000000000/25418854499508225483), 2⟩],
   [⟨5, (59/210), (79/280), 0, (1772740463/10000000000), (17430071657/10000000000), (781250000000000000/1773408453454062243), 3⟩],
   (367611315596346396771/228815844895160000000)⟩

theorem checked28 : input28.check 15 strip236Cell28 strip236Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip236Box5.domain 15)
  | 27 => some ⟨strip236Cell27, input27.certify checked27⟩
  | 28 => some ⟨strip236Cell28, input28.certify checked28⟩
  | _ => none

theorem covers5 : strip236Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip236
