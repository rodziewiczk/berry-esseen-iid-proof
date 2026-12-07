module

public import Step15.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip236

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input29 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (59/210), (79/280), (-3/4), (-1693310079/2500000000), (17430071657/10000000000), (781250000000000000/76256563498524676449), 2⟩],
   [⟨5, (59/210), (79/280), (-1/2), (-959865761/2500000000), (17430071657/10000000000), (3906250000000000000/25418854499508225483), 2⟩],
   (3590550000000/5720396122379)⟩

theorem checked29 : input29.check 15 strip236Cell29 strip236Box6.domain := by decide +kernel

def input30 : CountLeafInput :=
  ⟨(21/32),
   [(7/4)],
   [⟨5, (59/210), (79/280), (-1/2), (-959865761/2500000000), (17430071657/10000000000), (3906250000000000000/25418854499508225483), 2⟩],
   [⟨5, (59/210), (79/280), 0, (1772740463/10000000000), (17430071657/10000000000), (781250000000000000/1773408453454062243), 3⟩],
   (183656340998866475019/114407922447580000000)⟩

theorem checked30 : input30.check 15 strip236Cell30 strip236Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip236Box6.domain 15)
  | 29 => some ⟨strip236Cell29, input29.certify checked29⟩
  | 30 => some ⟨strip236Cell30, input30.certify checked30⟩
  | _ => none

theorem covers6 : strip236Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip236
