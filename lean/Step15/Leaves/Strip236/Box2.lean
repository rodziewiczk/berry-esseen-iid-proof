module

public import Step15.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip236

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input7 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (59/210), (79/280), (-1/2), (-184697933/400000000), (17430071657/10000000000), (-51250000000000000000000/122010501570497095918901), 3⟩],
   [⟨4, (59/210), (79/280), 0, (62036581/2500000000), (17430071657/10000000000), (-16250000000000000000000/122010501570497095918901), 2⟩],
   (-814405301489181317031822697402943853/1919511911318085885218750000000000000)⟩

theorem checked7 : input7.check 15 strip236Cell7 strip236Box2.domain := by decide +kernel

def input8 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (59/210), (79/280), 0, (62036581/2500000000), (17430071657/10000000000), (-16250000000000000000000/122010501570497095918901), 2⟩],
   [⟨4, (59/210), (79/280), (1/4), (693432793/2500000000), (17430071657/10000000000), (781250000000000000/76256563498524676449), 2⟩],
   (448818750000/5720396122379)⟩

theorem checked8 : input8.check 15 strip236Cell8 strip236Box2.domain := by decide +kernel

def input9 : CountLeafInput :=
  ⟨(7/8),
   [0],
   [⟨4, (59/210), (79/280), (1/4), (693432793/2500000000), (17430071657/10000000000), (781250000000000000/76256563498524676449), 2⟩],
   [⟨4, (59/210), (79/280), (1/2), (5295613887/10000000000), (17430071657/10000000000), (3906250000000000000/25418854499508225483), 2⟩],
   (22339361907267700743/57203961223790000000)⟩

theorem checked9 : input9.check 15 strip236Cell9 strip236Box2.domain := by decide +kernel

def lookup2 : ℕ → Option (CertifiedRectangle strip236Box2.domain 15)
  | 7 => some ⟨strip236Cell7, input7.certify checked7⟩
  | 8 => some ⟨strip236Cell8, input8.certify checked8⟩
  | 9 => some ⟨strip236Cell9, input9.certify checked9⟩
  | _ => none

theorem covers2 : strip236Box2.checkLeaves lookup2 := by decide +kernel

end Sharp.Step15.Leaves.Strip236
