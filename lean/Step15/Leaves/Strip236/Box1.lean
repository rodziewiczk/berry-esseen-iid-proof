module

public import Step15.CountPlacement.Strip236

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip236

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input4 : CountLeafInput :=
  ⟨(7/8),
   [1],
   [⟨4, (59/210), (79/280), (-3/4), (-53617431/78125000), (17430071657/10000000000), (-6250000000000000000000/11091863779136099628991), 3⟩],
   [⟨4, (59/210), (79/280), (-1/2), (-184697933/400000000), (17430071657/10000000000), (-51250000000000000000000/122010501570497095918901), 3⟩],
   (-9298152927698897119797230634010407131/7336595664861310336100000000000000000)⟩

theorem checked4 : input4.check 15 strip236Cell4 strip236Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(7/8),
   [(5/4)],
   [⟨4, (59/210), (79/280), (-1/2), (-184697933/400000000), (17430071657/10000000000), (-51250000000000000000000/122010501570497095918901), 3⟩],
   [⟨4, (59/210), (79/280), (-1/4), (-2232662827/10000000000), (17430071657/10000000000), (-33750000000000000000000/122010501570497095918901), 2⟩],
   (-61421288088671875000/73365956648613103361)⟩

theorem checked5 : input5.check 15 strip236Cell5 strip236Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(7/8),
   [],
   [⟨4, (59/210), (79/280), (-1/4), (-2232662827/10000000000), (17430071657/10000000000), (-33750000000000000000000/122010501570497095918901), 2⟩],
   [⟨4, (59/210), (79/280), 0, (62036581/2500000000), (17430071657/10000000000), (-16250000000000000000000/122010501570497095918901), 2⟩],
   (-6395634519754487930114731/9390842451022477230208000)⟩

theorem checked6 : input6.check 15 strip236Cell6 strip236Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip236Box1.domain 15)
  | 4 => some ⟨strip236Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip236Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip236Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip236Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step15.Leaves.Strip236
