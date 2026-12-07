module

public import Step16.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip235

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input33 : CountLeafInput :=
  ⟨(23/32),
   [(3/2)],
   [⟨5, (47/168), (59/210), (-1/2), (-4332181597/10000000000), (17978571271/10000000000), (500000000000000000000/188774998356047193749589), 2⟩],
   [⟨5, (47/168), (59/210), (-1/4), (-801120329/5000000000), (17978571271/10000000000), (26750000000000000000000/188774998356047193749589), 2⟩],
   (1926928500000/3190990958221)⟩

theorem checked33 : input33.check 16 strip235Cell33 strip235Box4.domain := by decide +kernel

def input34 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (47/168), (59/210), (-1/4), (-801120329/5000000000), (17978571271/10000000000), (26750000000000000000000/188774998356047193749589), 2⟩],
   [⟨5, (47/168), (59/210), 0, (267815991/2500000000), (17978571271/10000000000), (53000000000000000000000/188774998356047193749589), 3⟩],
   (335118000000/290090087111)⟩

theorem checked34 : input34.check 16 strip235Cell34 strip235Box4.domain := by decide +kernel

def input35 : CountLeafInput :=
  ⟨(23/32),
   [],
   [⟨5, (47/168), (59/210), 0, (267815991/2500000000), (17978571271/10000000000), (53000000000000000000000/188774998356047193749589), 3⟩],
   [⟨5, (47/168), (59/210), (1/2), (3029607799/5000000000), (17978571271/10000000000), (105500000000000000000000/188774998356047193749589), 4⟩],
   (304837591556133785709/199436934888812500000)⟩

theorem checked35 : input35.check 16 strip235Cell35 strip235Box4.domain := by decide +kernel

def lookup4 : ℕ → Option (CertifiedRectangle strip235Box4.domain 16)
  | 33 => some ⟨strip235Cell33, input33.certify checked33⟩
  | 34 => some ⟨strip235Cell34, input34.certify checked34⟩
  | 35 => some ⟨strip235Cell35, input35.certify checked35⟩
  | _ => none

theorem covers4 : strip235Box4.checkLeaves lookup4 := by decide +kernel

end Sharp.Step16.Leaves.Strip235
