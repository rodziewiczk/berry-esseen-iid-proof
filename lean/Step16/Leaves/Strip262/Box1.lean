module

public import Step16.CountPlacement.Strip262

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip262

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input3 : CountLeafInput :=
  ⟨(27/32),
   [(5/4)],
   [⟨5, (131/420), (263/840), (-1/2), (-2424649679/5000000000), (2318763733/1250000000), (-5350000000/19477615353), 2⟩],
   [⟨5, (131/420), (263/840), (-1/4), (-471707923/2000000000), (2318763733/1250000000), (-2725000000/19477615353), 2⟩],
   (-31408222153511767409800509172908197117133/72580304258673525778615000000000000000000)⟩

theorem checked3 : input3.check 16 strip262Cell3 strip262Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (131/420), (263/840), (-1/4), (-471707923/2000000000), (2318763733/1250000000), (-2725000000/19477615353), 2⟩],
   [⟨5, (131/420), (263/840), 0, (17955393/1000000000), (2318763733/1250000000), (-100000000/19477615353), 2⟩],
   (119685000000/6263922645269)⟩

theorem checked4 : input4.check 16 strip262Cell4 strip262Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (131/420), (263/840), 0, (17955393/1000000000), (2318763733/1250000000), (-100000000/19477615353), 2⟩],
   [⟨5, (131/420), (263/840), (1/8), (181515583/1250000000), (2318763733/1250000000), (12125000000000000000000/194776153572048694038393), 2⟩],
   (1690550625000/6263922645269)⟩

theorem checked5 : input5.check 16 strip262Cell5 strip262Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(27/32),
   [],
   [⟨5, (131/420), (263/840), (1/8), (181515583/1250000000), (2318763733/1250000000), (12125000000000000000000/194776153572048694038393), 2⟩],
   [⟨5, (131/420), (263/840), (3/16), (130423223/625000000), (2318763733/1250000000), (1437500000000000000000/14982781044003745695261), 2⟩],
   (43698947241769848189/125278452905380000000)⟩

theorem checked6 : input6.check 16 strip262Cell6 strip262Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip262Box1.domain 16)
  | 3 => some ⟨strip262Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip262Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip262Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip262Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip262Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip262
