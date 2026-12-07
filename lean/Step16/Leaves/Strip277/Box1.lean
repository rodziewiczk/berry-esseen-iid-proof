module

public import Step16.CountPlacement.Strip277

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step16.Leaves.Strip277

open Sharp.Step16.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input1 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (277/840), (139/420), (-1/2), (-2435545083/5000000000), (9411119009/5000000000), (-2609375000/6176046849), 3⟩],
   [⟨5, (277/840), (37/112), 0, 0, (2351708427/1250000000), (-5000000000/32923917971), 2⟩, ⟨5, (37/112), (139/420), 0, 0, (9411119009/5000000000), (-968750000/6176046849), 2⟩],
   (-4129248467102600874941683632535637170253/8478784985521518647916875000000000000000)⟩

theorem checked1 : input1.check 16 strip277Cell1 strip277Box1.domain := by decide +kernel

def input2 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (277/840), (37/112), 0, 0, (2351708427/1250000000), (-5000000000/32923917971), 2⟩, ⟨5, (37/112), (139/420), 0, 0, (9411119009/5000000000), (-968750000/6176046849), 2⟩],
   [⟨5, (277/840), (139/420), (1/8), (624097683/5000000000), (9411119009/5000000000), (-558593750/6176046849), 2⟩],
   (-3641837647476000000000/13566055976834429836667)⟩

theorem checked2 : input2.check 16 strip277Cell2 strip277Box1.domain := by decide +kernel

def input3 : CountLeafInput :=
  ⟨(29/32),
   [],
   [⟨5, (277/840), (37/112), (1/8), (84411987/625000000), (2351708427/1250000000), (-2812500000/32923917971), 2⟩],
   [⟨5, (277/840), (37/112), (3/16), (991839277/5000000000), (2351708427/1250000000), (-1718750000/32923917971), 2⟩],
   (-1077556035304656250000/6774146600297445459117)⟩

theorem checked3 : input3.check 16 strip277Cell3 strip277Box1.domain := by decide +kernel

def input4 : CountLeafInput :=
  ⟨(59/64),
   [],
   [⟨5, (37/112), (139/420), (1/8), (269382249/2000000000), (9411119009/5000000000), (-558593750/6176046849), 2⟩],
   [⟨5, (37/112), (139/420), (3/16), (1979961451/10000000000), (9411119009/5000000000), (-353515625/6176046849), 2⟩],
   (-5093671598246000000/28967410534628602161)⟩

theorem checked4 : input4.check 16 strip277Cell4 strip277Box1.domain := by decide +kernel

def input5 : CountLeafInput :=
  ⟨(23/32),
   [1],
   [⟨6, (277/840), (139/420), (-13/16), (-1978730649/2500000000), (9411119009/5000000000), (-353515625/6176046849), 2⟩],
   [⟨6, (277/840), (139/420), (-3/4), (-3606149881/5000000000), (9411119009/5000000000), (-148437500/6176046849), 2⟩],
   (-637693313868187500000/13566055976834429836667)⟩

theorem checked5 : input5.check 16 strip277Cell5 strip277Box1.domain := by decide +kernel

def input6 : CountLeafInput :=
  ⟨(59/64),
   [0],
   [⟨5, (277/840), (139/420), (1/4), (100581677/400000000), (9411119009/5000000000), (-148437500/6176046849), 2⟩],
   [⟨5, (277/840), (139/420), (1/2), (315482259/625000000), (9411119009/5000000000), (8600000000000000000000/79053399684019763349921), 2⟩],
   (154526223638293380783/458229428513243750000)⟩

theorem checked6 : input6.check 16 strip277Cell6 strip277Box1.domain := by decide +kernel

def lookup1 : ℕ → Option (CertifiedRectangle strip277Box1.domain 16)
  | 1 => some ⟨strip277Cell1, input1.certify checked1⟩
  | 2 => some ⟨strip277Cell2, input2.certify checked2⟩
  | 3 => some ⟨strip277Cell3, input3.certify checked3⟩
  | 4 => some ⟨strip277Cell4, input4.certify checked4⟩
  | 5 => some ⟨strip277Cell5, input5.certify checked5⟩
  | 6 => some ⟨strip277Cell6, input6.certify checked6⟩
  | _ => none

theorem covers1 : strip277Box1.checkLeaves lookup1 := by decide +kernel

end Sharp.Step16.Leaves.Strip277
