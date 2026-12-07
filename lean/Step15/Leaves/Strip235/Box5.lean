module

public import Step15.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip235

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input39 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (47/168), (59/210), (-3/4), (-1347394173/2000000000), (17407676781/10000000000), (39062500000000000000/1903964647951121299047), 2⟩],
   [⟨5, (47/168), (59/210), (-1/2), (-757655859/2000000000), (17407676781/10000000000), (312500000000000000000/1903964647951121299047), 2⟩],
   (2136377250000/3190990958221)⟩

theorem checked39 : input39.check 15 strip235Cell39 strip235Box5.domain := by decide +kernel

def input40 : CountLeafInput :=
  ⟨(21/32),
   [(7/4)],
   [⟨5, (47/168), (59/210), (-1/2), (-757655859/2000000000), (17407676781/10000000000), (312500000000000000000/1903964647951121299047), 2⟩],
   [⟨5, (47/168), (59/210), 0, (91949873/500000000), (17407676781/10000000000), (859375000000000000000/1903964647951121299047), 4⟩],
   (2569777706488958629083/1595495479110500000000)⟩

theorem checked40 : input40.check 15 strip235Cell40 strip235Box5.domain := by decide +kernel

def lookup5 : ℕ → Option (CertifiedRectangle strip235Box5.domain 15)
  | 39 => some ⟨strip235Cell39, input39.certify checked39⟩
  | 40 => some ⟨strip235Cell40, input40.certify checked40⟩
  | _ => none

theorem covers5 : strip235Box5.checkLeaves lookup5 := by decide +kernel

end Sharp.Step15.Leaves.Strip235
