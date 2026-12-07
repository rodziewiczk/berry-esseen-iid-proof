module

public import Step15.CountPlacement.Strip235

public import Sharp.CountCoverBound

public import Sharp.CountLeafInput

@[expose] public section

namespace Sharp.Step15.Leaves.Strip235

open Sharp.Step15.CountPlacement

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def input41 : CountLeafInput :=
  ⟨(21/32),
   [(5/4)],
   [⟨5, (47/168), (59/210), (-3/4), (-1347394173/2000000000), (17407676781/10000000000), (39062500000000000000/1903964647951121299047), 2⟩],
   [⟨5, (47/168), (59/210), (-1/2), (-757655859/2000000000), (17407676781/10000000000), (312500000000000000000/1903964647951121299047), 2⟩],
   (2136377250000/3190990958221)⟩

theorem checked41 : input41.check 15 strip235Cell41 strip235Box6.domain := by decide +kernel

def input42 : CountLeafInput :=
  ⟨(21/32),
   [(7/4)],
   [⟨5, (47/168), (59/210), (-1/2), (-757655859/2000000000), (17407676781/10000000000), (312500000000000000000/1903964647951121299047), 2⟩],
   [⟨5, (47/168), (59/210), 0, (91949873/500000000), (17407676781/10000000000), (859375000000000000000/1903964647951121299047), 4⟩],
   (642355758105772309893/398873869777625000000)⟩

theorem checked42 : input42.check 15 strip235Cell42 strip235Box6.domain := by decide +kernel

def lookup6 : ℕ → Option (CertifiedRectangle strip235Box6.domain 15)
  | 41 => some ⟨strip235Cell41, input41.certify checked41⟩
  | 42 => some ⟨strip235Cell42, input42.certify checked42⟩
  | _ => none

theorem covers6 : strip235Box6.checkLeaves lookup6 := by decide +kernel

end Sharp.Step15.Leaves.Strip235
