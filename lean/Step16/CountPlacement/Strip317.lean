module

public import Step16.Cover.Strip317

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip317Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(317/840), (53/140)⟩, ⟨0, (1/2)⟩, strip317From0.certified 0 (by decide +kernel)⟩

def strip317Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(317/840), (53/140)⟩, ⟨(-1/2), 0⟩, strip317From0.certified 1 (by decide +kernel)⟩

def strip317Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(317/840), (53/140)⟩, ⟨0, (1/2)⟩, strip317From0.certified 2 (by decide +kernel)⟩

def strip317Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(317/840), (53/140)⟩, ⟨0, (1/2)⟩, strip317From0.certified 3 (by decide +kernel)⟩

def strip317Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(317/840), (53/140)⟩, ⟨(-1/2), 0⟩, strip317From0.certified 4 (by decide +kernel)⟩

def strip317Box0 : CountCover :=
  ⟨⟨⟨(317/840), (53/140)⟩, ⟨(-141903/100000), (7523/20000)⟩, (5323/50000), (23203/25000), (36507/100000), (26463/50000), (5323/50000), (973/10000), (1528326365267/1400000000000), ⟨(2423657201/5000000000), (4918423041/10000000000)⟩, ⟨(-697938984787023/1000000000000000), (37001296537443/200000000000000)⟩⟩,
   [⟨⟨(317/840), (53/140)⟩, [strip317Cell0, strip317Cell1, strip317Cell2]⟩]⟩

theorem strip317Box0_checked : strip317Box0.check 16 = true := by decide +kernel

def strip317Box1 : CountCover :=
  ⟨⟨⟨(317/840), (53/140)⟩, ⟨(18807/50000), (9659/10000)⟩, (837/12500), (47709/50000), (16427/50000), (49457/100000), (837/12500), (3097/50000), (1528326365267/1400000000000), ⟨(2423657201/5000000000), (978652343/2000000000)⟩, ⟨(45581720979207/250000000000000), (9452802981037/20000000000000)⟩⟩,
   [⟨⟨(317/840), (53/140)⟩, [strip317Cell3, strip317Cell4]⟩]⟩

theorem strip317Box1_checked : strip317Box1.check 16 = true := by decide +kernel

def strip317Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip317Box0, strip317Box0_checked⟩,
   ⟨strip317Box1, strip317Box1_checked⟩]

end Sharp.Step16.CountPlacement
