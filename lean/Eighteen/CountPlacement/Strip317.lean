module

public import Eighteen.Cover.Strip317

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip317Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(317/840), (53/140)⟩, ⟨0, (1/2)⟩, strip317From0.certified 0 (by decide +kernel)⟩

def strip317Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(317/840), (53/140)⟩, ⟨(-1/2), 0⟩, strip317From0.certified 1 (by decide +kernel)⟩

def strip317Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(317/840), (53/140)⟩, ⟨0, (1/2)⟩, strip317From0.certified 2 (by decide +kernel)⟩

def strip317Box0 : CountCover :=
  ⟨⟨⟨(317/840), (53/140)⟩, ⟨(-5251/4000), (98799/100000)⟩, (4477/50000), (18907/20000), (33607/100000), (24981/50000), (4477/50000), (2063/25000), (1528326365267/1400000000000), ⟨(2423657201/5000000000), (196052869/400000000)⟩, ⟨(-1029473615119/1600000000000), (19369827404331/40000000000000)⟩⟩,
   [⟨⟨(317/840), (53/140)⟩, [strip317Cell0, strip317Cell1, strip317Cell2]⟩]⟩

theorem strip317Box0_checked : strip317Box0.check 18 = true := by decide +kernel

def strip317Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip317Box0, strip317Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
