module

public import Eighteen.Cover.Strip288

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip288Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(12/35), (289/840)⟩, ⟨(1/4), (1/2)⟩, strip288From0.certified 0 (by decide +kernel)⟩

def strip288Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 1 (by decide +kernel)⟩

def strip288Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(12/35), (289/840)⟩, ⟨0, (1/4)⟩, strip288From0.certified 2 (by decide +kernel)⟩

def strip288Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(12/35), (289/840)⟩, ⟨(1/4), (1/2)⟩, strip288From0.certified 3 (by decide +kernel)⟩

def strip288Cell4 : CountRectangle :=
  ⟨4, 7, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 4 (by decide +kernel)⟩

def strip288Box0 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(-15497/10000), (115779/100000)⟩, (3173/25000), (46411/50000), (37227/100000), (57977/100000), (3173/25000), (10309/100000), (388045921607/336000000000), ⟨(4746642207/10000000000), (1206052357/2500000000)⟩, ⟨(-18690193376429/25000000000000), (139635535841103/250000000000000)⟩⟩,
   [⟨⟨(12/35), (289/840)⟩, [strip288Cell0, strip288Cell1, strip288Cell2, strip288Cell3, strip288Cell4]⟩]⟩

theorem strip288Box0_checked : strip288Box0.check 18 = true := by decide +kernel

def strip288Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip288Box0, strip288Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
