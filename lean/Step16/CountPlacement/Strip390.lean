module

public import Step16.Cover.Strip390

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip390Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(13/28), (391/840)⟩, ⟨0, (1/2)⟩, strip390From0.certified 0 (by decide +kernel)⟩

def strip390Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(13/28), (391/840)⟩, ⟨(-1/2), 0⟩, strip390From0.certified 1 (by decide +kernel)⟩

def strip390Box0 : CountCover :=
  ⟨⟨⟨(13/28), (391/840)⟩, ⟨(-74127/100000), (63117/100000)⟩, (517/25000), (98489/100000), (759/2500), (31987/100000), (1887/100000), (517/25000), (1692047824027/1680000000000), ⟨(4987228587/10000000000), (1000201193/2000000000)⟩, ⟨(-74141913833511/200000000000000), (63129698698581/200000000000000)⟩⟩,
   [⟨⟨(13/28), (391/840)⟩, [strip390Cell0, strip390Cell1]⟩]⟩

theorem strip390Box0_checked : strip390Box0.check 16 = true := by decide +kernel

def strip390Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip390Box0, strip390Box0_checked⟩]

end Sharp.Step16.CountPlacement
