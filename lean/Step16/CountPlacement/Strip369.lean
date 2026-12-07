module

public import Step16.Cover.Strip369

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip369Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(123/280), (37/84)⟩, ⟨(-1/2), 0⟩, strip369From0.certified 0 (by decide +kernel)⟩

def strip369Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(123/280), (37/84)⟩, ⟨0, (1/2)⟩, strip369From0.certified 1 (by decide +kernel)⟩

def strip369Box0 : CountCover :=
  ⟨⟨⟨(123/280), (37/84)⟩, ⟨(-582/625), (74881/100000)⟩, (4233/100000), (19399/20000), (1253/4000), (1919/5000), (157/4000), (4233/100000), (858006435331/840000000000), ⟨(4963000861/10000000000), (4991017343/10000000000)⟩, ⟨(-1452386046813/3125000000000), (373732369661183/1000000000000000)⟩⟩,
   [⟨⟨(123/280), (37/84)⟩, [strip369Cell0, strip369Cell1]⟩]⟩

theorem strip369Box0_checked : strip369Box0.check 16 = true := by decide +kernel

def strip369Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip369Box0, strip369Box0_checked⟩]

end Sharp.Step16.CountPlacement
