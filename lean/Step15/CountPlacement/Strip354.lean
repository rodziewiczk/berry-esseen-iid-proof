module

public import Step15.Cover.Strip354

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip354Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(59/140), (71/168)⟩, ⟨(-1/2), 0⟩, strip354From0.certified 0 (by decide +kernel)⟩

def strip354Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(59/140), (71/168)⟩, ⟨0, (1/2)⟩, strip354From0.certified 1 (by decide +kernel)⟩

def strip354Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(59/140), (71/168)⟩, ⟨(-1/2), 0⟩, strip354From0.certified 2 (by decide +kernel)⟩

def strip354Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(59/140), (71/168)⟩, ⟨(-1/2), 0⟩, strip354From0.certified 3 (by decide +kernel)⟩

def strip354Box0 : CountCover :=
  ⟨⟨⟨(59/140), (71/168)⟩, ⟨(-109631/100000), (10427/25000)⟩, (6157/100000), (11923/12500), (8283/25000), (7/16), (5891/100000), (6157/100000), (174121662691/168000000000), ⟨(4937879409/10000000000), (4981132953/10000000000)⟩, ⟨(-546086586770343/1000000000000000), (51938273300931/250000000000000)⟩⟩,
   [⟨⟨(59/140), (71/168)⟩, [strip354Cell0, strip354Cell1, strip354Cell2]⟩]⟩

theorem strip354Box0_checked : strip354Box0.check 15 = true := by decide +kernel

def strip354Box1 : CountCover :=
  ⟨⟨⟨(59/140), (71/168)⟩, ⟨(41707/100000), (78463/100000)⟩, (1743/50000), (97331/100000), (1919/6250), (2547/6250), (1671/50000), (1743/50000), (174121662691/168000000000), ⟨(4937879409/10000000000), (992645331/2000000000)⟩, ⟨(205944136511163/1000000000000000), (77885930606253/200000000000000)⟩⟩,
   [⟨⟨(59/140), (71/168)⟩, [strip354Cell3]⟩]⟩

theorem strip354Box1_checked : strip354Box1.check 15 = true := by decide +kernel

def strip354Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip354Box0, strip354Box0_checked⟩,
   ⟨strip354Box1, strip354Box1_checked⟩]

end Sharp.Step15.CountPlacement
