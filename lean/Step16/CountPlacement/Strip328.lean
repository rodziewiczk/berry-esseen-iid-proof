module

public import Step16.Cover.Strip328

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip328Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(41/105), (47/120)⟩, ⟨(-1/2), 0⟩, strip328From0.certified 0 (by decide +kernel)⟩

def strip328Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(41/105), (47/120)⟩, ⟨0, (1/2)⟩, strip328From0.certified 1 (by decide +kernel)⟩

def strip328Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(41/105), (47/120)⟩, ⟨(-1/2), 0⟩, strip328From0.certified 2 (by decide +kernel)⟩

def strip328Box0 : CountCover :=
  ⟨⟨⟨(41/105), (47/120)⟩, ⟨(-8219/6250), (5003/5000)⟩, (449/5000), (11723/12500), (35041/100000), (49991/100000), (449/5000), (8587/100000), (160862860469/150000000000), ⟨(4878570847/10000000000), (4938384239/10000000000)⟩, ⟨(-40588580060341/62500000000000), (24706736347717/50000000000000)⟩⟩,
   [⟨⟨(41/105), (47/120)⟩, [strip328Cell0, strip328Cell1, strip328Cell2]⟩]⟩

theorem strip328Box0_checked : strip328Box0.check 16 = true := by decide +kernel

def strip328Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip328Box0, strip328Box0_checked⟩]

end Sharp.Step16.CountPlacement
