module

public import Seventeen.Cover.Strip375

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip375Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(25/56), (47/105)⟩, ⟨0, (1/2)⟩, strip375From0.certified 0 (by decide +kernel)⟩

def strip375Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(25/56), (47/105)⟩, ⟨(-1/2), 0⟩, strip375From0.certified 1 (by decide +kernel)⟩

def strip375Box0 : CountCover :=
  ⟨⟨⟨(25/56), (47/105)⟩, ⟨(-4311/5000), (70219/100000)⟩, (3449/100000), (24417/25000), (15287/50000), (35993/100000), (159/5000), (3449/100000), (533698671341/525000000000), ⟨(4971218181/10000000000), (199713819/400000000)⟩, ⟨(-860966273709/2000000000000), (14023704656361/40000000000000)⟩⟩,
   [⟨⟨(25/56), (47/105)⟩, [strip375Cell0, strip375Cell1]⟩]⟩

theorem strip375Box0_checked : strip375Box0.check 17 = true := by decide +kernel

def strip375Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip375Box0, strip375Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
