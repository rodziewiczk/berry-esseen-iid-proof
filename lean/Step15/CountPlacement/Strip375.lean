module

public import Step15.Cover.Strip375

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip375Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(25/56), (47/105)⟩, ⟨0, (1/2)⟩, strip375From0.certified 0 (by decide +kernel)⟩

def strip375Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(25/56), (47/105)⟩, ⟨(-1/2), 0⟩, strip375From0.certified 1 (by decide +kernel)⟩

def strip375Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(25/56), (47/105)⟩, ⟨(-1/2), 0⟩, strip375From0.certified 2 (by decide +kernel)⟩

def strip375Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(25/56), (47/105)⟩, ⟨0, (1/2)⟩, strip375From0.certified 3 (by decide +kernel)⟩

def strip375Box0 : CountCover :=
  ⟨⟨⟨(25/56), (47/105)⟩, ⟨(-89629/100000), (21347/50000)⟩, (191/5000), (607/625), (1577/5000), (18681/50000), (3499/100000), (191/5000), (533698671341/525000000000), ⟨(4971218181/10000000000), (4998028637/10000000000)⟩, ⟨(-447968308705673/1000000000000000), (106692917314039/500000000000000)⟩⟩,
   [⟨⟨(25/56), (47/105)⟩, [strip375Cell0, strip375Cell1]⟩]⟩

theorem strip375Box0_checked : strip375Box0.check 15 = true := by decide +kernel

def strip375Box1 : CountCover :=
  ⟨⟨⟨(25/56), (47/105)⟩, ⟨(42693/100000), (68103/100000)⟩, (1821/100000), (24649/25000), (29969/100000), (2193/6250), (843/50000), (1821/100000), (533698671341/525000000000), ⟨(4971218181/10000000000), (996935777/2000000000)⟩, ⟨(212236217801433/1000000000000000), (67894317221031/200000000000000)⟩⟩,
   [⟨⟨(25/56), (47/105)⟩, [strip375Cell2, strip375Cell3]⟩]⟩

theorem strip375Box1_checked : strip375Box1.check 15 = true := by decide +kernel

def strip375Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip375Box0, strip375Box0_checked⟩,
   ⟨strip375Box1, strip375Box1_checked⟩]

end Sharp.Step15.CountPlacement
