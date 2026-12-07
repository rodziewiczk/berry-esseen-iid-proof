module

public import Step16.Cover.Strip375

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip375Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(25/56), (47/105)⟩, ⟨(-1/2), 0⟩, strip375From0.certified 0 (by decide +kernel)⟩

def strip375Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(25/56), (47/105)⟩, ⟨0, (1/2)⟩, strip375From0.certified 1 (by decide +kernel)⟩

def strip375Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(25/56), (47/105)⟩, ⟨(-1/2), 0⟩, strip375From0.certified 2 (by decide +kernel)⟩

def strip375Box0 : CountCover :=
  ⟨⟨⟨(25/56), (47/105)⟩, ⟨(-87733/100000), (71533/100000)⟩, (3613/100000), (6089/6250), (3099/10000), (7321/20000), (3321/100000), (3613/100000), (533698671341/525000000000), ⟨(4971218181/10000000000), (39024541/78125000)⟩, ⟨(-3423740055553/7812500000000), (2791542491353/7812500000000)⟩⟩,
   [⟨⟨(25/56), (47/105)⟩, [strip375Cell0, strip375Cell1, strip375Cell2]⟩]⟩

theorem strip375Box0_checked : strip375Box0.check 16 = true := by decide +kernel

def strip375Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip375Box0, strip375Box0_checked⟩]

end Sharp.Step16.CountPlacement
