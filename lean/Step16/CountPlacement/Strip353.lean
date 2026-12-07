module

public import Step16.Cover.Strip353

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip353Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(353/840), (59/140)⟩, ⟨0, (1/2)⟩, strip353From0.certified 0 (by decide +kernel)⟩

def strip353Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(353/840), (59/140)⟩, ⟨(-1/2), 0⟩, strip353From0.certified 1 (by decide +kernel)⟩

def strip353Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(353/840), (59/140)⟩, ⟨0, (1/2)⟩, strip353From0.certified 2 (by decide +kernel)⟩

def strip353Box0 : CountCover :=
  ⟨⟨⟨(353/840), (59/140)⟩, ⟨(-53643/50000), (16789/20000)⟩, (5877/100000), (95831/100000), (809/2500), (42923/100000), (5647/100000), (5877/100000), (726309468901/700000000000), ⟨(2467985203/5000000000), (198997349/400000000)⟩, ⟨(-10674814792407/20000000000000), (3340966492361/8000000000000)⟩⟩,
   [⟨⟨(353/840), (59/140)⟩, [strip353Cell0, strip353Cell1, strip353Cell2]⟩]⟩

theorem strip353Box0_checked : strip353Box0.check 16 = true := by decide +kernel

def strip353Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip353Box0, strip353Box0_checked⟩]

end Sharp.Step16.CountPlacement
