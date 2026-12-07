module

public import Step16.Cover.Strip411

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip411Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(137/280), (103/210)⟩, ⟨(-1/2), 0⟩, strip411From0.certified 0 (by decide +kernel)⟩

def strip411Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(137/280), (103/210)⟩, ⟨0, (1/2)⟩, strip411From0.certified 1 (by decide +kernel)⟩

def strip411Box0 : CountCover :=
  ⟨⟨⟨(137/280), (103/210)⟩, ⟨(-53871/100000), (50811/100000)⟩, (39/100000), (99969/100000), (7453/25000), (5031/20000), (37/100000), (39/100000), (700381033013/700000000000), ⟨(4998851909/10000000000), (4999336677/10000000000)⟩, ⟨(-269319266126667/1000000000000000), (254021295895047/1000000000000000)⟩⟩,
   [⟨⟨(137/280), (103/210)⟩, [strip411Cell0, strip411Cell1]⟩]⟩

theorem strip411Box0_checked : strip411Box0.check 16 = true := by decide +kernel

def strip411Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip411Box0, strip411Box0_checked⟩]

end Sharp.Step16.CountPlacement
