module

public import Step16.Cover.Strip380

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip380Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(19/42), (127/280)⟩, ⟨(-1/2), 0⟩, strip380From0.certified 0 (by decide +kernel)⟩

def strip380Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(19/42), (127/280)⟩, ⟨0, (1/2)⟩, strip380From0.certified 1 (by decide +kernel)⟩

def strip380Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(19/42), (127/280)⟩, ⟨(-1/2), 0⟩, strip380From0.certified 2 (by decide +kernel)⟩

def strip380Box0 : CountCover :=
  ⟨⟨⟨(19/42), (127/280)⟩, ⟨(-83241/100000), (13749/20000)⟩, (3099/100000), (4889/5000), (6151/20000), (35109/100000), (2831/100000), (3099/100000), (405199668271/400000000000), ⟨(4977272609/10000000000), (4997812149/10000000000)⟩, ⟨(-416022881094909/1000000000000000), (68714919236601/200000000000000)⟩⟩,
   [⟨⟨(19/42), (127/280)⟩, [strip380Cell0, strip380Cell1, strip380Cell2]⟩]⟩

theorem strip380Box0_checked : strip380Box0.check 16 = true := by decide +kernel

def strip380Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip380Box0, strip380Box0_checked⟩]

end Sharp.Step16.CountPlacement
