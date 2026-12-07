module

public import Step16.Cover.Strip389

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip389Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(389/840), (13/28)⟩, ⟨0, (1/2)⟩, strip389From0.certified 0 (by decide +kernel)⟩

def strip389Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(389/840), (13/28)⟩, ⟨(-1/2), 0⟩, strip389From0.certified 1 (by decide +kernel)⟩

def strip389Box0 : CountCover :=
  ⟨⟨⟨(389/840), (13/28)⟩, ⟨(-75057/100000), (6369/10000)⟩, (217/10000), (98417/100000), (7599/25000), (16143/50000), (99/5000), (217/10000), (70537315089/70000000000), ⟨(997272357/2000000000), (5000807333/10000000000)⟩, ⟨(-375345595992981/1000000000000000), (31850141903877/100000000000000)⟩⟩,
   [⟨⟨(389/840), (13/28)⟩, [strip389Cell0, strip389Cell1]⟩]⟩

theorem strip389Box0_checked : strip389Box0.check 16 = true := by decide +kernel

def strip389Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip389Box0, strip389Box0_checked⟩]

end Sharp.Step16.CountPlacement
