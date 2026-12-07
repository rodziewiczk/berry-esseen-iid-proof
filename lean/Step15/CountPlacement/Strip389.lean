module

public import Step15.Cover.Strip389

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip389Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(389/840), (13/28)⟩, ⟨(-1/2), 0⟩, strip389From0.certified 0 (by decide +kernel)⟩

def strip389Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(389/840), (13/28)⟩, ⟨0, (1/2)⟩, strip389From0.certified 1 (by decide +kernel)⟩

def strip389Box0 : CountCover :=
  ⟨⟨⟨(389/840), (13/28)⟩, ⟨(-15311/20000), (65013/100000)⟩, (2331/100000), (19641/20000), (30781/100000), (3291/10000), (2113/100000), (2331/100000), (70537315089/70000000000), ⟨(997272357/2000000000), (5002784123/10000000000)⟩, ⟨(-76597627707253/200000000000000), (325246004188599/1000000000000000)⟩⟩,
   [⟨⟨(389/840), (13/28)⟩, [strip389Cell0, strip389Cell1]⟩]⟩

theorem strip389Box0_checked : strip389Box0.check 15 = true := by decide +kernel

def strip389Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip389Box0, strip389Box0_checked⟩]

end Sharp.Step15.CountPlacement
