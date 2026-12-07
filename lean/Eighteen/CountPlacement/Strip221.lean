module

public import Eighteen.Cover.Strip221

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip221Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(221/840), (37/140)⟩, ⟨(-5/8), (-1/2)⟩, strip221From0.certified 0 (by decide +kernel)⟩

def strip221Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(221/840), (37/140)⟩, ⟨(-1/2), (-3/8)⟩, strip221From0.certified 1 (by decide +kernel)⟩

def strip221Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(221/840), (443/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip221From0.certified 2 (by decide +kernel)⟩

def strip221Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(443/1680), (37/140)⟩, ⟨(-3/8), (-5/16)⟩, strip221From0.certified 3 (by decide +kernel)⟩

def strip221Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(221/840), (443/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip221From0.certified 4 (by decide +kernel)⟩

def strip221Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(443/1680), (37/140)⟩, ⟨(-5/16), (-1/4)⟩, strip221From0.certified 5 (by decide +kernel)⟩

def strip221Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(221/840), (37/140)⟩, ⟨(-1/4), 0⟩, strip221From0.certified 6 (by decide +kernel)⟩

def strip221Box0 : CountCover :=
  ⟨⟨⟨(221/840), (37/140)⟩, ⟨(-15727/20000), (6109/20000)⟩, (26153/100000), (87273/100000), (13759/25000), (79817/100000), (26153/100000), (1879/12500), (721836743604337330198441957775926770808028749/536564511764868820077091917473856939000000000), ⟨(880627353/2000000000), (457130419/1000000000)⟩, ⟨(-7189290099613/20000000000000), (2792609729671/20000000000000)⟩⟩,
   [⟨⟨(221/840), (443/1680)⟩, [strip221Cell0, strip221Cell1, strip221Cell2, strip221Cell4, strip221Cell6]⟩,
    ⟨⟨(443/1680), (37/140)⟩, [strip221Cell0, strip221Cell1, strip221Cell3, strip221Cell5, strip221Cell6]⟩]⟩

theorem strip221Box0_checked : strip221Box0.check 18 = true := by decide +kernel

def strip221Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip221Box0, strip221Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
