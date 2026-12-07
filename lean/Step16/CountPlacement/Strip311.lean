module

public import Step16.Cover.Strip311

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip311Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(311/840), (13/35)⟩, ⟨0, (1/4)⟩, strip311From0.certified 0 (by decide +kernel)⟩

def strip311Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(311/840), (13/35)⟩, ⟨(1/4), (1/2)⟩, strip311From0.certified 1 (by decide +kernel)⟩

def strip311Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(311/840), (13/35)⟩, ⟨(-1/2), 0⟩, strip311From0.certified 2 (by decide +kernel)⟩

def strip311Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(311/840), (13/35)⟩, ⟨0, (1/2)⟩, strip311From0.certified 3 (by decide +kernel)⟩

def strip311Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(311/840), (13/35)⟩, ⟨0, (1/2)⟩, strip311From0.certified 4 (by decide +kernel)⟩

def strip311Box0 : CountCover :=
  ⟨⟨⟨(311/840), (13/35)⟩, ⟨(-149619/100000), (7523/20000)⟩, (5969/50000), (23021/25000), (37839/100000), (27691/50000), (5969/50000), (17/160), (386126994553/350000000000), ⟨(1207170887/2500000000), (2454234289/5000000000)⟩, ⟨(-367200080085891/500000000000000), (18463204556147/100000000000000)⟩⟩,
   [⟨⟨(311/840), (13/35)⟩, [strip311Cell0, strip311Cell1, strip311Cell2, strip311Cell3]⟩]⟩

theorem strip311Box0_checked : strip311Box0.check 16 = true := by decide +kernel

def strip311Box1 : CountCover :=
  ⟨⟨⟨(311/840), (13/35)⟩, ⟨(18807/50000), (21289/20000)⟩, (1677/20000), (47263/50000), (8851/25000), (13251/25000), (1677/20000), (939/12500), (386126994553/350000000000), ⟨(1207170887/2500000000), (488579587/1000000000)⟩, ⟨(22703262871809/125000000000000), (10401370827643/20000000000000)⟩⟩,
   [⟨⟨(311/840), (13/35)⟩, [strip311Cell4]⟩]⟩

theorem strip311Box1_checked : strip311Box1.check 16 = true := by decide +kernel

def strip311Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip311Box0, strip311Box0_checked⟩,
   ⟨strip311Box1, strip311Box1_checked⟩]

end Sharp.Step16.CountPlacement
