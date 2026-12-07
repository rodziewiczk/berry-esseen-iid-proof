module

public import Seventeen.Cover.Strip366

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip366Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(61/140), (367/840)⟩, ⟨(-1/2), 0⟩, strip366From0.certified 0 (by decide +kernel)⟩

def strip366Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(61/140), (367/840)⟩, ⟨0, (1/2)⟩, strip366From0.certified 1 (by decide +kernel)⟩

def strip366Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(61/140), (367/840)⟩, ⟨(-1/2), 0⟩, strip366From0.certified 2 (by decide +kernel)⟩

def strip366Box0 : CountCover :=
  ⟨⟨⟨(61/140), (367/840)⟩, ⟨(-18801/20000), (75029/100000)⟩, (2173/50000), (97081/100000), (3097/10000), (19267/50000), (203/5000), (2173/50000), (1228932896039/1200000000000), ⟨(2479250627/5000000000), (997146853/2000000000)⟩, ⟨(-18747357983253/40000000000000), (74814931233737/200000000000000)⟩⟩,
   [⟨⟨(61/140), (367/840)⟩, [strip366Cell0, strip366Cell1, strip366Cell2]⟩]⟩

theorem strip366Box0_checked : strip366Box0.check 17 = true := by decide +kernel

def strip366Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip366Box0, strip366Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
