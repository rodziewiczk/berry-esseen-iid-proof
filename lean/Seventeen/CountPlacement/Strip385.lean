module

public import Seventeen.Cover.Strip385

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip385Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(11/24), (193/420)⟩, ⟨0, (1/2)⟩, strip385From0.certified 0 (by decide +kernel)⟩

def strip385Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(11/24), (193/420)⟩, ⟨(-1/2), 0⟩, strip385From0.certified 1 (by decide +kernel)⟩

def strip385Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(11/24), (193/420)⟩, ⟨0, (1/2)⟩, strip385From0.certified 2 (by decide +kernel)⟩

def strip385Box0 : CountCover :=
  ⟨⟨⟨(11/24), (193/420)⟩, ⟨(-38727/50000), (64837/100000)⟩, (1221/50000), (3933/4000), (30191/100000), (33003/100000), (2237/100000), (1221/50000), (4241444356133/4200000000000), ⟨(2491304321/5000000000), (4997981079/10000000000)⟩, ⟨(-193556813246433/500000000000000), (324054099219123/1000000000000000)⟩⟩,
   [⟨⟨(11/24), (193/420)⟩, [strip385Cell0, strip385Cell1, strip385Cell2]⟩]⟩

theorem strip385Box0_checked : strip385Box0.check 17 = true := by decide +kernel

def strip385Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip385Box0, strip385Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
