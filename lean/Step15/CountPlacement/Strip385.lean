module

public import Step15.Cover.Strip385

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip385Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(11/24), (193/420)⟩, ⟨0, (1/2)⟩, strip385From0.certified 0 (by decide +kernel)⟩

def strip385Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(11/24), (193/420)⟩, ⟨(-1/2), 0⟩, strip385From0.certified 1 (by decide +kernel)⟩

def strip385Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(11/24), (193/420)⟩, ⟨0, (1/2)⟩, strip385From0.certified 2 (by decide +kernel)⟩

def strip385Box0 : CountCover :=
  ⟨⟨⟨(11/24), (193/420)⟩, ⟨(-4021/5000), (67431/100000)⟩, (2761/100000), (19579/20000), (15493/50000), (34253/100000), (501/20000), (2761/100000), (4241444356133/4200000000000), ⟨(2491304321/5000000000), (2501011519/5000000000)⟩, ⟨(-10056567317899/25000000000000), (168645707737689/500000000000000)⟩⟩,
   [⟨⟨(11/24), (193/420)⟩, [strip385Cell0, strip385Cell1, strip385Cell2]⟩]⟩

theorem strip385Box0_checked : strip385Box0.check 15 = true := by decide +kernel

def strip385Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip385Box0, strip385Box0_checked⟩]

end Sharp.Step15.CountPlacement
