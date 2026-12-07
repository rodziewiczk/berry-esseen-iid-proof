module

public import Step16.Cover.Strip385

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip385Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(11/24), (193/420)⟩, ⟨(-1/2), 0⟩, strip385From0.certified 0 (by decide +kernel)⟩

def strip385Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(11/24), (193/420)⟩, ⟨0, (1/2)⟩, strip385From0.certified 1 (by decide +kernel)⟩

def strip385Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(11/24), (193/420)⟩, ⟨(-1/2), 0⟩, strip385From0.certified 2 (by decide +kernel)⟩

def strip385Box0 : CountCover :=
  ⟨⟨⟨(11/24), (193/420)⟩, ⟨(-78723/100000), (13189/20000)⟩, (1291/50000), (49067/50000), (6111/20000), (33553/100000), (2353/100000), (1291/50000), (4241444356133/4200000000000), ⟨(2491304321/5000000000), (199990171/400000000)⟩, ⟨(-15743826231633/40000000000000), (2637670365319/8000000000000)⟩⟩,
   [⟨⟨(11/24), (193/420)⟩, [strip385Cell0, strip385Cell1, strip385Cell2]⟩]⟩

theorem strip385Box0_checked : strip385Box0.check 16 = true := by decide +kernel

def strip385Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip385Box0, strip385Box0_checked⟩]

end Sharp.Step16.CountPlacement
