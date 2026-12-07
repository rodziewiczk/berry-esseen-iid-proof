module

public import Eighteen.Cover.Strip385

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip385Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(11/24), (193/420)⟩, ⟨(-1/2), 0⟩, strip385From0.certified 0 (by decide +kernel)⟩

def strip385Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(11/24), (193/420)⟩, ⟨0, (1/2)⟩, strip385From0.certified 1 (by decide +kernel)⟩

def strip385Cell2 : CountRectangle :=
  ⟨2, 9, ⟨(11/24), (193/420)⟩, ⟨(-1/2), 0⟩, strip385From0.certified 2 (by decide +kernel)⟩

def strip385Box0 : CountCover :=
  ⟨⟨⟨(11/24), (193/420)⟩, ⟨(-4777/6250), (1279/2000)⟩, (233/10000), (49241/50000), (5981/20000), (32537/100000), (107/5000), (233/10000), (4241444356133/4200000000000), ⟨(2491304321/5000000000), (2498280021/5000000000)⟩, ⟨(-11934283660317/31250000000000), (3195300146859/10000000000000)⟩⟩,
   [⟨⟨(11/24), (193/420)⟩, [strip385Cell0, strip385Cell1, strip385Cell2]⟩]⟩

theorem strip385Box0_checked : strip385Box0.check 18 = true := by decide +kernel

def strip385Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip385Box0, strip385Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
