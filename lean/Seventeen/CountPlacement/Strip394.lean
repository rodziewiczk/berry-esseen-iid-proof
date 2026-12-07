module

public import Seventeen.Cover.Strip394

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip394Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(197/420), (79/168)⟩, ⟨(-1/2), 0⟩, strip394From0.certified 0 (by decide +kernel)⟩

def strip394Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(197/420), (79/168)⟩, ⟨0, (1/2)⟩, strip394From0.certified 1 (by decide +kernel)⟩

def strip394Box0 : CountCover :=
  ⟨⟨⟨(197/420), (79/168)⟩, ⟨(-69327/100000), (5989/10000)⟩, (1541/100000), (2473/2500), (2993/10000), (30243/100000), (283/20000), (1541/100000), (844473538231/840000000000), ⟨(77975161/156250000), (312512937/625000000)⟩, ⟨(-21665584383399/62500000000000), (1871639979693/6250000000000)⟩⟩,
   [⟨⟨(197/420), (79/168)⟩, [strip394Cell0, strip394Cell1]⟩]⟩

theorem strip394Box0_checked : strip394Box0.check 17 = true := by decide +kernel

def strip394Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip394Box0, strip394Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
