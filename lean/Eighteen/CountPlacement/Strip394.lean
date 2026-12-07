module

public import Eighteen.Cover.Strip394

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip394Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(197/420), (79/168)⟩, ⟨0, (1/2)⟩, strip394From0.certified 0 (by decide +kernel)⟩

def strip394Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(197/420), (79/168)⟩, ⟨(-1/2), 0⟩, strip394From0.certified 1 (by decide +kernel)⟩

def strip394Box0 : CountCover :=
  ⟨⟨⟨(197/420), (79/168)⟩, ⟨(-1711/2500), (59107/100000)⟩, (1433/100000), (19809/20000), (29689/100000), (14913/50000), (661/50000), (1433/100000), (844473538231/840000000000), ⟨(77975161/156250000), (4999103321/10000000000)⟩, ⟨(-8553465782231/25000000000000), (295481999994347/1000000000000000)⟩⟩,
   [⟨⟨(197/420), (79/168)⟩, [strip394Cell0, strip394Cell1]⟩]⟩

theorem strip394Box0_checked : strip394Box0.check 18 = true := by decide +kernel

def strip394Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip394Box0, strip394Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
