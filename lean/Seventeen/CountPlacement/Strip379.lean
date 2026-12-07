module

public import Seventeen.Cover.Strip379

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip379Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(379/840), (19/42)⟩, ⟨0, (1/2)⟩, strip379From0.certified 0 (by decide +kernel)⟩

def strip379Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(379/840), (19/42)⟩, ⟨(-1/2), 0⟩, strip379From0.certified 1 (by decide +kernel)⟩

def strip379Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(379/840), (19/42)⟩, ⟨0, (1/2)⟩, strip379From0.certified 2 (by decide +kernel)⟩

def strip379Box0 : CountCover :=
  ⟨⟨⟨(379/840), (19/42)⟩, ⟨(-41367/50000), (68087/100000)⟩, (3051/100000), (9793/10000), (7607/25000), (34821/100000), (2799/100000), (3051/100000), (141914912387/140000000000), ⟨(2488059637/5000000000), (1248817271/2500000000)⟩, ⟨(-51659824049457/125000000000000), (85028221530577/250000000000000)⟩⟩,
   [⟨⟨(379/840), (19/42)⟩, [strip379Cell0, strip379Cell1, strip379Cell2]⟩]⟩

theorem strip379Box0_checked : strip379Box0.check 17 = true := by decide +kernel

def strip379Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip379Box0, strip379Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
