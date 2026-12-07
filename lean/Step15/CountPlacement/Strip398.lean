module

public import Step15.Cover.Strip398

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip398Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(199/420), (19/40)⟩, ⟨(-1/2), 0⟩, strip398From0.certified 0 (by decide +kernel)⟩

def strip398Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(199/420), (19/40)⟩, ⟨0, (1/2)⟩, strip398From0.certified 1 (by decide +kernel)⟩

def strip398Box0 : CountCover :=
  ⟨⟨⟨(199/420), (19/40)⟩, ⟨(-33959/50000), (11941/20000)⟩, (1407/100000), (12361/12500), (15211/50000), (599/2000), (257/20000), (1407/100000), (100375547947/100000000000), ⟨(4993135877/10000000000), (5003129021/10000000000)⟩, ⟨(-169901258424139/500000000000000), (59742363639761/200000000000000)⟩⟩,
   [⟨⟨(199/420), (19/40)⟩, [strip398Cell0, strip398Cell1]⟩]⟩

theorem strip398Box0_checked : strip398Box0.check 15 = true := by decide +kernel

def strip398Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip398Box0, strip398Box0_checked⟩]

end Sharp.Step15.CountPlacement
