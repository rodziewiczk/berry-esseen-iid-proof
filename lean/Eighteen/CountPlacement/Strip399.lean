module

public import Eighteen.Cover.Strip399

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip399Cell0 : CountRectangle :=
  ⟨0, 8, ⟨(19/40), (10/21)⟩, ⟨0, (1/2)⟩, strip399From0.certified 0 (by decide +kernel)⟩

def strip399Cell1 : CountRectangle :=
  ⟨1, 9, ⟨(19/40), (10/21)⟩, ⟨(-1/2), 0⟩, strip399From0.certified 1 (by decide +kernel)⟩

def strip399Box0 : CountCover :=
  ⟨⟨⟨(19/40), (10/21)⟩, ⟨(-12773/20000), (56351/100000)⟩, (59/6250), (99361/100000), (7397/25000), (5657/20000), (7/800), (59/6250), (70238410737/70000000000), ⟨(624218261/1250000000), (4999575493/10000000000)⟩, ⟨(-63859577772089/200000000000000), (281731078606043/1000000000000000)⟩⟩,
   [⟨⟨(19/40), (10/21)⟩, [strip399Cell0, strip399Cell1]⟩]⟩

theorem strip399Box0_checked : strip399Box0.check 18 = true := by decide +kernel

def strip399Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip399Box0, strip399Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
