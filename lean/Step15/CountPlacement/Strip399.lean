module

public import Step15.Cover.Strip399

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip399Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(19/40), (10/21)⟩, ⟨(-1/2), 0⟩, strip399From0.certified 0 (by decide +kernel)⟩

def strip399Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(19/40), (10/21)⟩, ⟨0, (1/2)⟩, strip399From0.certified 1 (by decide +kernel)⟩

def strip399Box0 : CountCover :=
  ⟨⟨⟨(19/40), (10/21)⟩, ⟨(-8369/12500), (59119/100000)⟩, (1309/100000), (98963/100000), (15199/50000), (14807/50000), (239/20000), (1309/100000), (70238410737/70000000000), ⟨(624218261/1250000000), (5003056799/10000000000)⟩, ⟨(-41870582350831/125000000000000), (295775714900081/1000000000000000)⟩⟩,
   [⟨⟨(19/40), (10/21)⟩, [strip399Cell0, strip399Cell1]⟩]⟩

theorem strip399Box0_checked : strip399Box0.check 15 = true := by decide +kernel

def strip399Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip399Box0, strip399Box0_checked⟩]

end Sharp.Step15.CountPlacement
