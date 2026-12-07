module

public import Seventeen.Cover.Strip378

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip378Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(9/20), (379/840)⟩, ⟨0, (1/2)⟩, strip378From0.certified 0 (by decide +kernel)⟩

def strip378Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(9/20), (379/840)⟩, ⟨(-1/2), 0⟩, strip378From0.certified 1 (by decide +kernel)⟩

def strip378Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(1531457853581841/3400000000000000), (379/840)⟩, ⟨0, (1/2)⟩, strip378From0.certified 2 (by decide +kernel)⟩

def strip378Box0 : CountCover :=
  ⟨⟨⟨(9/20), (379/840)⟩, ⟨(-10449/12500), (13723/20000)⟩, (787/25000), (12233/12500), (30441/100000), (35101/100000), (1447/50000), (787/25000), (4260371963639/4200000000000), ⟨(994987437/2000000000), (4994691133/10000000000)⟩, ⟨(-52189527648717/125000000000000), (68542146418159/200000000000000)⟩⟩,
   [⟨⟨(9/20), (1531457853581841/3400000000000000)⟩, [strip378Cell0, strip378Cell1]⟩,
    ⟨⟨(1531457853581841/3400000000000000), (379/840)⟩, [strip378Cell0, strip378Cell1, strip378Cell2]⟩]⟩

theorem strip378Box0_checked : strip378Box0.check 17 = true := by decide +kernel

def strip378Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip378Box0, strip378Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
