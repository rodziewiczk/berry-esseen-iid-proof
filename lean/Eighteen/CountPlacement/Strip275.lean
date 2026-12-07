module

public import Eighteen.Cover.Strip275

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip275Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(55/168), (23/70)⟩, ⟨0, (1/8)⟩, strip275From0.certified 0 (by decide +kernel)⟩

def strip275Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(55/168), (23/70)⟩, ⟨(1/8), (3/16)⟩, strip275From0.certified 1 (by decide +kernel)⟩

def strip275Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(55/168), (23/70)⟩, ⟨(3/16), (1/4)⟩, strip275From0.certified 2 (by decide +kernel)⟩

def strip275Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(55/168), (23/70)⟩, ⟨(1/4), (1/2)⟩, strip275From0.certified 3 (by decide +kernel)⟩

def strip275Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(55/168), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From0.certified 4 (by decide +kernel)⟩

def strip275Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(55/168), (23/70)⟩, ⟨0, (1/4)⟩, strip275From0.certified 5 (by decide +kernel)⟩

def strip275Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(55/168), (23/70)⟩, ⟨(1/4), (1/2)⟩, strip275From0.certified 6 (by decide +kernel)⟩

def strip275Cell7 : CountRectangle :=
  ⟨7, 7, ⟨(2950068183065471/9000000000000000), (23/70)⟩, ⟨(-1/2), 0⟩, strip275From0.certified 7 (by decide +kernel)⟩

def strip275Box0 : CountCover :=
  ⟨⟨⟨(55/168), (23/70)⟩, ⟨(-41871/25000), (62687/50000)⟩, (187/1250), (91847/100000), (19931/50000), (62237/100000), (187/1250), (11367/100000), (416380709741/350000000000), ⟨(586571959/1250000000), (4784593567/10000000000)⟩, ⟨(-200335717243857/250000000000000), (299931816934529/500000000000000)⟩⟩,
   [⟨⟨(55/168), (2950068183065471/9000000000000000)⟩, [strip275Cell0, strip275Cell1, strip275Cell2, strip275Cell3, strip275Cell4, strip275Cell5, strip275Cell6]⟩,
    ⟨⟨(2950068183065471/9000000000000000), (23/70)⟩, [strip275Cell0, strip275Cell1, strip275Cell2, strip275Cell3, strip275Cell4, strip275Cell5, strip275Cell6, strip275Cell7]⟩]⟩

theorem strip275Box0_checked : strip275Box0.check 18 = true := by decide +kernel

def strip275Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip275Box0, strip275Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
