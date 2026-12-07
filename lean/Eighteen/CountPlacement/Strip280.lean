module

public import Eighteen.Cover.Strip280

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip280Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(1/3), (281/840)⟩, ⟨0, (1/4)⟩, strip280From0.certified 0 (by decide +kernel)⟩

def strip280Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(1/3), (281/840)⟩, ⟨(1/4), (1/2)⟩, strip280From0.certified 1 (by decide +kernel)⟩

def strip280Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 2 (by decide +kernel)⟩

def strip280Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(1/3), (281/840)⟩, ⟨0, (1/4)⟩, strip280From0.certified 3 (by decide +kernel)⟩

def strip280Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(1/3), (281/840)⟩, ⟨(1/4), (1/2)⟩, strip280From0.certified 4 (by decide +kernel)⟩

def strip280Cell5 : CountRectangle :=
  ⟨5, 7, ⟨(1/3), (281/840)⟩, ⟨(-1/2), 0⟩, strip280From0.certified 5 (by decide +kernel)⟩

def strip280Box0 : CountCover :=
  ⟨⟨⟨(1/3), (281/840)⟩, ⟨(-162397/100000), (30357/25000)⟩, (14009/100000), (18451/20000), (9687/25000), (60521/100000), (14009/100000), (10931/100000), (9876620296783/8400000000000), ⟨(4714045207/10000000000), (1200001063/2500000000)⟩, ⟨(-194876572628011/250000000000000), (36428432269491/62500000000000)⟩⟩,
   [⟨⟨(1/3), (281/840)⟩, [strip280Cell0, strip280Cell1, strip280Cell2, strip280Cell3, strip280Cell4, strip280Cell5]⟩]⟩

theorem strip280Box0_checked : strip280Box0.check 18 = true := by decide +kernel

def strip280Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip280Box0, strip280Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
