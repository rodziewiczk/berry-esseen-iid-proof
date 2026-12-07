module

public import Step15.Cover.Strip366

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip366Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(61/140), (367/840)⟩, ⟨0, (1/2)⟩, strip366From0.certified 0 (by decide +kernel)⟩

def strip366Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(61/140), (367/840)⟩, ⟨(-1/2), 0⟩, strip366From0.certified 1 (by decide +kernel)⟩

def strip366Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(61/140), (367/840)⟩, ⟨(-1/2), 0⟩, strip366From0.certified 2 (by decide +kernel)⟩

def strip366Box0 : CountCover :=
  ⟨⟨⟨(61/140), (367/840)⟩, ⟨(-98077/100000), (10427/25000)⟩, (4799/100000), (48199/50000), (32127/100000), (40131/100000), (893/20000), (4799/100000), (1228932896039/1200000000000), ⟨(2479250627/5000000000), (4992177123/10000000000)⟩, ⟨(-489617755692471/1000000000000000), (52053430861521/250000000000000)⟩⟩,
   [⟨⟨(61/140), (367/840)⟩, [strip366Cell0, strip366Cell1]⟩]⟩

theorem strip366Box0_checked : strip366Box0.check 15 = true := by decide +kernel

def strip366Box1 : CountCover :=
  ⟨⟨⟨(61/140), (367/840)⟩, ⟨(41707/100000), (14523/20000)⟩, (1293/50000), (49009/50000), (30247/100000), (4701/12500), (121/5000), (1293/50000), (1228932896039/1200000000000), ⟨(2479250627/5000000000), (2488689369/5000000000)⟩, ⟨(103402105900289/500000000000000), (36143235705987/100000000000000)⟩⟩,
   [⟨⟨(61/140), (367/840)⟩, [strip366Cell2]⟩]⟩

theorem strip366Box1_checked : strip366Box1.check 15 = true := by decide +kernel

def strip366Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip366Box0, strip366Box0_checked⟩,
   ⟨strip366Box1, strip366Box1_checked⟩]

end Sharp.Step15.CountPlacement
