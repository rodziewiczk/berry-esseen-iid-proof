module

public import Step15.Cover.Strip355

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip355Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(71/168), (89/210)⟩, ⟨(-1/2), 0⟩, strip355From0.certified 0 (by decide +kernel)⟩

def strip355Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(71/168), (89/210)⟩, ⟨0, (1/2)⟩, strip355From0.certified 1 (by decide +kernel)⟩

def strip355Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(71/168), (89/210)⟩, ⟨(-1/2), 0⟩, strip355From0.certified 2 (by decide +kernel)⟩

def strip355Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(71/168), (89/210)⟩, ⟨(-1/2), 0⟩, strip355From0.certified 3 (by decide +kernel)⟩

def strip355Box0 : CountCover :=
  ⟨⟨⟨(71/168), (89/210)⟩, ⟨(-54311/50000), (10427/25000)⟩, (1509/25000), (5967/6250), (6609/20000), (21721/50000), (1441/25000), (1509/25000), (2174152015267/2100000000000), ⟨(617469873/1250000000), (4982158281/10000000000)⟩, ⟨(-270585998399391/500000000000000), (51948964395987/250000000000000)⟩⟩,
   [⟨⟨(71/168), (89/210)⟩, [strip355Cell0, strip355Cell1, strip355Cell2]⟩]⟩

theorem strip355Box0_checked : strip355Box0.check 15 = true := by decide +kernel

def strip355Box1 : CountCover :=
  ⟨⟨⟨(71/168), (89/210)⟩, ⟨(41707/100000), (77981/100000)⟩, (1707/50000), (24347/25000), (30667/100000), (1619/4000), (102/3125), (1707/50000), (2174152015267/2100000000000), ⟨(617469873/1250000000), (4964584689/10000000000)⟩, ⟨(25752815993211/125000000000000), (387143278632909/1000000000000000)⟩⟩,
   [⟨⟨(71/168), (89/210)⟩, [strip355Cell3]⟩]⟩

theorem strip355Box1_checked : strip355Box1.check 15 = true := by decide +kernel

def strip355Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip355Box0, strip355Box0_checked⟩,
   ⟨strip355Box1, strip355Box1_checked⟩]

end Sharp.Step15.CountPlacement
