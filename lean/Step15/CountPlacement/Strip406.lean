module

public import Step15.Cover.Strip406

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip406Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(29/60), (407/840)⟩, ⟨(-1/2), 0⟩, strip406From0.certified 0 (by decide +kernel)⟩

def strip406Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(29/60), (407/840)⟩, ⟨0, (1/2)⟩, strip406From0.certified 1 (by decide +kernel)⟩

def strip406Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(29/60), (407/840)⟩, ⟨(-1/2), 0⟩, strip406From0.certified 2 (by decide +kernel)⟩

def strip406Box0 : CountCover :=
  ⟨⟨⟨(29/60), (407/840)⟩, ⟨(-12011/20000), (54927/100000)⟩, (63/10000), (49743/50000), (1207/4000), (27247/100000), (73/12500), (63/10000), (8412078179363/8400000000000), ⟨(99944429/200000000), (100036091/200000000)⟩, ⟨(-1201533489001/4000000000000), (5494682370357/20000000000000)⟩⟩,
   [⟨⟨(29/60), (407/840)⟩, [strip406Cell0, strip406Cell1, strip406Cell2]⟩]⟩

theorem strip406Box0_checked : strip406Box0.check 15 = true := by decide +kernel

def strip406Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip406Box0, strip406Box0_checked⟩]

end Sharp.Step15.CountPlacement
