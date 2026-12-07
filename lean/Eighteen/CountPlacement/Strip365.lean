module

public import Eighteen.Cover.Strip365

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip365Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(73/168), (61/140)⟩, ⟨0, (1/2)⟩, strip365From0.certified 0 (by decide +kernel)⟩

def strip365Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(73/168), (61/140)⟩, ⟨(-1/2), 0⟩, strip365From0.certified 1 (by decide +kernel)⟩

def strip365Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(73/168), (61/140)⟩, ⟨0, (1/2)⟩, strip365From0.certified 2 (by decide +kernel)⟩

def strip365Box0 : CountCover :=
  ⟨⟨⟨(73/168), (61/140)⟩, ⟨(-93369/100000), (74297/100000)⟩, (107/2500), (24317/25000), (7649/25000), (19107/50000), (1003/25000), (107/2500), (205007634357/200000000000), ⟨(77452239/156250000), (4982420343/10000000000)⟩, ⟨(-465203605005567/1000000000000000), (370178884223871/1000000000000000)⟩⟩,
   [⟨⟨(73/168), (61/140)⟩, [strip365Cell0, strip365Cell1, strip365Cell2]⟩]⟩

theorem strip365Box0_checked : strip365Box0.check 18 = true := by decide +kernel

def strip365Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip365Box0, strip365Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
