module

public import Eighteen.Cover.Strip359

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip359Cell0 : CountRectangle :=
  ⟨0, 7, ⟨(359/840), (3/7)⟩, ⟨0, (1/2)⟩, strip359From0.certified 0 (by decide +kernel)⟩

def strip359Cell1 : CountRectangle :=
  ⟨1, 8, ⟨(359/840), (3/7)⟩, ⟨(-1/2), 0⟩, strip359From0.certified 1 (by decide +kernel)⟩

def strip359Cell2 : CountRectangle :=
  ⟨2, 8, ⟨(359/840), (3/7)⟩, ⟨0, (1/2)⟩, strip359From0.certified 2 (by decide +kernel)⟩

def strip359Box0 : CountCover :=
  ⟨⟨⟨(359/840), (3/7)⟩, ⟨(-98261/100000), (15469/20000)⟩, (4839/100000), (19383/20000), (6169/20000), (39821/100000), (4591/100000), (4839/100000), (72168783643/70000000000), ⟨(2473491833/5000000000), (4975804383/10000000000)⟩, ⟨(-488927514477963/1000000000000000), (76970718000627/200000000000000)⟩⟩,
   [⟨⟨(359/840), (3/7)⟩, [strip359Cell0, strip359Cell1, strip359Cell2]⟩]⟩

theorem strip359Box0_checked : strip359Box0.check 18 = true := by decide +kernel

def strip359Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip359Box0, strip359Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
