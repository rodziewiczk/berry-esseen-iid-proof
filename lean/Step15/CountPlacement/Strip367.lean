module

public import Step15.Cover.Strip367

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip367Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(367/840), (46/105)⟩, ⟨0, (1/2)⟩, strip367From0.certified 0 (by decide +kernel)⟩

def strip367Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(367/840), (46/105)⟩, ⟨(-1/2), 0⟩, strip367From0.certified 1 (by decide +kernel)⟩

def strip367Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(367/840), (46/105)⟩, ⟨(-1/2), 0⟩, strip367From0.certified 2 (by decide +kernel)⟩

def strip367Box0 : CountCover :=
  ⟨⟨⟨(367/840), (46/105)⟩, ⟨(-97149/100000), (8481/20000)⟩, (2347/50000), (96479/100000), (4009/12500), (39827/100000), (2177/50000), (2347/50000), (358120457393/350000000000), ⟨(99200603/200000000), (4992966391/10000000000)⟩, ⟨(-485061691919259/1000000000000000), (42345347962071/200000000000000)⟩⟩,
   [⟨⟨(367/840), (46/105)⟩, [strip367Cell0, strip367Cell1]⟩]⟩

theorem strip367Box0_checked : strip367Box0.check 15 = true := by decide +kernel

def strip367Box1 : CountCover :=
  ⟨⟨⟨(367/840), (46/105)⟩, ⟨(10601/25000), (2249/3125)⟩, (2447/100000), (49061/50000), (15089/50000), (9317/25000), (2287/100000), (2447/100000), (358120457393/350000000000), ⟨(99200603/200000000), (2488971343/5000000000)⟩, ⟨(1051625592403/5000000000000), (5597696550407/15625000000000)⟩⟩,
   [⟨⟨(367/840), (46/105)⟩, [strip367Cell2]⟩]⟩

theorem strip367Box1_checked : strip367Box1.check 15 = true := by decide +kernel

def strip367Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip367Box0, strip367Box0_checked⟩,
   ⟨strip367Box1, strip367Box1_checked⟩]

end Sharp.Step15.CountPlacement
