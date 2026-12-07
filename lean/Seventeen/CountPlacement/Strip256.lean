module

public import Seventeen.Cover.Strip256

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip256Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(32/105), (257/840)⟩, ⟨(1/4), (1/2)⟩, strip256From0.certified 0 (by decide +kernel)⟩

def strip256Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From0.certified 1 (by decide +kernel)⟩

def strip256Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From0.certified 2 (by decide +kernel)⟩

def strip256Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(32/105), (257/840)⟩, ⟨0, (1/16)⟩, strip256From0.certified 3 (by decide +kernel)⟩

def strip256Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(32/105), (171/560)⟩, ⟨(1/16), (1/8)⟩, strip256From0.certified 4 (by decide +kernel)⟩

def strip256Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(171/560), (257/840)⟩, ⟨(1/16), (1/8)⟩, strip256From0.certified 5 (by decide +kernel)⟩

def strip256Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(32/105), (171/560)⟩, ⟨(1/8), (3/16)⟩, strip256From0.certified 6 (by decide +kernel)⟩

def strip256Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(171/560), (257/840)⟩, ⟨(1/8), (3/16)⟩, strip256From0.certified 7 (by decide +kernel)⟩

def strip256Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(32/105), (257/840)⟩, ⟨(-13/16), (-3/4)⟩, strip256From0.certified 8 (by decide +kernel)⟩

def strip256Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From0.certified 9 (by decide +kernel)⟩

def strip256Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(32/105), (257/840)⟩, ⟨0, (1/2)⟩, strip256From0.certified 10 (by decide +kernel)⟩

def strip256Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From0.certified 11 (by decide +kernel)⟩

def strip256Box0 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-19999/12500), (-9459/12500)⟩, (2873/20000), (18417/20000), (5187/12500), (2647/4000), (2873/20000), (4983/50000), (4733661876113296195449498490017017427733073505240689/3802449534272665212643450601986059419303400000000000), ⟨(1150766283/2500000000), (1174722099/2500000000)⟩, ⟨(-23493267257901/31250000000000), (-10885098270897/31250000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell0, strip256Cell1]⟩]⟩

theorem strip256Box0_checked : strip256Box0.check 17 = true := by decide +kernel

def strip256Box1 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-75673/100000), (443/1250)⟩, (17701/100000), (90233/100000), (10957/25000), (33991/50000), (17701/100000), (12237/100000), (51117618168427146011098703352421441542248338617464760763/41136391117306112184572910968474380188784648487500000000), ⟨(1150766283/2500000000), (4719723239/10000000000)⟩, ⟨(-357155616664847/1000000000000000), (2090837394877/12500000000000)⟩⟩,
   [⟨⟨(32/105), (171/560)⟩, [strip256Cell2, strip256Cell3, strip256Cell4, strip256Cell6, strip256Cell8, strip256Cell9]⟩,
    ⟨⟨(171/560), (257/840)⟩, [strip256Cell2, strip256Cell3, strip256Cell5, strip256Cell7, strip256Cell8, strip256Cell9]⟩]⟩

theorem strip256Box1_checked : strip256Box1.check 17 = true := by decide +kernel

def strip256Box2 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(35439/100000), (122559/100000)⟩, (1387/12500), (23453/25000), (19007/50000), (31423/50000), (1387/12500), (39/500), (96945228334282559934339715694192059949619962971412581/77741477654610654032928340233428037422196600000000000), ⟨(1150766283/2500000000), (467838199/1000000000)⟩, ⟨(40782006303237/250000000000000), (57337781831241/100000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell10, strip256Cell11]⟩]⟩

theorem strip256Box2_checked : strip256Box2.check 17 = true := by decide +kernel

def strip256Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip256Box0, strip256Box0_checked⟩,
   ⟨strip256Box1, strip256Box1_checked⟩,
   ⟨strip256Box2, strip256Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
