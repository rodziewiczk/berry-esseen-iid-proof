module

public import Seventeen.Cover.Strip252

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip252Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(3/10), (253/840)⟩, ⟨(1/4), (1/2)⟩, strip252From0.certified 0 (by decide +kernel)⟩

def strip252Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From0.certified 1 (by decide +kernel)⟩

def strip252Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From0.certified 2 (by decide +kernel)⟩

def strip252Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(3/10), (253/840)⟩, ⟨0, (1/8)⟩, strip252From0.certified 3 (by decide +kernel)⟩

def strip252Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(3/10), (253/840)⟩, ⟨(1/8), (3/16)⟩, strip252From0.certified 4 (by decide +kernel)⟩

def strip252Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(3/10), (253/840)⟩, ⟨(-13/16), (-3/4)⟩, strip252From0.certified 5 (by decide +kernel)⟩

def strip252Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(3/10), (253/840)⟩, ⟨(-3/4), (-1/2)⟩, strip252From0.certified 6 (by decide +kernel)⟩

def strip252Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(3/10), (253/840)⟩, ⟨0, (1/2)⟩, strip252From0.certified 7 (by decide +kernel)⟩

def strip252Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From0.certified 8 (by decide +kernel)⟩

def strip252Box0 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-40213/25000), (-75731/100000)⟩, (1881/12500), (91801/100000), (21253/50000), (67561/100000), (1881/12500), (2041/20000), (319207137521303442039757599480639354960607560607/254079016937704205362255915220336876606250000000), ⟨(2291287847/5000000000), (585403891/1250000000)⟩, ⟨(-23540846668783/31250000000000), (-173521519941157/500000000000000)⟩⟩,
   [⟨⟨(3/10), (253/840)⟩, [strip252Cell0, strip252Cell1]⟩]⟩

theorem strip252Box0_checked : strip252Box0.check 17 = true := by decide +kernel

def strip252Box1 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-18933/25000), (35401/100000)⟩, (1817/10000), (90059/100000), (22367/50000), (69121/100000), (1817/10000), (309/2500), (25927948298930682178977129880569150532235166866842761297/20669837665559626549130776828315083726288447012500000000), ⟨(2291287847/5000000000), (4702797131/10000000000)⟩, ⟨(-89038058081223/250000000000000), (166483721234531/1000000000000000)⟩⟩,
   [⟨⟨(3/10), (253/840)⟩, [strip252Cell2, strip252Cell3, strip252Cell4, strip252Cell5, strip252Cell6]⟩]⟩

theorem strip252Box1_checked : strip252Box1.check 17 = true := by decide +kernel

def strip252Box2 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(177/500), (25043/20000)⟩, (5783/50000), (93629/100000), (38829/100000), (12791/20000), (5783/50000), (7949/100000), (237196434126492250234967180900120973658170181223/188382175334295762920047323833311629675000000000), ⟨(2291287847/5000000000), (1165328019/2500000000)⟩, ⟨(405557948919/2500000000000), (29183309579817/50000000000000)⟩⟩,
   [⟨⟨(3/10), (253/840)⟩, [strip252Cell7, strip252Cell8]⟩]⟩

theorem strip252Box2_checked : strip252Box2.check 17 = true := by decide +kernel

def strip252Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip252Box0, strip252Box0_checked⟩,
   ⟨strip252Box1, strip252Box1_checked⟩,
   ⟨strip252Box2, strip252Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
