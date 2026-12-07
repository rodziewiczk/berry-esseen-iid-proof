module

public import Eighteen.Cover.Strip226

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip226Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/4)⟩, strip226From0.certified 0 (by decide +kernel)⟩

def strip226Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(113/420), (227/840)⟩, ⟨(1/4), (1/2)⟩, strip226From0.certified 1 (by decide +kernel)⟩

def strip226Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(538109883679623/2000000000000000), (227/840)⟩, ⟨(-1/2), 0⟩, strip226From0.certified 2 (by decide +kernel)⟩

def strip226Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(113/420), (9483537594541/35156250000000)⟩, ⟨(-5/8), (-1/2)⟩, strip226From0.certified 3 (by decide +kernel)⟩

def strip226Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/2), (-3/8)⟩, strip226From0.certified 4 (by decide +kernel)⟩

def strip226Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(113/420), (151/560)⟩, ⟨(-3/8), (-5/16)⟩, strip226From0.certified 5 (by decide +kernel)⟩

def strip226Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(151/560), (227/840)⟩, ⟨(-3/8), (-5/16)⟩, strip226From0.certified 6 (by decide +kernel)⟩

def strip226Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(113/420), (227/840)⟩, ⟨(-5/16), (-1/4)⟩, strip226From0.certified 7 (by decide +kernel)⟩

def strip226Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/4), 0⟩, strip226From0.certified 8 (by decide +kernel)⟩

def strip226Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(20231761402729/75000000000000), (227/840)⟩, ⟨0, (1/4)⟩, strip226From0.certified 9 (by decide +kernel)⟩

def strip226Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(113/420), (1215183581307701/4500000000000000)⟩, ⟨(-1/2), 0⟩, strip226From0.certified 10 (by decide +kernel)⟩

def strip226Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(113/420), (227/840)⟩, ⟨0, (1/2)⟩, strip226From0.certified 11 (by decide +kernel)⟩

def strip226Box0 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-167407/100000), (-77343/100000)⟩, (2781/20000), (93277/100000), (8721/20000), (70387/100000), (2781/20000), (8251/100000), (815171180390270593079548719803480093720262106833947/604610130621151463672148516112982510698606250000000), ⟨(4434647649/10000000000), (2263484411/5000000000)⟩, ⟨(-378923134792277/500000000000000), (-342988953116607/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (538109883679623/2000000000000000)⟩, [strip226Cell0, strip226Cell1]⟩,
    ⟨⟨(538109883679623/2000000000000000), (227/840)⟩, [strip226Cell0, strip226Cell1, strip226Cell2]⟩]⟩

theorem strip226Box0_checked : strip226Box0.check 18 = true := by decide +kernel

def strip226Box1 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-2417/3125), (6281/20000)⟩, (25451/100000), (43767/50000), (26693/50000), (78097/100000), (25451/100000), (14901/100000), (43714672767946503599362941725667335993206857792245237239539097/32912600146954062606137756354296243459010365099141575000000000), ⟨(4434647649/10000000000), (287329373/625000000)⟩, ⟨(-694475094541/1953125000000), (1804715791813/12500000000000)⟩⟩,
   [⟨⟨(113/420), (151/560)⟩, [strip226Cell3, strip226Cell4, strip226Cell5, strip226Cell7, strip226Cell8]⟩,
    ⟨⟨(151/560), (9483537594541/35156250000000)⟩, [strip226Cell3, strip226Cell4, strip226Cell6, strip226Cell7, strip226Cell8]⟩,
    ⟨⟨(9483537594541/35156250000000), (20231761402729/75000000000000)⟩, [strip226Cell4, strip226Cell6, strip226Cell7, strip226Cell8]⟩,
    ⟨⟨(20231761402729/75000000000000), (227/840)⟩, [strip226Cell4, strip226Cell6, strip226Cell7, strip226Cell8, strip226Cell9]⟩]⟩

theorem strip226Box1_checked : strip226Box1.check 18 = true := by decide +kernel

def strip226Box2 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(7851/25000), (134457/100000)⟩, (6091/50000), (94077/100000), (20781/50000), (68307/100000), (6091/50000), (227/3125), (1402723073413916618038648431803849299717675089576109/1038425677469482097289487354366657284991134375000000), ⟨(4434647649/10000000000), (4516384007/10000000000)⟩, ⟨(34816418692299/250000000000000), (607259444429199/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (1215183581307701/4500000000000000)⟩, [strip226Cell10, strip226Cell11]⟩,
    ⟨⟨(1215183581307701/4500000000000000), (227/840)⟩, [strip226Cell11]⟩]⟩

theorem strip226Box2_checked : strip226Box2.check 18 = true := by decide +kernel

def strip226Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip226Box0, strip226Box0_checked⟩,
   ⟨strip226Box1, strip226Box1_checked⟩,
   ⟨strip226Box2, strip226Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
