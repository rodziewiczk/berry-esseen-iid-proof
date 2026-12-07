module

public import Step15.Cover.Strip328

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip328Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(41/105), (47/120)⟩, ⟨0, (1/2)⟩, strip328From0.certified 0 (by decide +kernel)⟩

def strip328Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(1174198184012023/3000000000000000), (47/120)⟩, ⟨(-1/2), 0⟩, strip328From0.certified 1 (by decide +kernel)⟩

def strip328Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(41/105), (47/120)⟩, ⟨(-3/4), (-1/2)⟩, strip328From0.certified 2 (by decide +kernel)⟩

def strip328Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(41/105), (47/120)⟩, ⟨(-1/2), (-1/4)⟩, strip328From0.certified 3 (by decide +kernel)⟩

def strip328Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(41/105), (47/120)⟩, ⟨(-1/4), 0⟩, strip328From0.certified 4 (by decide +kernel)⟩

def strip328Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(41/105), (47/120)⟩, ⟨0, (1/16)⟩, strip328From0.certified 5 (by decide +kernel)⟩

def strip328Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(5858113320142621/15000000000000000), (11733113320142621/30000000000000000)⟩, ⟨(1/16), (1/8)⟩, strip328From0.certified 6 (by decide +kernel)⟩

def strip328Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(11733113320142621/30000000000000000), (47/120)⟩, ⟨(1/16), (3/32)⟩, strip328From0.certified 7 (by decide +kernel)⟩

def strip328Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(41/105), (47/120)⟩, ⟨0, (1/2)⟩, strip328From0.certified 8 (by decide +kernel)⟩

def strip328Box0 : CountCover :=
  ⟨⟨⟨(41/105), (47/120)⟩, ⟨(-31259/25000), (-15209/20000)⟩, (247/4000), (23859/25000), (8367/25000), (24149/50000), (247/4000), (5919/100000), (160862860469/150000000000), ⟨(4878570847/10000000000), (4923215977/10000000000)⟩, ⟨(-153894808225043/250000000000000), (-74198184012023/200000000000000)⟩⟩,
   [⟨⟨(41/105), (1174198184012023/3000000000000000)⟩, [strip328Cell0]⟩,
    ⟨⟨(1174198184012023/3000000000000000), (47/120)⟩, [strip328Cell0, strip328Cell1]⟩]⟩

theorem strip328Box0_checked : strip328Box0.check 15 = true := by decide +kernel

def strip328Box1 : CountCover :=
  ⟨⟨⟨(41/105), (47/120)⟩, ⟨(-38023/50000), (40899/100000)⟩, (17207/100000), (1753/2000), (23007/50000), (64097/100000), (17207/100000), (4133/25000), (160862860469/150000000000), ⟨(4878570847/10000000000), (4997351521/10000000000)⟩, ⟨(-190014296882983/500000000000000), (204386679857379/1000000000000000)⟩⟩,
   [⟨⟨(41/105), (5858113320142621/15000000000000000)⟩, [strip328Cell2, strip328Cell3, strip328Cell4, strip328Cell5]⟩,
    ⟨⟨(5858113320142621/15000000000000000), (11733113320142621/30000000000000000)⟩, [strip328Cell2, strip328Cell3, strip328Cell4, strip328Cell5, strip328Cell6]⟩,
    ⟨⟨(11733113320142621/30000000000000000), (47/120)⟩, [strip328Cell2, strip328Cell3, strip328Cell4, strip328Cell5, strip328Cell7]⟩]⟩

theorem strip328Box1_checked : strip328Box1.check 15 = true := by decide +kernel

def strip328Box2 : CountCover :=
  ⟨⟨⟨(41/105), (47/120)⟩, ⟨(20449/50000), (91573/100000)⟩, (701/12500), (95777/100000), (32291/100000), (23621/50000), (701/12500), (5409/100000), (160862860469/150000000000), ⟨(4878570847/10000000000), (196775021/400000000)⟩, ⟨(99761895250303/500000000000000), (18019278998033/40000000000000)⟩⟩,
   [⟨⟨(41/105), (47/120)⟩, [strip328Cell8]⟩]⟩

theorem strip328Box2_checked : strip328Box2.check 15 = true := by decide +kernel

def strip328Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip328Box0, strip328Box0_checked⟩,
   ⟨strip328Box1, strip328Box1_checked⟩,
   ⟨strip328Box2, strip328Box2_checked⟩]

end Sharp.Step15.CountPlacement
