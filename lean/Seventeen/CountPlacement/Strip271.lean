module

public import Seventeen.Cover.Strip271

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip271Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(271/840), (34/105)⟩, ⟨(-1/2), 0⟩, strip271From0.certified 0 (by decide +kernel)⟩

def strip271Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(271/840), (34/105)⟩, ⟨0, (1/4)⟩, strip271From0.certified 1 (by decide +kernel)⟩

def strip271Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(271/840), (5484594937289117/17000000000000000)⟩, ⟨0, (1/8)⟩, strip271From0.certified 2 (by decide +kernel)⟩

def strip271Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(271/840), (181/560)⟩, ⟨(1/8), (5/32)⟩, strip271From0.certified 3 (by decide +kernel)⟩

def strip271Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(271/840), (31/96)⟩, ⟨(-27/32), (-13/16)⟩, strip271From0.certified 4 (by decide +kernel)⟩

def strip271Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(31/96), (181/560)⟩, ⟨(-27/32), (-13/16)⟩, strip271From0.certified 5 (by decide +kernel)⟩

def strip271Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(181/560), (34/105)⟩, ⟨(1/8), (5/32)⟩, strip271From0.certified 6 (by decide +kernel)⟩

def strip271Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(181/560), (1087/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip271From0.certified 7 (by decide +kernel)⟩

def strip271Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(1087/3360), (34/105)⟩, ⟨(-27/32), (-13/16)⟩, strip271From0.certified 8 (by decide +kernel)⟩

def strip271Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(271/840), (34/105)⟩, ⟨(-13/16), (-3/4)⟩, strip271From0.certified 9 (by decide +kernel)⟩

def strip271Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(271/840), (34/105)⟩, ⟨(-3/4), (-1/2)⟩, strip271From0.certified 10 (by decide +kernel)⟩

def strip271Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(271/840), (34/105)⟩, ⟨(-1/2), 0⟩, strip271From0.certified 11 (by decide +kernel)⟩

def strip271Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(271/840), (34/105)⟩, ⟨(-1/2), 0⟩, strip271From0.certified 12 (by decide +kernel)⟩

def strip271Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(271/840), (34/105)⟩, ⟨0, (1/2)⟩, strip271From0.certified 13 (by decide +kernel)⟩

def strip271Box0 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(-19299/12500), (-18817/25000)⟩, (3191/25000), (92677/100000), (19477/50000), (6197/10000), (3191/25000), (479/5000), (630641966177/525000000000), ⟨(4674783393/10000000000), (2379417741/5000000000)⟩, ⟨(-45920382983559/62500000000000), (-87965399106081/250000000000000)⟩⟩,
   [⟨⟨(271/840), (34/105)⟩, [strip271Cell0, strip271Cell1]⟩]⟩

theorem strip271Box0_checked : strip271Box0.check 17 = true := by decide +kernel

def strip271Box1 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(-75269/100000), (35709/100000)⟩, (1973/12500), (22741/25000), (20433/50000), (63871/100000), (1973/12500), (1173/10000), (630641966177/525000000000), ⟨(4674783393/10000000000), (4777463993/10000000000)⟩, ⟨(-359594937289117/1000000000000000), (170598461726037/1000000000000000)⟩⟩,
   [⟨⟨(271/840), (5484594937289117/17000000000000000)⟩, [strip271Cell2, strip271Cell3, strip271Cell4, strip271Cell9, strip271Cell10, strip271Cell11]⟩,
    ⟨⟨(5484594937289117/17000000000000000), (31/96)⟩, [strip271Cell3, strip271Cell4, strip271Cell9, strip271Cell10, strip271Cell11]⟩,
    ⟨⟨(31/96), (181/560)⟩, [strip271Cell3, strip271Cell5, strip271Cell9, strip271Cell10, strip271Cell11]⟩,
    ⟨⟨(181/560), (1087/3360)⟩, [strip271Cell6, strip271Cell7, strip271Cell9, strip271Cell10, strip271Cell11]⟩,
    ⟨⟨(1087/3360), (34/105)⟩, [strip271Cell6, strip271Cell8, strip271Cell9, strip271Cell10, strip271Cell11]⟩]⟩

theorem strip271Box1_checked : strip271Box1.check 17 = true := by decide +kernel

def strip271Box2 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(8927/25000), (120603/100000)⟩, (10983/100000), (93763/100000), (18911/50000), (30443/50000), (10983/100000), (413/5000), (630641966177/525000000000), ⟨(4674783393/10000000000), (4747815333/10000000000)⟩, ⟨(41731791349311/250000000000000), (572600772605799/1000000000000000)⟩⟩,
   [⟨⟨(271/840), (34/105)⟩, [strip271Cell12, strip271Cell13]⟩]⟩

theorem strip271Box2_checked : strip271Box2.check 17 = true := by decide +kernel

def strip271Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip271Box0, strip271Box0_checked⟩,
   ⟨strip271Box1, strip271Box1_checked⟩,
   ⟨strip271Box2, strip271Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
