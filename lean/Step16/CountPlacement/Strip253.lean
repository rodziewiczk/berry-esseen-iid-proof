module

public import Step16.Cover.Strip253

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip253Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(253/840), (127/420)⟩, ⟨0, (1/8)⟩, strip253From0.certified 0 (by decide +kernel)⟩

def strip253Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(253/840), (169/560)⟩, ⟨(1/8), (3/16)⟩, strip253From0.certified 1 (by decide +kernel)⟩

def strip253Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(169/560), (127/420)⟩, ⟨(1/8), (3/16)⟩, strip253From0.certified 2 (by decide +kernel)⟩

def strip253Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(253/840), (169/560)⟩, ⟨(-13/16), (-3/4)⟩, strip253From0.certified 3 (by decide +kernel)⟩

def strip253Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(169/560), (127/420)⟩, ⟨(-13/16), (-3/4)⟩, strip253From0.certified 4 (by decide +kernel)⟩

def strip253Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(253/840), (127/420)⟩, ⟨(-3/4), (-1/2)⟩, strip253From0.certified 5 (by decide +kernel)⟩

def strip253Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(253/840), (127/420)⟩, ⟨(-5/8), (-1/2)⟩, strip253From0.certified 6 (by decide +kernel)⟩

def strip253Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), (-3/8)⟩, strip253From0.certified 7 (by decide +kernel)⟩

def strip253Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(253/840), (127/420)⟩, ⟨(-3/8), (-1/4)⟩, strip253From0.certified 8 (by decide +kernel)⟩

def strip253Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/4), 0⟩, strip253From0.certified 9 (by decide +kernel)⟩

def strip253Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(241443899280769/800000000000000), (127/420)⟩, ⟨0, (1/4)⟩, strip253From0.certified 10 (by decide +kernel)⟩

def strip253Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(253/840), (1208604704942667/4000000000000000)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 11 (by decide +kernel)⟩

def strip253Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(253/840), (127/420)⟩, ⟨0, (1/4)⟩, strip253From0.certified 12 (by decide +kernel)⟩

def strip253Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(253/840), (127/420)⟩, ⟨(1/4), (1/2)⟩, strip253From0.certified 13 (by decide +kernel)⟩

def strip253Box0 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-82537/50000), (-77291/100000)⟩, (4667/25000), (89171/100000), (47183/100000), (72537/100000), (4667/25000), (12653/100000), (461218772857903892814812924204617905532907734105315346933075227/369359707698924577830393275276508035704183094367354900000000000), ⟨(4587752971/10000000000), (147443783/312500000)⟩, ⟨(-12169567517471/15625000000000), (-354592014881561/1000000000000000)⟩⟩,
   [⟨⟨(253/840), (169/560)⟩, [strip253Cell0, strip253Cell1, strip253Cell3, strip253Cell5]⟩,
    ⟨⟨(169/560), (127/420)⟩, [strip253Cell0, strip253Cell2, strip253Cell4, strip253Cell5]⟩]⟩

theorem strip253Box0_checked : strip253Box0.check 16 = true := by decide +kernel

def strip253Box1 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-19323/25000), (36093/100000)⟩, (1107/5000), (43487/50000), (49841/100000), (14909/20000), (1107/5000), (15227/100000), (475675150521124278928586465608911042943353910720239386018376683/381586465634123349506302197515488868194449932976785100000000000), ⟨(4587752971/10000000000), (237057067/500000000)⟩, ⟨(-4580653705641/12500000000000), (8556100719231/50000000000000)⟩⟩,
   [⟨⟨(253/840), (241443899280769/800000000000000)⟩, [strip253Cell6, strip253Cell7, strip253Cell8, strip253Cell9]⟩,
    ⟨⟨(241443899280769/800000000000000), (127/420)⟩, [strip253Cell6, strip253Cell7, strip253Cell8, strip253Cell9, strip253Cell10]⟩]⟩

theorem strip253Box1_checked : strip253Box1.check 16 = true := by decide +kernel

def strip253Box2 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(9023/25000), (139927/100000)⟩, (777/5000), (2844/3125), (5497/12500), (68989/100000), (777/5000), (10549/100000), (3637064833379720570185837754277080394713299876011497/2905508070912821021239033493811276420500587500000000), ⟨(4587752971/10000000000), (146794929/312500000)⟩, ⟨(41395295057333/250000000000000), (20540574030183/31250000000000)⟩⟩,
   [⟨⟨(253/840), (1208604704942667/4000000000000000)⟩, [strip253Cell11, strip253Cell12, strip253Cell13]⟩,
    ⟨⟨(1208604704942667/4000000000000000), (127/420)⟩, [strip253Cell12, strip253Cell13]⟩]⟩

theorem strip253Box2_checked : strip253Box2.check 16 = true := by decide +kernel

def strip253Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip253Box0, strip253Box0_checked⟩,
   ⟨strip253Box1, strip253Box1_checked⟩,
   ⟨strip253Box2, strip253Box2_checked⟩]

end Sharp.Step16.CountPlacement
