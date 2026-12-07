module

public import Step16.Cover.Strip285

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip285Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(19/56), (143/420)⟩, ⟨(-1/2), 0⟩, strip285From0.certified 0 (by decide +kernel)⟩

def strip285Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(19/56), (143/420)⟩, ⟨0, (1/4)⟩, strip285From0.certified 1 (by decide +kernel)⟩

def strip285Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(19/56), (13576493399141/40000000000000)⟩, ⟨0, (1/16)⟩, strip285From0.certified 2 (by decide +kernel)⟩

def strip285Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(19/56), (571/1680)⟩, ⟨(1/16), (1/8)⟩, strip285From0.certified 3 (by decide +kernel)⟩

def strip285Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(571/1680), (143/420)⟩, ⟨(1/16), (1/8)⟩, strip285From0.certified 4 (by decide +kernel)⟩

def strip285Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(19/56), (163/480)⟩, ⟨(1/8), (9/64)⟩, strip285From0.certified 5 (by decide +kernel)⟩

def strip285Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(19/56), (2281/6720)⟩, ⟨(9/64), (5/32)⟩, strip285From0.certified 6 (by decide +kernel)⟩

def strip285Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(2281/6720), (163/480)⟩, ⟨(9/64), (5/32)⟩, strip285From0.certified 7 (by decide +kernel)⟩

def strip285Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(163/480), (571/1680)⟩, ⟨(1/8), (9/64)⟩, strip285From0.certified 8 (by decide +kernel)⟩

def strip285Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(163/480), (761/2240)⟩, ⟨(9/64), (5/32)⟩, strip285From0.certified 9 (by decide +kernel)⟩

def strip285Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(761/2240), (571/1680)⟩, ⟨(9/64), (5/32)⟩, strip285From0.certified 10 (by decide +kernel)⟩

def strip285Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(19/56), (163/480)⟩, ⟨(-27/32), (-13/16)⟩, strip285From0.certified 11 (by decide +kernel)⟩

def strip285Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(163/480), (571/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip285From0.certified 12 (by decide +kernel)⟩

def strip285Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(571/1680), (381/1120)⟩, ⟨(1/8), (9/64)⟩, strip285From0.certified 13 (by decide +kernel)⟩

def strip285Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(571/1680), (457/1344)⟩, ⟨(9/64), (5/32)⟩, strip285From0.certified 14 (by decide +kernel)⟩

def strip285Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(457/1344), (381/1120)⟩, ⟨(9/64), (5/32)⟩, strip285From0.certified 15 (by decide +kernel)⟩

def strip285Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(381/1120), (143/420)⟩, ⟨(1/8), (9/64)⟩, strip285From16.certified 0 (by decide +kernel)⟩

def strip285Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(381/1120), (2287/6720)⟩, ⟨(9/64), (5/32)⟩, strip285From16.certified 1 (by decide +kernel)⟩

def strip285Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(2287/6720), (143/420)⟩, ⟨(9/64), (5/32)⟩, strip285From16.certified 2 (by decide +kernel)⟩

def strip285Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(571/1680), (381/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip285From16.certified 3 (by decide +kernel)⟩

def strip285Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(381/1120), (143/420)⟩, ⟨(-27/32), (-53/64)⟩, strip285From16.certified 4 (by decide +kernel)⟩

def strip285Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(381/1120), (143/420)⟩, ⟨(-53/64), (-13/16)⟩, strip285From16.certified 5 (by decide +kernel)⟩

def strip285Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(19/56), (143/420)⟩, ⟨(-13/16), (-3/4)⟩, strip285From16.certified 6 (by decide +kernel)⟩

def strip285Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(19/56), (143/420)⟩, ⟨(-3/4), (-1/2)⟩, strip285From16.certified 7 (by decide +kernel)⟩

def strip285Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(19/56), (143/420)⟩, ⟨(-1/2), 0⟩, strip285From16.certified 8 (by decide +kernel)⟩

def strip285Cell25 : CountRectangle :=
  ⟨25, 6, ⟨(19/56), (143/420)⟩, ⟨(-1/2), 0⟩, strip285From16.certified 9 (by decide +kernel)⟩

def strip285Box0 : CountCover :=
  ⟨⟨⟨(19/56), (143/420)⟩, ⟨(-76307/50000), (-9503/12500)⟩, (2547/20000), (92013/100000), (7841/20000), (60639/100000), (2547/20000), (2033/20000), (2441350067369/2100000000000), ⟨(295916821/625000000), (1205486233/2500000000)⟩, ⟨(-91987037981531/125000000000000), (-2812097549963/7812500000000)⟩⟩,
   [⟨⟨(19/56), (143/420)⟩, [strip285Cell0, strip285Cell1]⟩]⟩

theorem strip285Box0_checked : strip285Box0.check 16 = true := by decide +kernel

def strip285Box1 : CountCover :=
  ⟨⟨⟨(19/56), (143/420)⟩, ⟨(-3041/4000), (36937/100000)⟩, (3951/25000), (90087/100000), (4127/10000), (63033/100000), (3951/25000), (6261/50000), (2441350067369/2100000000000), ⟨(295916821/625000000), (302612101/625000000)⟩, ⟨(-920243399141/2500000000000), (11177583174637/62500000000000)⟩⟩,
   [⟨⟨(19/56), (13576493399141/40000000000000)⟩, [strip285Cell2, strip285Cell3, strip285Cell5, strip285Cell6, strip285Cell11, strip285Cell22, strip285Cell23, strip285Cell24]⟩,
    ⟨⟨(13576493399141/40000000000000), (2281/6720)⟩, [strip285Cell3, strip285Cell5, strip285Cell6, strip285Cell11, strip285Cell22, strip285Cell23, strip285Cell24]⟩,
    ⟨⟨(2281/6720), (163/480)⟩, [strip285Cell3, strip285Cell5, strip285Cell7, strip285Cell11, strip285Cell22, strip285Cell23, strip285Cell24]⟩,
    ⟨⟨(163/480), (761/2240)⟩, [strip285Cell3, strip285Cell8, strip285Cell9, strip285Cell12, strip285Cell22, strip285Cell23, strip285Cell24]⟩,
    ⟨⟨(761/2240), (571/1680)⟩, [strip285Cell3, strip285Cell8, strip285Cell10, strip285Cell12, strip285Cell22, strip285Cell23, strip285Cell24]⟩,
    ⟨⟨(571/1680), (457/1344)⟩, [strip285Cell4, strip285Cell13, strip285Cell14, strip285Cell19, strip285Cell22, strip285Cell23, strip285Cell24]⟩,
    ⟨⟨(457/1344), (381/1120)⟩, [strip285Cell4, strip285Cell13, strip285Cell15, strip285Cell19, strip285Cell22, strip285Cell23, strip285Cell24]⟩,
    ⟨⟨(381/1120), (2287/6720)⟩, [strip285Cell4, strip285Cell16, strip285Cell17, strip285Cell20, strip285Cell21, strip285Cell22, strip285Cell23, strip285Cell24]⟩,
    ⟨⟨(2287/6720), (143/420)⟩, [strip285Cell4, strip285Cell16, strip285Cell18, strip285Cell20, strip285Cell21, strip285Cell22, strip285Cell23, strip285Cell24]⟩]⟩

theorem strip285Box1_checked : strip285Box1.check 16 = true := by decide +kernel

def strip285Box2 : CountCover :=
  ⟨⟨⟨(19/56), (143/420)⟩, ⟨(4617/12500), (111781/100000)⟩, (9541/100000), (9393/10000), (7151/20000), (28637/50000), (9541/100000), (3853/50000), (2441350067369/2100000000000), ⟨(295916821/625000000), (192048027/400000000)⟩, ⟨(1366247962557/7812500000000), (21467320506087/40000000000000)⟩⟩,
   [⟨⟨(19/56), (143/420)⟩, [strip285Cell25]⟩]⟩

theorem strip285Box2_checked : strip285Box2.check 16 = true := by decide +kernel

def strip285Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip285Box0, strip285Box0_checked⟩,
   ⟨strip285Box1, strip285Box1_checked⟩,
   ⟨strip285Box2, strip285Box2_checked⟩]

end Sharp.Step16.CountPlacement
