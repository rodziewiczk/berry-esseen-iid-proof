module

public import Step15.Cover.Strip274

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip274Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(137/420), (122586588687391/375000000000000)⟩, ⟨0, (1/8)⟩, strip274From0.certified 0 (by decide +kernel)⟩

def strip274Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(137/420), (183/560)⟩, ⟨(1/8), (5/32)⟩, strip274From0.certified 1 (by decide +kernel)⟩

def strip274Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(137/420), (1097/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip274From0.certified 2 (by decide +kernel)⟩

def strip274Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(1097/3360), (183/560)⟩, ⟨(-27/32), (-13/16)⟩, strip274From0.certified 3 (by decide +kernel)⟩

def strip274Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(183/560), (55/168)⟩, ⟨(1/8), (5/32)⟩, strip274From0.certified 4 (by decide +kernel)⟩

def strip274Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(183/560), (157/480)⟩, ⟨(-27/32), (-13/16)⟩, strip274From0.certified 5 (by decide +kernel)⟩

def strip274Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(157/480), (55/168)⟩, ⟨(-27/32), (-13/16)⟩, strip274From0.certified 6 (by decide +kernel)⟩

def strip274Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(137/420), (55/168)⟩, ⟨(-13/16), (-3/4)⟩, strip274From0.certified 7 (by decide +kernel)⟩

def strip274Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(137/420), (55/168)⟩, ⟨(-3/4), (-1/2)⟩, strip274From0.certified 8 (by decide +kernel)⟩

def strip274Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From0.certified 9 (by decide +kernel)⟩

def strip274Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(137/420), (55/168)⟩, ⟨(-1/2), (-3/8)⟩, strip274From0.certified 10 (by decide +kernel)⟩

def strip274Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(137/420), (55/168)⟩, ⟨(-3/8), (-1/4)⟩, strip274From0.certified 11 (by decide +kernel)⟩

def strip274Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(137/420), (55/168)⟩, ⟨(-1/4), 0⟩, strip274From0.certified 12 (by decide +kernel)⟩

def strip274Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(137/420), (55/168)⟩, ⟨0, (1/8)⟩, strip274From0.certified 13 (by decide +kernel)⟩

def strip274Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(137/420), (55/168)⟩, ⟨0, (1/4)⟩, strip274From0.certified 14 (by decide +kernel)⟩

def strip274Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(137/420), (55/168)⟩, ⟨(1/4), (1/2)⟩, strip274From0.certified 15 (by decide +kernel)⟩

def strip274Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(137/420), (55/168)⟩, ⟨(-1/2), 0⟩, strip274From16.certified 0 (by decide +kernel)⟩

def strip274Box0 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(-40357/25000), (-7727/10000)⟩, (18523/100000), (87933/100000), (46649/100000), (70421/100000), (18523/100000), (6953/50000), (667805993419/560000000000), ⟨(2344089639/5000000000), (482235763/1000000000)⟩, ⟨(-19461588687391/25000000000000), (-18112780640553/50000000000000)⟩⟩,
   [⟨⟨(137/420), (1097/3360)⟩, [strip274Cell0, strip274Cell1, strip274Cell2, strip274Cell7, strip274Cell8, strip274Cell9]⟩,
    ⟨⟨(1097/3360), (183/560)⟩, [strip274Cell0, strip274Cell1, strip274Cell3, strip274Cell7, strip274Cell8, strip274Cell9]⟩,
    ⟨⟨(183/560), (122586588687391/375000000000000)⟩, [strip274Cell0, strip274Cell4, strip274Cell5, strip274Cell7, strip274Cell8, strip274Cell9]⟩,
    ⟨⟨(122586588687391/375000000000000), (157/480)⟩, [strip274Cell4, strip274Cell5, strip274Cell7, strip274Cell8, strip274Cell9]⟩,
    ⟨⟨(157/480), (55/168)⟩, [strip274Cell4, strip274Cell6, strip274Cell7, strip274Cell8, strip274Cell9]⟩]⟩

theorem strip274Box0_checked : strip274Box0.check 15 = true := by decide +kernel

def strip274Box1 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(-77271/100000), (20041/50000)⟩, (5313/25000), (86187/100000), (48559/100000), (72099/100000), (5313/25000), (15967/100000), (265595792865964883229873508909517980234868952225012311119248386427796307/222798270860744983622771112135489164173624558721859919420243680000000000), ⟨(2344089639/5000000000), (968236881/2000000000)⟩, ⟨(-74816632031751/200000000000000), (19404435332121/100000000000000)⟩⟩,
   [⟨⟨(137/420), (55/168)⟩, [strip274Cell10, strip274Cell11, strip274Cell12, strip274Cell13]⟩]⟩

theorem strip274Box1_checked : strip274Box1.check 15 = true := by decide +kernel

def strip274Box2 : CountCover :=
  ⟨⟨⟨(137/420), (55/168)⟩, ⟨(40081/100000), (129977/100000)⟩, (13569/100000), (91193/100000), (20763/50000), (647/1000), (13569/100000), (2563/25000), (667805993419/560000000000), ⟨(2344089639/5000000000), (4787991901/10000000000)⟩, ⟨(93953456820759/500000000000000), (622328823316277/1000000000000000)⟩⟩,
   [⟨⟨(137/420), (55/168)⟩, [strip274Cell14, strip274Cell15, strip274Cell16]⟩]⟩

theorem strip274Box2_checked : strip274Box2.check 15 = true := by decide +kernel

def strip274Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip274Box0, strip274Box0_checked⟩,
   ⟨strip274Box1, strip274Box1_checked⟩,
   ⟨strip274Box2, strip274Box2_checked⟩]

end Sharp.Step15.CountPlacement
