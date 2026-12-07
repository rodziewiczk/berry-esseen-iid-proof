module

public import Seventeen.Cover.Strip225

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip225Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From0.certified 0 (by decide +kernel)⟩

def strip225Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/8)⟩, strip225From0.certified 1 (by decide +kernel)⟩

def strip225Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(15/56), (113/420)⟩, ⟨(1/8), (3/16)⟩, strip225From0.certified 2 (by decide +kernel)⟩

def strip225Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(15/56), (113/420)⟩, ⟨(-13/16), (-3/4)⟩, strip225From0.certified 3 (by decide +kernel)⟩

def strip225Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(15/56), (451/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip225From0.certified 4 (by decide +kernel)⟩

def strip225Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(451/1680), (113/420)⟩, ⟨(-13/16), (-3/4)⟩, strip225From0.certified 5 (by decide +kernel)⟩

def strip225Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(15/56), (113/420)⟩, ⟨(-3/4), (-1/2)⟩, strip225From0.certified 6 (by decide +kernel)⟩

def strip225Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From0.certified 7 (by decide +kernel)⟩

def strip225Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(15/56), (113/420)⟩, ⟨(-13/16), (-3/4)⟩, strip225From0.certified 8 (by decide +kernel)⟩

def strip225Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(15/56), (113/420)⟩, ⟨(-3/4), (-1/2)⟩, strip225From0.certified 9 (by decide +kernel)⟩

def strip225Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From0.certified 10 (by decide +kernel)⟩

def strip225Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From0.certified 11 (by decide +kernel)⟩

def strip225Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(15/56), (113/420)⟩, ⟨0, (1/2)⟩, strip225From0.certified 12 (by decide +kernel)⟩

def strip225Box0 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-42633/25000), (-78257/100000)⟩, (9307/50000), (181/200), (49511/100000), (76369/100000), (9307/50000), (5471/50000), (78795413084514484203991355822912224329604170025788108897107/58677736819284061750300916134883798196773896982437500000000), ⟨(4428427417/10000000000), (4556428531/10000000000)⟩, ⟨(-194254217562123/250000000000000), (-346555444372169/1000000000000000)⟩⟩,
   [⟨⟨(15/56), (113/420)⟩, [strip225Cell0, strip225Cell1, strip225Cell2, strip225Cell3]⟩]⟩

theorem strip225Box0_checked : strip225Box0.check 17 = true := by decide +kernel

def strip225Box1 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-39129/50000), (33717/100000)⟩, (19041/100000), (90107/100000), (6197/12500), (75101/100000), (19041/100000), (11713/100000), (113666824818058343558100448129764375544856192116904125999273/84377666421385299483700422565373582578440384523790625000000), ⟨(4428427417/10000000000), (284948999/625000000)⟩, ⟨(-11149769381871/31250000000000), (9607625399283/62500000000000)⟩⟩,
   [⟨⟨(15/56), (451/1680)⟩, [strip225Cell4, strip225Cell6, strip225Cell7]⟩,
    ⟨⟨(451/1680), (113/420)⟩, [strip225Cell5, strip225Cell6, strip225Cell7]⟩]⟩

theorem strip225Box1_checked : strip225Box1.check 17 = true := by decide +kernel

def strip225Box2 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-39129/50000), (33717/100000)⟩, (18451/100000), (45247/50000), (46953/100000), (72179/100000), (18451/100000), (10921/100000), (13143261382148794833032030341375070490528130385457473351671231/9775379972360519074367512085369715209001193952744925000000000), ⟨(4428427417/10000000000), (4555376243/10000000000)⟩, ⟨(-178247317012347/500000000000000), (153593620785231/1000000000000000)⟩⟩,
   [⟨⟨(15/56), (113/420)⟩, [strip225Cell8, strip225Cell9, strip225Cell10]⟩]⟩

theorem strip225Box2_checked : strip225Box2.check 17 = true := by decide +kernel

def strip225Box3 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(8429/25000), (145691/100000)⟩, (719/4000), (90841/100000), (24313/50000), (4693/6250), (719/4000), (5257/50000), (233730616761448387817410072670952697239329296818001592140201/173954428993781936883128571103200391290804806573212500000000), ⟨(4428427417/10000000000), (2276150957/5000000000)⟩, ⟨(37327214697893/250000000000000), (331614709076287/500000000000000)⟩⟩,
   [⟨⟨(15/56), (113/420)⟩, [strip225Cell11, strip225Cell12]⟩]⟩

theorem strip225Box3_checked : strip225Box3.check 17 = true := by decide +kernel

def strip225Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip225Box0, strip225Box0_checked⟩,
   ⟨strip225Box1, strip225Box1_checked⟩,
   ⟨strip225Box2, strip225Box2_checked⟩,
   ⟨strip225Box3, strip225Box3_checked⟩]

end Sharp.Seventeen.CountPlacement
