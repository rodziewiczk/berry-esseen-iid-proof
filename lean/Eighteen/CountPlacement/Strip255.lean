module

public import Eighteen.Cover.Strip255

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip255Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From0.certified 0 (by decide +kernel)⟩

def strip255Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(17/56), (73/240)⟩, ⟨0, (1/16)⟩, strip255From0.certified 1 (by decide +kernel)⟩

def strip255Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(73/240), (32/105)⟩, ⟨0, (1/16)⟩, strip255From0.certified 2 (by decide +kernel)⟩

def strip255Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(17/56), (73/240)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 3 (by decide +kernel)⟩

def strip255Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(73/240), (32/105)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 4 (by decide +kernel)⟩

def strip255Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(2735508854453509/9000000000000000), (38348561981174563/126000000000000000)⟩, ⟨(1/8), (5/32)⟩, strip255From0.certified 5 (by decide +kernel)⟩

def strip255Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(38348561981174563/126000000000000000), (32/105)⟩, ⟨(1/8), (5/32)⟩, strip255From0.certified 6 (by decide +kernel)⟩

def strip255Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(17/56), (383056933091333/1260000000000000)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 7 (by decide +kernel)⟩

def strip255Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(383056933091333/1260000000000000), (27400990441619/90000000000000)⟩, ⟨(1/16), (1/8)⟩, strip255From0.certified 8 (by decide +kernel)⟩

def strip255Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(17/56), (1021/3360)⟩, ⟨(1/8), (5/32)⟩, strip255From0.certified 9 (by decide +kernel)⟩

def strip255Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1021/3360), (73/240)⟩, ⟨(1/8), (5/32)⟩, strip255From0.certified 10 (by decide +kernel)⟩

def strip255Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(17/56), (1021/3360)⟩, ⟨(5/32), (3/16)⟩, strip255From0.certified 11 (by decide +kernel)⟩

def strip255Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1021/3360), (73/240)⟩, ⟨(5/32), (3/16)⟩, strip255From0.certified 12 (by decide +kernel)⟩

def strip255Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(73/240), (341/1120)⟩, ⟨(1/8), (5/32)⟩, strip255From0.certified 13 (by decide +kernel)⟩

def strip255Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(341/1120), (32/105)⟩, ⟨(1/8), (5/32)⟩, strip255From0.certified 14 (by decide +kernel)⟩

def strip255Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(73/240), (341/1120)⟩, ⟨(5/32), (3/16)⟩, strip255From0.certified 15 (by decide +kernel)⟩

def strip255Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(341/1120), (32/105)⟩, ⟨(5/32), (3/16)⟩, strip255From16.certified 0 (by decide +kernel)⟩

def strip255Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(17/56), (2041/6720)⟩, ⟨(3/16), (13/64)⟩, strip255From16.certified 1 (by decide +kernel)⟩

def strip255Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(2041/6720), (1021/3360)⟩, ⟨(3/16), (13/64)⟩, strip255From16.certified 2 (by decide +kernel)⟩

def strip255Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(17/56), (1021/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip255From16.certified 3 (by decide +kernel)⟩

def strip255Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(1021/3360), (681/2240)⟩, ⟨(3/16), (13/64)⟩, strip255From16.certified 4 (by decide +kernel)⟩

def strip255Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(681/2240), (73/240)⟩, ⟨(3/16), (13/64)⟩, strip255From16.certified 5 (by decide +kernel)⟩

def strip255Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(1021/3360), (73/240)⟩, ⟨(-51/64), (-25/32)⟩, strip255From16.certified 6 (by decide +kernel)⟩

def strip255Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(17/56), (73/240)⟩, ⟨(-25/32), (-3/4)⟩, strip255From16.certified 7 (by decide +kernel)⟩

def strip255Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(73/240), (409/1344)⟩, ⟨(3/16), (13/64)⟩, strip255From16.certified 8 (by decide +kernel)⟩

def strip255Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(409/1344), (341/1120)⟩, ⟨(3/16), (13/64)⟩, strip255From16.certified 9 (by decide +kernel)⟩

def strip255Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(73/240), (341/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip255From16.certified 10 (by decide +kernel)⟩

def strip255Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(341/1120), (2047/6720)⟩, ⟨(3/16), (13/64)⟩, strip255From16.certified 11 (by decide +kernel)⟩

def strip255Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(2047/6720), (32/105)⟩, ⟨(3/16), (13/64)⟩, strip255From16.certified 12 (by decide +kernel)⟩

def strip255Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(341/1120), (32/105)⟩, ⟨(-51/64), (-25/32)⟩, strip255From16.certified 13 (by decide +kernel)⟩

def strip255Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(73/240), (32/105)⟩, ⟨(-25/32), (-3/4)⟩, strip255From16.certified 14 (by decide +kernel)⟩

def strip255Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(17/56), (32/105)⟩, ⟨(-3/4), (-1/2)⟩, strip255From16.certified 15 (by decide +kernel)⟩

def strip255Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From32.certified 0 (by decide +kernel)⟩

def strip255Cell33 : CountRectangle :=
  ⟨33, 6, ⟨(17/56), (32/105)⟩, ⟨(-1/2), 0⟩, strip255From32.certified 1 (by decide +kernel)⟩

def strip255Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(17/56), (32/105)⟩, ⟨0, (1/2)⟩, strip255From32.certified 2 (by decide +kernel)⟩

def strip255Box0 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-183307/100000), (-37627/50000)⟩, (9181/50000), (90517/100000), (44627/100000), (69137/100000), (9181/50000), (2511/20000), (940682662441339466558733978084901607640280942492259/755657108952594425933426500963103874507737500000000), ⟨(4597997567/10000000000), (1178142599/2500000000)⟩, ⟨(-215961785394893/250000000000000), (-173008854453509/500000000000000)⟩⟩,
   [⟨⟨(17/56), (2735508854453509/9000000000000000)⟩, [strip255Cell0, strip255Cell1, strip255Cell3]⟩,
    ⟨⟨(2735508854453509/9000000000000000), (73/240)⟩, [strip255Cell0, strip255Cell1, strip255Cell3, strip255Cell5]⟩,
    ⟨⟨(73/240), (38348561981174563/126000000000000000)⟩, [strip255Cell0, strip255Cell2, strip255Cell4, strip255Cell5]⟩,
    ⟨⟨(38348561981174563/126000000000000000), (32/105)⟩, [strip255Cell0, strip255Cell2, strip255Cell4, strip255Cell6]⟩]⟩

theorem strip255Box0_checked : strip255Box0.check 18 = true := by decide +kernel

def strip255Box1 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(-15051/20000), (16399/50000)⟩, (19611/100000), (2807/3125), (44481/100000), (4277/6250), (19611/100000), (2669/20000), (3304253918241691526885501948187821879916927877731895973232861/2656553530855522351763095089009326452957744951409387500000000), ⟨(4597997567/10000000000), (117998169/250000000)⟩, ⟨(-1775990441619/5000000000000), (1935051973431/12500000000000)⟩⟩,
   [⟨⟨(17/56), (2041/6720)⟩, [strip255Cell7, strip255Cell9, strip255Cell11, strip255Cell17, strip255Cell19, strip255Cell23, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(2041/6720), (1021/3360)⟩, [strip255Cell7, strip255Cell9, strip255Cell11, strip255Cell18, strip255Cell19, strip255Cell23, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(1021/3360), (383056933091333/1260000000000000)⟩, [strip255Cell7, strip255Cell10, strip255Cell12, strip255Cell20, strip255Cell22, strip255Cell23, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(383056933091333/1260000000000000), (681/2240)⟩, [strip255Cell8, strip255Cell10, strip255Cell12, strip255Cell20, strip255Cell22, strip255Cell23, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(681/2240), (73/240)⟩, [strip255Cell8, strip255Cell10, strip255Cell12, strip255Cell21, strip255Cell22, strip255Cell23, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(73/240), (409/1344)⟩, [strip255Cell8, strip255Cell13, strip255Cell15, strip255Cell24, strip255Cell26, strip255Cell30, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(409/1344), (27400990441619/90000000000000)⟩, [strip255Cell8, strip255Cell13, strip255Cell15, strip255Cell25, strip255Cell26, strip255Cell30, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(27400990441619/90000000000000), (341/1120)⟩, [strip255Cell13, strip255Cell15, strip255Cell25, strip255Cell26, strip255Cell30, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(341/1120), (2047/6720)⟩, [strip255Cell14, strip255Cell16, strip255Cell27, strip255Cell29, strip255Cell30, strip255Cell31, strip255Cell32]⟩,
    ⟨⟨(2047/6720), (32/105)⟩, [strip255Cell14, strip255Cell16, strip255Cell28, strip255Cell29, strip255Cell30, strip255Cell31, strip255Cell32]⟩]⟩

theorem strip255Box1_checked : strip255Box1.check 18 = true := by decide +kernel

def strip255Box2 : CountCover :=
  ⟨⟨⟨(17/56), (32/105)⟩, ⟨(32797/100000), (1177/1000)⟩, (9781/100000), (94807/100000), (35999/100000), (30503/50000), (9781/100000), (3449/50000), (23524955046525473429610105513358917052311702767/18805061138920965458542123059919245665625000000), ⟨(4597997567/10000000000), (932343231/2000000000)⟩, ⟨(150800526204899/1000000000000000), (1097367982887/2000000000000)⟩⟩,
   [⟨⟨(17/56), (32/105)⟩, [strip255Cell33, strip255Cell34]⟩]⟩

theorem strip255Box2_checked : strip255Box2.check 18 = true := by decide +kernel

def strip255Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip255Box0, strip255Box0_checked⟩,
   ⟨strip255Box1, strip255Box1_checked⟩,
   ⟨strip255Box2, strip255Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
