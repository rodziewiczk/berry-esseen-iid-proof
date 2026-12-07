module

public import Eighteen.Cover.Strip256

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip256Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From0.certified 0 (by decide +kernel)⟩

def strip256Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(32/105), (257/840)⟩, ⟨0, (1/16)⟩, strip256From0.certified 1 (by decide +kernel)⟩

def strip256Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(32/105), (171/560)⟩, ⟨(1/16), (1/8)⟩, strip256From0.certified 2 (by decide +kernel)⟩

def strip256Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(171/560), (257/840)⟩, ⟨(1/16), (1/8)⟩, strip256From0.certified 3 (by decide +kernel)⟩

def strip256Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(32/105), (171/560)⟩, ⟨(1/8), (3/16)⟩, strip256From0.certified 4 (by decide +kernel)⟩

def strip256Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(171/560), (257/840)⟩, ⟨(1/8), (5/32)⟩, strip256From0.certified 5 (by decide +kernel)⟩

def strip256Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(229277044310147/750000000000000), (257/840)⟩, ⟨(5/32), (3/16)⟩, strip256From0.certified 6 (by decide +kernel)⟩

def strip256Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(32/105), (205/672)⟩, ⟨(1/8), (5/32)⟩, strip256From0.certified 7 (by decide +kernel)⟩

def strip256Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(205/672), (171/560)⟩, ⟨(1/8), (5/32)⟩, strip256From0.certified 8 (by decide +kernel)⟩

def strip256Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(32/105), (205/672)⟩, ⟨(5/32), (3/16)⟩, strip256From0.certified 9 (by decide +kernel)⟩

def strip256Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(205/672), (171/560)⟩, ⟨(5/32), (3/16)⟩, strip256From0.certified 10 (by decide +kernel)⟩

def strip256Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(171/560), (1027/3360)⟩, ⟨(1/8), (5/32)⟩, strip256From0.certified 11 (by decide +kernel)⟩

def strip256Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1027/3360), (257/840)⟩, ⟨(1/8), (5/32)⟩, strip256From0.certified 12 (by decide +kernel)⟩

def strip256Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(171/560), (1027/3360)⟩, ⟨(5/32), (3/16)⟩, strip256From0.certified 13 (by decide +kernel)⟩

def strip256Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1027/3360), (257/840)⟩, ⟨(5/32), (3/16)⟩, strip256From0.certified 14 (by decide +kernel)⟩

def strip256Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(32/105), (205/672)⟩, ⟨(3/16), (13/64)⟩, strip256From0.certified 15 (by decide +kernel)⟩

def strip256Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(32/105), (205/672)⟩, ⟨(-51/64), (-25/32)⟩, strip256From16.certified 0 (by decide +kernel)⟩

def strip256Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(205/672), (171/560)⟩, ⟨(3/16), (13/64)⟩, strip256From16.certified 1 (by decide +kernel)⟩

def strip256Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(205/672), (171/560)⟩, ⟨(-51/64), (-25/32)⟩, strip256From16.certified 2 (by decide +kernel)⟩

def strip256Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(32/105), (171/560)⟩, ⟨(-25/32), (-3/4)⟩, strip256From16.certified 3 (by decide +kernel)⟩

def strip256Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(171/560), (2053/6720)⟩, ⟨(3/16), (13/64)⟩, strip256From16.certified 4 (by decide +kernel)⟩

def strip256Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(2053/6720), (1027/3360)⟩, ⟨(3/16), (13/64)⟩, strip256From16.certified 5 (by decide +kernel)⟩

def strip256Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(171/560), (1027/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip256From16.certified 6 (by decide +kernel)⟩

def strip256Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(1027/3360), (137/448)⟩, ⟨(3/16), (13/64)⟩, strip256From16.certified 7 (by decide +kernel)⟩

def strip256Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(137/448), (257/840)⟩, ⟨(3/16), (13/64)⟩, strip256From16.certified 8 (by decide +kernel)⟩

def strip256Cell25 : CountRectangle :=
  ⟨25, 6, ⟨(1027/3360), (257/840)⟩, ⟨(-51/64), (-25/32)⟩, strip256From16.certified 9 (by decide +kernel)⟩

def strip256Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(171/560), (257/840)⟩, ⟨(-25/32), (-3/4)⟩, strip256From16.certified 10 (by decide +kernel)⟩

def strip256Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From16.certified 11 (by decide +kernel)⟩

def strip256Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From16.certified 12 (by decide +kernel)⟩

def strip256Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From16.certified 13 (by decide +kernel)⟩

def strip256Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(32/105), (257/840)⟩, ⟨0, (1/2)⟩, strip256From16.certified 14 (by decide +kernel)⟩

def strip256Box0 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-183307/100000), (-37627/50000)⟩, (17803/100000), (18157/20000), (22043/50000), (34237/50000), (17803/100000), (2451/20000), (71885000121953966773988414929795617781013319310877/57855990817624708966333362661875175615950000000000), ⟨(1150766283/2500000000), (4714192159/10000000000)⟩, ⟨(-864144422089813/1000000000000000), (-43299882930441/125000000000000)⟩⟩,
   [⟨⟨(32/105), (171/560)⟩, [strip256Cell0, strip256Cell1, strip256Cell2, strip256Cell4]⟩,
    ⟨⟨(171/560), (229277044310147/750000000000000)⟩, [strip256Cell0, strip256Cell1, strip256Cell3, strip256Cell5]⟩,
    ⟨⟨(229277044310147/750000000000000), (257/840)⟩, [strip256Cell0, strip256Cell1, strip256Cell3, strip256Cell5, strip256Cell6]⟩]⟩

theorem strip256Box0_checked : strip256Box0.check 18 = true := by decide +kernel

def strip256Box1 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-15051/20000), (16399/50000)⟩, (9587/50000), (22507/25000), (881/2000), (33941/50000), (9587/50000), (13113/100000), (2401333044482939373552887199702583160021862676351830155538557/1934454892548150423285956696660995717882971984426150000000000), ⟨(1150766283/2500000000), (1180565923/2500000000)⟩, ⟨(-17768697707073/50000000000000), (19360100571277/125000000000000)⟩⟩,
   [⟨⟨(32/105), (205/672)⟩, [strip256Cell7, strip256Cell9, strip256Cell15, strip256Cell16, strip256Cell19, strip256Cell27, strip256Cell28]⟩,
    ⟨⟨(205/672), (171/560)⟩, [strip256Cell8, strip256Cell10, strip256Cell17, strip256Cell18, strip256Cell19, strip256Cell27, strip256Cell28]⟩,
    ⟨⟨(171/560), (2053/6720)⟩, [strip256Cell11, strip256Cell13, strip256Cell20, strip256Cell22, strip256Cell26, strip256Cell27, strip256Cell28]⟩,
    ⟨⟨(2053/6720), (1027/3360)⟩, [strip256Cell11, strip256Cell13, strip256Cell21, strip256Cell22, strip256Cell26, strip256Cell27, strip256Cell28]⟩,
    ⟨⟨(1027/3360), (137/448)⟩, [strip256Cell12, strip256Cell14, strip256Cell23, strip256Cell25, strip256Cell26, strip256Cell27, strip256Cell28]⟩,
    ⟨⟨(137/448), (257/840)⟩, [strip256Cell12, strip256Cell14, strip256Cell24, strip256Cell25, strip256Cell26, strip256Cell27, strip256Cell28]⟩]⟩

theorem strip256Box1_checked : strip256Box1.check 18 = true := by decide +kernel

def strip256Box2 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(32797/100000), (117211/100000)⟩, (1943/20000), (3793/4000), (35837/100000), (60783/100000), (1943/20000), (6897/100000), (95261258415642441761887766357233715221788263191632721/76336750323232875045737977819316335251360600000000000), ⟨(1150766283/2500000000), (583286411/1250000000)⟩, ⟨(37741681783551/250000000000000), (68367583519721/125000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell29, strip256Cell30]⟩]⟩

theorem strip256Box2_checked : strip256Box2.check 18 = true := by decide +kernel

def strip256Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip256Box0, strip256Box0_checked⟩,
   ⟨strip256Box1, strip256Box1_checked⟩,
   ⟨strip256Box2, strip256Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
