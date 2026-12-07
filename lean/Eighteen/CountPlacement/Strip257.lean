module

public import Eighteen.Cover.Strip257

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip257Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From0.certified 0 (by decide +kernel)⟩

def strip257Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(257/840), (43/140)⟩, ⟨0, (1/16)⟩, strip257From0.certified 1 (by decide +kernel)⟩

def strip257Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(257/840), (103/336)⟩, ⟨(1/16), (1/8)⟩, strip257From0.certified 2 (by decide +kernel)⟩

def strip257Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(103/336), (43/140)⟩, ⟨(1/16), (1/8)⟩, strip257From0.certified 3 (by decide +kernel)⟩

def strip257Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(257/840), (103/336)⟩, ⟨(1/8), (5/32)⟩, strip257From0.certified 4 (by decide +kernel)⟩

def strip257Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(257/840), (49/160)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 5 (by decide +kernel)⟩

def strip257Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(49/160), (103/336)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 6 (by decide +kernel)⟩

def strip257Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(103/336), (43/140)⟩, ⟨(1/8), (5/32)⟩, strip257From0.certified 7 (by decide +kernel)⟩

def strip257Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(103/336), (1031/3360)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 8 (by decide +kernel)⟩

def strip257Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1031/3360), (43/140)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 9 (by decide +kernel)⟩

def strip257Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(257/840), (122484948770993/400000000000000)⟩, ⟨(1/8), (5/32)⟩, strip257From0.certified 10 (by decide +kernel)⟩

def strip257Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(257/840), (49/160)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 11 (by decide +kernel)⟩

def strip257Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(49/160), (103/336)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 12 (by decide +kernel)⟩

def strip257Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(103/336), (1031/3360)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 13 (by decide +kernel)⟩

def strip257Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1031/3360), (43/140)⟩, ⟨(5/32), (3/16)⟩, strip257From0.certified 14 (by decide +kernel)⟩

def strip257Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(257/840), (49/160)⟩, ⟨(-13/16), (-25/32)⟩, strip257From0.certified 15 (by decide +kernel)⟩

def strip257Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(49/160), (103/336)⟩, ⟨(-13/16), (-25/32)⟩, strip257From16.certified 0 (by decide +kernel)⟩

def strip257Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(257/840), (103/336)⟩, ⟨(-25/32), (-3/4)⟩, strip257From16.certified 1 (by decide +kernel)⟩

def strip257Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(103/336), (1031/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip257From16.certified 2 (by decide +kernel)⟩

def strip257Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(1031/3360), (43/140)⟩, ⟨(-13/16), (-25/32)⟩, strip257From16.certified 3 (by decide +kernel)⟩

def strip257Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(103/336), (43/140)⟩, ⟨(-25/32), (-3/4)⟩, strip257From16.certified 4 (by decide +kernel)⟩

def strip257Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(257/840), (43/140)⟩, ⟨(-3/4), (-1/2)⟩, strip257From16.certified 5 (by decide +kernel)⟩

def strip257Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From16.certified 6 (by decide +kernel)⟩

def strip257Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(257/840), (43/140)⟩, ⟨(-1/2), 0⟩, strip257From16.certified 7 (by decide +kernel)⟩

def strip257Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(257/840), (43/140)⟩, ⟨0, (1/2)⟩, strip257From16.certified 8 (by decide +kernel)⟩

def strip257Box0 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-183307/100000), (-37627/50000)⟩, (2157/12500), (11381/12500), (5437/12500), (33923/50000), (2157/12500), (2389/20000), (32018619982456797340811252395708258295839825137668493/25820339356625201428112971742271523564558700000000000), ⟨(4608096369/10000000000), (1178963499/2500000000)⟩, ⟨(-216112262111193/250000000000000), (-173388842076363/500000000000000)⟩⟩,
   [⟨⟨(257/840), (49/160)⟩, [strip257Cell0, strip257Cell1, strip257Cell2, strip257Cell4, strip257Cell5]⟩,
    ⟨⟨(49/160), (103/336)⟩, [strip257Cell0, strip257Cell1, strip257Cell2, strip257Cell4, strip257Cell6]⟩,
    ⟨⟨(103/336), (1031/3360)⟩, [strip257Cell0, strip257Cell1, strip257Cell3, strip257Cell7, strip257Cell8]⟩,
    ⟨⟨(1031/3360), (43/140)⟩, [strip257Cell0, strip257Cell1, strip257Cell3, strip257Cell7, strip257Cell9]⟩]⟩

theorem strip257Box0_checked : strip257Box0.check 18 = true := by decide +kernel

def strip257Box1 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(-15051/20000), (16399/50000)⟩, (9397/50000), (90201/100000), (1363/3125), (8429/12500), (9397/50000), (12933/100000), (351498888641137357085265992682649314739479916800503/283726385960292820564540451361415700988900000000000), ⟨(4608096369/10000000000), (4724904587/10000000000)⟩, ⟨(-71114538938937/200000000000000), (77483710322213/500000000000000)⟩⟩,
   [⟨⟨(257/840), (122484948770993/400000000000000)⟩, [strip257Cell10, strip257Cell11, strip257Cell15, strip257Cell17, strip257Cell21, strip257Cell22]⟩,
    ⟨⟨(122484948770993/400000000000000), (49/160)⟩, [strip257Cell11, strip257Cell15, strip257Cell17, strip257Cell21, strip257Cell22]⟩,
    ⟨⟨(49/160), (103/336)⟩, [strip257Cell12, strip257Cell16, strip257Cell17, strip257Cell21, strip257Cell22]⟩,
    ⟨⟨(103/336), (1031/3360)⟩, [strip257Cell13, strip257Cell18, strip257Cell20, strip257Cell21, strip257Cell22]⟩,
    ⟨⟨(1031/3360), (43/140)⟩, [strip257Cell14, strip257Cell19, strip257Cell20, strip257Cell21, strip257Cell22]⟩]⟩

theorem strip257Box1_checked : strip257Box1.check 18 = true := by decide +kernel

def strip257Box2 : CountCover :=
  ⟨⟨⟨(257/840), (43/140)⟩, ⟨(32797/100000), (1459/1250)⟩, (9653/100000), (18969/20000), (35717/100000), (12101/20000), (9653/100000), (1721/25000), (2741688690788225755707943812752834722611791146149427/2202444243177254932314701868553322193779300000000000), ⟨(4608096369/10000000000), (934171077/2000000000)⟩, ⟨(151131736614093/1000000000000000), (1362955601343/2500000000000)⟩⟩,
   [⟨⟨(257/840), (43/140)⟩, [strip257Cell23, strip257Cell24]⟩]⟩

theorem strip257Box2_checked : strip257Box2.check 18 = true := by decide +kernel

def strip257Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip257Box0, strip257Box0_checked⟩,
   ⟨strip257Box1, strip257Box1_checked⟩,
   ⟨strip257Box2, strip257Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
