module

public import Step16.Cover.Strip233

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip233Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(233/840), (39/140)⟩, ⟨(-3/8), (-5/16)⟩, strip233From0.certified 0 (by decide +kernel)⟩

def strip233Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(233/840), (39/140)⟩, ⟨(-5/16), (-1/4)⟩, strip233From0.certified 1 (by decide +kernel)⟩

def strip233Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(233/840), (39/140)⟩, ⟨(-1/4), 0⟩, strip233From0.certified 2 (by decide +kernel)⟩

def strip233Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(233/840), (39/140)⟩, ⟨0, (1/16)⟩, strip233From0.certified 3 (by decide +kernel)⟩

def strip233Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(233/840), (467/1680)⟩, ⟨(1/16), (3/32)⟩, strip233From0.certified 4 (by decide +kernel)⟩

def strip233Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(467/1680), (39/140)⟩, ⟨(1/16), (3/32)⟩, strip233From0.certified 5 (by decide +kernel)⟩

def strip233Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(890663241383921/3200000000000000), (39/140)⟩, ⟨(3/32), (7/64)⟩, strip233From0.certified 6 (by decide +kernel)⟩

def strip233Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(233/840), (39/140)⟩, ⟨0, (1/4)⟩, strip233From0.certified 7 (by decide +kernel)⟩

def strip233Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(233/840), (39/140)⟩, ⟨(1/4), (1/2)⟩, strip233From0.certified 8 (by decide +kernel)⟩

def strip233Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From0.certified 9 (by decide +kernel)⟩

def strip233Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(233/840), (39/140)⟩, ⟨0, (1/8)⟩, strip233From0.certified 10 (by decide +kernel)⟩

def strip233Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(233/840), (39/140)⟩, ⟨(1/8), (3/16)⟩, strip233From0.certified 11 (by decide +kernel)⟩

def strip233Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(233/840), (39/140)⟩, ⟨(-13/16), (-3/4)⟩, strip233From0.certified 12 (by decide +kernel)⟩

def strip233Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From0.certified 13 (by decide +kernel)⟩

def strip233Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From0.certified 14 (by decide +kernel)⟩

def strip233Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(233/840), (39/140)⟩, ⟨0, (1/8)⟩, strip233From0.certified 15 (by decide +kernel)⟩

def strip233Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(233/840), (467/1680)⟩, ⟨(1/8), (5/32)⟩, strip233From16.certified 0 (by decide +kernel)⟩

def strip233Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(233/840), (311/1120)⟩, ⟨(5/32), (3/16)⟩, strip233From16.certified 1 (by decide +kernel)⟩

def strip233Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(311/1120), (467/1680)⟩, ⟨(5/32), (3/16)⟩, strip233From16.certified 2 (by decide +kernel)⟩

def strip233Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(467/1680), (39/140)⟩, ⟨(1/8), (5/32)⟩, strip233From16.certified 3 (by decide +kernel)⟩

def strip233Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(467/1680), (187/672)⟩, ⟨(5/32), (3/16)⟩, strip233From16.certified 4 (by decide +kernel)⟩

def strip233Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(187/672), (39/140)⟩, ⟨(5/32), (3/16)⟩, strip233From16.certified 5 (by decide +kernel)⟩

def strip233Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(233/840), (467/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip233From16.certified 6 (by decide +kernel)⟩

def strip233Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(467/1680), (39/140)⟩, ⟨(-13/16), (-3/4)⟩, strip233From16.certified 7 (by decide +kernel)⟩

def strip233Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(233/840), (39/140)⟩, ⟨(-3/4), (-1/2)⟩, strip233From16.certified 8 (by decide +kernel)⟩

def strip233Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), 0⟩, strip233From16.certified 9 (by decide +kernel)⟩

def strip233Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/2), (-3/8)⟩, strip233From16.certified 10 (by decide +kernel)⟩

def strip233Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(233/840), (39/140)⟩, ⟨(-3/8), (-5/16)⟩, strip233From16.certified 11 (by decide +kernel)⟩

def strip233Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(233/840), (467/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip233From16.certified 12 (by decide +kernel)⟩

def strip233Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(467/1680), (39/140)⟩, ⟨(-5/16), (-1/4)⟩, strip233From16.certified 13 (by decide +kernel)⟩

def strip233Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(233/840), (39/140)⟩, ⟨(-1/4), 0⟩, strip233From16.certified 14 (by decide +kernel)⟩

def strip233Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(233/840), (39/140)⟩, ⟨0, (1/2)⟩, strip233From16.certified 15 (by decide +kernel)⟩

def strip233Box0 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-34473/20000), (-80313/100000)⟩, (12003/50000), (86413/100000), (55581/100000), (16569/20000), (12003/50000), (15017/100000), (3153999845806366935416744986568681595279388070201/2418666910846049686705983817002795168870000000000), ⟨(895412217/2000000000), (929458203/2000000000)⟩, ⟨(-32041212632019/40000000000000), (-71913241383921/200000000000000)⟩⟩,
   [⟨⟨(233/840), (467/1680)⟩, [strip233Cell0, strip233Cell1, strip233Cell2, strip233Cell3, strip233Cell4]⟩,
    ⟨⟨(467/1680), (890663241383921/3200000000000000)⟩, [strip233Cell0, strip233Cell1, strip233Cell2, strip233Cell3, strip233Cell5]⟩,
    ⟨⟨(890663241383921/3200000000000000), (39/140)⟩, [strip233Cell0, strip233Cell1, strip233Cell2, strip233Cell3, strip233Cell5, strip233Cell6]⟩]⟩

theorem strip233Box0_checked : strip233Box0.check 16 = true := by decide +kernel

def strip233Box1 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-40157/50000), (17039/50000)⟩, (14547/100000), (91807/100000), (42079/100000), (4163/6250), (14547/100000), (1817/20000), (23918217608533149773715299906236609522963075368544454177851/18108345127842559953140512630848078906678093861195000000000), ⟨(895412217/2000000000), (2291622039/5000000000)⟩, ⟨(-92024666220123/250000000000000), (39046947922521/250000000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell7, strip233Cell8, strip233Cell9]⟩]⟩

theorem strip233Box1_checked : strip233Box1.check 16 = true := by decide +kernel

def strip233Box2 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-40157/50000), (17039/50000)⟩, (4291/25000), (45199/50000), (45861/100000), (70629/100000), (4291/25000), (667/6250), (11060911696490673214936848841990397414078211855988608584142793/8399499740394151566635775104235342652614987195901110000000000), ⟨(895412217/2000000000), (287565813/625000000)⟩, ⟨(-11547780352641/31250000000000), (4899833887707/31250000000000)⟩⟩,
   [⟨⟨(233/840), (39/140)⟩, [strip233Cell10, strip233Cell11, strip233Cell12, strip233Cell13, strip233Cell14]⟩]⟩

theorem strip233Box2_checked : strip233Box2.check 16 = true := by decide +kernel

def strip233Box3 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(-40157/50000), (17039/50000)⟩, (10679/50000), (5523/6250), (4509/10000), (4819/6250), (10679/50000), (527/4000), (12961/9600), ⟨(895412217/2000000000), (46294507/100000000)⟩, ⟨(-1859048517599/5000000000000), (788812104773/5000000000000)⟩⟩,
   [⟨⟨(233/840), (311/1120)⟩, [strip233Cell15, strip233Cell16, strip233Cell17, strip233Cell22, strip233Cell24, strip233Cell25]⟩,
    ⟨⟨(311/1120), (467/1680)⟩, [strip233Cell15, strip233Cell16, strip233Cell18, strip233Cell22, strip233Cell24, strip233Cell25]⟩,
    ⟨⟨(467/1680), (187/672)⟩, [strip233Cell15, strip233Cell19, strip233Cell20, strip233Cell23, strip233Cell24, strip233Cell25]⟩,
    ⟨⟨(187/672), (39/140)⟩, [strip233Cell15, strip233Cell19, strip233Cell21, strip233Cell23, strip233Cell24, strip233Cell25]⟩]⟩

theorem strip233Box3_checked : strip233Box3.check 16 = true := by decide +kernel

def strip233Box4 : CountCover :=
  ⟨⟨⟨(233/840), (39/140)⟩, ⟨(34077/100000), (37117/25000)⟩, (6773/25000), (42179/50000), (58131/100000), (21241/25000), (6773/25000), (17259/100000), (3887652376226113835206846286905657471364075365931/2990362922136347221366759537080824734432500000000), ⟨(895412217/2000000000), (1166999057/2500000000)⟩, ⟨(30512962118709/200000000000000), (43315503998669/62500000000000)⟩⟩,
   [⟨⟨(233/840), (467/1680)⟩, [strip233Cell26, strip233Cell27, strip233Cell28, strip233Cell30, strip233Cell31]⟩,
    ⟨⟨(467/1680), (39/140)⟩, [strip233Cell26, strip233Cell27, strip233Cell29, strip233Cell30, strip233Cell31]⟩]⟩

theorem strip233Box4_checked : strip233Box4.check 16 = true := by decide +kernel

def strip233Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip233Box0, strip233Box0_checked⟩,
   ⟨strip233Box1, strip233Box1_checked⟩,
   ⟨strip233Box2, strip233Box2_checked⟩,
   ⟨strip233Box3, strip233Box3_checked⟩,
   ⟨strip233Box4, strip233Box4_checked⟩]

end Sharp.Step16.CountPlacement
