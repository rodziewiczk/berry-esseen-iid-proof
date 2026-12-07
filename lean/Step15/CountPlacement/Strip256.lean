module

public import Step15.Cover.Strip256

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip256Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From0.certified 0 (by decide +kernel)⟩

def strip256Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(32/105), (257/840)⟩, ⟨0, (1/16)⟩, strip256From0.certified 1 (by decide +kernel)⟩

def strip256Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(32/105), (171/560)⟩, ⟨(1/16), (1/8)⟩, strip256From0.certified 2 (by decide +kernel)⟩

def strip256Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(171/560), (257/840)⟩, ⟨(1/16), (1/8)⟩, strip256From0.certified 3 (by decide +kernel)⟩

def strip256Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(32/105), (171/560)⟩, ⟨(1/8), (3/16)⟩, strip256From0.certified 4 (by decide +kernel)⟩

def strip256Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(171/560), (257/840)⟩, ⟨(1/8), (5/32)⟩, strip256From0.certified 5 (by decide +kernel)⟩

def strip256Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(171/560), (1027/3360)⟩, ⟨(5/32), (3/16)⟩, strip256From0.certified 6 (by decide +kernel)⟩

def strip256Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(1027/3360), (257/840)⟩, ⟨(5/32), (3/16)⟩, strip256From0.certified 7 (by decide +kernel)⟩

def strip256Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(32/105), (257/840)⟩, ⟨(-13/16), (-3/4)⟩, strip256From0.certified 8 (by decide +kernel)⟩

def strip256Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From0.certified 9 (by decide +kernel)⟩

def strip256Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(32/105), (257/840)⟩, ⟨0, (1/16)⟩, strip256From0.certified 10 (by decide +kernel)⟩

def strip256Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(32/105), (171/560)⟩, ⟨(1/16), (1/8)⟩, strip256From0.certified 11 (by decide +kernel)⟩

def strip256Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(171/560), (257/840)⟩, ⟨(1/16), (1/8)⟩, strip256From0.certified 12 (by decide +kernel)⟩

def strip256Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(32/105), (171/560)⟩, ⟨(1/8), (3/16)⟩, strip256From0.certified 13 (by decide +kernel)⟩

def strip256Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(171/560), (257/840)⟩, ⟨(1/8), (3/16)⟩, strip256From0.certified 14 (by decide +kernel)⟩

def strip256Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(32/105), (257/840)⟩, ⟨(-13/16), (-3/4)⟩, strip256From0.certified 15 (by decide +kernel)⟩

def strip256Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(32/105), (257/840)⟩, ⟨(-13/16), (-3/4)⟩, strip256From16.certified 0 (by decide +kernel)⟩

def strip256Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From16.certified 1 (by decide +kernel)⟩

def strip256Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From16.certified 2 (by decide +kernel)⟩

def strip256Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(32/105), (257/840)⟩, ⟨(-13/16), (-3/4)⟩, strip256From16.certified 3 (by decide +kernel)⟩

def strip256Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From16.certified 4 (by decide +kernel)⟩

def strip256Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From16.certified 5 (by decide +kernel)⟩

def strip256Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(32/105), (171/560)⟩, ⟨(-13/16), (-3/4)⟩, strip256From16.certified 6 (by decide +kernel)⟩

def strip256Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(171/560), (257/840)⟩, ⟨(-13/16), (-3/4)⟩, strip256From16.certified 7 (by decide +kernel)⟩

def strip256Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From16.certified 8 (by decide +kernel)⟩

def strip256Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From16.certified 9 (by decide +kernel)⟩

def strip256Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(32/105), (683/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip256From16.certified 10 (by decide +kernel)⟩

def strip256Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(683/2240), (205/672)⟩, ⟨(-13/16), (-51/64)⟩, strip256From16.certified 11 (by decide +kernel)⟩

def strip256Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(32/105), (205/672)⟩, ⟨(-51/64), (-25/32)⟩, strip256From16.certified 12 (by decide +kernel)⟩

def strip256Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(205/672), (1144292617942729/3750000000000000)⟩, ⟨(-13/16), (-51/64)⟩, strip256From16.certified 13 (by decide +kernel)⟩

def strip256Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(205/672), (171/560)⟩, ⟨(-51/64), (-25/32)⟩, strip256From16.certified 14 (by decide +kernel)⟩

def strip256Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(32/105), (171/560)⟩, ⟨(-25/32), (-3/4)⟩, strip256From16.certified 15 (by decide +kernel)⟩

def strip256Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(171/560), (1027/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip256From32.certified 0 (by decide +kernel)⟩

def strip256Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(1027/3360), (257/840)⟩, ⟨(-51/64), (-25/32)⟩, strip256From32.certified 1 (by decide +kernel)⟩

def strip256Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(171/560), (257/840)⟩, ⟨(-25/32), (-3/4)⟩, strip256From32.certified 2 (by decide +kernel)⟩

def strip256Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From32.certified 3 (by decide +kernel)⟩

def strip256Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From32.certified 4 (by decide +kernel)⟩

def strip256Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(32/105), (257/840)⟩, ⟨(-3/4), (-1/2)⟩, strip256From32.certified 5 (by decide +kernel)⟩

def strip256Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From32.certified 6 (by decide +kernel)⟩

def strip256Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/2), 0⟩, strip256From32.certified 7 (by decide +kernel)⟩

def strip256Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(32/105), (257/840)⟩, ⟨0, (1/2)⟩, strip256From32.certified 8 (by decide +kernel)⟩

def strip256Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(32/105), (257/840)⟩, ⟨(-1/4), 0⟩, strip256From32.certified 9 (by decide +kernel)⟩

def strip256Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(32/105), (257/840)⟩, ⟨0, (1/2)⟩, strip256From32.certified 10 (by decide +kernel)⟩

def strip256Box0 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-41333/25000), (-19687/25000)⟩, (8819/50000), (44463/50000), (47841/100000), (73681/100000), (8819/50000), (12677/100000), (51002047176992640890859694458727821510964374258945218669203/40985770050385932581720978294737165956164159062890000000000), ⟨(1150766283/2500000000), (1183491097/2500000000)⟩, ⟨(-48917237512301/62500000000000), (-22655135813421/62500000000000)⟩⟩,
   [⟨⟨(32/105), (171/560)⟩, [strip256Cell0, strip256Cell1, strip256Cell2, strip256Cell4, strip256Cell8]⟩,
    ⟨⟨(171/560), (1027/3360)⟩, [strip256Cell0, strip256Cell1, strip256Cell3, strip256Cell5, strip256Cell6, strip256Cell8]⟩,
    ⟨⟨(1027/3360), (257/840)⟩, [strip256Cell0, strip256Cell1, strip256Cell3, strip256Cell5, strip256Cell7, strip256Cell8]⟩]⟩

theorem strip256Box0_checked : strip256Box0.check 15 = true := by decide +kernel

def strip256Box1 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-31999/20000), (-19687/25000)⟩, (4299/25000), (11163/12500), (4679/10000), (18063/25000), (4299/25000), (5903/50000), (110358449951473033016219683063877339003245153217902705298026957/88987397796352086813026610792092342370724220295578200000000000), ⟨(1150766283/2500000000), (4730851103/10000000000)⟩, ⟨(-151382504444897/200000000000000), (-22655135813421/62500000000000)⟩⟩,
   [⟨⟨(32/105), (171/560)⟩, [strip256Cell9, strip256Cell10, strip256Cell11, strip256Cell13, strip256Cell15]⟩,
    ⟨⟨(171/560), (257/840)⟩, [strip256Cell9, strip256Cell10, strip256Cell12, strip256Cell14, strip256Cell15]⟩]⟩

theorem strip256Box1_checked : strip256Box1.check 15 = true := by decide +kernel

def strip256Box2 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (3823/25000), (903/1000), (41801/100000), (657/1000), (3823/25000), (338/3125), (4332381584570828280518832584007613092036956272032411328639/3478970586312030403317719270000103983069909042650000000000), ⟨(1150766283/2500000000), (4717416541/10000000000)⟩, ⟨(-371491835187209/1000000000000000), (184436834503477/1000000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell16, strip256Cell17, strip256Cell18]⟩]⟩

theorem strip256Box2_checked : strip256Box2.check 15 = true := by decide +kernel

def strip256Box3 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (20869/100000), (21691/25000), (2523/5000), (121/160), (20869/100000), (7597/50000), (42083/32000), ⟨(1150766283/2500000000), (475666047/1000000000)⟩, ⟨(-37458225535203/100000000000000), (18597115439559/100000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell19, strip256Cell20, strip256Cell21]⟩]⟩

theorem strip256Box3_checked : strip256Box3.check 15 = true := by decide +kernel

def strip256Box4 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (9249/50000), (44173/50000), (47673/100000), (14461/20000), (9249/50000), (13159/100000), (5241817221222508341315930229456792127580549546543217530301849/4216955590760580619044938252924228852970229203038775000000000), ⟨(1150766283/2500000000), (94800321/200000000)⟩, ⟨(-7465430478429/20000000000000), (3706408150137/20000000000000)⟩⟩,
   [⟨⟨(32/105), (171/560)⟩, [strip256Cell22, strip256Cell24, strip256Cell25]⟩,
    ⟨⟨(171/560), (257/840)⟩, [strip256Cell23, strip256Cell24, strip256Cell25]⟩]⟩

theorem strip256Box4_checked : strip256Box4.check 15 = true := by decide +kernel

def strip256Box5 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-78749/100000), (-49287/100000)⟩, (19897/100000), (21957/25000), (8379/20000), (36693/50000), (19897/100000), (1699/12500), (119527/96000), ⟨(1150766283/2500000000), (1187461021/2500000000)⟩, ⟨(-93511367942729/250000000000000), (-56717817790221/250000000000000)⟩⟩,
   [⟨⟨(32/105), (683/2240)⟩, [strip256Cell26, strip256Cell28, strip256Cell31, strip256Cell35]⟩,
    ⟨⟨(683/2240), (205/672)⟩, [strip256Cell27, strip256Cell28, strip256Cell31, strip256Cell35]⟩,
    ⟨⟨(205/672), (1144292617942729/3750000000000000)⟩, [strip256Cell29, strip256Cell30, strip256Cell31, strip256Cell35]⟩,
    ⟨⟨(1144292617942729/3750000000000000), (171/560)⟩, [strip256Cell30, strip256Cell31, strip256Cell35]⟩,
    ⟨⟨(171/560), (1027/3360)⟩, [strip256Cell32, strip256Cell34, strip256Cell35]⟩,
    ⟨⟨(1027/3360), (257/840)⟩, [strip256Cell33, strip256Cell34, strip256Cell35]⟩]⟩

theorem strip256Box5_checked : strip256Box5.check 15 = true := by decide +kernel

def strip256Box6 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-6161/12500), (-9913/50000)⟩, (20099/100000), (43843/50000), (20793/50000), (911/1250), (20099/100000), (1373/10000), (119527/96000), ⟨(1150766283/2500000000), (4751261463/10000000000)⟩, ⟨(-29272521873543/125000000000000), (-11407546163379/125000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell36]⟩]⟩

theorem strip256Box6_checked : strip256Box6.check 15 = true := by decide +kernel

def strip256Box7 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(-19827/100000), (39097/100000)⟩, (19167/100000), (5513/6250), (40871/100000), (14381/20000), (19167/100000), (13101/100000), (119527/96000), ⟨(1150766283/2500000000), (4744718343/10000000000)⟩, ⟨(-94073530586661/1000000000000000), (185504253056271/1000000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell37, strip256Cell38]⟩]⟩

theorem strip256Box7_checked : strip256Box7.check 15 = true := by decide +kernel

def strip256Box8 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(4887/12500), (14589/10000)⟩, (8301/50000), (44801/50000), (46533/100000), (14401/20000), (8301/50000), (11861/100000), (17921725952512059306917748977900960655820906629686654216317981/14398629248723152434736375034139214938628001554445100000000000), ⟨(1150766283/2500000000), (4726663957/10000000000)⟩, ⟨(5623794825021/31250000000000), (68957300468673/100000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell39, strip256Cell40]⟩]⟩

theorem strip256Box8_checked : strip256Box8.check 15 = true := by decide +kernel

def strip256Box9 : CountCover :=
  ⟨⟨⟨(32/105), (257/840)⟩, ⟨(4887/12500), (149683/100000)⟩, (5031/25000), (21847/25000), (12481/25000), (121/160), (5031/25000), (13849/100000), (249650914957310303001415650869170424199575521179975294007441/201848362335382896126138507830480469443204059204920000000000), ⟨(1150766283/2500000000), (1187859213/2500000000)⟩, ⟨(5623794825021/31250000000000), (177802330579479/250000000000000)⟩⟩,
   [⟨⟨(32/105), (257/840)⟩, [strip256Cell41, strip256Cell42]⟩]⟩

theorem strip256Box9_checked : strip256Box9.check 15 = true := by decide +kernel

def strip256Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip256Box0, strip256Box0_checked⟩,
   ⟨strip256Box1, strip256Box1_checked⟩,
   ⟨strip256Box2, strip256Box2_checked⟩,
   ⟨strip256Box3, strip256Box3_checked⟩,
   ⟨strip256Box4, strip256Box4_checked⟩,
   ⟨strip256Box5, strip256Box5_checked⟩,
   ⟨strip256Box6, strip256Box6_checked⟩,
   ⟨strip256Box7, strip256Box7_checked⟩,
   ⟨strip256Box8, strip256Box8_checked⟩,
   ⟨strip256Box9, strip256Box9_checked⟩]

end Sharp.Step15.CountPlacement
