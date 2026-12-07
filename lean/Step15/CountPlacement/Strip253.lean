module

public import Step15.Cover.Strip253

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip253Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 0 (by decide +kernel)⟩

def strip253Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(253/840), (127/420)⟩, ⟨0, (1/16)⟩, strip253From0.certified 1 (by decide +kernel)⟩

def strip253Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(253/840), (169/560)⟩, ⟨(1/16), (1/8)⟩, strip253From0.certified 2 (by decide +kernel)⟩

def strip253Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(169/560), (127/420)⟩, ⟨(1/16), (1/8)⟩, strip253From0.certified 3 (by decide +kernel)⟩

def strip253Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(253/840), (169/560)⟩, ⟨(1/8), (5/32)⟩, strip253From0.certified 4 (by decide +kernel)⟩

def strip253Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(253/840), (1013/3360)⟩, ⟨(5/32), (3/16)⟩, strip253From0.certified 5 (by decide +kernel)⟩

def strip253Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(1013/3360), (169/560)⟩, ⟨(5/32), (3/16)⟩, strip253From0.certified 6 (by decide +kernel)⟩

def strip253Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(169/560), (127/420)⟩, ⟨(1/8), (5/32)⟩, strip253From0.certified 7 (by decide +kernel)⟩

def strip253Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(169/560), (29/96)⟩, ⟨(5/32), (3/16)⟩, strip253From0.certified 8 (by decide +kernel)⟩

def strip253Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(29/96), (127/420)⟩, ⟨(5/32), (11/64)⟩, strip253From0.certified 9 (by decide +kernel)⟩

def strip253Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1133287842740077/3750000000000000), (127/420)⟩, ⟨(-53/64), (-13/16)⟩, strip253From0.certified 10 (by decide +kernel)⟩

def strip253Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From0.certified 11 (by decide +kernel)⟩

def strip253Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(253/840), (127/420)⟩, ⟨0, (1/16)⟩, strip253From0.certified 12 (by decide +kernel)⟩

def strip253Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(253/840), (169/560)⟩, ⟨(1/16), (1/8)⟩, strip253From0.certified 13 (by decide +kernel)⟩

def strip253Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(169/560), (127/420)⟩, ⟨(1/16), (1/8)⟩, strip253From0.certified 14 (by decide +kernel)⟩

def strip253Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(253/840), (169/560)⟩, ⟨(1/8), (3/16)⟩, strip253From0.certified 15 (by decide +kernel)⟩

def strip253Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(169/560), (127/420)⟩, ⟨(1/8), (5/32)⟩, strip253From16.certified 0 (by decide +kernel)⟩

def strip253Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(169/560), (29/96)⟩, ⟨(5/32), (3/16)⟩, strip253From16.certified 1 (by decide +kernel)⟩

def strip253Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(29/96), (127/420)⟩, ⟨(5/32), (3/16)⟩, strip253From16.certified 2 (by decide +kernel)⟩

def strip253Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(253/840), (169/560)⟩, ⟨(1/8), (3/16)⟩, strip253From16.certified 3 (by decide +kernel)⟩

def strip253Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(169/560), (127/420)⟩, ⟨(1/8), (3/16)⟩, strip253From16.certified 4 (by decide +kernel)⟩

def strip253Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(253/840), (127/420)⟩, ⟨(-13/16), (-3/4)⟩, strip253From16.certified 5 (by decide +kernel)⟩

def strip253Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(253/840), (127/420)⟩, ⟨(-3/4), (-1/2)⟩, strip253From16.certified 6 (by decide +kernel)⟩

def strip253Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From16.certified 7 (by decide +kernel)⟩

def strip253Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(253/840), (169/560)⟩, ⟨(1/8), (3/16)⟩, strip253From16.certified 8 (by decide +kernel)⟩

def strip253Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(169/560), (127/420)⟩, ⟨(1/8), (3/16)⟩, strip253From16.certified 9 (by decide +kernel)⟩

def strip253Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(253/840), (127/420)⟩, ⟨(-13/16), (-3/4)⟩, strip253From16.certified 10 (by decide +kernel)⟩

def strip253Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(253/840), (127/420)⟩, ⟨(-3/4), (-1/2)⟩, strip253From16.certified 11 (by decide +kernel)⟩

def strip253Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From16.certified 12 (by decide +kernel)⟩

def strip253Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(253/840), (169/560)⟩, ⟨(1/8), (3/16)⟩, strip253From16.certified 13 (by decide +kernel)⟩

def strip253Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(169/560), (754702305839539/2500000000000000)⟩, ⟨(1/8), (5/32)⟩, strip253From16.certified 14 (by decide +kernel)⟩

def strip253Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(169/560), (29/96)⟩, ⟨(5/32), (3/16)⟩, strip253From16.certified 15 (by decide +kernel)⟩

def strip253Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(29/96), (127/420)⟩, ⟨(5/32), (3/16)⟩, strip253From32.certified 0 (by decide +kernel)⟩

def strip253Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(253/840), (169/560)⟩, ⟨(-13/16), (-3/4)⟩, strip253From32.certified 1 (by decide +kernel)⟩

def strip253Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(169/560), (127/420)⟩, ⟨(-13/16), (-3/4)⟩, strip253From32.certified 2 (by decide +kernel)⟩

def strip253Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(253/840), (127/420)⟩, ⟨(-3/4), (-1/2)⟩, strip253From32.certified 3 (by decide +kernel)⟩

def strip253Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From32.certified 4 (by decide +kernel)⟩

def strip253Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(253/840), (169/560)⟩, ⟨(1/8), (5/32)⟩, strip253From32.certified 5 (by decide +kernel)⟩

def strip253Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(253/840), (1013/3360)⟩, ⟨(5/32), (3/16)⟩, strip253From32.certified 6 (by decide +kernel)⟩

def strip253Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(1013/3360), (169/560)⟩, ⟨(5/32), (3/16)⟩, strip253From32.certified 7 (by decide +kernel)⟩

def strip253Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(169/560), (4529205612149329/15000000000000000)⟩, ⟨(1/8), (5/32)⟩, strip253From32.certified 8 (by decide +kernel)⟩

def strip253Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(169/560), (29/96)⟩, ⟨(5/32), (3/16)⟩, strip253From32.certified 9 (by decide +kernel)⟩

def strip253Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(29/96), (127/420)⟩, ⟨(5/32), (11/64)⟩, strip253From32.certified 10 (by decide +kernel)⟩

def strip253Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(29/96), (677/2240)⟩, ⟨(11/64), (3/16)⟩, strip253From32.certified 11 (by decide +kernel)⟩

def strip253Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(677/2240), (4063/13440)⟩, ⟨(11/64), (3/16)⟩, strip253From32.certified 12 (by decide +kernel)⟩

def strip253Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(4063/13440), (127/420)⟩, ⟨(11/64), (3/16)⟩, strip253From32.certified 13 (by decide +kernel)⟩

def strip253Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(253/840), (135/448)⟩, ⟨(-13/16), (-51/64)⟩, strip253From32.certified 14 (by decide +kernel)⟩

def strip253Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(135/448), (1013/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip253From32.certified 15 (by decide +kernel)⟩

def strip253Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(253/840), (1013/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip253From48.certified 0 (by decide +kernel)⟩

def strip253Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(1013/3360), (2027/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip253From48.certified 1 (by decide +kernel)⟩

def strip253Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(2027/6720), (169/560)⟩, ⟨(-13/16), (-51/64)⟩, strip253From48.certified 2 (by decide +kernel)⟩

def strip253Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(1013/3360), (169/560)⟩, ⟨(-51/64), (-25/32)⟩, strip253From48.certified 3 (by decide +kernel)⟩

def strip253Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(253/840), (169/560)⟩, ⟨(-25/32), (-3/4)⟩, strip253From48.certified 4 (by decide +kernel)⟩

def strip253Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(169/560), (2029/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip253From48.certified 5 (by decide +kernel)⟩

def strip253Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(2029/6720), (29/96)⟩, ⟨(-13/16), (-51/64)⟩, strip253From48.certified 6 (by decide +kernel)⟩

def strip253Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(169/560), (29/96)⟩, ⟨(-51/64), (-25/32)⟩, strip253From48.certified 7 (by decide +kernel)⟩

def strip253Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(29/96), (677/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip253From48.certified 8 (by decide +kernel)⟩

def strip253Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(677/2240), (4063/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip253From48.certified 9 (by decide +kernel)⟩

def strip253Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(4063/13440), (127/420)⟩, ⟨(-13/16), (-51/64)⟩, strip253From48.certified 10 (by decide +kernel)⟩

def strip253Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(29/96), (127/420)⟩, ⟨(-51/64), (-25/32)⟩, strip253From48.certified 11 (by decide +kernel)⟩

def strip253Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(169/560), (127/420)⟩, ⟨(-25/32), (-3/4)⟩, strip253From48.certified 12 (by decide +kernel)⟩

def strip253Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(253/840), (127/420)⟩, ⟨(-3/4), (-1/2)⟩, strip253From48.certified 13 (by decide +kernel)⟩

def strip253Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(253/840), (127/420)⟩, ⟨(-3/4), (-1/2)⟩, strip253From48.certified 14 (by decide +kernel)⟩

def strip253Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(253/840), (127/420)⟩, ⟨(-3/4), (-1/2)⟩, strip253From48.certified 15 (by decide +kernel)⟩

def strip253Cell64 : CountRectangle :=
  ⟨64, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From64.certified 0 (by decide +kernel)⟩

def strip253Cell65 : CountRectangle :=
  ⟨65, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), 0⟩, strip253From64.certified 1 (by decide +kernel)⟩

def strip253Cell66 : CountRectangle :=
  ⟨66, 5, ⟨(253/840), (127/420)⟩, ⟨0, (1/2)⟩, strip253From64.certified 2 (by decide +kernel)⟩

def strip253Cell67 : CountRectangle :=
  ⟨67, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/2), (-1/4)⟩, strip253From64.certified 3 (by decide +kernel)⟩

def strip253Cell68 : CountRectangle :=
  ⟨68, 5, ⟨(253/840), (127/420)⟩, ⟨(-1/4), 0⟩, strip253From64.certified 4 (by decide +kernel)⟩

def strip253Cell69 : CountRectangle :=
  ⟨69, 5, ⟨(253/840), (127/420)⟩, ⟨0, (1/2)⟩, strip253From64.certified 5 (by decide +kernel)⟩

def strip253Box0 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-167689/100000), (-19687/25000)⟩, (18801/100000), (88231/100000), (1237/2500), (75781/100000), (18801/100000), (13409/100000), (9205820108469445933795696689352759420934166218507856412482859/7350065946156329015139203733438889840895759591227800000000000), ⟨(4587752971/10000000000), (4727374663/10000000000)⟩, ⟨(-792728729863807/1000000000000000), (-90319092740077/250000000000000)⟩⟩,
   [⟨⟨(253/840), (1013/3360)⟩, [strip253Cell0, strip253Cell1, strip253Cell2, strip253Cell4, strip253Cell5]⟩,
    ⟨⟨(1013/3360), (169/560)⟩, [strip253Cell0, strip253Cell1, strip253Cell2, strip253Cell4, strip253Cell6]⟩,
    ⟨⟨(169/560), (29/96)⟩, [strip253Cell0, strip253Cell1, strip253Cell3, strip253Cell7, strip253Cell8]⟩,
    ⟨⟨(29/96), (1133287842740077/3750000000000000)⟩, [strip253Cell0, strip253Cell1, strip253Cell3, strip253Cell7, strip253Cell9]⟩,
    ⟨⟨(1133287842740077/3750000000000000), (127/420)⟩, [strip253Cell0, strip253Cell1, strip253Cell3, strip253Cell7, strip253Cell9, strip253Cell10]⟩]⟩

theorem strip253Box0_checked : strip253Box0.check 15 = true := by decide +kernel

def strip253Box1 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-162641/100000), (-19687/25000)⟩, (18307/100000), (88659/100000), (24183/50000), (14847/20000), (18307/100000), (311/2500), (2096310763685935906167494551803279547790606972928226675629991/1679911996523925751909599459387978206046628706424700000000000), ⟨(4587752971/10000000000), (4723890121/10000000000)⟩, ⟨(-768298213169561/1000000000000000), (-90319092740077/250000000000000)⟩⟩,
   [⟨⟨(253/840), (169/560)⟩, [strip253Cell11, strip253Cell12, strip253Cell13, strip253Cell15]⟩,
    ⟨⟨(169/560), (29/96)⟩, [strip253Cell11, strip253Cell12, strip253Cell14, strip253Cell16, strip253Cell17]⟩,
    ⟨⟨(29/96), (127/420)⟩, [strip253Cell11, strip253Cell12, strip253Cell14, strip253Cell16, strip253Cell18]⟩]⟩

theorem strip253Box1_checked : strip253Box1.check 15 = true := by decide +kernel

def strip253Box2 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-78749/100000), (39097/100000)⟩, (16233/100000), (22457/25000), (44259/100000), (68939/100000), (16233/100000), (2841/25000), (482370056504698237832340387198779037116942925895879572767269067/384809468520773076226469646882446954950728540268962900000000000), ⟨(4587752971/10000000000), (94184651/200000000)⟩, ⟨(-7416947081599/20000000000000), (3682337300147/20000000000000)⟩⟩,
   [⟨⟨(253/840), (169/560)⟩, [strip253Cell19, strip253Cell21, strip253Cell22, strip253Cell23]⟩,
    ⟨⟨(169/560), (127/420)⟩, [strip253Cell20, strip253Cell21, strip253Cell22, strip253Cell23]⟩]⟩

theorem strip253Box2_checked : strip253Box2.check 15 = true := by decide +kernel

def strip253Box3 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-78749/100000), (39097/100000)⟩, (1069/5000), (8657/10000), (3211/6250), (76713/100000), (1069/5000), (3069/20000), (12961/9600), ⟨(4587752971/10000000000), (949104937/2000000000)⟩, ⟨(-74741064683813/200000000000000), (37107155721889/200000000000000)⟩⟩,
   [⟨⟨(253/840), (169/560)⟩, [strip253Cell24, strip253Cell26, strip253Cell27, strip253Cell28]⟩,
    ⟨⟨(169/560), (127/420)⟩, [strip253Cell25, strip253Cell26, strip253Cell27, strip253Cell28]⟩]⟩

theorem strip253Box3_checked : strip253Box3.check 15 = true := by decide +kernel

def strip253Box4 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-78749/100000), (39097/100000)⟩, (18239/100000), (88589/100000), (47507/100000), (2248/3125), (18239/100000), (3187/25000), (8050161705046031095449856888555266945055768341448587460031/6431473140260394117551157859783410716281558417324500000000), ⟨(4587752971/10000000000), (2361705133/5000000000)⟩, ⟨(-185981917518617/500000000000000), (92335585584901/500000000000000)⟩⟩,
   [⟨⟨(253/840), (169/560)⟩, [strip253Cell29, strip253Cell33, strip253Cell35, strip253Cell36]⟩,
    ⟨⟨(169/560), (754702305839539/2500000000000000)⟩, [strip253Cell30, strip253Cell31, strip253Cell34, strip253Cell35, strip253Cell36]⟩,
    ⟨⟨(754702305839539/2500000000000000), (29/96)⟩, [strip253Cell31, strip253Cell34, strip253Cell35, strip253Cell36]⟩,
    ⟨⟨(29/96), (127/420)⟩, [strip253Cell32, strip253Cell34, strip253Cell35, strip253Cell36]⟩]⟩

theorem strip253Box4_checked : strip253Box4.check 15 = true := by decide +kernel

def strip253Box5 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-78749/100000), (-49287/100000)⟩, (10013/50000), (87773/100000), (10503/25000), (7303/10000), (10013/50000), (13511/100000), (26096873727098167119716417546027350275642011967076294958341055031503527/20932437575210125520705390432619310234488187854019499022927150000000000), ⟨(4587752971/10000000000), (4736004421/10000000000)⟩, ⟨(-372955612149329/1000000000000000), (-226116580681677/1000000000000000)⟩⟩,
   [⟨⟨(253/840), (135/448)⟩, [strip253Cell37, strip253Cell38, strip253Cell46, strip253Cell48, strip253Cell52, strip253Cell61]⟩,
    ⟨⟨(135/448), (1013/3360)⟩, [strip253Cell37, strip253Cell38, strip253Cell47, strip253Cell48, strip253Cell52, strip253Cell61]⟩,
    ⟨⟨(1013/3360), (2027/6720)⟩, [strip253Cell37, strip253Cell39, strip253Cell49, strip253Cell51, strip253Cell52, strip253Cell61]⟩,
    ⟨⟨(2027/6720), (169/560)⟩, [strip253Cell37, strip253Cell39, strip253Cell50, strip253Cell51, strip253Cell52, strip253Cell61]⟩,
    ⟨⟨(169/560), (2029/6720)⟩, [strip253Cell40, strip253Cell41, strip253Cell53, strip253Cell55, strip253Cell60, strip253Cell61]⟩,
    ⟨⟨(2029/6720), (4529205612149329/15000000000000000)⟩, [strip253Cell40, strip253Cell41, strip253Cell54, strip253Cell55, strip253Cell60, strip253Cell61]⟩,
    ⟨⟨(4529205612149329/15000000000000000), (29/96)⟩, [strip253Cell41, strip253Cell54, strip253Cell55, strip253Cell60, strip253Cell61]⟩,
    ⟨⟨(29/96), (677/2240)⟩, [strip253Cell42, strip253Cell43, strip253Cell56, strip253Cell59, strip253Cell60, strip253Cell61]⟩,
    ⟨⟨(677/2240), (4063/13440)⟩, [strip253Cell42, strip253Cell44, strip253Cell57, strip253Cell59, strip253Cell60, strip253Cell61]⟩,
    ⟨⟨(4063/13440), (127/420)⟩, [strip253Cell42, strip253Cell45, strip253Cell58, strip253Cell59, strip253Cell60, strip253Cell61]⟩]⟩

theorem strip253Box5_checked : strip253Box5.check 15 = true := by decide +kernel

def strip253Box6 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-6161/12500), (-9913/50000)⟩, (4037/20000), (87657/100000), (20849/50000), (14503/20000), (4037/20000), (13619/100000), (77740760745938741152199508599306568964736593860865553533405445358806029/62361671728872092437485750612730294826621412214826963881984800000000000), ⟨(4587752971/10000000000), (37896987/80000000)⟩, ⟨(-233483336907/1000000000000), (-45478395201523/500000000000000)⟩⟩,
   [⟨⟨(253/840), (127/420)⟩, [strip253Cell62]⟩]⟩

theorem strip253Box6_checked : strip253Box6.check 15 = true := by decide +kernel

def strip253Box7 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(-19827/100000), (39097/100000)⟩, (973/5000), (17617/20000), (20753/50000), (72143/100000), (973/5000), (1641/12500), (9582106388761256345308369728613105681569455786801522674968440389621/7683510937087797934340643971400334192100334211357636856362500000000), ⟨(4587752971/10000000000), (1183004769/2500000000)⟩, ⟨(-23455435554963/250000000000000), (46251937453593/250000000000000)⟩⟩,
   [⟨⟨(253/840), (127/420)⟩, [strip253Cell63, strip253Cell64]⟩]⟩

theorem strip253Box7_checked : strip253Box7.check 15 = true := by decide +kernel

def strip253Box8 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(4887/12500), (30661/20000)⟩, (18099/100000), (887/1000), (6077/12500), (37327/50000), (18099/100000), (3213/25000), (520040249618790854907063864018784363379928281725107930931502867/415126793930821444581655185768196954857534503486885400000000000), ⟨(4587752971/10000000000), (147575693/312500000)⟩, ⟨(22420348769277/125000000000000), (4524818323073/6250000000000)⟩⟩,
   [⟨⟨(253/840), (127/420)⟩, [strip253Cell65, strip253Cell66]⟩]⟩

theorem strip253Box8_checked : strip253Box8.check 15 = true := by decide +kernel

def strip253Box9 : CountCover :=
  ⟨⟨⟨(253/840), (127/420)⟩, ⟨(4887/12500), (156941/100000)⟩, (11473/50000), (5343/6250), (53531/100000), (80041/100000), (11473/50000), (15889/100000), (23599660225818828895025184557066851525884080781755770520235023/18981342371012980443843463072188371503639955930789350000000000), ⟨(4587752971/10000000000), (1189127951/2500000000)⟩, ⟨(22420348769277/125000000000000), (186622929757891/250000000000000)⟩⟩,
   [⟨⟨(253/840), (127/420)⟩, [strip253Cell67, strip253Cell68, strip253Cell69]⟩]⟩

theorem strip253Box9_checked : strip253Box9.check 15 = true := by decide +kernel

def strip253Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip253Box0, strip253Box0_checked⟩,
   ⟨strip253Box1, strip253Box1_checked⟩,
   ⟨strip253Box2, strip253Box2_checked⟩,
   ⟨strip253Box3, strip253Box3_checked⟩,
   ⟨strip253Box4, strip253Box4_checked⟩,
   ⟨strip253Box5, strip253Box5_checked⟩,
   ⟨strip253Box6, strip253Box6_checked⟩,
   ⟨strip253Box7, strip253Box7_checked⟩,
   ⟨strip253Box8, strip253Box8_checked⟩,
   ⟨strip253Box9, strip253Box9_checked⟩]

end Sharp.Step15.CountPlacement
