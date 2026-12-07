module

public import Step15.Cover.Strip238

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip238Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From0.certified 0 (by decide +kernel)⟩

def strip238Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/2), (-1/4)⟩, strip238From0.certified 1 (by decide +kernel)⟩

def strip238Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/4), 0⟩, strip238From0.certified 2 (by decide +kernel)⟩

def strip238Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From0.certified 3 (by decide +kernel)⟩

def strip238Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/2), (-3/8)⟩, strip238From0.certified 4 (by decide +kernel)⟩

def strip238Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(17/60), (239/840)⟩, ⟨(-3/8), (-1/4)⟩, strip238From0.certified 5 (by decide +kernel)⟩

def strip238Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/4), 0⟩, strip238From0.certified 6 (by decide +kernel)⟩

def strip238Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From0.certified 7 (by decide +kernel)⟩

def strip238Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/4)⟩, strip238From0.certified 8 (by decide +kernel)⟩

def strip238Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(17/60), (239/840)⟩, ⟨(1/4), (1/2)⟩, strip238From0.certified 9 (by decide +kernel)⟩

def strip238Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/4), 0⟩, strip238From0.certified 10 (by decide +kernel)⟩

def strip238Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/8)⟩, strip238From0.certified 11 (by decide +kernel)⟩

def strip238Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(17/60), (953/3360)⟩, ⟨(1/8), (5/32)⟩, strip238From0.certified 12 (by decide +kernel)⟩

def strip238Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(953/3360), (159/560)⟩, ⟨(1/8), (5/32)⟩, strip238From0.certified 13 (by decide +kernel)⟩

def strip238Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(17/60), (953/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip238From0.certified 14 (by decide +kernel)⟩

def strip238Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(953/3360), (159/560)⟩, ⟨(-27/32), (-13/16)⟩, strip238From0.certified 15 (by decide +kernel)⟩

def strip238Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(159/560), (191/672)⟩, ⟨(1/8), (5/32)⟩, strip238From16.certified 0 (by decide +kernel)⟩

def strip238Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(191/672), (239/840)⟩, ⟨(1/8), (5/32)⟩, strip238From16.certified 1 (by decide +kernel)⟩

def strip238Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(159/560), (191/672)⟩, ⟨(-27/32), (-13/16)⟩, strip238From16.certified 2 (by decide +kernel)⟩

def strip238Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(191/672), (239/840)⟩, ⟨(-27/32), (-13/16)⟩, strip238From16.certified 3 (by decide +kernel)⟩

def strip238Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(17/60), (239/840)⟩, ⟨(-13/16), (-3/4)⟩, strip238From16.certified 4 (by decide +kernel)⟩

def strip238Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From16.certified 5 (by decide +kernel)⟩

def strip238Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/4), 0⟩, strip238From16.certified 6 (by decide +kernel)⟩

def strip238Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/8)⟩, strip238From16.certified 7 (by decide +kernel)⟩

def strip238Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(17/60), (159/560)⟩, ⟨(1/8), (3/16)⟩, strip238From16.certified 8 (by decide +kernel)⟩

def strip238Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(159/560), (239/840)⟩, ⟨(1/8), (3/16)⟩, strip238From16.certified 9 (by decide +kernel)⟩

def strip238Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(17/60), (159/560)⟩, ⟨(-13/16), (-3/4)⟩, strip238From16.certified 10 (by decide +kernel)⟩

def strip238Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(159/560), (239/840)⟩, ⟨(-13/16), (-3/4)⟩, strip238From16.certified 11 (by decide +kernel)⟩

def strip238Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From16.certified 12 (by decide +kernel)⟩

def strip238Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(17/60), (239/840)⟩, ⟨(-1/4), 0⟩, strip238From16.certified 13 (by decide +kernel)⟩

def strip238Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/8)⟩, strip238From16.certified 14 (by decide +kernel)⟩

def strip238Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(17/60), (239/840)⟩, ⟨0, (1/8)⟩, strip238From16.certified 15 (by decide +kernel)⟩

def strip238Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(17/60), (159/560)⟩, ⟨(1/8), (5/32)⟩, strip238From32.certified 0 (by decide +kernel)⟩

def strip238Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(17/60), (953/3360)⟩, ⟨(5/32), (11/64)⟩, strip238From32.certified 1 (by decide +kernel)⟩

def strip238Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(953/3360), (159/560)⟩, ⟨(5/32), (11/64)⟩, strip238From32.certified 2 (by decide +kernel)⟩

def strip238Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(159/560), (239/840)⟩, ⟨(1/8), (5/32)⟩, strip238From32.certified 3 (by decide +kernel)⟩

def strip238Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(159/560), (191/672)⟩, ⟨(5/32), (11/64)⟩, strip238From32.certified 4 (by decide +kernel)⟩

def strip238Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(191/672), (239/840)⟩, ⟨(5/32), (11/64)⟩, strip238From32.certified 5 (by decide +kernel)⟩

def strip238Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(2132310481175801/7500000000000000), (29863673368230607/105000000000000000)⟩, ⟨(11/64), (3/16)⟩, strip238From32.certified 6 (by decide +kernel)⟩

def strip238Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(29863673368230607/105000000000000000), (239/840)⟩, ⟨(11/64), (3/16)⟩, strip238From32.certified 7 (by decide +kernel)⟩

def strip238Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(17/60), (159/560)⟩, ⟨(1/8), (3/16)⟩, strip238From32.certified 8 (by decide +kernel)⟩

def strip238Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(159/560), (239/840)⟩, ⟨(1/8), (3/16)⟩, strip238From32.certified 9 (by decide +kernel)⟩

def strip238Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(17/60), (127/448)⟩, ⟨(3/16), (13/64)⟩, strip238From32.certified 10 (by decide +kernel)⟩

def strip238Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(127/448), (953/3360)⟩, ⟨(3/16), (13/64)⟩, strip238From32.certified 11 (by decide +kernel)⟩

def strip238Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(17/60), (953/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip238From32.certified 12 (by decide +kernel)⟩

def strip238Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(953/3360), (1907/6720)⟩, ⟨(3/16), (13/64)⟩, strip238From32.certified 13 (by decide +kernel)⟩

def strip238Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(1907/6720), (159/560)⟩, ⟨(3/16), (13/64)⟩, strip238From32.certified 14 (by decide +kernel)⟩

def strip238Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(953/3360), (159/560)⟩, ⟨(-51/64), (-25/32)⟩, strip238From32.certified 15 (by decide +kernel)⟩

def strip238Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(17/60), (159/560)⟩, ⟨(-25/32), (-3/4)⟩, strip238From48.certified 0 (by decide +kernel)⟩

def strip238Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(159/560), (1909/6720)⟩, ⟨(3/16), (13/64)⟩, strip238From48.certified 1 (by decide +kernel)⟩

def strip238Cell50 : CountRectangle :=
  ⟨50, 4, ⟨(1909/6720), (191/672)⟩, ⟨(3/16), (13/64)⟩, strip238From48.certified 2 (by decide +kernel)⟩

def strip238Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(159/560), (191/672)⟩, ⟨(-51/64), (-25/32)⟩, strip238From48.certified 3 (by decide +kernel)⟩

def strip238Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(191/672), (239/840)⟩, ⟨(-13/16), (-25/32)⟩, strip238From48.certified 4 (by decide +kernel)⟩

def strip238Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(159/560), (239/840)⟩, ⟨(-25/32), (-3/4)⟩, strip238From48.certified 5 (by decide +kernel)⟩

def strip238Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(17/60), (239/840)⟩, ⟨(-3/4), (-1/2)⟩, strip238From48.certified 6 (by decide +kernel)⟩

def strip238Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(17/60), (239/840)⟩, ⟨(-5/8), (-1/2)⟩, strip238From48.certified 7 (by decide +kernel)⟩

def strip238Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From48.certified 8 (by decide +kernel)⟩

def strip238Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(533437612853917/1875000000000000), (239/840)⟩, ⟨0, (1/2)⟩, strip238From48.certified 9 (by decide +kernel)⟩

def strip238Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(17/60), (239/840)⟩, ⟨(-5/8), (-1/2)⟩, strip238From48.certified 10 (by decide +kernel)⟩

def strip238Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(17/60), (239/840)⟩, ⟨(-1/2), 0⟩, strip238From48.certified 11 (by decide +kernel)⟩

def strip238Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(2133654442203481/7500000000000000), (239/840)⟩, ⟨0, (1/2)⟩, strip238From48.certified 12 (by decide +kernel)⟩

def strip238Box0 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-167689/100000), (-15931/20000)⟩, (5143/25000), (5467/6250), (26637/50000), (5063/6250), (5143/25000), (3397/25000), (7755983202916994581622185416121047584655329801225685495424009/5989338170536157753257700253014197332589229959935200000000000), ⟨(4506168611/10000000000), (4661380461/10000000000)⟩, ⟨(-781662228124629/1000000000000000), (-71787772141841/200000000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell0, strip238Cell1, strip238Cell2]⟩]⟩

theorem strip238Box0_checked : strip238Box0.check 15 = true := by decide +kernel

def strip238Box1 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-169779/100000), (-15931/20000)⟩, (21411/100000), (87017/100000), (52517/100000), (3983/5000), (21411/100000), (1699/12500), (152702409399011717937814410064631522323425148157476289844778409/118447377032376269186686653752799896824864199795515200000000000), ⟨(4506168611/10000000000), (4667376259/10000000000)⟩, ⟨(-792422473876761/1000000000000000), (-71787772141841/200000000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell3, strip238Cell4, strip238Cell5, strip238Cell6]⟩]⟩

theorem strip238Box1_checked : strip238Box1.check 15 = true := by decide +kernel

def strip238Box2 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-9957/12500), (9623/25000)⟩, (102/625), (45011/50000), (41983/100000), (66819/100000), (102/625), (5197/50000), (6420326303206751753927368810670876664770238447010088301800321/4942108182179749243223783090082877842691534872868800000000000), ⟨(4506168611/10000000000), (463087477/1000000000)⟩, ⟨(-4610962008489/12500000000000), (4456290791171/25000000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell7, strip238Cell8, strip238Cell9]⟩]⟩

theorem strip238Box2_checked : strip238Box2.check 15 = true := by decide +kernel

def strip238Box3 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-9957/12500), (9623/25000)⟩, (11171/50000), (43301/50000), (337/625), (80073/100000), (11171/50000), (14587/100000), (12961/9600), ⟨(4506168611/10000000000), (2337010259/5000000000)⟩, ⟨(-23269611148863/62500000000000), (22489049722357/125000000000000)⟩⟩,
   [⟨⟨(17/60), (953/3360)⟩, [strip238Cell10, strip238Cell11, strip238Cell12, strip238Cell14, strip238Cell20, strip238Cell21]⟩,
    ⟨⟨(953/3360), (159/560)⟩, [strip238Cell10, strip238Cell11, strip238Cell13, strip238Cell15, strip238Cell20, strip238Cell21]⟩,
    ⟨⟨(159/560), (191/672)⟩, [strip238Cell10, strip238Cell11, strip238Cell16, strip238Cell18, strip238Cell20, strip238Cell21]⟩,
    ⟨⟨(191/672), (239/840)⟩, [strip238Cell10, strip238Cell11, strip238Cell17, strip238Cell19, strip238Cell20, strip238Cell21]⟩]⟩

theorem strip238Box3_checked : strip238Box3.check 15 = true := by decide +kernel

def strip238Box4 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-9957/12500), (9623/25000)⟩, (20461/100000), (87541/100000), (51287/100000), (19183/25000), (20461/100000), (13287/100000), (600921056303733625243691583791181144180481040767350923991257561/464259474968100528891496441473164076117977398570840800000000000), ⟨(4506168611/10000000000), (4660586637/10000000000)⟩, ⟨(-46405461144609/125000000000000), (44848825207851/250000000000000)⟩⟩,
   [⟨⟨(17/60), (159/560)⟩, [strip238Cell22, strip238Cell23, strip238Cell24, strip238Cell26, strip238Cell28]⟩,
    ⟨⟨(159/560), (239/840)⟩, [strip238Cell22, strip238Cell23, strip238Cell25, strip238Cell27, strip238Cell28]⟩]⟩

theorem strip238Box4_checked : strip238Box4.check 15 = true := by decide +kernel

def strip238Box5 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-9957/12500), (-25059/50000)⟩, (4573/20000), (43319/50000), (44287/100000), (38817/50000), (4573/20000), (443/3125), (42083/32000), ⟨(4506168611/10000000000), (1169437217/2500000000)⟩, ⟨(-11644086369669/31250000000000), (-112920079223049/500000000000000)⟩⟩,
   [⟨⟨(17/60), (239/840)⟩, [strip238Cell29, strip238Cell30]⟩]⟩

theorem strip238Box5_checked : strip238Box5.check 15 = true := by decide +kernel

def strip238Box6 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-50119/100000), (-10291/50000)⟩, (23011/100000), (86537/100000), (1757/4000), (19237/25000), (23011/100000), (14259/100000), (42083/32000), ⟨(4506168611/10000000000), (4678789139/10000000000)⟩, ⟨(-234496232857541/1000000000000000), (-46372981175801/500000000000000)⟩⟩,
   [⟨⟨(17/60), (953/3360)⟩, [strip238Cell31, strip238Cell32, strip238Cell33]⟩,
    ⟨⟨(953/3360), (159/560)⟩, [strip238Cell31, strip238Cell32, strip238Cell34]⟩,
    ⟨⟨(159/560), (191/672)⟩, [strip238Cell31, strip238Cell35, strip238Cell36]⟩,
    ⟨⟨(191/672), (2132310481175801/7500000000000000)⟩, [strip238Cell31, strip238Cell35, strip238Cell37]⟩,
    ⟨⟨(2132310481175801/7500000000000000), (29863673368230607/105000000000000000)⟩, [strip238Cell31, strip238Cell35, strip238Cell37, strip238Cell38]⟩,
    ⟨⟨(29863673368230607/105000000000000000), (239/840)⟩, [strip238Cell31, strip238Cell35, strip238Cell37, strip238Cell39]⟩]⟩

theorem strip238Box6_checked : strip238Box6.check 15 = true := by decide +kernel

def strip238Box7 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(-20583/100000), (9623/25000)⟩, (22149/100000), (87023/100000), (5461/12500), (76403/100000), (22149/100000), (6859/50000), (42083/32000), ⟨(4506168611/10000000000), (4672643913/10000000000)⟩, ⟨(-96177029661279/1000000000000000), (44964852374799/250000000000000)⟩⟩,
   [⟨⟨(17/60), (127/448)⟩, [strip238Cell40, strip238Cell42, strip238Cell44, strip238Cell48, strip238Cell54]⟩,
    ⟨⟨(127/448), (953/3360)⟩, [strip238Cell40, strip238Cell43, strip238Cell44, strip238Cell48, strip238Cell54]⟩,
    ⟨⟨(953/3360), (1907/6720)⟩, [strip238Cell40, strip238Cell45, strip238Cell47, strip238Cell48, strip238Cell54]⟩,
    ⟨⟨(1907/6720), (159/560)⟩, [strip238Cell40, strip238Cell46, strip238Cell47, strip238Cell48, strip238Cell54]⟩,
    ⟨⟨(159/560), (1909/6720)⟩, [strip238Cell41, strip238Cell49, strip238Cell51, strip238Cell53, strip238Cell54]⟩,
    ⟨⟨(1909/6720), (191/672)⟩, [strip238Cell41, strip238Cell50, strip238Cell51, strip238Cell53, strip238Cell54]⟩,
    ⟨⟨(191/672), (239/840)⟩, [strip238Cell41, strip238Cell52, strip238Cell53, strip238Cell54]⟩]⟩

theorem strip238Box7_checked : strip238Box7.check 15 = true := by decide +kernel

def strip238Box8 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(38491/100000), (156639/100000)⟩, (22669/100000), (3441/4000), (55471/100000), (831/1000), (22669/100000), (15167/100000), (318337284099701920061558793219017858132748742204449066056161/246221504892124945557237389768363961680215816744800000000000), ⟨(4506168611/10000000000), (584543997/1250000000)⟩, ⟨(173446936006001/1000000000000000), (91562387146083/125000000000000)⟩⟩,
   [⟨⟨(17/60), (533437612853917/1875000000000000)⟩, [strip238Cell55, strip238Cell56]⟩,
    ⟨⟨(533437612853917/1875000000000000), (239/840)⟩, [strip238Cell55, strip238Cell56, strip238Cell57]⟩]⟩

theorem strip238Box8_checked : strip238Box8.check 15 = true := by decide +kernel

def strip238Box9 : CountCover :=
  ⟨⟨⟨(17/60), (239/840)⟩, ⟨(38491/100000), (156639/100000)⟩, (22841/100000), (3441/4000), (26483/50000), (39853/50000), (22841/100000), (14603/100000), (157076776090158288042555612320421050933455666735924583012032453/122003715845499484159627740842046954972175784531153400000000000), ⟨(4506168611/10000000000), (2338788921/5000000000)⟩, ⟨(173446936006001/1000000000000000), (366345557796519/500000000000000)⟩⟩,
   [⟨⟨(17/60), (2133654442203481/7500000000000000)⟩, [strip238Cell58, strip238Cell59]⟩,
    ⟨⟨(2133654442203481/7500000000000000), (239/840)⟩, [strip238Cell58, strip238Cell59, strip238Cell60]⟩]⟩

theorem strip238Box9_checked : strip238Box9.check 15 = true := by decide +kernel

def strip238Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip238Box0, strip238Box0_checked⟩,
   ⟨strip238Box1, strip238Box1_checked⟩,
   ⟨strip238Box2, strip238Box2_checked⟩,
   ⟨strip238Box3, strip238Box3_checked⟩,
   ⟨strip238Box4, strip238Box4_checked⟩,
   ⟨strip238Box5, strip238Box5_checked⟩,
   ⟨strip238Box6, strip238Box6_checked⟩,
   ⟨strip238Box7, strip238Box7_checked⟩,
   ⟨strip238Box8, strip238Box8_checked⟩,
   ⟨strip238Box9, strip238Box9_checked⟩]

end Sharp.Step15.CountPlacement
