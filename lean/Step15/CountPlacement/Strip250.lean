module

public import Step15.Cover.Strip250

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip250Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 0 (by decide +kernel)⟩

def strip250Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(25/84), (251/840)⟩, ⟨0, (1/16)⟩, strip250From0.certified 1 (by decide +kernel)⟩

def strip250Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(25/84), (167/560)⟩, ⟨(1/16), (1/8)⟩, strip250From0.certified 2 (by decide +kernel)⟩

def strip250Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(167/560), (251/840)⟩, ⟨(1/16), (1/8)⟩, strip250From0.certified 3 (by decide +kernel)⟩

def strip250Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 4 (by decide +kernel)⟩

def strip250Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(25/84), (251/840)⟩, ⟨0, (1/16)⟩, strip250From0.certified 5 (by decide +kernel)⟩

def strip250Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(25/84), (167/560)⟩, ⟨(1/16), (1/8)⟩, strip250From0.certified 6 (by decide +kernel)⟩

def strip250Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(167/560), (251/840)⟩, ⟨(1/16), (1/8)⟩, strip250From0.certified 7 (by decide +kernel)⟩

def strip250Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(25/84), (251/840)⟩, ⟨0, (1/8)⟩, strip250From0.certified 8 (by decide +kernel)⟩

def strip250Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(25/84), (167/560)⟩, ⟨(1/8), (3/16)⟩, strip250From0.certified 9 (by decide +kernel)⟩

def strip250Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(167/560), (251/840)⟩, ⟨(1/8), (3/16)⟩, strip250From0.certified 10 (by decide +kernel)⟩

def strip250Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(25/84), (251/840)⟩, ⟨(-13/16), (-3/4)⟩, strip250From0.certified 11 (by decide +kernel)⟩

def strip250Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(25/84), (251/840)⟩, ⟨(-3/4), (-1/2)⟩, strip250From0.certified 12 (by decide +kernel)⟩

def strip250Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From0.certified 13 (by decide +kernel)⟩

def strip250Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(25/84), (4466784042688373/15000000000000000)⟩, ⟨(1/16), (3/32)⟩, strip250From0.certified 14 (by decide +kernel)⟩

def strip250Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(25/84), (143/480)⟩, ⟨(3/32), (1/8)⟩, strip250From0.certified 15 (by decide +kernel)⟩

def strip250Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(143/480), (167/560)⟩, ⟨(3/32), (1/8)⟩, strip250From16.certified 0 (by decide +kernel)⟩

def strip250Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(167/560), (1003/3360)⟩, ⟨(3/32), (1/8)⟩, strip250From16.certified 1 (by decide +kernel)⟩

def strip250Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(1003/3360), (251/840)⟩, ⟨(3/32), (1/8)⟩, strip250From16.certified 2 (by decide +kernel)⟩

def strip250Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(25/84), (143/480)⟩, ⟨(1/8), (5/32)⟩, strip250From16.certified 3 (by decide +kernel)⟩

def strip250Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(143/480), (167/560)⟩, ⟨(1/8), (5/32)⟩, strip250From16.certified 4 (by decide +kernel)⟩

def strip250Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(25/84), (167/560)⟩, ⟨(-27/32), (-13/16)⟩, strip250From16.certified 5 (by decide +kernel)⟩

def strip250Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(167/560), (1003/3360)⟩, ⟨(1/8), (5/32)⟩, strip250From16.certified 6 (by decide +kernel)⟩

def strip250Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(1003/3360), (251/840)⟩, ⟨(1/8), (5/32)⟩, strip250From16.certified 7 (by decide +kernel)⟩

def strip250Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(167/560), (251/840)⟩, ⟨(-27/32), (-13/16)⟩, strip250From16.certified 8 (by decide +kernel)⟩

def strip250Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(25/84), (251/840)⟩, ⟨(-13/16), (-3/4)⟩, strip250From16.certified 9 (by decide +kernel)⟩

def strip250Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(25/84), (251/840)⟩, ⟨(-3/4), (-1/2)⟩, strip250From16.certified 10 (by decide +kernel)⟩

def strip250Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From16.certified 11 (by decide +kernel)⟩

def strip250Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(25/84), (167/560)⟩, ⟨(1/16), (1/8)⟩, strip250From16.certified 12 (by decide +kernel)⟩

def strip250Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(167/560), (251/840)⟩, ⟨(1/16), (1/8)⟩, strip250From16.certified 13 (by decide +kernel)⟩

def strip250Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(25/84), (167/560)⟩, ⟨(1/8), (3/16)⟩, strip250From16.certified 14 (by decide +kernel)⟩

def strip250Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(167/560), (251/840)⟩, ⟨(1/8), (3/16)⟩, strip250From16.certified 15 (by decide +kernel)⟩

def strip250Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(25/84), (251/840)⟩, ⟨(-13/16), (-3/4)⟩, strip250From32.certified 0 (by decide +kernel)⟩

def strip250Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(25/84), (251/840)⟩, ⟨(-3/4), (-1/2)⟩, strip250From32.certified 1 (by decide +kernel)⟩

def strip250Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From32.certified 2 (by decide +kernel)⟩

def strip250Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(25/84), (167/560)⟩, ⟨(1/16), (1/8)⟩, strip250From32.certified 3 (by decide +kernel)⟩

def strip250Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(167/560), (251/840)⟩, ⟨(1/16), (1/8)⟩, strip250From32.certified 4 (by decide +kernel)⟩

def strip250Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(25/84), (167/560)⟩, ⟨(1/8), (5/32)⟩, strip250From32.certified 5 (by decide +kernel)⟩

def strip250Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(25/84), (143/480)⟩, ⟨(5/32), (3/16)⟩, strip250From32.certified 6 (by decide +kernel)⟩

def strip250Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(143/480), (167/560)⟩, ⟨(5/32), (3/16)⟩, strip250From32.certified 7 (by decide +kernel)⟩

def strip250Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(167/560), (251/840)⟩, ⟨(1/8), (5/32)⟩, strip250From32.certified 8 (by decide +kernel)⟩

def strip250Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(167/560), (1003/3360)⟩, ⟨(5/32), (3/16)⟩, strip250From32.certified 9 (by decide +kernel)⟩

def strip250Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(1003/3360), (251/840)⟩, ⟨(5/32), (11/64)⟩, strip250From32.certified 10 (by decide +kernel)⟩

def strip250Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(1003/3360), (251/840)⟩, ⟨(-53/64), (-13/16)⟩, strip250From32.certified 11 (by decide +kernel)⟩

def strip250Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(25/84), (167/560)⟩, ⟨(-13/16), (-3/4)⟩, strip250From32.certified 12 (by decide +kernel)⟩

def strip250Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(167/560), (251/840)⟩, ⟨(-13/16), (-3/4)⟩, strip250From32.certified 13 (by decide +kernel)⟩

def strip250Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(25/84), (251/840)⟩, ⟨(-3/4), (-1/2)⟩, strip250From32.certified 14 (by decide +kernel)⟩

def strip250Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From32.certified 15 (by decide +kernel)⟩

def strip250Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), (-1/4)⟩, strip250From48.certified 0 (by decide +kernel)⟩

def strip250Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/4), 0⟩, strip250From48.certified 1 (by decide +kernel)⟩

def strip250Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(25/84), (251/840)⟩, ⟨0, (1/2)⟩, strip250From48.certified 2 (by decide +kernel)⟩

def strip250Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(25/84), (251/840)⟩, ⟨(-1/2), 0⟩, strip250From48.certified 3 (by decide +kernel)⟩

def strip250Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(25/84), (251/840)⟩, ⟨0, (1/2)⟩, strip250From48.certified 4 (by decide +kernel)⟩

def strip250Box0 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-168509/100000), (-19687/25000)⟩, (4809/25000), (88023/100000), (25131/50000), (19241/25000), (4809/25000), (169/1250), (213844068885357875169933778673348600348602183898546247329/169632454556553191143480832238442020072542418401250000000), ⟨(1143027641/2500000000), (4715362047/10000000000)⟩, ⟨(-794580943177923/1000000000000000), (-22502785168367/62500000000000)⟩⟩,
   [⟨⟨(25/84), (167/560)⟩, [strip250Cell0, strip250Cell1, strip250Cell2]⟩,
    ⟨⟨(167/560), (251/840)⟩, [strip250Cell0, strip250Cell1, strip250Cell3]⟩]⟩

theorem strip250Box0_checked : strip250Box0.check 15 = true := by decide +kernel

def strip250Box1 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-163217/100000), (-19687/25000)⟩, (3651/20000), (71/80), (11993/25000), (73813/100000), (3651/20000), (12227/100000), (33947391964036087405867902475687075035697023649709211012443803/27010295246006960011217039616527358354323994262014840000000000), ⟨(1143027641/2500000000), (58855277/125000000)⟩, ⟨(-9606181746109/12500000000000), (-22502785168367/62500000000000)⟩⟩,
   [⟨⟨(25/84), (167/560)⟩, [strip250Cell4, strip250Cell5, strip250Cell6]⟩,
    ⟨⟨(167/560), (251/840)⟩, [strip250Cell4, strip250Cell5, strip250Cell7]⟩]⟩

theorem strip250Box1_checked : strip250Box1.check 15 = true := by decide +kernel

def strip250Box2 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (7951/50000), (45043/50000), (21819/50000), (68379/100000), (7951/50000), (2187/20000), (544864043952927692945594686702263035967328972331217106324363/431529456903763495207368725576308572107605396417515000000000), ⟨(1143027641/2500000000), (938346899/2000000000)⟩, ⟨(-73893879949351/200000000000000), (36686548710203/200000000000000)⟩⟩,
   [⟨⟨(25/84), (167/560)⟩, [strip250Cell8, strip250Cell9, strip250Cell11, strip250Cell12, strip250Cell13]⟩,
    ⟨⟨(167/560), (251/840)⟩, [strip250Cell8, strip250Cell10, strip250Cell11, strip250Cell12, strip250Cell13]⟩]⟩

theorem strip250Box2_checked : strip250Box2.check 15 = true := by decide +kernel

def strip250Box3 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (697/3125), (10749/12500), (26383/50000), (9799/12500), (697/3125), (15839/100000), (12961/9600), ⟨(1143027641/2500000000), (4737000377/10000000000)⟩, ⟨(-373034042688373/1000000000000000), (185202503739569/1000000000000000)⟩⟩,
   [⟨⟨(25/84), (4466784042688373/15000000000000000)⟩, [strip250Cell14, strip250Cell15, strip250Cell19, strip250Cell21, strip250Cell25, strip250Cell26, strip250Cell27]⟩,
    ⟨⟨(4466784042688373/15000000000000000), (143/480)⟩, [strip250Cell15, strip250Cell19, strip250Cell21, strip250Cell25, strip250Cell26, strip250Cell27]⟩,
    ⟨⟨(143/480), (167/560)⟩, [strip250Cell16, strip250Cell20, strip250Cell21, strip250Cell25, strip250Cell26, strip250Cell27]⟩,
    ⟨⟨(167/560), (1003/3360)⟩, [strip250Cell17, strip250Cell22, strip250Cell24, strip250Cell25, strip250Cell26, strip250Cell27]⟩,
    ⟨⟨(1003/3360), (251/840)⟩, [strip250Cell18, strip250Cell23, strip250Cell24, strip250Cell25, strip250Cell26, strip250Cell27]⟩]⟩

theorem strip250Box3_checked : strip250Box3.check 15 = true := by decide +kernel

def strip250Box4 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (8911/50000), (88929/100000), (46913/100000), (35599/50000), (8911/50000), (611/5000), (154171962628035235849169926644956127552470068789082361292981/122306177863399340791956431775835174241012108370180000000000), ⟨(1143027641/2500000000), (1176338933/2500000000)⟩, ⟨(-92635514634817/250000000000000), (45991323263501/250000000000000)⟩⟩,
   [⟨⟨(25/84), (167/560)⟩, [strip250Cell28, strip250Cell30, strip250Cell32, strip250Cell33, strip250Cell34]⟩,
    ⟨⟨(167/560), (251/840)⟩, [strip250Cell29, strip250Cell31, strip250Cell32, strip250Cell33, strip250Cell34]⟩]⟩

theorem strip250Box4_checked : strip250Box4.check 15 = true := by decide +kernel

def strip250Box5 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (20157/100000), (17549/20000), (2111/5000), (36297/50000), (20157/100000), (13409/100000), (15361/12000), ⟨(1143027641/2500000000), (4721868193/10000000000)⟩, ⟨(-371842398330557/1000000000000000), (184610880741721/1000000000000000)⟩⟩,
   [⟨⟨(25/84), (143/480)⟩, [strip250Cell35, strip250Cell37, strip250Cell38, strip250Cell44, strip250Cell46, strip250Cell47]⟩,
    ⟨⟨(143/480), (167/560)⟩, [strip250Cell35, strip250Cell37, strip250Cell39, strip250Cell44, strip250Cell46, strip250Cell47]⟩,
    ⟨⟨(167/560), (1003/3360)⟩, [strip250Cell36, strip250Cell40, strip250Cell41, strip250Cell45, strip250Cell46, strip250Cell47]⟩,
    ⟨⟨(1003/3360), (251/840)⟩, [strip250Cell36, strip250Cell40, strip250Cell42, strip250Cell43, strip250Cell45, strip250Cell46, strip250Cell47]⟩]⟩

theorem strip250Box5_checked : strip250Box5.check 15 = true := by decide +kernel

def strip250Box6 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(4887/12500), (156941/100000)⟩, (10871/50000), (86313/100000), (6671/12500), (3209/4000), (10871/50000), (3107/20000), (1697439096105484231995895394745005666615758154049960586303/1348048647583816922125390302998995933661664672090000000000), ⟨(1143027641/2500000000), (2366522021/5000000000)⟩, ⟨(5585976081567/31250000000000), (371404332497761/500000000000000)⟩⟩,
   [⟨⟨(25/84), (251/840)⟩, [strip250Cell48, strip250Cell49, strip250Cell50]⟩]⟩

theorem strip250Box6_checked : strip250Box6.check 15 = true := by decide +kernel

def strip250Box7 : CountCover :=
  ⟨⟨⟨(25/84), (251/840)⟩, ⟨(4887/12500), (72769/50000)⟩, (18429/100000), (8863/10000), (23937/50000), (14697/20000), (18429/100000), (6169/50000), (3764071599757641411239188314190518877605141692440053549753387/2995199145005819293322445467895347902960169218012360000000000), ⟨(1143027641/2500000000), (2354826917/5000000000)⟩, ⟨(5585976081567/31250000000000), (171358399923173/250000000000000)⟩⟩,
   [⟨⟨(25/84), (251/840)⟩, [strip250Cell51, strip250Cell52]⟩]⟩

theorem strip250Box7_checked : strip250Box7.check 15 = true := by decide +kernel

def strip250Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip250Box0, strip250Box0_checked⟩,
   ⟨strip250Box1, strip250Box1_checked⟩,
   ⟨strip250Box2, strip250Box2_checked⟩,
   ⟨strip250Box3, strip250Box3_checked⟩,
   ⟨strip250Box4, strip250Box4_checked⟩,
   ⟨strip250Box5, strip250Box5_checked⟩,
   ⟨strip250Box6, strip250Box6_checked⟩,
   ⟨strip250Box7, strip250Box7_checked⟩]

end Sharp.Step15.CountPlacement
