module

public import Step15.Cover.Strip248

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip248Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From0.certified 0 (by decide +kernel)⟩

def strip248Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(31/105), (83/280)⟩, ⟨0, (1/16)⟩, strip248From0.certified 1 (by decide +kernel)⟩

def strip248Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(31/105), (71/240)⟩, ⟨(1/16), (1/8)⟩, strip248From0.certified 2 (by decide +kernel)⟩

def strip248Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(71/240), (83/280)⟩, ⟨(1/16), (1/8)⟩, strip248From0.certified 3 (by decide +kernel)⟩

def strip248Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(31/105), (110777577893567/375000000000000)⟩, ⟨(-1/2), (-3/8)⟩, strip248From0.certified 4 (by decide +kernel)⟩

def strip248Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(31/105), (83/280)⟩, ⟨(-3/8), (-5/16)⟩, strip248From0.certified 5 (by decide +kernel)⟩

def strip248Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(31/105), (71/240)⟩, ⟨(-5/16), (-1/4)⟩, strip248From0.certified 6 (by decide +kernel)⟩

def strip248Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(71/240), (83/280)⟩, ⟨(-5/16), (-1/4)⟩, strip248From0.certified 7 (by decide +kernel)⟩

def strip248Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(31/105), (83/280)⟩, ⟨(-1/4), 0⟩, strip248From0.certified 8 (by decide +kernel)⟩

def strip248Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(31/105), (83/280)⟩, ⟨0, (1/16)⟩, strip248From0.certified 9 (by decide +kernel)⟩

def strip248Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(31/105), (331/1120)⟩, ⟨(1/16), (3/32)⟩, strip248From0.certified 10 (by decide +kernel)⟩

def strip248Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(331/1120), (71/240)⟩, ⟨(1/16), (3/32)⟩, strip248From0.certified 11 (by decide +kernel)⟩

def strip248Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(71/240), (199/672)⟩, ⟨(1/16), (3/32)⟩, strip248From0.certified 12 (by decide +kernel)⟩

def strip248Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(199/672), (83/280)⟩, ⟨(1/16), (3/32)⟩, strip248From0.certified 13 (by decide +kernel)⟩

def strip248Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(31/105), (83/280)⟩, ⟨0, (1/8)⟩, strip248From0.certified 14 (by decide +kernel)⟩

def strip248Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(31/105), (71/240)⟩, ⟨(1/8), (3/16)⟩, strip248From0.certified 15 (by decide +kernel)⟩

def strip248Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(71/240), (83/280)⟩, ⟨(1/8), (3/16)⟩, strip248From16.certified 0 (by decide +kernel)⟩

def strip248Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(31/105), (83/280)⟩, ⟨(-13/16), (-3/4)⟩, strip248From16.certified 1 (by decide +kernel)⟩

def strip248Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(31/105), (83/280)⟩, ⟨(-3/4), (-1/2)⟩, strip248From16.certified 2 (by decide +kernel)⟩

def strip248Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From16.certified 3 (by decide +kernel)⟩

def strip248Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(31/105), (83/280)⟩, ⟨0, (1/4)⟩, strip248From16.certified 4 (by decide +kernel)⟩

def strip248Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(31/105), (83/280)⟩, ⟨(1/4), (1/2)⟩, strip248From16.certified 5 (by decide +kernel)⟩

def strip248Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From16.certified 6 (by decide +kernel)⟩

def strip248Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(31/105), (83/280)⟩, ⟨0, (1/8)⟩, strip248From16.certified 7 (by decide +kernel)⟩

def strip248Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(31/105), (71/240)⟩, ⟨(1/8), (5/32)⟩, strip248From16.certified 8 (by decide +kernel)⟩

def strip248Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(31/105), (71/240)⟩, ⟨(-27/32), (-13/16)⟩, strip248From16.certified 9 (by decide +kernel)⟩

def strip248Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(71/240), (83/280)⟩, ⟨(1/8), (5/32)⟩, strip248From16.certified 10 (by decide +kernel)⟩

def strip248Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(71/240), (83/280)⟩, ⟨(-27/32), (-13/16)⟩, strip248From16.certified 11 (by decide +kernel)⟩

def strip248Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(31/105), (83/280)⟩, ⟨(-13/16), (-3/4)⟩, strip248From16.certified 12 (by decide +kernel)⟩

def strip248Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(31/105), (83/280)⟩, ⟨(-3/4), (-1/2)⟩, strip248From16.certified 13 (by decide +kernel)⟩

def strip248Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From16.certified 14 (by decide +kernel)⟩

def strip248Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(31/105), (1108025272944551/3750000000000000)⟩, ⟨0, (1/16)⟩, strip248From16.certified 15 (by decide +kernel)⟩

def strip248Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(31/105), (71/240)⟩, ⟨(1/16), (1/8)⟩, strip248From32.certified 0 (by decide +kernel)⟩

def strip248Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(71/240), (83/280)⟩, ⟨(1/16), (1/8)⟩, strip248From32.certified 1 (by decide +kernel)⟩

def strip248Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(31/105), (71/240)⟩, ⟨(1/8), (3/16)⟩, strip248From32.certified 2 (by decide +kernel)⟩

def strip248Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(71/240), (83/280)⟩, ⟨(1/8), (3/16)⟩, strip248From32.certified 3 (by decide +kernel)⟩

def strip248Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(31/105), (83/280)⟩, ⟨(-13/16), (-3/4)⟩, strip248From32.certified 4 (by decide +kernel)⟩

def strip248Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(31/105), (83/280)⟩, ⟨(-3/4), (-1/2)⟩, strip248From32.certified 5 (by decide +kernel)⟩

def strip248Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From32.certified 6 (by decide +kernel)⟩

def strip248Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(31/105), (2216759760564337/7500000000000000)⟩, ⟨0, (1/16)⟩, strip248From32.certified 7 (by decide +kernel)⟩

def strip248Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(31/105), (71/240)⟩, ⟨(1/16), (1/8)⟩, strip248From32.certified 8 (by decide +kernel)⟩

def strip248Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(71/240), (83/280)⟩, ⟨(1/16), (1/8)⟩, strip248From32.certified 9 (by decide +kernel)⟩

def strip248Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(31/105), (71/240)⟩, ⟨(1/8), (3/16)⟩, strip248From32.certified 10 (by decide +kernel)⟩

def strip248Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(71/240), (83/280)⟩, ⟨(1/8), (3/16)⟩, strip248From32.certified 11 (by decide +kernel)⟩

def strip248Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(31/105), (71/240)⟩, ⟨(-13/16), (-3/4)⟩, strip248From32.certified 12 (by decide +kernel)⟩

def strip248Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(71/240), (83/280)⟩, ⟨(-13/16), (-3/4)⟩, strip248From32.certified 13 (by decide +kernel)⟩

def strip248Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(31/105), (83/280)⟩, ⟨(-3/4), (-1/2)⟩, strip248From32.certified 14 (by decide +kernel)⟩

def strip248Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From32.certified 15 (by decide +kernel)⟩

def strip248Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), (-1/4)⟩, strip248From48.certified 0 (by decide +kernel)⟩

def strip248Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/4), 0⟩, strip248From48.certified 1 (by decide +kernel)⟩

def strip248Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(31/105), (83/280)⟩, ⟨0, (1/2)⟩, strip248From48.certified 2 (by decide +kernel)⟩

def strip248Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(31/105), (83/280)⟩, ⟨(-1/2), 0⟩, strip248From48.certified 3 (by decide +kernel)⟩

def strip248Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(31/105), (83/280)⟩, ⟨0, (1/2)⟩, strip248From48.certified 4 (by decide +kernel)⟩

def strip248Box0 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-168509/100000), (-19687/25000)⟩, (4851/25000), (43981/50000), (50773/100000), (19399/25000), (4851/25000), (2707/20000), (75037072736636252731610732937918703259263018845361018729102409/59247785788916728269840414480068037643407364698051400000000000), ⟨(1140374287/2500000000), (2353161031/5000000000)⟩, ⟨(-396528812172779/500000000000000), (-22450548588169/62500000000000)⟩⟩,
   [⟨⟨(31/105), (71/240)⟩, [strip248Cell0, strip248Cell1, strip248Cell2]⟩,
    ⟨⟨(71/240), (83/280)⟩, [strip248Cell0, strip248Cell1, strip248Cell3]⟩]⟩

theorem strip248Box0_checked : strip248Box0.check 15 = true := by decide +kernel

def strip248Box1 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-170191/100000), (-19687/25000)⟩, (23673/100000), (42569/50000), (27447/50000), (82057/100000), (23673/100000), (15979/100000), (1080715224071383335762345820611116534081968224264995630654179/860461214872758197495558962647010318224512802250275000000000), ⟨(1140374287/2500000000), (118411537/250000000)⟩, ⟨(-20152577893567/25000000000000), (-22450548588169/62500000000000)⟩⟩,
   [⟨⟨(31/105), (110777577893567/375000000000000)⟩, [strip248Cell4, strip248Cell5, strip248Cell6, strip248Cell8, strip248Cell9, strip248Cell10]⟩,
    ⟨⟨(110777577893567/375000000000000), (331/1120)⟩, [strip248Cell5, strip248Cell6, strip248Cell8, strip248Cell9, strip248Cell10]⟩,
    ⟨⟨(331/1120), (71/240)⟩, [strip248Cell5, strip248Cell6, strip248Cell8, strip248Cell9, strip248Cell11]⟩,
    ⟨⟨(71/240), (199/672)⟩, [strip248Cell5, strip248Cell7, strip248Cell8, strip248Cell9, strip248Cell12]⟩,
    ⟨⟨(199/672), (83/280)⟩, [strip248Cell5, strip248Cell7, strip248Cell8, strip248Cell9, strip248Cell13]⟩]⟩

theorem strip248Box1_checked : strip248Box1.check 15 = true := by decide +kernel

def strip248Box2 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-78749/100000), (39097/100000)⟩, (8067/50000), (8997/10000), (4343/10000), (33943/50000), (8067/50000), (10949/100000), (7402756825448750708145165012885224731448805454667026357474529/5836388563699794528490758603891676452433445669013400000000000), ⟨(1140374287/2500000000), (4683104457/10000000000)⟩, ⟨(-368789792884293/1000000000000000), (183095334955329/1000000000000000)⟩⟩,
   [⟨⟨(31/105), (71/240)⟩, [strip248Cell14, strip248Cell15, strip248Cell17, strip248Cell18, strip248Cell19]⟩,
    ⟨⟨(71/240), (83/280)⟩, [strip248Cell14, strip248Cell16, strip248Cell17, strip248Cell18, strip248Cell19]⟩]⟩

theorem strip248Box2_checked : strip248Box2.check 15 = true := by decide +kernel

def strip248Box3 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-78749/100000), (39097/100000)⟩, (14299/100000), (91139/100000), (43893/100000), (13053/20000), (14299/100000), (9857/100000), (12961/9600), ⟨(1140374287/2500000000), (934005011/2000000000)⟩, ⟨(-73551960611239/200000000000000), (36516793915067/200000000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell20, strip248Cell21, strip248Cell22]⟩]⟩

theorem strip248Box3_checked : strip248Box3.check 15 = true := by decide +kernel

def strip248Box4 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-78749/100000), (39097/100000)⟩, (2661/12500), (87141/100000), (50837/100000), (3853/5000), (2661/12500), (3639/25000), (12961/9600), ⟨(1140374287/2500000000), (589955869/1250000000)⟩, ⟨(-46458434727881/125000000000000), (23065504610293/125000000000000)⟩⟩,
   [⟨⟨(31/105), (71/240)⟩, [strip248Cell23, strip248Cell24, strip248Cell25, strip248Cell28, strip248Cell29, strip248Cell30]⟩,
    ⟨⟨(71/240), (83/280)⟩, [strip248Cell23, strip248Cell26, strip248Cell27, strip248Cell28, strip248Cell29, strip248Cell30]⟩]⟩

theorem strip248Box4_checked : strip248Box4.check 15 = true := by decide +kernel

def strip248Box5 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-78749/100000), (39097/100000)⟩, (17583/100000), (22283/25000), (46591/100000), (35623/50000), (17583/100000), (5949/50000), (17162110489194857543545953355000186521091135525880216454084373/13551837301232961502841257562860257543984463992438300000000000), ⟨(1140374287/2500000000), (1173351699/2500000000)⟩, ⟨(-92400272944551/250000000000000), (45874531375803/250000000000000)⟩⟩,
   [⟨⟨(31/105), (1108025272944551/3750000000000000)⟩, [strip248Cell31, strip248Cell32, strip248Cell34, strip248Cell36, strip248Cell37, strip248Cell38]⟩,
    ⟨⟨(1108025272944551/3750000000000000), (71/240)⟩, [strip248Cell32, strip248Cell34, strip248Cell36, strip248Cell37, strip248Cell38]⟩,
    ⟨⟨(71/240), (83/280)⟩, [strip248Cell33, strip248Cell35, strip248Cell36, strip248Cell37, strip248Cell38]⟩]⟩

theorem strip248Box5_checked : strip248Box5.check 15 = true := by decide +kernel

def strip248Box6 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(-78749/100000), (39097/100000)⟩, (5031/25000), (5487/6250), (2559/6250), (18071/25000), (5031/25000), (6611/50000), (15361/12000), ⟨(1140374287/2500000000), (2355709413/5000000000)⟩, ⟨(-185509760564337/500000000000000), (92101170920061/500000000000000)⟩⟩,
   [⟨⟨(31/105), (2216759760564337/7500000000000000)⟩, [strip248Cell39, strip248Cell40, strip248Cell42, strip248Cell44, strip248Cell46, strip248Cell47]⟩,
    ⟨⟨(2216759760564337/7500000000000000), (71/240)⟩, [strip248Cell40, strip248Cell42, strip248Cell44, strip248Cell46, strip248Cell47]⟩,
    ⟨⟨(71/240), (83/280)⟩, [strip248Cell41, strip248Cell43, strip248Cell45, strip248Cell46, strip248Cell47]⟩]⟩

theorem strip248Box6_checked : strip248Box6.check 15 = true := by decide +kernel

def strip248Box7 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(4887/12500), (156941/100000)⟩, (12051/50000), (21167/25000), (1409/2500), (83761/100000), (12051/50000), (2169/12500), (80721436685222091349893318411330846340108598238427886278155289/63879435542725491109973335617054274610353573500229400000000000), ⟨(1140374287/2500000000), (94789593/200000000)⟩, ⟨(5573009140569/31250000000000), (14876373515013/20000000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell48, strip248Cell49, strip248Cell50]⟩]⟩

theorem strip248Box7_checked : strip248Box7.check 15 = true := by decide +kernel

def strip248Box8 : CountCover :=
  ⟨⟨⟨(31/105), (83/280)⟩, ⟨(4887/12500), (146823/100000)⟩, (18611/100000), (17713/20000), (23853/50000), (36657/50000), (18611/100000), (12271/100000), (2565087381882177183093837988326035888653624078576469523244973/2032655247668657606513362865064808007880074106551800000000000), ⟨(1140374287/2500000000), (1175175537/2500000000)⟩, ⟨(5573009140569/31250000000000), (172542797868951/250000000000000)⟩⟩,
   [⟨⟨(31/105), (83/280)⟩, [strip248Cell51, strip248Cell52]⟩]⟩

theorem strip248Box8_checked : strip248Box8.check 15 = true := by decide +kernel

def strip248Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip248Box0, strip248Box0_checked⟩,
   ⟨strip248Box1, strip248Box1_checked⟩,
   ⟨strip248Box2, strip248Box2_checked⟩,
   ⟨strip248Box3, strip248Box3_checked⟩,
   ⟨strip248Box4, strip248Box4_checked⟩,
   ⟨strip248Box5, strip248Box5_checked⟩,
   ⟨strip248Box6, strip248Box6_checked⟩,
   ⟨strip248Box7, strip248Box7_checked⟩,
   ⟨strip248Box8, strip248Box8_checked⟩]

end Sharp.Step15.CountPlacement
