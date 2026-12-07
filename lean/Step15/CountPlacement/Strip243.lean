module

public import Step15.Cover.Strip243

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip243Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/2), (-1/4)⟩, strip243From0.certified 0 (by decide +kernel)⟩

def strip243Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/4), 0⟩, strip243From0.certified 1 (by decide +kernel)⟩

def strip243Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 2 (by decide +kernel)⟩

def strip243Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/2), (-3/8)⟩, strip243From0.certified 3 (by decide +kernel)⟩

def strip243Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(81/280), (61/210)⟩, ⟨(-3/8), (-1/4)⟩, strip243From0.certified 4 (by decide +kernel)⟩

def strip243Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/4), 0⟩, strip243From0.certified 5 (by decide +kernel)⟩

def strip243Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 6 (by decide +kernel)⟩

def strip243Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(81/280), (61/210)⟩, ⟨0, (1/8)⟩, strip243From0.certified 7 (by decide +kernel)⟩

def strip243Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(81/280), (61/210)⟩, ⟨(1/8), (3/16)⟩, strip243From0.certified 8 (by decide +kernel)⟩

def strip243Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(81/280), (61/210)⟩, ⟨(-13/16), (-3/4)⟩, strip243From0.certified 9 (by decide +kernel)⟩

def strip243Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From0.certified 10 (by decide +kernel)⟩

def strip243Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 11 (by decide +kernel)⟩

def strip243Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From0.certified 12 (by decide +kernel)⟩

def strip243Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(81/280), (61/210)⟩, ⟨0, (1/8)⟩, strip243From0.certified 13 (by decide +kernel)⟩

def strip243Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(81/280), (487/1680)⟩, ⟨(1/8), (3/16)⟩, strip243From0.certified 14 (by decide +kernel)⟩

def strip243Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(487/1680), (61/210)⟩, ⟨(1/8), (3/16)⟩, strip243From0.certified 15 (by decide +kernel)⟩

def strip243Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(81/280), (61/210)⟩, ⟨(-13/16), (-3/4)⟩, strip243From16.certified 0 (by decide +kernel)⟩

def strip243Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From16.certified 1 (by decide +kernel)⟩

def strip243Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From16.certified 2 (by decide +kernel)⟩

def strip243Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(81/280), (61/210)⟩, ⟨(-1/4), 0⟩, strip243From16.certified 3 (by decide +kernel)⟩

def strip243Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(81/280), (61/210)⟩, ⟨0, (1/16)⟩, strip243From16.certified 4 (by decide +kernel)⟩

def strip243Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(81/280), (487/1680)⟩, ⟨(1/16), (1/8)⟩, strip243From16.certified 5 (by decide +kernel)⟩

def strip243Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(487/1680), (61/210)⟩, ⟨(1/16), (1/8)⟩, strip243From16.certified 6 (by decide +kernel)⟩

def strip243Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(725375074665529/2500000000000000), (61/210)⟩, ⟨(1/8), (3/16)⟩, strip243From16.certified 7 (by decide +kernel)⟩

def strip243Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(81/280), (61/210)⟩, ⟨0, (1/8)⟩, strip243From16.certified 8 (by decide +kernel)⟩

def strip243Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(81/280), (487/1680)⟩, ⟨(1/8), (3/16)⟩, strip243From16.certified 9 (by decide +kernel)⟩

def strip243Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(487/1680), (61/210)⟩, ⟨(1/8), (3/16)⟩, strip243From16.certified 10 (by decide +kernel)⟩

def strip243Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(81/280), (61/210)⟩, ⟨(-13/16), (-3/4)⟩, strip243From16.certified 11 (by decide +kernel)⟩

def strip243Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(723887521185321/2500000000000000), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From16.certified 12 (by decide +kernel)⟩

def strip243Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(81/280), (61/210)⟩, ⟨0, (1/8)⟩, strip243From16.certified 13 (by decide +kernel)⟩

def strip243Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(81/280), (487/1680)⟩, ⟨(1/8), (3/16)⟩, strip243From16.certified 14 (by decide +kernel)⟩

def strip243Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(487/1680), (61/210)⟩, ⟨(1/8), (3/16)⟩, strip243From16.certified 15 (by decide +kernel)⟩

def strip243Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(81/280), (61/210)⟩, ⟨(-13/16), (-3/4)⟩, strip243From32.certified 0 (by decide +kernel)⟩

def strip243Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(723887521185321/2500000000000000), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From32.certified 1 (by decide +kernel)⟩

def strip243Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(81/280), (34772181886411/120000000000000)⟩, ⟨(-25/32), (-3/4)⟩, strip243From32.certified 2 (by decide +kernel)⟩

def strip243Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/4), (-1/2)⟩, strip243From32.certified 3 (by decide +kernel)⟩

def strip243Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), 0⟩, strip243From32.certified 4 (by decide +kernel)⟩

def strip243Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/2), (-3/8)⟩, strip243From32.certified 5 (by decide +kernel)⟩

def strip243Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(81/280), (61/210)⟩, ⟨(-3/8), (-5/16)⟩, strip243From32.certified 6 (by decide +kernel)⟩

def strip243Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(81/280), (487/1680)⟩, ⟨(-5/16), (-1/4)⟩, strip243From32.certified 7 (by decide +kernel)⟩

def strip243Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(487/1680), (61/210)⟩, ⟨(-5/16), (-1/4)⟩, strip243From32.certified 8 (by decide +kernel)⟩

def strip243Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(81/280), (487/1680)⟩, ⟨(-1/4), (-3/16)⟩, strip243From32.certified 9 (by decide +kernel)⟩

def strip243Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(487/1680), (61/210)⟩, ⟨(-1/4), (-7/32)⟩, strip243From32.certified 10 (by decide +kernel)⟩

def strip243Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(487/1680), (61/210)⟩, ⟨(-7/32), (-3/16)⟩, strip243From32.certified 11 (by decide +kernel)⟩

def strip243Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(81/280), (487/1680)⟩, ⟨(-3/16), (-5/32)⟩, strip243From32.certified 12 (by decide +kernel)⟩

def strip243Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(81/280), (487/1680)⟩, ⟨(-5/32), (-1/8)⟩, strip243From32.certified 13 (by decide +kernel)⟩

def strip243Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(487/1680), (61/210)⟩, ⟨(-3/16), (-5/32)⟩, strip243From32.certified 14 (by decide +kernel)⟩

def strip243Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(487/1680), (61/210)⟩, ⟨(-5/32), (-1/8)⟩, strip243From32.certified 15 (by decide +kernel)⟩

def strip243Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(81/280), (61/210)⟩, ⟨(-1/8), 0⟩, strip243From48.certified 0 (by decide +kernel)⟩

def strip243Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(81/280), (61/210)⟩, ⟨0, (1/2)⟩, strip243From48.certified 1 (by decide +kernel)⟩

def strip243Box0 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-85437/50000), (-15931/20000)⟩, (20817/100000), (17427/20000), (26533/50000), (40341/50000), (20817/100000), (7159/50000), (2447222200190014419081445129072385749678049298641287408402333/1910729862036350083117852070252356975949061927066614062500000), ⟨(4534307993/10000000000), (18321011/39062500)⟩, ⟨(-1565292216807/1953125000000), (-72236060636483/200000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell0, strip243Cell1]⟩]⟩

theorem strip243Box0_checked : strip243Box0.check 15 = true := by decide +kernel

def strip243Box1 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-161367/100000), (-15931/20000)⟩, (17241/100000), (11191/12500), (24277/50000), (74747/100000), (17241/100000), (11393/100000), (1715088654114931864947908725615873164957531189884137652884463/1337855216047418080831353053231211237862643445786168750000000), ⟨(4534307993/10000000000), (4664694773/10000000000)⟩, ⟨(-752727801434691/1000000000000000), (-72236060636483/200000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell2]⟩]⟩

theorem strip243Box1_checked : strip243Box1.check 15 = true := by decide +kernel

def strip243Box2 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-34409/20000), (-15931/20000)⟩, (1093/5000), (87179/100000), (46533/100000), (20007/25000), (1093/5000), (13751/100000), (15361/12000), ⟨(4534307993/10000000000), (4697585621/10000000000)⟩, ⟨(-161639223632989/200000000000000), (-72236060636483/200000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell3, strip243Cell4, strip243Cell5]⟩]⟩

theorem strip243Box2_checked : strip243Box2.check 15 = true := by decide +kernel

def strip243Box3 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-9957/12500), (9623/25000)⟩, (16803/100000), (44847/50000), (45517/100000), (70729/100000), (16803/100000), (2797/25000), (34818415783015217367410252970742221737427858258179066017120093/27122835656283617387864648112053354431462825404141356250000000), ⟨(4534307993/10000000000), (4661563829/10000000000)⟩, ⟨(-46415191045353/125000000000000), (44858228726467/250000000000000)⟩⟩,
   [⟨⟨(81/280), (61/210)⟩, [strip243Cell6, strip243Cell7, strip243Cell8, strip243Cell9, strip243Cell10, strip243Cell11]⟩]⟩

theorem strip243Box3_checked : strip243Box3.check 15 = true := by decide +kernel

def strip243Box4 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-9957/12500), (9623/25000)⟩, (18169/100000), (22209/25000), (23067/50000), (14093/20000), (18169/100000), (11969/100000), (212025534508566832941329775541156767019492419165634244094689/165487223482037848235456792066594156249040207885822656250000), ⟨(4534307993/10000000000), (29195759/62500000)⟩, ⟨(-290702172363/781250000000), (280950788857/1562500000000)⟩⟩,
   [⟨⟨(81/280), (487/1680)⟩, [strip243Cell12, strip243Cell13, strip243Cell14, strip243Cell16, strip243Cell17, strip243Cell18]⟩,
    ⟨⟨(487/1680), (61/210)⟩, [strip243Cell12, strip243Cell13, strip243Cell15, strip243Cell16, strip243Cell17, strip243Cell18]⟩]⟩

theorem strip243Box4_checked : strip243Box4.check 15 = true := by decide +kernel

def strip243Box5 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-9957/12500), (-25059/50000)⟩, (21271/100000), (43653/50000), (43079/100000), (74981/100000), (21271/100000), (13627/100000), (15361/12000), ⟨(4534307993/10000000000), (1173351077/2500000000)⟩, ⟨(-11683056673689/31250000000000), (-113625223996587/500000000000000)⟩⟩,
   [⟨⟨(81/280), (487/1680)⟩, [strip243Cell19, strip243Cell20, strip243Cell21]⟩,
    ⟨⟨(487/1680), (725375074665529/2500000000000000)⟩, [strip243Cell19, strip243Cell20, strip243Cell22]⟩,
    ⟨⟨(725375074665529/2500000000000000), (61/210)⟩, [strip243Cell19, strip243Cell20, strip243Cell22, strip243Cell23]⟩]⟩

theorem strip243Box5_checked : strip243Box5.check 15 = true := by decide +kernel

def strip243Box6 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-50119/100000), (-10291/50000)⟩, (1757/10000), (89099/100000), (18413/50000), (8423/12500), (1757/10000), (2297/20000), (15361/12000), ⟨(4534307993/10000000000), (186681807/400000000)⟩, ⟨(-9356305485033/40000000000000), (-46662563555963/500000000000000)⟩⟩,
   [⟨⟨(81/280), (723887521185321/2500000000000000)⟩, [strip243Cell24, strip243Cell25, strip243Cell27]⟩,
    ⟨⟨(723887521185321/2500000000000000), (487/1680)⟩, [strip243Cell24, strip243Cell25, strip243Cell27, strip243Cell28]⟩,
    ⟨⟨(487/1680), (61/210)⟩, [strip243Cell24, strip243Cell26, strip243Cell27, strip243Cell28]⟩]⟩

theorem strip243Box6_checked : strip243Box6.check 15 = true := by decide +kernel

def strip243Box7 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-50119/100000), (-10291/50000)⟩, (5251/25000), (43739/50000), (42111/100000), (37101/50000), (5251/25000), (84/625), (12961/9600), ⟨(4534307993/10000000000), (2345753823/5000000000)⟩, ⟨(-117566835854937/500000000000000), (-46662563555963/500000000000000)⟩⟩,
   [⟨⟨(81/280), (723887521185321/2500000000000000)⟩, [strip243Cell29, strip243Cell30, strip243Cell32]⟩,
    ⟨⟨(723887521185321/2500000000000000), (487/1680)⟩, [strip243Cell29, strip243Cell30, strip243Cell32, strip243Cell33]⟩,
    ⟨⟨(487/1680), (61/210)⟩, [strip243Cell29, strip243Cell31, strip243Cell32, strip243Cell33]⟩]⟩

theorem strip243Box7_checked : strip243Box7.check 15 = true := by decide +kernel

def strip243Box8 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(-20583/100000), (9623/25000)⟩, (20713/100000), (43803/50000), (2657/6250), (4621/6250), (20713/100000), (2651/20000), (15361/12000), ⟨(4534307993/10000000000), (37515517/80000000)⟩, ⟨(-772181886411/8000000000000), (361011820091/2000000000000)⟩⟩,
   [⟨⟨(81/280), (34772181886411/120000000000000)⟩, [strip243Cell34, strip243Cell35, strip243Cell36]⟩,
    ⟨⟨(34772181886411/120000000000000), (61/210)⟩, [strip243Cell35, strip243Cell36]⟩]⟩

theorem strip243Box8_checked : strip243Box8.check 15 = true := by decide +kernel

def strip243Box9 : CountCover :=
  ⟨⟨⟨(81/280), (61/210)⟩, ⟨(38491/100000), (156639/100000)⟩, (5773/20000), (4083/5000), (382/625), (44531/50000), (5773/20000), (9699/50000), (23139833950132951918484500811679796861743973909441/18308790630166501440567882290268533609712500000000), ⟨(4534307993/10000000000), (2373515887/5000000000)⟩, ⟨(174530048958563/1000000000000000), (371785155023793/500000000000000)⟩⟩,
   [⟨⟨(81/280), (487/1680)⟩, [strip243Cell37, strip243Cell38, strip243Cell39, strip243Cell41, strip243Cell44, strip243Cell45, strip243Cell48, strip243Cell49]⟩,
    ⟨⟨(487/1680), (61/210)⟩, [strip243Cell37, strip243Cell38, strip243Cell40, strip243Cell42, strip243Cell43, strip243Cell46, strip243Cell47, strip243Cell48, strip243Cell49]⟩]⟩

theorem strip243Box9_checked : strip243Box9.check 15 = true := by decide +kernel

def strip243Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip243Box0, strip243Box0_checked⟩,
   ⟨strip243Box1, strip243Box1_checked⟩,
   ⟨strip243Box2, strip243Box2_checked⟩,
   ⟨strip243Box3, strip243Box3_checked⟩,
   ⟨strip243Box4, strip243Box4_checked⟩,
   ⟨strip243Box5, strip243Box5_checked⟩,
   ⟨strip243Box6, strip243Box6_checked⟩,
   ⟨strip243Box7, strip243Box7_checked⟩,
   ⟨strip243Box8, strip243Box8_checked⟩,
   ⟨strip243Box9, strip243Box9_checked⟩]

end Sharp.Step15.CountPlacement
