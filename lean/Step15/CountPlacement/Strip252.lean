module

public import Step15.Cover.Strip252

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip252Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From0.certified 0 (by decide +kernel)⟩

def strip252Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(3/10), (253/840)⟩, ⟨0, (1/16)⟩, strip252From0.certified 1 (by decide +kernel)⟩

def strip252Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(3/10), (101/336)⟩, ⟨(1/16), (1/8)⟩, strip252From0.certified 2 (by decide +kernel)⟩

def strip252Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(101/336), (253/840)⟩, ⟨(1/16), (1/8)⟩, strip252From0.certified 3 (by decide +kernel)⟩

def strip252Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(3/10), (101/336)⟩, ⟨(1/8), (5/32)⟩, strip252From0.certified 4 (by decide +kernel)⟩

def strip252Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(101/336), (253/840)⟩, ⟨(1/8), (5/32)⟩, strip252From0.certified 5 (by decide +kernel)⟩

def strip252Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(188213277947963/625000000000000), (253/840)⟩, ⟨(5/32), (3/16)⟩, strip252From0.certified 6 (by decide +kernel)⟩

def strip252Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From0.certified 7 (by decide +kernel)⟩

def strip252Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(3/10), (253/840)⟩, ⟨0, (1/16)⟩, strip252From0.certified 8 (by decide +kernel)⟩

def strip252Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(3/10), (101/336)⟩, ⟨(1/16), (1/8)⟩, strip252From0.certified 9 (by decide +kernel)⟩

def strip252Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(101/336), (253/840)⟩, ⟨(1/16), (1/8)⟩, strip252From0.certified 10 (by decide +kernel)⟩

def strip252Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(3/10), (101/336)⟩, ⟨(1/8), (3/16)⟩, strip252From0.certified 11 (by decide +kernel)⟩

def strip252Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(101/336), (253/840)⟩, ⟨(1/8), (3/16)⟩, strip252From0.certified 12 (by decide +kernel)⟩

def strip252Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(3/10), (101/336)⟩, ⟨(1/8), (3/16)⟩, strip252From0.certified 13 (by decide +kernel)⟩

def strip252Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(101/336), (253/840)⟩, ⟨(1/8), (3/16)⟩, strip252From0.certified 14 (by decide +kernel)⟩

def strip252Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(3/10), (253/840)⟩, ⟨(-13/16), (-3/4)⟩, strip252From0.certified 15 (by decide +kernel)⟩

def strip252Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(3/10), (253/840)⟩, ⟨(-3/4), (-1/2)⟩, strip252From16.certified 0 (by decide +kernel)⟩

def strip252Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From16.certified 1 (by decide +kernel)⟩

def strip252Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(3/10), (101/336)⟩, ⟨(1/8), (5/32)⟩, strip252From16.certified 2 (by decide +kernel)⟩

def strip252Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(3/10), (101/336)⟩, ⟨(-27/32), (-13/16)⟩, strip252From16.certified 3 (by decide +kernel)⟩

def strip252Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(101/336), (253/840)⟩, ⟨(1/8), (3/16)⟩, strip252From16.certified 4 (by decide +kernel)⟩

def strip252Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(3/10), (253/840)⟩, ⟨(-13/16), (-3/4)⟩, strip252From16.certified 5 (by decide +kernel)⟩

def strip252Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(3/10), (253/840)⟩, ⟨(-3/4), (-1/2)⟩, strip252From16.certified 6 (by decide +kernel)⟩

def strip252Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From16.certified 7 (by decide +kernel)⟩

def strip252Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(3/10), (101/336)⟩, ⟨(1/8), (3/16)⟩, strip252From16.certified 8 (by decide +kernel)⟩

def strip252Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(101/336), (253/840)⟩, ⟨(1/8), (3/16)⟩, strip252From16.certified 9 (by decide +kernel)⟩

def strip252Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(3/10), (253/840)⟩, ⟨(-13/16), (-3/4)⟩, strip252From16.certified 10 (by decide +kernel)⟩

def strip252Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(3/10), (253/840)⟩, ⟨(-3/4), (-1/2)⟩, strip252From16.certified 11 (by decide +kernel)⟩

def strip252Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From16.certified 12 (by decide +kernel)⟩

def strip252Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(3/10), (1009/3360)⟩, ⟨(1/8), (9/64)⟩, strip252From16.certified 13 (by decide +kernel)⟩

def strip252Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(3/10), (4033/13440)⟩, ⟨(9/64), (5/32)⟩, strip252From16.certified 14 (by decide +kernel)⟩

def strip252Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(4033/13440), (2017/6720)⟩, ⟨(9/64), (5/32)⟩, strip252From16.certified 15 (by decide +kernel)⟩

def strip252Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(2017/6720), (269/896)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 0 (by decide +kernel)⟩

def strip252Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(269/896), (1009/3360)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 1 (by decide +kernel)⟩

def strip252Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(1009/3360), (101/336)⟩, ⟨(1/8), (9/64)⟩, strip252From32.certified 2 (by decide +kernel)⟩

def strip252Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(1009/3360), (4037/13440)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 3 (by decide +kernel)⟩

def strip252Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(4037/13440), (673/2240)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 4 (by decide +kernel)⟩

def strip252Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(673/2240), (577/1920)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 5 (by decide +kernel)⟩

def strip252Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(577/1920), (101/336)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 6 (by decide +kernel)⟩

def strip252Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(3/10), (1009/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip252From32.certified 7 (by decide +kernel)⟩

def strip252Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(1009/3360), (101/336)⟩, ⟨(-27/32), (-13/16)⟩, strip252From32.certified 8 (by decide +kernel)⟩

def strip252Cell41 : CountRectangle :=
  ⟨41, 4, ⟨(101/336), (337/1120)⟩, ⟨(1/8), (9/64)⟩, strip252From32.certified 9 (by decide +kernel)⟩

def strip252Cell42 : CountRectangle :=
  ⟨42, 4, ⟨(101/336), (1347/4480)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 10 (by decide +kernel)⟩

def strip252Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(1347/4480), (2021/6720)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 11 (by decide +kernel)⟩

def strip252Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(2021/6720), (337/1120)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 12 (by decide +kernel)⟩

def strip252Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(337/1120), (18807421876449/62500000000000)⟩, ⟨(1/8), (9/64)⟩, strip252From32.certified 13 (by decide +kernel)⟩

def strip252Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(337/1120), (289/960)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 14 (by decide +kernel)⟩

def strip252Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(289/960), (253/840)⟩, ⟨(9/64), (5/32)⟩, strip252From32.certified 15 (by decide +kernel)⟩

def strip252Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(101/336), (337/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip252From48.certified 0 (by decide +kernel)⟩

def strip252Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(337/1120), (253/840)⟩, ⟨(-27/32), (-13/16)⟩, strip252From48.certified 1 (by decide +kernel)⟩

def strip252Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(3/10), (253/840)⟩, ⟨(-13/16), (-3/4)⟩, strip252From48.certified 2 (by decide +kernel)⟩

def strip252Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(3/10), (253/840)⟩, ⟨(-3/4), (-1/2)⟩, strip252From48.certified 3 (by decide +kernel)⟩

def strip252Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From48.certified 4 (by decide +kernel)⟩

def strip252Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), 0⟩, strip252From48.certified 5 (by decide +kernel)⟩

def strip252Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(3/10), (253/840)⟩, ⟨0, (1/2)⟩, strip252From48.certified 6 (by decide +kernel)⟩

def strip252Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/2), (-1/4)⟩, strip252From48.certified 7 (by decide +kernel)⟩

def strip252Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(3/10), (253/840)⟩, ⟨(-1/4), 0⟩, strip252From48.certified 8 (by decide +kernel)⟩

def strip252Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(3/10), (253/840)⟩, ⟨0, (1/2)⟩, strip252From48.certified 9 (by decide +kernel)⟩

def strip252Box0 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-167689/100000), (-19687/25000)⟩, (9413/50000), (88237/100000), (49681/100000), (19029/25000), (9413/50000), (6691/50000), (350772102339331292289318135246746926770800163044140955759/279404963275564516228019543891897168201228855212500000000), ⟨(2291287847/5000000000), (2361278467/5000000000)⟩, ⟨(-395960424852763/500000000000000), (-45108583843889/125000000000000)⟩⟩,
   [⟨⟨(3/10), (101/336)⟩, [strip252Cell0, strip252Cell1, strip252Cell2, strip252Cell4]⟩,
    ⟨⟨(101/336), (188213277947963/625000000000000)⟩, [strip252Cell0, strip252Cell1, strip252Cell3, strip252Cell5]⟩,
    ⟨⟨(188213277947963/625000000000000), (253/840)⟩, [strip252Cell0, strip252Cell1, strip252Cell3, strip252Cell5, strip252Cell6]⟩]⟩

theorem strip252Box0_checked : strip252Box0.check 15 = true := by decide +kernel

def strip252Box1 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-162641/100000), (-19687/25000)⟩, (3629/20000), (88787/100000), (12033/25000), (74097/100000), (3629/20000), (613/5000), (1362317158220731304971217495353874132014722945183855359/1089035806974865640761310041504616449648012837500000000), ⟨(2291287847/5000000000), (4717747767/10000000000)⟩, ⟨(-767299214572647/1000000000000000), (-45108583843889/125000000000000)⟩⟩,
   [⟨⟨(3/10), (101/336)⟩, [strip252Cell7, strip252Cell8, strip252Cell9, strip252Cell11]⟩,
    ⟨⟨(101/336), (253/840)⟩, [strip252Cell7, strip252Cell8, strip252Cell10, strip252Cell12]⟩]⟩

theorem strip252Box1_checked : strip252Box1.check 15 = true := by decide +kernel

def strip252Box2 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (16069/100000), (22487/25000), (22023/50000), (13759/20000), (16069/100000), (11187/100000), (2030812069030998084442066653341680333486987692495704625647/1616089981950590444470954664855150827673321309512500000000), ⟨(2291287847/5000000000), (2351528439/5000000000)⟩, ⟨(-185180513042811/500000000000000), (91937707379583/500000000000000)⟩⟩,
   [⟨⟨(3/10), (101/336)⟩, [strip252Cell13, strip252Cell15, strip252Cell16, strip252Cell17]⟩,
    ⟨⟨(101/336), (253/840)⟩, [strip252Cell14, strip252Cell15, strip252Cell16, strip252Cell17]⟩]⟩

theorem strip252Box2_checked : strip252Box2.check 15 = true := by decide +kernel

def strip252Box3 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (21549/100000), (86471/100000), (25847/50000), (3087/4000), (21549/100000), (15429/100000), (12961/9600), ⟨(2291287847/5000000000), (1185434449/2500000000)⟩, ⟨(-93351777424301/250000000000000), (46346930652553/250000000000000)⟩⟩,
   [⟨⟨(3/10), (101/336)⟩, [strip252Cell18, strip252Cell19, strip252Cell21, strip252Cell22, strip252Cell23]⟩,
    ⟨⟨(101/336), (253/840)⟩, [strip252Cell20, strip252Cell21, strip252Cell22, strip252Cell23]⟩]⟩

theorem strip252Box3_checked : strip252Box3.check 15 = true := by decide +kernel

def strip252Box4 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (8639/50000), (89111/100000), (21083/50000), (3303/5000), (8639/50000), (5877/50000), (4417199870452981036050654731759471118906064239982397178587/3524626552108732244698105471410390318778947603825000000000), ⟨(2291287847/5000000000), (4711617981/10000000000)⟩, ⟨(-371035204385769/1000000000000000), (184210128203157/1000000000000000)⟩⟩,
   [⟨⟨(3/10), (101/336)⟩, [strip252Cell24, strip252Cell26, strip252Cell27, strip252Cell28]⟩,
    ⟨⟨(101/336), (253/840)⟩, [strip252Cell25, strip252Cell26, strip252Cell27, strip252Cell28]⟩]⟩

theorem strip252Box4_checked : strip252Box4.check 15 = true := by decide +kernel

def strip252Box5 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(-78749/100000), (39097/100000)⟩, (2637/12500), (86803/100000), (1947/4000), (73159/100000), (2637/12500), (3589/25000), (42083/32000), ⟨(2291287847/5000000000), (59231903/125000000)⟩, ⟨(-4664453129347/12500000000000), (2315789711591/12500000000000)⟩⟩,
   [⟨⟨(3/10), (4033/13440)⟩, [strip252Cell29, strip252Cell30, strip252Cell39, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(4033/13440), (2017/6720)⟩, [strip252Cell29, strip252Cell31, strip252Cell39, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(2017/6720), (269/896)⟩, [strip252Cell29, strip252Cell32, strip252Cell39, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(269/896), (1009/3360)⟩, [strip252Cell29, strip252Cell33, strip252Cell39, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(1009/3360), (4037/13440)⟩, [strip252Cell34, strip252Cell35, strip252Cell40, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(4037/13440), (673/2240)⟩, [strip252Cell34, strip252Cell36, strip252Cell40, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(673/2240), (577/1920)⟩, [strip252Cell34, strip252Cell37, strip252Cell40, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(577/1920), (101/336)⟩, [strip252Cell34, strip252Cell38, strip252Cell40, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(101/336), (1347/4480)⟩, [strip252Cell41, strip252Cell42, strip252Cell48, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(1347/4480), (2021/6720)⟩, [strip252Cell41, strip252Cell43, strip252Cell48, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(2021/6720), (337/1120)⟩, [strip252Cell41, strip252Cell44, strip252Cell48, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(337/1120), (18807421876449/62500000000000)⟩, [strip252Cell45, strip252Cell46, strip252Cell49, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(18807421876449/62500000000000), (289/960)⟩, [strip252Cell46, strip252Cell49, strip252Cell50, strip252Cell51, strip252Cell52]⟩,
    ⟨⟨(289/960), (253/840)⟩, [strip252Cell47, strip252Cell49, strip252Cell50, strip252Cell51, strip252Cell52]⟩]⟩

theorem strip252Box5_checked : strip252Box5.check 15 = true := by decide +kernel

def strip252Box6 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(4887/12500), (15589/10000)⟩, (18569/100000), (22103/25000), (4937/10000), (15119/20000), (18569/100000), (823/6250), (26609055521678659876122474813523845032913775124187247773301/21194180423360686871838457913130816865277905145475000000000), ⟨(2291287847/5000000000), (1180185649/2500000000)⟩, ⟨(11197523708289/62500000000000), (18397914082261/25000000000000)⟩⟩,
   [⟨⟨(3/10), (253/840)⟩, [strip252Cell53, strip252Cell54]⟩]⟩

theorem strip252Box6_checked : strip252Box6.check 15 = true := by decide +kernel

def strip252Box7 : CountCover :=
  ⟨⟨⟨(3/10), (253/840)⟩, ⟨(4887/12500), (156941/100000)⟩, (23429/100000), (17033/20000), (1693/3125), (20193/25000), (23429/100000), (3241/20000), (3279402301629803584344864287761135449899635584723379655621058553883/2632283023025878868287597679167127420461048347260999368425000000000), ⟨(2291287847/5000000000), (23774677/50000000)⟩, ⟨(11197523708289/62500000000000), (3731221583057/5000000000000)⟩⟩,
   [⟨⟨(3/10), (253/840)⟩, [strip252Cell55, strip252Cell56, strip252Cell57]⟩]⟩

theorem strip252Box7_checked : strip252Box7.check 15 = true := by decide +kernel

def strip252Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip252Box0, strip252Box0_checked⟩,
   ⟨strip252Box1, strip252Box1_checked⟩,
   ⟨strip252Box2, strip252Box2_checked⟩,
   ⟨strip252Box3, strip252Box3_checked⟩,
   ⟨strip252Box4, strip252Box4_checked⟩,
   ⟨strip252Box5, strip252Box5_checked⟩,
   ⟨strip252Box6, strip252Box6_checked⟩,
   ⟨strip252Box7, strip252Box7_checked⟩]

end Sharp.Step15.CountPlacement
