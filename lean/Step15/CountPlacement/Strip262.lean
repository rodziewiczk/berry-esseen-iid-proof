module

public import Step15.Cover.Strip262

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip262Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From0.certified 0 (by decide +kernel)⟩

def strip262Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(131/420), (263/840)⟩, ⟨0, (1/16)⟩, strip262From0.certified 1 (by decide +kernel)⟩

def strip262Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(131/420), (5/16)⟩, ⟨(1/16), (1/8)⟩, strip262From0.certified 2 (by decide +kernel)⟩

def strip262Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(5/16), (263/840)⟩, ⟨(1/16), (1/8)⟩, strip262From0.certified 3 (by decide +kernel)⟩

def strip262Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(131/420), (5/16)⟩, ⟨(1/8), (3/16)⟩, strip262From0.certified 4 (by decide +kernel)⟩

def strip262Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(5/16), (263/840)⟩, ⟨(1/8), (3/16)⟩, strip262From0.certified 5 (by decide +kernel)⟩

def strip262Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(131/420), (263/840)⟩, ⟨(-13/16), (-3/4)⟩, strip262From0.certified 6 (by decide +kernel)⟩

def strip262Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(131/420), (263/840)⟩, ⟨(-3/4), (-1/2)⟩, strip262From0.certified 7 (by decide +kernel)⟩

def strip262Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From0.certified 8 (by decide +kernel)⟩

def strip262Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(131/420), (263/840)⟩, ⟨0, (1/16)⟩, strip262From0.certified 9 (by decide +kernel)⟩

def strip262Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(131/420), (5/16)⟩, ⟨(1/16), (1/8)⟩, strip262From0.certified 10 (by decide +kernel)⟩

def strip262Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(5/16), (263/840)⟩, ⟨(1/16), (1/8)⟩, strip262From0.certified 11 (by decide +kernel)⟩

def strip262Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(131/420), (5/16)⟩, ⟨(1/8), (3/16)⟩, strip262From0.certified 12 (by decide +kernel)⟩

def strip262Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(5/16), (263/840)⟩, ⟨(1/8), (3/16)⟩, strip262From0.certified 13 (by decide +kernel)⟩

def strip262Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(131/420), (263/840)⟩, ⟨(-13/16), (-3/4)⟩, strip262From0.certified 14 (by decide +kernel)⟩

def strip262Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(131/420), (263/840)⟩, ⟨(-3/4), (-1/2)⟩, strip262From0.certified 15 (by decide +kernel)⟩

def strip262Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From16.certified 0 (by decide +kernel)⟩

def strip262Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(131/420), (263/840)⟩, ⟨0, (1/4)⟩, strip262From16.certified 1 (by decide +kernel)⟩

def strip262Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(131/420), (263/840)⟩, ⟨(1/4), (1/2)⟩, strip262From16.certified 2 (by decide +kernel)⟩

def strip262Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(131/420), (2048692792406779/6562500000000000)⟩, ⟨(-45/64), (-11/16)⟩, strip262From16.certified 3 (by decide +kernel)⟩

def strip262Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(2048692792406779/6562500000000000), (48821680590799/156250000000000)⟩, ⟨(-45/64), (-11/16)⟩, strip262From16.certified 4 (by decide +kernel)⟩

def strip262Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(131/420), (5/16)⟩, ⟨(-11/16), (-5/8)⟩, strip262From16.certified 5 (by decide +kernel)⟩

def strip262Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(5/16), (263/840)⟩, ⟨(-11/16), (-5/8)⟩, strip262From16.certified 6 (by decide +kernel)⟩

def strip262Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(131/420), (263/840)⟩, ⟨(-5/8), (-1/2)⟩, strip262From16.certified 7 (by decide +kernel)⟩

def strip262Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(131/420), (263/840)⟩, ⟨(-1/2), (-3/8)⟩, strip262From16.certified 8 (by decide +kernel)⟩

def strip262Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(131/420), (5/16)⟩, ⟨(-3/8), (-5/16)⟩, strip262From16.certified 9 (by decide +kernel)⟩

def strip262Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(5/16), (263/840)⟩, ⟨(-3/8), (-5/16)⟩, strip262From16.certified 10 (by decide +kernel)⟩

def strip262Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(131/420), (1049/3360)⟩, ⟨(-5/16), (-9/32)⟩, strip262From16.certified 11 (by decide +kernel)⟩

def strip262Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(1049/3360), (5/16)⟩, ⟨(-5/16), (-9/32)⟩, strip262From16.certified 12 (by decide +kernel)⟩

def strip262Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(131/420), (1049/3360)⟩, ⟨(-9/32), (-17/64)⟩, strip262From16.certified 13 (by decide +kernel)⟩

def strip262Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(131/420), (1049/3360)⟩, ⟨(-17/64), (-1/4)⟩, strip262From16.certified 14 (by decide +kernel)⟩

def strip262Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(1049/3360), (2099/6720)⟩, ⟨(-9/32), (-17/64)⟩, strip262From16.certified 15 (by decide +kernel)⟩

def strip262Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(2099/6720), (5/16)⟩, ⟨(-9/32), (-17/64)⟩, strip262From32.certified 0 (by decide +kernel)⟩

def strip262Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(1049/3360), (5/16)⟩, ⟨(-17/64), (-1/4)⟩, strip262From32.certified 1 (by decide +kernel)⟩

def strip262Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(5/16), (1051/3360)⟩, ⟨(-5/16), (-9/32)⟩, strip262From32.certified 2 (by decide +kernel)⟩

def strip262Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(1051/3360), (263/840)⟩, ⟨(-5/16), (-9/32)⟩, strip262From32.certified 3 (by decide +kernel)⟩

def strip262Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(5/16), (2101/6720)⟩, ⟨(-9/32), (-17/64)⟩, strip262From32.certified 4 (by decide +kernel)⟩

def strip262Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(2101/6720), (1051/3360)⟩, ⟨(-9/32), (-17/64)⟩, strip262From32.certified 5 (by decide +kernel)⟩

def strip262Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(5/16), (1051/3360)⟩, ⟨(-17/64), (-1/4)⟩, strip262From32.certified 6 (by decide +kernel)⟩

def strip262Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(1051/3360), (701/2240)⟩, ⟨(-9/32), (-17/64)⟩, strip262From32.certified 7 (by decide +kernel)⟩

def strip262Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(701/2240), (263/840)⟩, ⟨(-9/32), (-17/64)⟩, strip262From32.certified 8 (by decide +kernel)⟩

def strip262Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(1051/3360), (263/840)⟩, ⟨(-17/64), (-1/4)⟩, strip262From32.certified 9 (by decide +kernel)⟩

def strip262Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(131/420), (5/16)⟩, ⟨(-1/4), (-3/16)⟩, strip262From32.certified 10 (by decide +kernel)⟩

def strip262Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(5/16), (263/840)⟩, ⟨(-1/4), (-3/16)⟩, strip262From32.certified 11 (by decide +kernel)⟩

def strip262Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(131/420), (263/840)⟩, ⟨(-3/16), (-1/8)⟩, strip262From32.certified 12 (by decide +kernel)⟩

def strip262Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(156122802995009/500000000000000), (263/840)⟩, ⟨(-1/8), 0⟩, strip262From32.certified 13 (by decide +kernel)⟩

def strip262Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(131/420), (263/840)⟩, ⟨(-1/4), 0⟩, strip262From32.certified 14 (by decide +kernel)⟩

def strip262Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(131/420), (263/840)⟩, ⟨0, (1/4)⟩, strip262From32.certified 15 (by decide +kernel)⟩

def strip262Cell48 : CountRectangle :=
  ⟨48, 6, ⟨(131/420), (263/840)⟩, ⟨(-3/4), (-1/2)⟩, strip262From48.certified 0 (by decide +kernel)⟩

def strip262Box0 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-82479/50000), (-3111/4000)⟩, (1087/6250), (88939/100000), (46999/100000), (9023/12500), (1087/6250), (12863/100000), (12095581387758863123575515204156561223152647206096084189309/9849607198551992268819026226876174718394209061985000000000), ⟨(1158177937/2500000000), (4760895679/10000000000)⟩, ⟨(-392673914708241/500000000000000), (-3603091562007/10000000000000)⟩⟩,
   [⟨⟨(131/420), (5/16)⟩, [strip262Cell0, strip262Cell1, strip262Cell2, strip262Cell4, strip262Cell6, strip262Cell7]⟩,
    ⟨⟨(5/16), (263/840)⟩, [strip262Cell0, strip262Cell1, strip262Cell3, strip262Cell5, strip262Cell6, strip262Cell7]⟩]⟩

theorem strip262Box0_checked : strip262Box0.check 15 = true := by decide +kernel

def strip262Box1 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-79531/50000), (-3111/4000)⟩, (16421/100000), (44823/50000), (9097/20000), (35157/50000), (16421/100000), (11639/100000), (63647179404941372594732277894326671313830046529178461201328339/51977660107476903128541311069198057481665862955374060000000000), ⟨(1158177937/2500000000), (2377046189/5000000000)⟩, ⟨(-189048860457359/250000000000000), (-3603091562007/10000000000000)⟩⟩,
   [⟨⟨(131/420), (5/16)⟩, [strip262Cell8, strip262Cell9, strip262Cell10, strip262Cell12, strip262Cell14, strip262Cell15]⟩,
    ⟨⟨(5/16), (263/840)⟩, [strip262Cell8, strip262Cell9, strip262Cell11, strip262Cell13, strip262Cell14, strip262Cell15]⟩]⟩

theorem strip262Box1_checked : strip262Box1.check 15 = true := by decide +kernel

def strip262Box2 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-164543/100000), (-3111/4000)⟩, (4/25), (89887/100000), (9079/20000), (17599/25000), (4/25), (2927/25000), (12961/9600), ⟨(1158177937/2500000000), (2375569809/5000000000)⟩, ⟨(-390883383082287/500000000000000), (-3603091562007/10000000000000)⟩⟩,
   [⟨⟨(131/420), (263/840)⟩, [strip262Cell16, strip262Cell17, strip262Cell18]⟩]⟩

theorem strip262Box2_checked : strip262Box2.check 15 = true := by decide +kernel

def strip262Box3 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-4861/6250), (7949/20000)⟩, (24959/100000), (84023/100000), (5349/10000), (78379/100000), (24959/100000), (9/50), (4571053546894348127711510523071559475464923695268410091390032730938621/3749184868097773000050464452273591018648975582329198215032402500000000), ⟨(1158177937/2500000000), (2406792177/5000000000)⟩, ⟨(-11699416772397/31250000000000), (19131591014973/100000000000000)⟩⟩,
   [⟨⟨(131/420), (2048692792406779/6562500000000000)⟩, [strip262Cell19, strip262Cell21, strip262Cell23, strip262Cell24, strip262Cell25, strip262Cell27, strip262Cell29, strip262Cell30, strip262Cell42, strip262Cell44]⟩,
    ⟨⟨(2048692792406779/6562500000000000), (1049/3360)⟩, [strip262Cell20, strip262Cell21, strip262Cell23, strip262Cell24, strip262Cell25, strip262Cell27, strip262Cell29, strip262Cell30, strip262Cell42, strip262Cell44]⟩,
    ⟨⟨(1049/3360), (156122802995009/500000000000000)⟩, [strip262Cell20, strip262Cell21, strip262Cell23, strip262Cell24, strip262Cell25, strip262Cell28, strip262Cell31, strip262Cell33, strip262Cell42, strip262Cell44]⟩,
    ⟨⟨(156122802995009/500000000000000), (2099/6720)⟩, [strip262Cell20, strip262Cell21, strip262Cell23, strip262Cell24, strip262Cell25, strip262Cell28, strip262Cell31, strip262Cell33, strip262Cell42, strip262Cell44, strip262Cell45]⟩,
    ⟨⟨(2099/6720), (48821680590799/156250000000000)⟩, [strip262Cell20, strip262Cell21, strip262Cell23, strip262Cell24, strip262Cell25, strip262Cell28, strip262Cell32, strip262Cell33, strip262Cell42, strip262Cell44, strip262Cell45]⟩,
    ⟨⟨(48821680590799/156250000000000), (5/16)⟩, [strip262Cell21, strip262Cell23, strip262Cell24, strip262Cell25, strip262Cell28, strip262Cell32, strip262Cell33, strip262Cell42, strip262Cell44, strip262Cell45]⟩,
    ⟨⟨(5/16), (2101/6720)⟩, [strip262Cell22, strip262Cell23, strip262Cell24, strip262Cell26, strip262Cell34, strip262Cell36, strip262Cell38, strip262Cell43, strip262Cell44, strip262Cell45]⟩,
    ⟨⟨(2101/6720), (1051/3360)⟩, [strip262Cell22, strip262Cell23, strip262Cell24, strip262Cell26, strip262Cell34, strip262Cell37, strip262Cell38, strip262Cell43, strip262Cell44, strip262Cell45]⟩,
    ⟨⟨(1051/3360), (701/2240)⟩, [strip262Cell22, strip262Cell23, strip262Cell24, strip262Cell26, strip262Cell35, strip262Cell39, strip262Cell41, strip262Cell43, strip262Cell44, strip262Cell45]⟩,
    ⟨⟨(701/2240), (263/840)⟩, [strip262Cell22, strip262Cell23, strip262Cell24, strip262Cell26, strip262Cell35, strip262Cell40, strip262Cell41, strip262Cell43, strip262Cell44, strip262Cell45]⟩]⟩

theorem strip262Box3_checked : strip262Box3.check 15 = true := by decide +kernel

def strip262Box4 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(1242/3125), (31453/20000)⟩, (21917/100000), (3437/4000), (51357/100000), (38441/50000), (21917/100000), (3157/20000), (347387672434212179761689600969489085371279825184182018240056353/284600622306486760405263175697520586376834598560298120000000000), ⟨(1158177937/2500000000), (191698907/400000000)⟩, ⟨(719228498877/3906250000000), (6029505721871/8000000000000)⟩⟩,
   [⟨⟨(131/420), (263/840)⟩, [strip262Cell46, strip262Cell47, strip262Cell48]⟩]⟩

theorem strip262Box4_checked : strip262Box4.check 15 = true := by decide +kernel

def strip262Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip262Box0, strip262Box0_checked⟩,
   ⟨strip262Box1, strip262Box1_checked⟩,
   ⟨strip262Box2, strip262Box2_checked⟩,
   ⟨strip262Box3, strip262Box3_checked⟩,
   ⟨strip262Box4, strip262Box4_checked⟩]

end Sharp.Step15.CountPlacement
