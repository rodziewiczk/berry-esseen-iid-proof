module

public import Step16.Cover.Strip235

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip235Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/2), (-1/4)⟩, strip235From0.certified 0 (by decide +kernel)⟩

def strip235Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(47/168), (59/210)⟩, ⟨(-1/4), 0⟩, strip235From0.certified 1 (by decide +kernel)⟩

def strip235Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(47/168), (59/210)⟩, ⟨0, (1/16)⟩, strip235From0.certified 2 (by decide +kernel)⟩

def strip235Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(47/168), (157/560)⟩, ⟨(1/16), (1/8)⟩, strip235From0.certified 3 (by decide +kernel)⟩

def strip235Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(157/560), (59/210)⟩, ⟨(1/16), (1/8)⟩, strip235From0.certified 4 (by decide +kernel)⟩

def strip235Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(560688839779779/2000000000000000), (23574465635375359/84000000000000000)⟩, ⟨(1/8), (9/64)⟩, strip235From0.certified 5 (by decide +kernel)⟩

def strip235Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(23574465635375359/84000000000000000), (59/210)⟩, ⟨(1/8), (9/64)⟩, strip235From0.certified 6 (by decide +kernel)⟩

def strip235Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(47/168), (59/210)⟩, ⟨0, (1/4)⟩, strip235From0.certified 7 (by decide +kernel)⟩

def strip235Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(47/168), (59/210)⟩, ⟨(1/4), (1/2)⟩, strip235From0.certified 8 (by decide +kernel)⟩

def strip235Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From0.certified 9 (by decide +kernel)⟩

def strip235Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(47/168), (59/210)⟩, ⟨0, (1/8)⟩, strip235From0.certified 10 (by decide +kernel)⟩

def strip235Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(47/168), (157/560)⟩, ⟨(1/8), (5/32)⟩, strip235From0.certified 11 (by decide +kernel)⟩

def strip235Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(47/168), (941/3360)⟩, ⟨(5/32), (3/16)⟩, strip235From0.certified 12 (by decide +kernel)⟩

def strip235Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(941/3360), (157/560)⟩, ⟨(5/32), (3/16)⟩, strip235From0.certified 13 (by decide +kernel)⟩

def strip235Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(157/560), (59/210)⟩, ⟨(1/8), (5/32)⟩, strip235From0.certified 14 (by decide +kernel)⟩

def strip235Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(157/560), (943/3360)⟩, ⟨(5/32), (3/16)⟩, strip235From0.certified 15 (by decide +kernel)⟩

def strip235Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(943/3360), (59/210)⟩, ⟨(5/32), (11/64)⟩, strip235From16.certified 0 (by decide +kernel)⟩

def strip235Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(943/3360), (629/2240)⟩, ⟨(11/64), (3/16)⟩, strip235From16.certified 1 (by decide +kernel)⟩

def strip235Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(629/2240), (59/210)⟩, ⟨(11/64), (3/16)⟩, strip235From16.certified 2 (by decide +kernel)⟩

def strip235Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(47/168), (941/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip235From16.certified 3 (by decide +kernel)⟩

def strip235Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(941/3360), (157/560)⟩, ⟨(-13/16), (-25/32)⟩, strip235From16.certified 4 (by decide +kernel)⟩

def strip235Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(47/168), (157/560)⟩, ⟨(-25/32), (-3/4)⟩, strip235From16.certified 5 (by decide +kernel)⟩

def strip235Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(157/560), (943/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip235From16.certified 6 (by decide +kernel)⟩

def strip235Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(943/3360), (59/210)⟩, ⟨(-13/16), (-25/32)⟩, strip235From16.certified 7 (by decide +kernel)⟩

def strip235Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(157/560), (59/210)⟩, ⟨(-25/32), (-3/4)⟩, strip235From16.certified 8 (by decide +kernel)⟩

def strip235Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From16.certified 9 (by decide +kernel)⟩

def strip235Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From16.certified 10 (by decide +kernel)⟩

def strip235Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(47/168), (59/210)⟩, ⟨0, (1/8)⟩, strip235From16.certified 11 (by decide +kernel)⟩

def strip235Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(47/168), (59/210)⟩, ⟨(1/8), (3/16)⟩, strip235From16.certified 12 (by decide +kernel)⟩

def strip235Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(47/168), (157/560)⟩, ⟨(-13/16), (-3/4)⟩, strip235From16.certified 13 (by decide +kernel)⟩

def strip235Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(157/560), (59/210)⟩, ⟨(-13/16), (-3/4)⟩, strip235From16.certified 14 (by decide +kernel)⟩

def strip235Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From16.certified 15 (by decide +kernel)⟩

def strip235Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From32.certified 0 (by decide +kernel)⟩

def strip235Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), (-1/4)⟩, strip235From32.certified 1 (by decide +kernel)⟩

def strip235Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/4), 0⟩, strip235From32.certified 2 (by decide +kernel)⟩

def strip235Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(47/168), (59/210)⟩, ⟨0, (1/2)⟩, strip235From32.certified 3 (by decide +kernel)⟩

def strip235Box0 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-171111/100000), (-80313/100000)⟩, (10989/50000), (87629/100000), (13241/25000), (15997/20000), (10989/50000), (13797/100000), (50462914177484806745503967246722729381450473874723525469588929/38794764566737176582665656226704061277698529893398837500000000), ⟨(561102683/1250000000), (145154279/312500000)⟩, ⟨(-24837493833969/31250000000000), (-45063839779779/125000000000000)⟩⟩,
   [⟨⟨(47/168), (560688839779779/2000000000000000)⟩, [strip235Cell0, strip235Cell1, strip235Cell2, strip235Cell3]⟩,
    ⟨⟨(560688839779779/2000000000000000), (157/560)⟩, [strip235Cell0, strip235Cell1, strip235Cell2, strip235Cell3, strip235Cell5]⟩,
    ⟨⟨(157/560), (23574465635375359/84000000000000000)⟩, [strip235Cell0, strip235Cell1, strip235Cell2, strip235Cell4, strip235Cell5]⟩,
    ⟨⟨(23574465635375359/84000000000000000), (59/210)⟩, [strip235Cell0, strip235Cell1, strip235Cell2, strip235Cell4, strip235Cell6]⟩]⟩

theorem strip235Box0_checked : strip235Box0.check 16 = true := by decide +kernel

def strip235Box1 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-40157/50000), (17039/50000)⟩, (2849/20000), (1839/2000), (1322/3125), (6713/10000), (2849/20000), (4521/50000), (4476092176069296973308878402033936261569725177754191177251/3405346834250021173732243143860552683698362884162500000000), ⟨(561102683/1250000000), (4592616527/10000000000)⟩, ⟨(-184425701874739/500000000000000), (78253593003553/500000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell7, strip235Cell8, strip235Cell9]⟩]⟩

theorem strip235Box1_checked : strip235Box1.check 16 = true := by decide +kernel

def strip235Box2 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-40157/50000), (17039/50000)⟩, (4037/20000), (11073/12500), (50451/100000), (75227/100000), (4037/20000), (1299/10000), (192974589748851259407221909203969131431414767242500703098933/147568983412952860313752872970555084828537319400956250000000), ⟨(561102683/1250000000), (2316429179/5000000000)⟩, ⟨(-93020846541103/250000000000000), (39469636780981/250000000000000)⟩⟩,
   [⟨⟨(47/168), (941/3360)⟩, [strip235Cell10, strip235Cell11, strip235Cell12, strip235Cell19, strip235Cell21, strip235Cell25, strip235Cell26]⟩,
    ⟨⟨(941/3360), (157/560)⟩, [strip235Cell10, strip235Cell11, strip235Cell13, strip235Cell20, strip235Cell21, strip235Cell25, strip235Cell26]⟩,
    ⟨⟨(157/560), (943/3360)⟩, [strip235Cell10, strip235Cell14, strip235Cell15, strip235Cell22, strip235Cell24, strip235Cell25, strip235Cell26]⟩,
    ⟨⟨(943/3360), (629/2240)⟩, [strip235Cell10, strip235Cell14, strip235Cell16, strip235Cell17, strip235Cell23, strip235Cell24, strip235Cell25, strip235Cell26]⟩,
    ⟨⟨(629/2240), (59/210)⟩, [strip235Cell10, strip235Cell14, strip235Cell16, strip235Cell18, strip235Cell23, strip235Cell24, strip235Cell25, strip235Cell26]⟩]⟩

theorem strip235Box2_checked : strip235Box2.check 16 = true := by decide +kernel

def strip235Box3 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-40157/50000), (17039/50000)⟩, (18953/100000), (22361/25000), (8159/20000), (18021/25000), (18953/100000), (5901/50000), (42083/32000), ⟨(561102683/1250000000), (4624540687/10000000000)⟩, ⟨(-185707680367859/500000000000000), (78797548765793/500000000000000)⟩⟩,
   [⟨⟨(47/168), (157/560)⟩, [strip235Cell27, strip235Cell28, strip235Cell29, strip235Cell31, strip235Cell32]⟩,
    ⟨⟨(157/560), (59/210)⟩, [strip235Cell27, strip235Cell28, strip235Cell30, strip235Cell31, strip235Cell32]⟩]⟩

theorem strip235Box3_checked : strip235Box3.check 16 = true := by decide +kernel

def strip235Box4 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(34077/100000), (37117/25000)⟩, (25427/100000), (5337/6250), (14163/25000), (83497/100000), (25427/100000), (3263/20000), (36012907905313221130122714899777850542388990494923/27773354244868095167867399065760407143393750000000), ⟨(561102683/1250000000), (2334041643/5000000000)⟩, ⟨(19120696128591/125000000000000), (86632623663231/125000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell33, strip235Cell34, strip235Cell35]⟩]⟩

theorem strip235Box4_checked : strip235Box4.check 16 = true := by decide +kernel

def strip235Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip235Box0, strip235Box0_checked⟩,
   ⟨strip235Box1, strip235Box1_checked⟩,
   ⟨strip235Box2, strip235Box2_checked⟩,
   ⟨strip235Box3, strip235Box3_checked⟩,
   ⟨strip235Box4, strip235Box4_checked⟩]

end Sharp.Step16.CountPlacement
