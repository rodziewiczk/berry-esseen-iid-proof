module

public import Step16.Cover.Strip234

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip234Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From0.certified 0 (by decide +kernel)⟩

def strip234Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/8)⟩, strip234From0.certified 1 (by decide +kernel)⟩

def strip234Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/2), (-1/4)⟩, strip234From0.certified 2 (by decide +kernel)⟩

def strip234Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(39/140), (47/168)⟩, ⟨(-1/4), 0⟩, strip234From0.certified 3 (by decide +kernel)⟩

def strip234Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/8)⟩, strip234From0.certified 4 (by decide +kernel)⟩

def strip234Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/4)⟩, strip234From0.certified 5 (by decide +kernel)⟩

def strip234Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(39/140), (47/168)⟩, ⟨(1/4), (1/2)⟩, strip234From0.certified 6 (by decide +kernel)⟩

def strip234Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From0.certified 7 (by decide +kernel)⟩

def strip234Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/8)⟩, strip234From0.certified 8 (by decide +kernel)⟩

def strip234Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(39/140), (67/240)⟩, ⟨(1/8), (5/32)⟩, strip234From0.certified 9 (by decide +kernel)⟩

def strip234Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(39/140), (937/3360)⟩, ⟨(5/32), (11/64)⟩, strip234From0.certified 10 (by decide +kernel)⟩

def strip234Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(39/140), (107/384)⟩, ⟨(11/64), (3/16)⟩, strip234From0.certified 11 (by decide +kernel)⟩

def strip234Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(107/384), (1873/6720)⟩, ⟨(11/64), (3/16)⟩, strip234From0.certified 12 (by decide +kernel)⟩

def strip234Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(1873/6720), (1249/4480)⟩, ⟨(11/64), (3/16)⟩, strip234From0.certified 13 (by decide +kernel)⟩

def strip234Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(1249/4480), (937/3360)⟩, ⟨(11/64), (3/16)⟩, strip234From0.certified 14 (by decide +kernel)⟩

def strip234Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(937/3360), (67/240)⟩, ⟨(5/32), (11/64)⟩, strip234From0.certified 15 (by decide +kernel)⟩

def strip234Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(937/3360), (3749/13440)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 0 (by decide +kernel)⟩

def strip234Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(3749/13440), (125/448)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 1 (by decide +kernel)⟩

def strip234Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(125/448), (3751/13440)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 2 (by decide +kernel)⟩

def strip234Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(3751/13440), (67/240)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 3 (by decide +kernel)⟩

def strip234Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(67/240), (47/168)⟩, ⟨(1/8), (5/32)⟩, strip234From16.certified 4 (by decide +kernel)⟩

def strip234Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(67/240), (313/1120)⟩, ⟨(5/32), (11/64)⟩, strip234From16.certified 5 (by decide +kernel)⟩

def strip234Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(67/240), (1251/4480)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 6 (by decide +kernel)⟩

def strip234Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(1251/4480), (1877/6720)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 7 (by decide +kernel)⟩

def strip234Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(1877/6720), (751/2688)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 8 (by decide +kernel)⟩

def strip234Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(751/2688), (313/1120)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 9 (by decide +kernel)⟩

def strip234Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(313/1120), (47/168)⟩, ⟨(5/32), (11/64)⟩, strip234From16.certified 10 (by decide +kernel)⟩

def strip234Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(313/1120), (3757/13440)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 11 (by decide +kernel)⟩

def strip234Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(3757/13440), (1879/6720)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 12 (by decide +kernel)⟩

def strip234Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(1879/6720), (179/640)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 13 (by decide +kernel)⟩

def strip234Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(179/640), (47/168)⟩, ⟨(11/64), (3/16)⟩, strip234From16.certified 14 (by decide +kernel)⟩

def strip234Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(39/140), (1873/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip234From16.certified 15 (by decide +kernel)⟩

def strip234Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(1873/6720), (937/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip234From32.certified 0 (by decide +kernel)⟩

def strip234Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(39/140), (937/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip234From32.certified 1 (by decide +kernel)⟩

def strip234Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(937/3360), (125/448)⟩, ⟨(-13/16), (-51/64)⟩, strip234From32.certified 2 (by decide +kernel)⟩

def strip234Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(125/448), (67/240)⟩, ⟨(-13/16), (-51/64)⟩, strip234From32.certified 3 (by decide +kernel)⟩

def strip234Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(937/3360), (67/240)⟩, ⟨(-51/64), (-25/32)⟩, strip234From32.certified 4 (by decide +kernel)⟩

def strip234Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(39/140), (67/240)⟩, ⟨(-25/32), (-3/4)⟩, strip234From32.certified 5 (by decide +kernel)⟩

def strip234Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(67/240), (1877/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip234From32.certified 6 (by decide +kernel)⟩

def strip234Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(1877/6720), (313/1120)⟩, ⟨(-13/16), (-51/64)⟩, strip234From32.certified 7 (by decide +kernel)⟩

def strip234Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(67/240), (313/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip234From32.certified 8 (by decide +kernel)⟩

def strip234Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(313/1120), (1879/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip234From32.certified 9 (by decide +kernel)⟩

def strip234Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(1879/6720), (47/168)⟩, ⟨(-13/16), (-51/64)⟩, strip234From32.certified 10 (by decide +kernel)⟩

def strip234Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(313/1120), (47/168)⟩, ⟨(-51/64), (-25/32)⟩, strip234From32.certified 11 (by decide +kernel)⟩

def strip234Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(67/240), (47/168)⟩, ⟨(-25/32), (-3/4)⟩, strip234From32.certified 12 (by decide +kernel)⟩

def strip234Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From32.certified 13 (by decide +kernel)⟩

def strip234Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From32.certified 14 (by decide +kernel)⟩

def strip234Cell47 : CountRectangle :=
  ⟨47, 4, ⟨(39/140), (47/168)⟩, ⟨0, (1/8)⟩, strip234From32.certified 15 (by decide +kernel)⟩

def strip234Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(39/140), (67/240)⟩, ⟨(1/8), (3/16)⟩, strip234From48.certified 0 (by decide +kernel)⟩

def strip234Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(67/240), (47/168)⟩, ⟨(1/8), (3/16)⟩, strip234From48.certified 1 (by decide +kernel)⟩

def strip234Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(39/140), (937/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip234From48.certified 2 (by decide +kernel)⟩

def strip234Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(937/3360), (67/240)⟩, ⟨(-13/16), (-25/32)⟩, strip234From48.certified 3 (by decide +kernel)⟩

def strip234Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(39/140), (67/240)⟩, ⟨(-25/32), (-3/4)⟩, strip234From48.certified 4 (by decide +kernel)⟩

def strip234Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(67/240), (313/1120)⟩, ⟨(-13/16), (-25/32)⟩, strip234From48.certified 5 (by decide +kernel)⟩

def strip234Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(313/1120), (47/168)⟩, ⟨(-13/16), (-25/32)⟩, strip234From48.certified 6 (by decide +kernel)⟩

def strip234Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(67/240), (47/168)⟩, ⟨(-25/32), (-3/4)⟩, strip234From48.certified 7 (by decide +kernel)⟩

def strip234Cell56 : CountRectangle :=
  ⟨56, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/4), (-1/2)⟩, strip234From48.certified 8 (by decide +kernel)⟩

def strip234Cell57 : CountRectangle :=
  ⟨57, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/2), 0⟩, strip234From48.certified 9 (by decide +kernel)⟩

def strip234Cell58 : CountRectangle :=
  ⟨58, 5, ⟨(39/140), (2236117070057887/8000000000000000)⟩, ⟨(-1/2), (-3/8)⟩, strip234From48.certified 10 (by decide +kernel)⟩

def strip234Cell59 : CountRectangle :=
  ⟨59, 5, ⟨(39/140), (47/168)⟩, ⟨(-3/8), (-5/16)⟩, strip234From48.certified 11 (by decide +kernel)⟩

def strip234Cell60 : CountRectangle :=
  ⟨60, 5, ⟨(39/140), (67/240)⟩, ⟨(-5/16), (-1/4)⟩, strip234From48.certified 12 (by decide +kernel)⟩

def strip234Cell61 : CountRectangle :=
  ⟨61, 5, ⟨(67/240), (47/168)⟩, ⟨(-5/16), (-1/4)⟩, strip234From48.certified 13 (by decide +kernel)⟩

def strip234Cell62 : CountRectangle :=
  ⟨62, 5, ⟨(39/140), (47/168)⟩, ⟨(-1/4), 0⟩, strip234From48.certified 14 (by decide +kernel)⟩

def strip234Cell63 : CountRectangle :=
  ⟨63, 5, ⟨(39/140), (47/168)⟩, ⟨0, (1/2)⟩, strip234From48.certified 15 (by decide +kernel)⟩

def strip234Box0 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-171111/100000), (-80313/100000)⟩, (8919/50000), (18001/20000), (24619/50000), (4773/6250), (8919/50000), (2297/20000), (25617305184483749010892576668998878709616707738316854753/19492042464940429597790772797335734309017723014000000000), ⟨(2241480469/5000000000), (900651/1953125)⟩, ⟨(-154111293261/195312500000), (-180020020906797/500000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell0, strip234Cell1]⟩]⟩

theorem strip234Box0_checked : strip234Box0.check 16 = true := by decide +kernel

def strip234Box1 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-34473/20000), (-80313/100000)⟩, (649/3125), (88427/100000), (12909/25000), (15737/20000), (649/3125), (12781/100000), (17333334849328897246971613903306832058566049222910919730647659/13284761237492093899181055757217021452542958306595264000000000), ⟨(2241480469/5000000000), (2315573263/5000000000)⟩, ⟨(-79824757095399/100000000000000), (-180020020906797/500000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell2, strip234Cell3, strip234Cell4]⟩]⟩

theorem strip234Box1_checked : strip234Box1.check 16 = true := by decide +kernel

def strip234Box2 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-40157/50000), (17039/50000)⟩, (14709/100000), (91703/100000), (1322/3125), (33467/50000), (14709/100000), (1849/20000), (7675805938462110292957525889401688589795807517195113611693/5827666084442555286286875912695372602704106233592000000000), ⟨(2241480469/5000000000), (459007959/1000000000)⟩, ⟨(-18432382609563/50000000000000), (7821036613401/50000000000000)⟩⟩,
   [⟨⟨(39/140), (47/168)⟩, [strip234Cell5, strip234Cell6, strip234Cell7]⟩]⟩

theorem strip234Box2_checked : strip234Box2.check 16 = true := by decide +kernel

def strip234Box3 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-40157/50000), (17039/50000)⟩, (4133/20000), (88333/100000), (12771/25000), (75999/100000), (4133/20000), (3299/25000), (11478760844591750076918305692979314269477140804001765192733253/8762931194998924501979686191787442314241504383636608000000000), ⟨(2241480469/5000000000), (1157612863/2500000000)⟩, ⟨(-46486259739491/125000000000000), (19724565572657/125000000000000)⟩⟩,
   [⟨⟨(39/140), (107/384)⟩, [strip234Cell8, strip234Cell9, strip234Cell10, strip234Cell11, strip234Cell31, strip234Cell33, strip234Cell37, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(107/384), (1873/6720)⟩, [strip234Cell8, strip234Cell9, strip234Cell10, strip234Cell12, strip234Cell31, strip234Cell33, strip234Cell37, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(1873/6720), (1249/4480)⟩, [strip234Cell8, strip234Cell9, strip234Cell10, strip234Cell13, strip234Cell32, strip234Cell33, strip234Cell37, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(1249/4480), (937/3360)⟩, [strip234Cell8, strip234Cell9, strip234Cell10, strip234Cell14, strip234Cell32, strip234Cell33, strip234Cell37, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(937/3360), (3749/13440)⟩, [strip234Cell8, strip234Cell9, strip234Cell15, strip234Cell16, strip234Cell34, strip234Cell36, strip234Cell37, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(3749/13440), (125/448)⟩, [strip234Cell8, strip234Cell9, strip234Cell15, strip234Cell17, strip234Cell34, strip234Cell36, strip234Cell37, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(125/448), (3751/13440)⟩, [strip234Cell8, strip234Cell9, strip234Cell15, strip234Cell18, strip234Cell35, strip234Cell36, strip234Cell37, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(3751/13440), (67/240)⟩, [strip234Cell8, strip234Cell9, strip234Cell15, strip234Cell19, strip234Cell35, strip234Cell36, strip234Cell37, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(67/240), (1251/4480)⟩, [strip234Cell8, strip234Cell20, strip234Cell21, strip234Cell22, strip234Cell38, strip234Cell40, strip234Cell44, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(1251/4480), (1877/6720)⟩, [strip234Cell8, strip234Cell20, strip234Cell21, strip234Cell23, strip234Cell38, strip234Cell40, strip234Cell44, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(1877/6720), (751/2688)⟩, [strip234Cell8, strip234Cell20, strip234Cell21, strip234Cell24, strip234Cell39, strip234Cell40, strip234Cell44, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(751/2688), (313/1120)⟩, [strip234Cell8, strip234Cell20, strip234Cell21, strip234Cell25, strip234Cell39, strip234Cell40, strip234Cell44, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(313/1120), (3757/13440)⟩, [strip234Cell8, strip234Cell20, strip234Cell26, strip234Cell27, strip234Cell41, strip234Cell43, strip234Cell44, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(3757/13440), (1879/6720)⟩, [strip234Cell8, strip234Cell20, strip234Cell26, strip234Cell28, strip234Cell41, strip234Cell43, strip234Cell44, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(1879/6720), (179/640)⟩, [strip234Cell8, strip234Cell20, strip234Cell26, strip234Cell29, strip234Cell42, strip234Cell43, strip234Cell44, strip234Cell45, strip234Cell46]⟩,
    ⟨⟨(179/640), (47/168)⟩, [strip234Cell8, strip234Cell20, strip234Cell26, strip234Cell30, strip234Cell42, strip234Cell43, strip234Cell44, strip234Cell45, strip234Cell46]⟩]⟩

theorem strip234Box3_checked : strip234Box3.check 16 = true := by decide +kernel

def strip234Box4 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(-40157/50000), (17039/50000)⟩, (20419/100000), (88807/100000), (1367/3125), (18809/25000), (20419/100000), (627/5000), (42083/32000), ⟨(2241480469/5000000000), (4628790949/10000000000)⟩, ⟨(-185878358138993/500000000000000), (78869968980011/500000000000000)⟩⟩,
   [⟨⟨(39/140), (937/3360)⟩, [strip234Cell47, strip234Cell48, strip234Cell50, strip234Cell52, strip234Cell56, strip234Cell57]⟩,
    ⟨⟨(937/3360), (67/240)⟩, [strip234Cell47, strip234Cell48, strip234Cell51, strip234Cell52, strip234Cell56, strip234Cell57]⟩,
    ⟨⟨(67/240), (313/1120)⟩, [strip234Cell47, strip234Cell49, strip234Cell53, strip234Cell55, strip234Cell56, strip234Cell57]⟩,
    ⟨⟨(313/1120), (47/168)⟩, [strip234Cell47, strip234Cell49, strip234Cell54, strip234Cell55, strip234Cell56, strip234Cell57]⟩]⟩

theorem strip234Box4_checked : strip234Box4.check 16 = true := by decide +kernel

def strip234Box5 : CountCover :=
  ⟨⟨⟨(39/140), (47/168)⟩, ⟨(34077/100000), (37117/25000)⟩, (27187/100000), (4213/5000), (14553/25000), (85191/100000), (27187/100000), (17409/100000), (5598727618549966601837349843343814407933431075799/4317688276226736504681654749153876843298000000000), ⟨(2241480469/5000000000), (4674259903/10000000000)⟩, ⟨(76382929942113/500000000000000), (173494504819651/250000000000000)⟩⟩,
   [⟨⟨(39/140), (67/240)⟩, [strip234Cell58, strip234Cell59, strip234Cell60, strip234Cell62, strip234Cell63]⟩,
    ⟨⟨(67/240), (2236117070057887/8000000000000000)⟩, [strip234Cell58, strip234Cell59, strip234Cell61, strip234Cell62, strip234Cell63]⟩,
    ⟨⟨(2236117070057887/8000000000000000), (47/168)⟩, [strip234Cell59, strip234Cell61, strip234Cell62, strip234Cell63]⟩]⟩

theorem strip234Box5_checked : strip234Box5.check 16 = true := by decide +kernel

def strip234Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip234Box0, strip234Box0_checked⟩,
   ⟨strip234Box1, strip234Box1_checked⟩,
   ⟨strip234Box2, strip234Box2_checked⟩,
   ⟨strip234Box3, strip234Box3_checked⟩,
   ⟨strip234Box4, strip234Box4_checked⟩,
   ⟨strip234Box5, strip234Box5_checked⟩]

end Sharp.Step16.CountPlacement
