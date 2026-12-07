module

public import Step16.Cover.Strip225

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip225Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(15/56), (268298610257777/1000000000000000)⟩, ⟨(-3/4), (-1/2)⟩, strip225From0.certified 0 (by decide +kernel)⟩

def strip225Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From0.certified 1 (by decide +kernel)⟩

def strip225Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(15/56), (858107332924057/3200000000000000)⟩, ⟨(-3/4), (-1/2)⟩, strip225From0.certified 2 (by decide +kernel)⟩

def strip225Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/2), (-3/8)⟩, strip225From0.certified 3 (by decide +kernel)⟩

def strip225Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(15/56), (113/420)⟩, ⟨(-3/8), (-1/4)⟩, strip225From0.certified 4 (by decide +kernel)⟩

def strip225Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/4), 0⟩, strip225From0.certified 5 (by decide +kernel)⟩

def strip225Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/2), 0⟩, strip225From0.certified 6 (by decide +kernel)⟩

def strip225Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/4)⟩, strip225From0.certified 7 (by decide +kernel)⟩

def strip225Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(15/56), (113/420)⟩, ⟨(1/4), (1/2)⟩, strip225From0.certified 8 (by decide +kernel)⟩

def strip225Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/4), 0⟩, strip225From0.certified 9 (by decide +kernel)⟩

def strip225Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/8)⟩, strip225From0.certified 10 (by decide +kernel)⟩

def strip225Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(15/56), (451/1680)⟩, ⟨(1/8), (5/32)⟩, strip225From0.certified 11 (by decide +kernel)⟩

def strip225Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(15/56), (901/3360)⟩, ⟨(5/32), (11/64)⟩, strip225From0.certified 12 (by decide +kernel)⟩

def strip225Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(15/56), (3601/13440)⟩, ⟨(11/64), (3/16)⟩, strip225From0.certified 13 (by decide +kernel)⟩

def strip225Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(3601/13440), (1801/6720)⟩, ⟨(11/64), (3/16)⟩, strip225From0.certified 14 (by decide +kernel)⟩

def strip225Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(1801/6720), (1201/4480)⟩, ⟨(11/64), (3/16)⟩, strip225From0.certified 15 (by decide +kernel)⟩

def strip225Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(1201/4480), (901/3360)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 0 (by decide +kernel)⟩

def strip225Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(901/3360), (451/1680)⟩, ⟨(5/32), (11/64)⟩, strip225From16.certified 1 (by decide +kernel)⟩

def strip225Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(901/3360), (103/384)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 2 (by decide +kernel)⟩

def strip225Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(103/384), (601/2240)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 3 (by decide +kernel)⟩

def strip225Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(601/2240), (3607/13440)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 4 (by decide +kernel)⟩

def strip225Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(3607/13440), (451/1680)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 5 (by decide +kernel)⟩

def strip225Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(451/1680), (113/420)⟩, ⟨(1/8), (5/32)⟩, strip225From16.certified 6 (by decide +kernel)⟩

def strip225Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(451/1680), (43/160)⟩, ⟨(5/32), (11/64)⟩, strip225From16.certified 7 (by decide +kernel)⟩

def strip225Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(451/1680), (1203/4480)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 8 (by decide +kernel)⟩

def strip225Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(1203/4480), (361/1344)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 9 (by decide +kernel)⟩

def strip225Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(361/1344), (3611/13440)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 10 (by decide +kernel)⟩

def strip225Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(3611/13440), (43/160)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 11 (by decide +kernel)⟩

def strip225Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(43/160), (113/420)⟩, ⟨(5/32), (11/64)⟩, strip225From16.certified 12 (by decide +kernel)⟩

def strip225Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(43/160), (3613/13440)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 13 (by decide +kernel)⟩

def strip225Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(3613/13440), (1807/6720)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 14 (by decide +kernel)⟩

def strip225Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(1807/6720), (241/896)⟩, ⟨(11/64), (3/16)⟩, strip225From16.certified 15 (by decide +kernel)⟩

def strip225Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(241/896), (113/420)⟩, ⟨(11/64), (3/16)⟩, strip225From32.certified 0 (by decide +kernel)⟩

def strip225Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(15/56), (1801/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip225From32.certified 1 (by decide +kernel)⟩

def strip225Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(1801/6720), (901/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip225From32.certified 2 (by decide +kernel)⟩

def strip225Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(15/56), (901/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip225From32.certified 3 (by decide +kernel)⟩

def strip225Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(901/3360), (601/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip225From32.certified 4 (by decide +kernel)⟩

def strip225Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(601/2240), (451/1680)⟩, ⟨(-13/16), (-51/64)⟩, strip225From32.certified 5 (by decide +kernel)⟩

def strip225Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(901/3360), (451/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip225From32.certified 6 (by decide +kernel)⟩

def strip225Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(15/56), (451/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip225From32.certified 7 (by decide +kernel)⟩

def strip225Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(451/1680), (361/1344)⟩, ⟨(-13/16), (-51/64)⟩, strip225From32.certified 8 (by decide +kernel)⟩

def strip225Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(361/1344), (43/160)⟩, ⟨(-13/16), (-51/64)⟩, strip225From32.certified 9 (by decide +kernel)⟩

def strip225Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(451/1680), (43/160)⟩, ⟨(-51/64), (-25/32)⟩, strip225From32.certified 10 (by decide +kernel)⟩

def strip225Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(43/160), (1807/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip225From32.certified 11 (by decide +kernel)⟩

def strip225Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(1807/6720), (113/420)⟩, ⟨(-13/16), (-51/64)⟩, strip225From32.certified 12 (by decide +kernel)⟩

def strip225Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(43/160), (113/420)⟩, ⟨(-51/64), (-25/32)⟩, strip225From32.certified 13 (by decide +kernel)⟩

def strip225Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(451/1680), (113/420)⟩, ⟨(-25/32), (-3/4)⟩, strip225From32.certified 14 (by decide +kernel)⟩

def strip225Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(15/56), (113/420)⟩, ⟨(-3/4), (-1/2)⟩, strip225From32.certified 15 (by decide +kernel)⟩

def strip225Cell48 : CountRectangle :=
  ⟨48, 4, ⟨(15/56), (113/420)⟩, ⟨(-1/4), 0⟩, strip225From48.certified 0 (by decide +kernel)⟩

def strip225Cell49 : CountRectangle :=
  ⟨49, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/8)⟩, strip225From48.certified 1 (by decide +kernel)⟩

def strip225Cell50 : CountRectangle :=
  ⟨50, 4, ⟨(15/56), (113/420)⟩, ⟨0, (1/8)⟩, strip225From48.certified 2 (by decide +kernel)⟩

def strip225Cell51 : CountRectangle :=
  ⟨51, 4, ⟨(15/56), (451/1680)⟩, ⟨(1/8), (5/32)⟩, strip225From48.certified 3 (by decide +kernel)⟩

def strip225Cell52 : CountRectangle :=
  ⟨52, 4, ⟨(15/56), (901/3360)⟩, ⟨(5/32), (3/16)⟩, strip225From48.certified 4 (by decide +kernel)⟩

def strip225Cell53 : CountRectangle :=
  ⟨53, 4, ⟨(901/3360), (451/1680)⟩, ⟨(5/32), (3/16)⟩, strip225From48.certified 5 (by decide +kernel)⟩

def strip225Cell54 : CountRectangle :=
  ⟨54, 4, ⟨(451/1680), (113/420)⟩, ⟨(1/8), (5/32)⟩, strip225From48.certified 6 (by decide +kernel)⟩

def strip225Cell55 : CountRectangle :=
  ⟨55, 4, ⟨(451/1680), (43/160)⟩, ⟨(5/32), (3/16)⟩, strip225From48.certified 7 (by decide +kernel)⟩

def strip225Cell56 : CountRectangle :=
  ⟨56, 4, ⟨(43/160), (113/420)⟩, ⟨(5/32), (3/16)⟩, strip225From48.certified 8 (by decide +kernel)⟩

def strip225Cell57 : CountRectangle :=
  ⟨57, 4, ⟨(2145877019125507/8000000000000000), (144230252204906941/537600000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 9 (by decide +kernel)⟩

def strip225Cell58 : CountRectangle :=
  ⟨58, 4, ⟨(144230252204906941/537600000000000000), (360643921811449529/1344000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 10 (by decide +kernel)⟩

def strip225Cell59 : CountRectangle :=
  ⟨59, 4, ⟨(360643921811449529/1344000000000000000), (240474808740421137/896000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 11 (by decide +kernel)⟩

def strip225Cell60 : CountRectangle :=
  ⟨60, 4, ⟨(240474808740421137/896000000000000000), (180390252204906941/672000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 12 (by decide +kernel)⟩

def strip225Cell61 : CountRectangle :=
  ⟨61, 4, ⟨(180390252204906941/672000000000000000), (721697591417992117/2688000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 13 (by decide +kernel)⟩

def strip225Cell62 : CountRectangle :=
  ⟨62, 4, ⟨(721697591417992117/2688000000000000000), (24061139133878549/89600000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 14 (by decide +kernel)⟩

def strip225Cell63 : CountRectangle :=
  ⟨63, 4, ⟨(24061139133878549/89600000000000000), (103138679516388689/384000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From48.certified 15 (by decide +kernel)⟩

def strip225Cell64 : CountRectangle :=
  ⟨64, 4, ⟨(103138679516388689/384000000000000000), (90263417401635647/336000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 0 (by decide +kernel)⟩

def strip225Cell65 : CountRectangle :=
  ⟨65, 4, ⟨(90263417401635647/336000000000000000), (240747973937149843/896000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 1 (by decide +kernel)⟩

def strip225Cell66 : CountRectangle :=
  ⟨66, 4, ⟨(240747973937149843/896000000000000000), (361190252204906941/1344000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 2 (by decide +kernel)⟩

def strip225Cell67 : CountRectangle :=
  ⟨67, 4, ⟨(361190252204906941/1344000000000000000), (144503417401635647/537600000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 3 (by decide +kernel)⟩

def strip225Cell68 : CountRectangle :=
  ⟨68, 4, ⟨(144503417401635647/537600000000000000), (60221139133878549/224000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 4 (by decide +kernel)⟩

def strip225Cell69 : CountRectangle :=
  ⟨69, 4, ⟨(60221139133878549/224000000000000000), (722790252204906941/2688000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 5 (by decide +kernel)⟩

def strip225Cell70 : CountRectangle :=
  ⟨70, 4, ⟨(722790252204906941/2688000000000000000), (51637631057376521/192000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 6 (by decide +kernel)⟩

def strip225Cell71 : CountRectangle :=
  ⟨71, 4, ⟨(51637631057376521/192000000000000000), (241021139133878549/896000000000000000)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 7 (by decide +kernel)⟩

def strip225Cell72 : CountRectangle :=
  ⟨72, 4, ⟨(241021139133878549/896000000000000000), (113/420)⟩, ⟨(3/16), (13/64)⟩, strip225From64.certified 8 (by decide +kernel)⟩

def strip225Cell73 : CountRectangle :=
  ⟨73, 4, ⟨(15/56), (4295416890904901/16000000000000000)⟩, ⟨(1/8), (3/16)⟩, strip225From64.certified 9 (by decide +kernel)⟩

def strip225Cell74 : CountRectangle :=
  ⟨74, 5, ⟨(15/56), (901/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip225From64.certified 10 (by decide +kernel)⟩

def strip225Cell75 : CountRectangle :=
  ⟨75, 5, ⟨(901/3360), (451/1680)⟩, ⟨(-13/16), (-25/32)⟩, strip225From64.certified 11 (by decide +kernel)⟩

def strip225Cell76 : CountRectangle :=
  ⟨76, 5, ⟨(15/56), (451/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip225From64.certified 12 (by decide +kernel)⟩

def strip225Cell77 : CountRectangle :=
  ⟨77, 5, ⟨(451/1680), (43/160)⟩, ⟨(-13/16), (-25/32)⟩, strip225From64.certified 13 (by decide +kernel)⟩

def strip225Cell78 : CountRectangle :=
  ⟨78, 5, ⟨(43/160), (113/420)⟩, ⟨(-13/16), (-25/32)⟩, strip225From64.certified 14 (by decide +kernel)⟩

def strip225Cell79 : CountRectangle :=
  ⟨79, 5, ⟨(451/1680), (113/420)⟩, ⟨(-25/32), (-3/4)⟩, strip225From64.certified 15 (by decide +kernel)⟩

def strip225Cell80 : CountRectangle :=
  ⟨80, 5, ⟨(15/56), (113/420)⟩, ⟨(-3/4), (-1/2)⟩, strip225From80.certified 0 (by decide +kernel)⟩

def strip225Cell81 : CountRectangle :=
  ⟨81, 5, ⟨(15/56), (113/420)⟩, ⟨(-5/8), (-1/2)⟩, strip225From80.certified 1 (by decide +kernel)⟩

def strip225Cell82 : CountRectangle :=
  ⟨82, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/2), (-1/4)⟩, strip225From80.certified 2 (by decide +kernel)⟩

def strip225Cell83 : CountRectangle :=
  ⟨83, 5, ⟨(15/56), (113/420)⟩, ⟨(-1/4), 0⟩, strip225From80.certified 3 (by decide +kernel)⟩

def strip225Box0 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-21699/12500), (-40411/50000)⟩, (2381/12500), (22373/25000), (51967/100000), (79791/100000), (2381/12500), (368/3125), (185309968616097568570429636529199950735063180009629867001107/137801390312216535300078062474066776754086119512887500000000), ⟨(4428427417/10000000000), (2283451323/5000000000)⟩, ⟨(-49548610257777/62500000000000), (-178957180348387/500000000000000)⟩⟩,
   [⟨⟨(15/56), (268298610257777/1000000000000000)⟩, [strip225Cell0, strip225Cell1]⟩,
    ⟨⟨(268298610257777/1000000000000000), (113/420)⟩, [strip225Cell1]⟩]⟩

theorem strip225Box0_checked : strip225Box0.check 16 = true := by decide +kernel

def strip225Box1 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-34473/20000), (-40411/50000)⟩, (4381/20000), (87971/100000), (10889/20000), (81957/100000), (4381/20000), (3237/25000), (567551568137129213163987901377991361493911422592092643066827/425433277141083784644192648278138217703936278913762500000000), ⟨(4428427417/10000000000), (4586410609/10000000000)⟩, ⟨(-158107332924057/200000000000000), (-178957180348387/500000000000000)⟩⟩,
   [⟨⟨(15/56), (858107332924057/3200000000000000)⟩, [strip225Cell2, strip225Cell3, strip225Cell4, strip225Cell5]⟩,
    ⟨⟨(858107332924057/3200000000000000), (113/420)⟩, [strip225Cell3, strip225Cell4, strip225Cell5]⟩]⟩

theorem strip225Box1_checked : strip225Box1.check 16 = true := by decide +kernel

def strip225Box2 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-80823/100000), (33739/100000)⟩, (927/6250), (91797/100000), (1737/4000), (681/1000), (927/6250), (8917/100000), (1904781058865789137737629818353576392084130045752618758187923/1410312608614877767954117104346696131516366922881525000000000), ⟨(4428427417/10000000000), (4537962073/10000000000)⟩, ⟨(-366771708626079/1000000000000000), (153106302380947/1000000000000000)⟩⟩,
   [⟨⟨(15/56), (113/420)⟩, [strip225Cell6, strip225Cell7, strip225Cell8]⟩]⟩

theorem strip225Box2_checked : strip225Box2.check 16 = true := by decide +kernel

def strip225Box3 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-80823/100000), (33739/100000)⟩, (10927/50000), (87819/100000), (26947/50000), (78847/100000), (10927/50000), (2693/20000), (13249692931280360102769535578566472108929573729368519589143/9887929123884055012299642189692842557718632218887500000000), ⟨(4428427417/10000000000), (2293031551/5000000000)⟩, ⟨(-185329689046473/500000000000000), (77364591499189/500000000000000)⟩⟩,
   [⟨⟨(15/56), (3601/13440)⟩, [strip225Cell9, strip225Cell10, strip225Cell11, strip225Cell12, strip225Cell13, strip225Cell33, strip225Cell35, strip225Cell39, strip225Cell47]⟩,
    ⟨⟨(3601/13440), (1801/6720)⟩, [strip225Cell9, strip225Cell10, strip225Cell11, strip225Cell12, strip225Cell14, strip225Cell33, strip225Cell35, strip225Cell39, strip225Cell47]⟩,
    ⟨⟨(1801/6720), (1201/4480)⟩, [strip225Cell9, strip225Cell10, strip225Cell11, strip225Cell12, strip225Cell15, strip225Cell34, strip225Cell35, strip225Cell39, strip225Cell47]⟩,
    ⟨⟨(1201/4480), (901/3360)⟩, [strip225Cell9, strip225Cell10, strip225Cell11, strip225Cell12, strip225Cell16, strip225Cell34, strip225Cell35, strip225Cell39, strip225Cell47]⟩,
    ⟨⟨(901/3360), (103/384)⟩, [strip225Cell9, strip225Cell10, strip225Cell11, strip225Cell17, strip225Cell18, strip225Cell36, strip225Cell38, strip225Cell39, strip225Cell47]⟩,
    ⟨⟨(103/384), (601/2240)⟩, [strip225Cell9, strip225Cell10, strip225Cell11, strip225Cell17, strip225Cell19, strip225Cell36, strip225Cell38, strip225Cell39, strip225Cell47]⟩,
    ⟨⟨(601/2240), (3607/13440)⟩, [strip225Cell9, strip225Cell10, strip225Cell11, strip225Cell17, strip225Cell20, strip225Cell37, strip225Cell38, strip225Cell39, strip225Cell47]⟩,
    ⟨⟨(3607/13440), (451/1680)⟩, [strip225Cell9, strip225Cell10, strip225Cell11, strip225Cell17, strip225Cell21, strip225Cell37, strip225Cell38, strip225Cell39, strip225Cell47]⟩,
    ⟨⟨(451/1680), (1203/4480)⟩, [strip225Cell9, strip225Cell10, strip225Cell22, strip225Cell23, strip225Cell24, strip225Cell40, strip225Cell42, strip225Cell46, strip225Cell47]⟩,
    ⟨⟨(1203/4480), (361/1344)⟩, [strip225Cell9, strip225Cell10, strip225Cell22, strip225Cell23, strip225Cell25, strip225Cell40, strip225Cell42, strip225Cell46, strip225Cell47]⟩,
    ⟨⟨(361/1344), (3611/13440)⟩, [strip225Cell9, strip225Cell10, strip225Cell22, strip225Cell23, strip225Cell26, strip225Cell41, strip225Cell42, strip225Cell46, strip225Cell47]⟩,
    ⟨⟨(3611/13440), (43/160)⟩, [strip225Cell9, strip225Cell10, strip225Cell22, strip225Cell23, strip225Cell27, strip225Cell41, strip225Cell42, strip225Cell46, strip225Cell47]⟩,
    ⟨⟨(43/160), (3613/13440)⟩, [strip225Cell9, strip225Cell10, strip225Cell22, strip225Cell28, strip225Cell29, strip225Cell43, strip225Cell45, strip225Cell46, strip225Cell47]⟩,
    ⟨⟨(3613/13440), (1807/6720)⟩, [strip225Cell9, strip225Cell10, strip225Cell22, strip225Cell28, strip225Cell30, strip225Cell43, strip225Cell45, strip225Cell46, strip225Cell47]⟩,
    ⟨⟨(1807/6720), (241/896)⟩, [strip225Cell9, strip225Cell10, strip225Cell22, strip225Cell28, strip225Cell31, strip225Cell44, strip225Cell45, strip225Cell46, strip225Cell47]⟩,
    ⟨⟨(241/896), (113/420)⟩, [strip225Cell9, strip225Cell10, strip225Cell22, strip225Cell28, strip225Cell32, strip225Cell44, strip225Cell45, strip225Cell46, strip225Cell47]⟩]⟩

theorem strip225Box3_checked : strip225Box3.check 16 = true := by decide +kernel

def strip225Box4 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-80823/100000), (-26091/50000)⟩, (4431/20000), (44063/50000), (23619/50000), (3971/5000), (4431/20000), (3281/25000), (12961/9600), ⟨(4428427417/10000000000), (917622739/2000000000)⟩, ⟨(-74165022634197/200000000000000), (-115542099736947/500000000000000)⟩⟩,
   [⟨⟨(15/56), (113/420)⟩, [strip225Cell48, strip225Cell49]⟩]⟩

theorem strip225Box4_checked : strip225Box4.check 16 = true := by decide +kernel

def strip225Box5 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-52183/100000), (-11771/50000)⟩, (4507/20000), (87923/100000), (23593/50000), (39437/50000), (4507/20000), (2667/20000), (12961/9600), ⟨(4428427417/10000000000), (183628047/400000000)⟩, ⟨(-9582262376601/40000000000000), (-52127019125507/500000000000000)⟩⟩,
   [⟨⟨(15/56), (901/3360)⟩, [strip225Cell50, strip225Cell51, strip225Cell52]⟩,
    ⟨⟨(901/3360), (2145877019125507/8000000000000000)⟩, [strip225Cell50, strip225Cell51, strip225Cell53]⟩,
    ⟨⟨(2145877019125507/8000000000000000), (144230252204906941/537600000000000000)⟩, [strip225Cell50, strip225Cell51, strip225Cell53, strip225Cell57]⟩,
    ⟨⟨(144230252204906941/537600000000000000), (360643921811449529/1344000000000000000)⟩, [strip225Cell50, strip225Cell51, strip225Cell53, strip225Cell58]⟩,
    ⟨⟨(360643921811449529/1344000000000000000), (240474808740421137/896000000000000000)⟩, [strip225Cell50, strip225Cell51, strip225Cell53, strip225Cell59]⟩,
    ⟨⟨(240474808740421137/896000000000000000), (180390252204906941/672000000000000000)⟩, [strip225Cell50, strip225Cell51, strip225Cell53, strip225Cell60]⟩,
    ⟨⟨(180390252204906941/672000000000000000), (451/1680)⟩, [strip225Cell50, strip225Cell51, strip225Cell53, strip225Cell61]⟩,
    ⟨⟨(451/1680), (721697591417992117/2688000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell55, strip225Cell61]⟩,
    ⟨⟨(721697591417992117/2688000000000000000), (24061139133878549/89600000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell55, strip225Cell62]⟩,
    ⟨⟨(24061139133878549/89600000000000000), (103138679516388689/384000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell55, strip225Cell63]⟩,
    ⟨⟨(103138679516388689/384000000000000000), (90263417401635647/336000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell55, strip225Cell64]⟩,
    ⟨⟨(90263417401635647/336000000000000000), (240747973937149843/896000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell55, strip225Cell65]⟩,
    ⟨⟨(240747973937149843/896000000000000000), (361190252204906941/1344000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell55, strip225Cell66]⟩,
    ⟨⟨(361190252204906941/1344000000000000000), (43/160)⟩, [strip225Cell50, strip225Cell54, strip225Cell55, strip225Cell67]⟩,
    ⟨⟨(43/160), (144503417401635647/537600000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell56, strip225Cell67]⟩,
    ⟨⟨(144503417401635647/537600000000000000), (60221139133878549/224000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell56, strip225Cell68]⟩,
    ⟨⟨(60221139133878549/224000000000000000), (722790252204906941/2688000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell56, strip225Cell69]⟩,
    ⟨⟨(722790252204906941/2688000000000000000), (51637631057376521/192000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell56, strip225Cell70]⟩,
    ⟨⟨(51637631057376521/192000000000000000), (241021139133878549/896000000000000000)⟩, [strip225Cell50, strip225Cell54, strip225Cell56, strip225Cell71]⟩,
    ⟨⟨(241021139133878549/896000000000000000), (113/420)⟩, [strip225Cell50, strip225Cell54, strip225Cell56, strip225Cell72]⟩]⟩

theorem strip225Box5_checked : strip225Box5.check 16 = true := by decide +kernel

def strip225Box6 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(-23543/100000), (33739/100000)⟩, (861/4000), (88427/100000), (23059/50000), (19367/25000), (861/4000), (6361/50000), (12961/9600), ⟨(4428427417/10000000000), (4583820707/10000000000)⟩, ⟨(-107916890904901/1000000000000000), (154653526833473/1000000000000000)⟩⟩,
   [⟨⟨(15/56), (901/3360)⟩, [strip225Cell73, strip225Cell74, strip225Cell76, strip225Cell80]⟩,
    ⟨⟨(901/3360), (451/1680)⟩, [strip225Cell73, strip225Cell75, strip225Cell76, strip225Cell80]⟩,
    ⟨⟨(451/1680), (4295416890904901/16000000000000000)⟩, [strip225Cell73, strip225Cell77, strip225Cell79, strip225Cell80]⟩,
    ⟨⟨(4295416890904901/16000000000000000), (43/160)⟩, [strip225Cell77, strip225Cell79, strip225Cell80]⟩,
    ⟨⟨(43/160), (113/420)⟩, [strip225Cell78, strip225Cell79, strip225Cell80]⟩]⟩

theorem strip225Box6_checked : strip225Box6.check 16 = true := by decide +kernel

def strip225Box7 : CountCover :=
  ⟨⟨⟨(15/56), (113/420)⟩, ⟨(16869/50000), (148299/100000)⟩, (5409/20000), (84679/100000), (59487/100000), (43303/50000), (5409/20000), (16489/100000), (213463468701726521419409881295983560932948278289/160981141883576974198851713317320391773046875000), ⟨(4428427417/10000000000), (4621299847/10000000000)⟩, ⟨(74703142097373/500000000000000), (685334146010253/1000000000000000)⟩⟩,
   [⟨⟨(15/56), (113/420)⟩, [strip225Cell81, strip225Cell82, strip225Cell83]⟩]⟩

theorem strip225Box7_checked : strip225Box7.check 16 = true := by decide +kernel

def strip225Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip225Box0, strip225Box0_checked⟩,
   ⟨strip225Box1, strip225Box1_checked⟩,
   ⟨strip225Box2, strip225Box2_checked⟩,
   ⟨strip225Box3, strip225Box3_checked⟩,
   ⟨strip225Box4, strip225Box4_checked⟩,
   ⟨strip225Box5, strip225Box5_checked⟩,
   ⟨strip225Box6, strip225Box6_checked⟩,
   ⟨strip225Box7, strip225Box7_checked⟩]

end Sharp.Step16.CountPlacement
