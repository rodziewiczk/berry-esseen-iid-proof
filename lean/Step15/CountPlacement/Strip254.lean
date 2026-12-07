module

public import Step15.Cover.Strip254

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip254Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From0.certified 0 (by decide +kernel)⟩

def strip254Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(127/420), (17/56)⟩, ⟨0, (1/16)⟩, strip254From0.certified 1 (by decide +kernel)⟩

def strip254Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(127/420), (509/1680)⟩, ⟨(1/16), (1/8)⟩, strip254From0.certified 2 (by decide +kernel)⟩

def strip254Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(509/1680), (17/56)⟩, ⟨(1/16), (1/8)⟩, strip254From0.certified 3 (by decide +kernel)⟩

def strip254Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(127/420), (509/1680)⟩, ⟨(1/8), (5/32)⟩, strip254From0.certified 4 (by decide +kernel)⟩

def strip254Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(127/420), (339/1120)⟩, ⟨(5/32), (11/64)⟩, strip254From0.certified 5 (by decide +kernel)⟩

def strip254Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(127/420), (2033/6720)⟩, ⟨(11/64), (3/16)⟩, strip254From0.certified 6 (by decide +kernel)⟩

def strip254Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(2033/6720), (339/1120)⟩, ⟨(11/64), (3/16)⟩, strip254From0.certified 7 (by decide +kernel)⟩

def strip254Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(339/1120), (509/1680)⟩, ⟨(5/32), (11/64)⟩, strip254From0.certified 8 (by decide +kernel)⟩

def strip254Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(339/1120), (407/1344)⟩, ⟨(11/64), (3/16)⟩, strip254From0.certified 9 (by decide +kernel)⟩

def strip254Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(407/1344), (509/1680)⟩, ⟨(11/64), (3/16)⟩, strip254From0.certified 10 (by decide +kernel)⟩

def strip254Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(509/1680), (17/56)⟩, ⟨(1/8), (5/32)⟩, strip254From0.certified 11 (by decide +kernel)⟩

def strip254Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(509/1680), (1019/3360)⟩, ⟨(5/32), (11/64)⟩, strip254From0.certified 12 (by decide +kernel)⟩

def strip254Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(509/1680), (97/320)⟩, ⟨(11/64), (3/16)⟩, strip254From0.certified 13 (by decide +kernel)⟩

def strip254Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(97/320), (1019/3360)⟩, ⟨(11/64), (3/16)⟩, strip254From0.certified 14 (by decide +kernel)⟩

def strip254Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(1019/3360), (17/56)⟩, ⟨(5/32), (11/64)⟩, strip254From0.certified 15 (by decide +kernel)⟩

def strip254Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(1019/3360), (2039/6720)⟩, ⟨(11/64), (3/16)⟩, strip254From16.certified 0 (by decide +kernel)⟩

def strip254Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(2039/6720), (17/56)⟩, ⟨(11/64), (3/16)⟩, strip254From16.certified 1 (by decide +kernel)⟩

def strip254Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(568647647698799/1875000000000000), (17/56)⟩, ⟨(-13/16), (-3/4)⟩, strip254From16.certified 2 (by decide +kernel)⟩

def strip254Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From16.certified 3 (by decide +kernel)⟩

def strip254Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(127/420), (17/56)⟩, ⟨0, (1/16)⟩, strip254From16.certified 4 (by decide +kernel)⟩

def strip254Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(127/420), (509/1680)⟩, ⟨(1/16), (1/8)⟩, strip254From16.certified 5 (by decide +kernel)⟩

def strip254Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(509/1680), (17/56)⟩, ⟨(1/16), (1/8)⟩, strip254From16.certified 6 (by decide +kernel)⟩

def strip254Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(127/420), (509/1680)⟩, ⟨(1/8), (5/32)⟩, strip254From16.certified 7 (by decide +kernel)⟩

def strip254Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(127/420), (339/1120)⟩, ⟨(5/32), (3/16)⟩, strip254From16.certified 8 (by decide +kernel)⟩

def strip254Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(339/1120), (509/1680)⟩, ⟨(5/32), (3/16)⟩, strip254From16.certified 9 (by decide +kernel)⟩

def strip254Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(509/1680), (17/56)⟩, ⟨(1/8), (5/32)⟩, strip254From16.certified 10 (by decide +kernel)⟩

def strip254Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(509/1680), (1019/3360)⟩, ⟨(5/32), (3/16)⟩, strip254From16.certified 11 (by decide +kernel)⟩

def strip254Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(1019/3360), (17/56)⟩, ⟨(5/32), (3/16)⟩, strip254From16.certified 12 (by decide +kernel)⟩

def strip254Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(568647647698799/1875000000000000), (17/56)⟩, ⟨(-13/16), (-3/4)⟩, strip254From16.certified 13 (by decide +kernel)⟩

def strip254Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(127/420), (509/1680)⟩, ⟨(1/8), (3/16)⟩, strip254From16.certified 14 (by decide +kernel)⟩

def strip254Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(509/1680), (17/56)⟩, ⟨(1/8), (3/16)⟩, strip254From16.certified 15 (by decide +kernel)⟩

def strip254Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(127/420), (17/56)⟩, ⟨(-13/16), (-3/4)⟩, strip254From32.certified 0 (by decide +kernel)⟩

def strip254Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(127/420), (17/56)⟩, ⟨(-3/4), (-1/2)⟩, strip254From32.certified 1 (by decide +kernel)⟩

def strip254Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From32.certified 2 (by decide +kernel)⟩

def strip254Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(127/420), (339/1120)⟩, ⟨(-27/32), (-53/64)⟩, strip254From32.certified 3 (by decide +kernel)⟩

def strip254Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(127/420), (339/1120)⟩, ⟨(-53/64), (-13/16)⟩, strip254From32.certified 4 (by decide +kernel)⟩

def strip254Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(339/1120), (509/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip254From32.certified 5 (by decide +kernel)⟩

def strip254Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(509/1680), (1019/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip254From32.certified 6 (by decide +kernel)⟩

def strip254Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(1019/3360), (17/56)⟩, ⟨(-27/32), (-13/16)⟩, strip254From32.certified 7 (by decide +kernel)⟩

def strip254Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(127/420), (17/56)⟩, ⟨(-13/16), (-3/4)⟩, strip254From32.certified 8 (by decide +kernel)⟩

def strip254Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(127/420), (17/56)⟩, ⟨(-3/4), (-1/2)⟩, strip254From32.certified 9 (by decide +kernel)⟩

def strip254Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From32.certified 10 (by decide +kernel)⟩

def strip254Cell43 : CountRectangle :=
  ⟨43, 4, ⟨(127/420), (339/1120)⟩, ⟨(5/32), (3/16)⟩, strip254From32.certified 11 (by decide +kernel)⟩

def strip254Cell44 : CountRectangle :=
  ⟨44, 4, ⟨(339/1120), (509/1680)⟩, ⟨(5/32), (3/16)⟩, strip254From32.certified 12 (by decide +kernel)⟩

def strip254Cell45 : CountRectangle :=
  ⟨45, 4, ⟨(509/1680), (1019/3360)⟩, ⟨(5/32), (3/16)⟩, strip254From32.certified 13 (by decide +kernel)⟩

def strip254Cell46 : CountRectangle :=
  ⟨46, 4, ⟨(1019/3360), (17/56)⟩, ⟨(5/32), (3/16)⟩, strip254From32.certified 14 (by decide +kernel)⟩

def strip254Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(127/420), (509/1680)⟩, ⟨(-13/16), (-3/4)⟩, strip254From32.certified 15 (by decide +kernel)⟩

def strip254Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(509/1680), (17/56)⟩, ⟨(-13/16), (-3/4)⟩, strip254From48.certified 0 (by decide +kernel)⟩

def strip254Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(127/420), (17/56)⟩, ⟨(-3/4), (-1/2)⟩, strip254From48.certified 1 (by decide +kernel)⟩

def strip254Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From48.certified 2 (by decide +kernel)⟩

def strip254Cell51 : CountRectangle :=
  ⟨51, 4, ⟨(127/420), (339/1120)⟩, ⟨(5/32), (11/64)⟩, strip254From48.certified 3 (by decide +kernel)⟩

def strip254Cell52 : CountRectangle :=
  ⟨52, 4, ⟨(127/420), (271/896)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 4 (by decide +kernel)⟩

def strip254Cell53 : CountRectangle :=
  ⟨53, 4, ⟨(271/896), (2033/6720)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 5 (by decide +kernel)⟩

def strip254Cell54 : CountRectangle :=
  ⟨54, 4, ⟨(2033/6720), (581/1920)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 6 (by decide +kernel)⟩

def strip254Cell55 : CountRectangle :=
  ⟨55, 4, ⟨(581/1920), (339/1120)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 7 (by decide +kernel)⟩

def strip254Cell56 : CountRectangle :=
  ⟨56, 4, ⟨(339/1120), (509/1680)⟩, ⟨(5/32), (11/64)⟩, strip254From48.certified 8 (by decide +kernel)⟩

def strip254Cell57 : CountRectangle :=
  ⟨57, 4, ⟨(339/1120), (4069/13440)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 9 (by decide +kernel)⟩

def strip254Cell58 : CountRectangle :=
  ⟨58, 4, ⟨(4069/13440), (407/1344)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 10 (by decide +kernel)⟩

def strip254Cell59 : CountRectangle :=
  ⟨59, 4, ⟨(407/1344), (1357/4480)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 11 (by decide +kernel)⟩

def strip254Cell60 : CountRectangle :=
  ⟨60, 4, ⟨(1357/4480), (509/1680)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 12 (by decide +kernel)⟩

def strip254Cell61 : CountRectangle :=
  ⟨61, 4, ⟨(509/1680), (757545317330717/2500000000000000)⟩, ⟨(5/32), (11/64)⟩, strip254From48.certified 13 (by decide +kernel)⟩

def strip254Cell62 : CountRectangle :=
  ⟨62, 4, ⟨(509/1680), (4073/13440)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 14 (by decide +kernel)⟩

def strip254Cell63 : CountRectangle :=
  ⟨63, 4, ⟨(4073/13440), (97/320)⟩, ⟨(11/64), (3/16)⟩, strip254From48.certified 15 (by decide +kernel)⟩

def strip254Cell64 : CountRectangle :=
  ⟨64, 4, ⟨(97/320), (815/2688)⟩, ⟨(11/64), (3/16)⟩, strip254From64.certified 0 (by decide +kernel)⟩

def strip254Cell65 : CountRectangle :=
  ⟨65, 4, ⟨(815/2688), (1019/3360)⟩, ⟨(11/64), (3/16)⟩, strip254From64.certified 1 (by decide +kernel)⟩

def strip254Cell66 : CountRectangle :=
  ⟨66, 4, ⟨(1019/3360), (1359/4480)⟩, ⟨(11/64), (3/16)⟩, strip254From64.certified 2 (by decide +kernel)⟩

def strip254Cell67 : CountRectangle :=
  ⟨67, 4, ⟨(1359/4480), (2039/6720)⟩, ⟨(11/64), (3/16)⟩, strip254From64.certified 3 (by decide +kernel)⟩

def strip254Cell68 : CountRectangle :=
  ⟨68, 4, ⟨(2039/6720), (4079/13440)⟩, ⟨(11/64), (3/16)⟩, strip254From64.certified 4 (by decide +kernel)⟩

def strip254Cell69 : CountRectangle :=
  ⟨69, 4, ⟨(4079/13440), (17/56)⟩, ⟨(11/64), (3/16)⟩, strip254From64.certified 5 (by decide +kernel)⟩

def strip254Cell70 : CountRectangle :=
  ⟨70, 5, ⟨(127/420), (271/896)⟩, ⟨(-13/16), (-51/64)⟩, strip254From64.certified 6 (by decide +kernel)⟩

def strip254Cell71 : CountRectangle :=
  ⟨71, 5, ⟨(271/896), (2033/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip254From64.certified 7 (by decide +kernel)⟩

def strip254Cell72 : CountRectangle :=
  ⟨72, 5, ⟨(2033/6720), (581/1920)⟩, ⟨(-13/16), (-51/64)⟩, strip254From64.certified 8 (by decide +kernel)⟩

def strip254Cell73 : CountRectangle :=
  ⟨73, 5, ⟨(581/1920), (339/1120)⟩, ⟨(-13/16), (-51/64)⟩, strip254From64.certified 9 (by decide +kernel)⟩

def strip254Cell74 : CountRectangle :=
  ⟨74, 5, ⟨(127/420), (339/1120)⟩, ⟨(-51/64), (-25/32)⟩, strip254From64.certified 10 (by decide +kernel)⟩

def strip254Cell75 : CountRectangle :=
  ⟨75, 5, ⟨(339/1120), (4069/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip254From64.certified 11 (by decide +kernel)⟩

def strip254Cell76 : CountRectangle :=
  ⟨76, 5, ⟨(4069/13440), (407/1344)⟩, ⟨(-13/16), (-51/64)⟩, strip254From64.certified 12 (by decide +kernel)⟩

def strip254Cell77 : CountRectangle :=
  ⟨77, 5, ⟨(407/1344), (1357/4480)⟩, ⟨(-13/16), (-51/64)⟩, strip254From64.certified 13 (by decide +kernel)⟩

def strip254Cell78 : CountRectangle :=
  ⟨78, 5, ⟨(1357/4480), (509/1680)⟩, ⟨(-13/16), (-51/64)⟩, strip254From64.certified 14 (by decide +kernel)⟩

def strip254Cell79 : CountRectangle :=
  ⟨79, 5, ⟨(339/1120), (509/1680)⟩, ⟨(-51/64), (-25/32)⟩, strip254From64.certified 15 (by decide +kernel)⟩

def strip254Cell80 : CountRectangle :=
  ⟨80, 5, ⟨(127/420), (509/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip254From80.certified 0 (by decide +kernel)⟩

def strip254Cell81 : CountRectangle :=
  ⟨81, 5, ⟨(509/1680), (4073/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip254From80.certified 1 (by decide +kernel)⟩

def strip254Cell82 : CountRectangle :=
  ⟨82, 5, ⟨(4073/13440), (97/320)⟩, ⟨(-13/16), (-51/64)⟩, strip254From80.certified 2 (by decide +kernel)⟩

def strip254Cell83 : CountRectangle :=
  ⟨83, 5, ⟨(97/320), (815/2688)⟩, ⟨(-13/16), (-51/64)⟩, strip254From80.certified 3 (by decide +kernel)⟩

def strip254Cell84 : CountRectangle :=
  ⟨84, 5, ⟨(815/2688), (1019/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip254From80.certified 4 (by decide +kernel)⟩

def strip254Cell85 : CountRectangle :=
  ⟨85, 5, ⟨(509/1680), (1019/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip254From80.certified 5 (by decide +kernel)⟩

def strip254Cell86 : CountRectangle :=
  ⟨86, 5, ⟨(1019/3360), (1359/4480)⟩, ⟨(-13/16), (-51/64)⟩, strip254From80.certified 6 (by decide +kernel)⟩

def strip254Cell87 : CountRectangle :=
  ⟨87, 5, ⟨(1359/4480), (2039/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip254From80.certified 7 (by decide +kernel)⟩

def strip254Cell88 : CountRectangle :=
  ⟨88, 5, ⟨(2039/6720), (4079/13440)⟩, ⟨(-13/16), (-51/64)⟩, strip254From80.certified 8 (by decide +kernel)⟩

def strip254Cell89 : CountRectangle :=
  ⟨89, 5, ⟨(4079/13440), (17/56)⟩, ⟨(-13/16), (-51/64)⟩, strip254From80.certified 9 (by decide +kernel)⟩

def strip254Cell90 : CountRectangle :=
  ⟨90, 5, ⟨(1019/3360), (17/56)⟩, ⟨(-51/64), (-25/32)⟩, strip254From80.certified 10 (by decide +kernel)⟩

def strip254Cell91 : CountRectangle :=
  ⟨91, 5, ⟨(509/1680), (17/56)⟩, ⟨(-25/32), (-3/4)⟩, strip254From80.certified 11 (by decide +kernel)⟩

def strip254Cell92 : CountRectangle :=
  ⟨92, 5, ⟨(127/420), (17/56)⟩, ⟨(-3/4), (-1/2)⟩, strip254From80.certified 12 (by decide +kernel)⟩

def strip254Cell93 : CountRectangle :=
  ⟨93, 5, ⟨(127/420), (17/56)⟩, ⟨(-3/4), (-1/2)⟩, strip254From80.certified 13 (by decide +kernel)⟩

def strip254Cell94 : CountRectangle :=
  ⟨94, 5, ⟨(127/420), (17/56)⟩, ⟨(-3/4), (-1/2)⟩, strip254From80.certified 14 (by decide +kernel)⟩

def strip254Cell95 : CountRectangle :=
  ⟨95, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From80.certified 15 (by decide +kernel)⟩

def strip254Cell96 : CountRectangle :=
  ⟨96, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), 0⟩, strip254From96.certified 0 (by decide +kernel)⟩

def strip254Cell97 : CountRectangle :=
  ⟨97, 5, ⟨(127/420), (17/56)⟩, ⟨0, (1/2)⟩, strip254From96.certified 1 (by decide +kernel)⟩

def strip254Cell98 : CountRectangle :=
  ⟨98, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/2), (-1/4)⟩, strip254From96.certified 2 (by decide +kernel)⟩

def strip254Cell99 : CountRectangle :=
  ⟨99, 5, ⟨(127/420), (17/56)⟩, ⟨(-1/4), 0⟩, strip254From96.certified 3 (by decide +kernel)⟩

def strip254Cell100 : CountRectangle :=
  ⟨100, 5, ⟨(127/420), (17/56)⟩, ⟨0, (1/2)⟩, strip254From96.certified 4 (by decide +kernel)⟩

def strip254Box0 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-167689/100000), (-19687/25000)⟩, (18701/100000), (88271/100000), (4927/10000), (37767/50000), (18701/100000), (419/3125), (47680286416238386305366398313520467528378697244937041403479/38153578530440361134840854694550764753687834950433750000000), ⟨(2296446777/5000000000), (4731629209/10000000000)⟩, ⟨(-793442170428001/1000000000000000), (-45210147698799/125000000000000)⟩⟩,
   [⟨⟨(127/420), (2033/6720)⟩, [strip254Cell0, strip254Cell1, strip254Cell2, strip254Cell4, strip254Cell5, strip254Cell6]⟩,
    ⟨⟨(2033/6720), (339/1120)⟩, [strip254Cell0, strip254Cell1, strip254Cell2, strip254Cell4, strip254Cell5, strip254Cell7]⟩,
    ⟨⟨(339/1120), (407/1344)⟩, [strip254Cell0, strip254Cell1, strip254Cell2, strip254Cell4, strip254Cell8, strip254Cell9]⟩,
    ⟨⟨(407/1344), (509/1680)⟩, [strip254Cell0, strip254Cell1, strip254Cell2, strip254Cell4, strip254Cell8, strip254Cell10]⟩,
    ⟨⟨(509/1680), (97/320)⟩, [strip254Cell0, strip254Cell1, strip254Cell3, strip254Cell11, strip254Cell12, strip254Cell13]⟩,
    ⟨⟨(97/320), (1019/3360)⟩, [strip254Cell0, strip254Cell1, strip254Cell3, strip254Cell11, strip254Cell12, strip254Cell14]⟩,
    ⟨⟨(1019/3360), (568647647698799/1875000000000000)⟩, [strip254Cell0, strip254Cell1, strip254Cell3, strip254Cell11, strip254Cell15, strip254Cell16]⟩,
    ⟨⟨(568647647698799/1875000000000000), (2039/6720)⟩, [strip254Cell0, strip254Cell1, strip254Cell3, strip254Cell11, strip254Cell15, strip254Cell16, strip254Cell18]⟩,
    ⟨⟨(2039/6720), (17/56)⟩, [strip254Cell0, strip254Cell1, strip254Cell3, strip254Cell11, strip254Cell15, strip254Cell17, strip254Cell18]⟩]⟩

theorem strip254Box0_checked : strip254Box0.check 15 = true := by decide +kernel

def strip254Box1 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-162641/100000), (-19687/25000)⟩, (9099/50000), (17741/20000), (24041/50000), (73903/100000), (9099/50000), (1551/12500), (6943897024799227175439515930261417465316095842338416422633/5577397156169563480046707894256006629512351539692500000000), ⟨(2296446777/5000000000), (36938159/78125000)⟩, ⟨(-6007659117919/7812500000000), (-45210147698799/125000000000000)⟩⟩,
   [⟨⟨(127/420), (339/1120)⟩, [strip254Cell19, strip254Cell20, strip254Cell21, strip254Cell23, strip254Cell24]⟩,
    ⟨⟨(339/1120), (509/1680)⟩, [strip254Cell19, strip254Cell20, strip254Cell21, strip254Cell23, strip254Cell25]⟩,
    ⟨⟨(509/1680), (1019/3360)⟩, [strip254Cell19, strip254Cell20, strip254Cell22, strip254Cell26, strip254Cell27]⟩,
    ⟨⟨(1019/3360), (568647647698799/1875000000000000)⟩, [strip254Cell19, strip254Cell20, strip254Cell22, strip254Cell26, strip254Cell28]⟩,
    ⟨⟨(568647647698799/1875000000000000), (17/56)⟩, [strip254Cell19, strip254Cell20, strip254Cell22, strip254Cell26, strip254Cell28, strip254Cell29]⟩]⟩

theorem strip254Box1_checked : strip254Box1.check 15 = true := by decide +kernel

def strip254Box2 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-78749/100000), (39097/100000)⟩, (16029/100000), (89837/100000), (8373/20000), (16503/25000), (16029/100000), (11279/100000), (609880031059818143116282481172747020398269582791289621874987/487586426751015168581789758931341399165295831952932500000000), ⟨(2296446777/5000000000), (2356383969/5000000000)⟩, ⟨(-185562881174781/500000000000000), (92127544035993/500000000000000)⟩⟩,
   [⟨⟨(127/420), (509/1680)⟩, [strip254Cell30, strip254Cell32, strip254Cell33, strip254Cell34]⟩,
    ⟨⟨(509/1680), (17/56)⟩, [strip254Cell31, strip254Cell32, strip254Cell33, strip254Cell34]⟩]⟩

theorem strip254Box2_checked : strip254Box2.check 15 = true := by decide +kernel

def strip254Box3 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-78749/100000), (39097/100000)⟩, (5453/25000), (86147/100000), (6483/12500), (7723/10000), (5453/25000), (15853/100000), (42083/32000), ⟨(2296446777/5000000000), (4753495027/10000000000)⟩, ⟨(-374332979881223/1000000000000000), (185847395070619/1000000000000000)⟩⟩,
   [⟨⟨(127/420), (339/1120)⟩, [strip254Cell35, strip254Cell36, strip254Cell40, strip254Cell41, strip254Cell42]⟩,
    ⟨⟨(339/1120), (509/1680)⟩, [strip254Cell37, strip254Cell40, strip254Cell41, strip254Cell42]⟩,
    ⟨⟨(509/1680), (1019/3360)⟩, [strip254Cell38, strip254Cell40, strip254Cell41, strip254Cell42]⟩,
    ⟨⟨(1019/3360), (17/56)⟩, [strip254Cell39, strip254Cell40, strip254Cell41, strip254Cell42]⟩]⟩

theorem strip254Box3_checked : strip254Box3.check 15 = true := by decide +kernel

def strip254Box4 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-78749/100000), (39097/100000)⟩, (229/1250), (44257/50000), (47641/100000), (3607/5000), (229/1250), (6441/50000), (3597308491192419532821736585334660618283917059749561157177/2880659686246538128124569703207747070044984136066875000000), ⟨(2296446777/5000000000), (2364472191/5000000000)⟩, ⟨(-186199820569059/500000000000000), (92443769251527/500000000000000)⟩⟩,
   [⟨⟨(127/420), (339/1120)⟩, [strip254Cell43, strip254Cell47, strip254Cell49, strip254Cell50]⟩,
    ⟨⟨(339/1120), (509/1680)⟩, [strip254Cell44, strip254Cell47, strip254Cell49, strip254Cell50]⟩,
    ⟨⟨(509/1680), (1019/3360)⟩, [strip254Cell45, strip254Cell48, strip254Cell49, strip254Cell50]⟩,
    ⟨⟨(1019/3360), (17/56)⟩, [strip254Cell46, strip254Cell48, strip254Cell49, strip254Cell50]⟩]⟩

theorem strip254Box4_checked : strip254Box4.check 15 = true := by decide +kernel

def strip254Box5 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-78749/100000), (-49287/100000)⟩, (20119/100000), (8771/10000), (20989/50000), (36577/50000), (20119/100000), (2727/20000), (119527/96000), ⟨(2296446777/5000000000), (2370804099/5000000000)⟩, ⟨(-186698451992151/500000000000000), (-113184972297999/500000000000000)⟩⟩,
   [⟨⟨(127/420), (271/896)⟩, [strip254Cell51, strip254Cell52, strip254Cell70, strip254Cell74, strip254Cell80, strip254Cell92]⟩,
    ⟨⟨(271/896), (2033/6720)⟩, [strip254Cell51, strip254Cell53, strip254Cell71, strip254Cell74, strip254Cell80, strip254Cell92]⟩,
    ⟨⟨(2033/6720), (581/1920)⟩, [strip254Cell51, strip254Cell54, strip254Cell72, strip254Cell74, strip254Cell80, strip254Cell92]⟩,
    ⟨⟨(581/1920), (339/1120)⟩, [strip254Cell51, strip254Cell55, strip254Cell73, strip254Cell74, strip254Cell80, strip254Cell92]⟩,
    ⟨⟨(339/1120), (4069/13440)⟩, [strip254Cell56, strip254Cell57, strip254Cell75, strip254Cell79, strip254Cell80, strip254Cell92]⟩,
    ⟨⟨(4069/13440), (407/1344)⟩, [strip254Cell56, strip254Cell58, strip254Cell76, strip254Cell79, strip254Cell80, strip254Cell92]⟩,
    ⟨⟨(407/1344), (1357/4480)⟩, [strip254Cell56, strip254Cell59, strip254Cell77, strip254Cell79, strip254Cell80, strip254Cell92]⟩,
    ⟨⟨(1357/4480), (509/1680)⟩, [strip254Cell56, strip254Cell60, strip254Cell78, strip254Cell79, strip254Cell80, strip254Cell92]⟩,
    ⟨⟨(509/1680), (757545317330717/2500000000000000)⟩, [strip254Cell61, strip254Cell62, strip254Cell81, strip254Cell85, strip254Cell91, strip254Cell92]⟩,
    ⟨⟨(757545317330717/2500000000000000), (4073/13440)⟩, [strip254Cell62, strip254Cell81, strip254Cell85, strip254Cell91, strip254Cell92]⟩,
    ⟨⟨(4073/13440), (97/320)⟩, [strip254Cell63, strip254Cell82, strip254Cell85, strip254Cell91, strip254Cell92]⟩,
    ⟨⟨(97/320), (815/2688)⟩, [strip254Cell64, strip254Cell83, strip254Cell85, strip254Cell91, strip254Cell92]⟩,
    ⟨⟨(815/2688), (1019/3360)⟩, [strip254Cell65, strip254Cell84, strip254Cell85, strip254Cell91, strip254Cell92]⟩,
    ⟨⟨(1019/3360), (1359/4480)⟩, [strip254Cell66, strip254Cell86, strip254Cell90, strip254Cell91, strip254Cell92]⟩,
    ⟨⟨(1359/4480), (2039/6720)⟩, [strip254Cell67, strip254Cell87, strip254Cell90, strip254Cell91, strip254Cell92]⟩,
    ⟨⟨(2039/6720), (4079/13440)⟩, [strip254Cell68, strip254Cell88, strip254Cell90, strip254Cell91, strip254Cell92]⟩,
    ⟨⟨(4079/13440), (17/56)⟩, [strip254Cell69, strip254Cell89, strip254Cell90, strip254Cell91, strip254Cell92]⟩]⟩

theorem strip254Box5_checked : strip254Box5.check 15 = true := by decide +kernel

def strip254Box6 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-6161/12500), (-9913/50000)⟩, (20263/100000), (87603/100000), (20831/50000), (14527/20000), (20263/100000), (13733/100000), (119527/96000), ⟨(2296446777/5000000000), (948524081/2000000000)⟩, ⟨(-5843856863041/25000000000000), (-22764676900401/250000000000000)⟩⟩,
   [⟨⟨(127/420), (17/56)⟩, [strip254Cell93]⟩]⟩

theorem strip254Box6_checked : strip254Box6.check 15 = true := by decide +kernel

def strip254Box7 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(-19827/100000), (39097/100000)⟩, (19513/100000), (44023/50000), (10367/25000), (36129/50000), (19513/100000), (13223/100000), (119527/96000), ⟨(2296446777/5000000000), (37898769/80000000)⟩, ⟨(-751418892963/8000000000000), (1481728171593/8000000000000)⟩⟩,
   [⟨⟨(127/420), (17/56)⟩, [strip254Cell94, strip254Cell95]⟩]⟩

theorem strip254Box7_checked : strip254Box7.check 15 = true := by decide +kernel

def strip254Box8 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(4887/12500), (7501/5000)⟩, (1091/6250), (17819/20000), (9563/20000), (73601/100000), (1091/6250), (2483/20000), (1559786527774515274466751152808181873394472705730022220504813/1247699376665335760023800761713519166708563962378567500000000), ⟨(2296446777/5000000000), (2361425151/5000000000)⟩, ⟨(11222735399199/62500000000000), (17713050057651/25000000000000)⟩⟩,
   [⟨⟨(127/420), (17/56)⟩, [strip254Cell96, strip254Cell97]⟩]⟩

theorem strip254Box8_checked : strip254Box8.check 15 = true := by decide +kernel

def strip254Box9 : CountCover :=
  ⟨⟨⟨(127/420), (17/56)⟩, ⟨(4887/12500), (156941/100000)⟩, (5523/25000), (10759/12500), (131/250), (78711/100000), (5523/25000), (1527/10000), (791075363503585426814272005507023117710831112448382452717/637396819959243338243575415164420831050915281963750000000), ⟨(2296446777/5000000000), (4755458089/10000000000)⟩, ⟨(11222735399199/62500000000000), (746326347945749/1000000000000000)⟩⟩,
   [⟨⟨(127/420), (17/56)⟩, [strip254Cell98, strip254Cell99, strip254Cell100]⟩]⟩

theorem strip254Box9_checked : strip254Box9.check 15 = true := by decide +kernel

def strip254Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip254Box0, strip254Box0_checked⟩,
   ⟨strip254Box1, strip254Box1_checked⟩,
   ⟨strip254Box2, strip254Box2_checked⟩,
   ⟨strip254Box3, strip254Box3_checked⟩,
   ⟨strip254Box4, strip254Box4_checked⟩,
   ⟨strip254Box5, strip254Box5_checked⟩,
   ⟨strip254Box6, strip254Box6_checked⟩,
   ⟨strip254Box7, strip254Box7_checked⟩,
   ⟨strip254Box8, strip254Box8_checked⟩,
   ⟨strip254Box9, strip254Box9_checked⟩]

end Sharp.Step15.CountPlacement
