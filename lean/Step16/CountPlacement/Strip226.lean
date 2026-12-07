module

public import Step16.Cover.Strip226

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip226Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/2), (-3/8)⟩, strip226From0.certified 0 (by decide +kernel)⟩

def strip226Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(113/420), (151/560)⟩, ⟨(-3/8), (-5/16)⟩, strip226From0.certified 1 (by decide +kernel)⟩

def strip226Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(151/560), (227/840)⟩, ⟨(-3/8), (-5/16)⟩, strip226From0.certified 2 (by decide +kernel)⟩

def strip226Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(113/420), (181/672)⟩, ⟨(-5/16), (-19/64)⟩, strip226From0.certified 3 (by decide +kernel)⟩

def strip226Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(113/420), (181/672)⟩, ⟨(-19/64), (-9/32)⟩, strip226From0.certified 4 (by decide +kernel)⟩

def strip226Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(181/672), (151/560)⟩, ⟨(-5/16), (-19/64)⟩, strip226From0.certified 5 (by decide +kernel)⟩

def strip226Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(181/672), (151/560)⟩, ⟨(-19/64), (-9/32)⟩, strip226From0.certified 6 (by decide +kernel)⟩

def strip226Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(113/420), (151/560)⟩, ⟨(-9/32), (-1/4)⟩, strip226From0.certified 7 (by decide +kernel)⟩

def strip226Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(151/560), (907/3360)⟩, ⟨(-5/16), (-19/64)⟩, strip226From0.certified 8 (by decide +kernel)⟩

def strip226Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(151/560), (907/3360)⟩, ⟨(-19/64), (-9/32)⟩, strip226From0.certified 9 (by decide +kernel)⟩

def strip226Cell10 : CountRectangle :=
  ⟨10, 4, ⟨(907/3360), (227/840)⟩, ⟨(-5/16), (-19/64)⟩, strip226From0.certified 10 (by decide +kernel)⟩

def strip226Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(907/3360), (227/840)⟩, ⟨(-19/64), (-9/32)⟩, strip226From0.certified 11 (by decide +kernel)⟩

def strip226Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(151/560), (227/840)⟩, ⟨(-9/32), (-1/4)⟩, strip226From0.certified 12 (by decide +kernel)⟩

def strip226Cell13 : CountRectangle :=
  ⟨13, 4, ⟨(113/420), (151/560)⟩, ⟨(-1/4), (-3/16)⟩, strip226From0.certified 13 (by decide +kernel)⟩

def strip226Cell14 : CountRectangle :=
  ⟨14, 4, ⟨(151/560), (227/840)⟩, ⟨(-1/4), (-3/16)⟩, strip226From0.certified 14 (by decide +kernel)⟩

def strip226Cell15 : CountRectangle :=
  ⟨15, 4, ⟨(113/420), (227/840)⟩, ⟨(-3/16), (-1/8)⟩, strip226From0.certified 15 (by decide +kernel)⟩

def strip226Cell16 : CountRectangle :=
  ⟨16, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/8), 0⟩, strip226From16.certified 0 (by decide +kernel)⟩

def strip226Cell17 : CountRectangle :=
  ⟨17, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/4), 0⟩, strip226From16.certified 1 (by decide +kernel)⟩

def strip226Cell18 : CountRectangle :=
  ⟨18, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/8)⟩, strip226From16.certified 2 (by decide +kernel)⟩

def strip226Cell19 : CountRectangle :=
  ⟨19, 4, ⟨(113/420), (151/560)⟩, ⟨(1/8), (5/32)⟩, strip226From16.certified 3 (by decide +kernel)⟩

def strip226Cell20 : CountRectangle :=
  ⟨20, 4, ⟨(113/420), (181/672)⟩, ⟨(5/32), (11/64)⟩, strip226From16.certified 4 (by decide +kernel)⟩

def strip226Cell21 : CountRectangle :=
  ⟨21, 4, ⟨(113/420), (3617/13440)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 5 (by decide +kernel)⟩

def strip226Cell22 : CountRectangle :=
  ⟨22, 4, ⟨(3617/13440), (603/2240)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 6 (by decide +kernel)⟩

def strip226Cell23 : CountRectangle :=
  ⟨23, 4, ⟨(603/2240), (517/1920)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 7 (by decide +kernel)⟩

def strip226Cell24 : CountRectangle :=
  ⟨24, 4, ⟨(517/1920), (181/672)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 8 (by decide +kernel)⟩

def strip226Cell25 : CountRectangle :=
  ⟨25, 4, ⟨(181/672), (151/560)⟩, ⟨(5/32), (11/64)⟩, strip226From16.certified 9 (by decide +kernel)⟩

def strip226Cell26 : CountRectangle :=
  ⟨26, 4, ⟨(181/672), (1207/4480)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 10 (by decide +kernel)⟩

def strip226Cell27 : CountRectangle :=
  ⟨27, 4, ⟨(1207/4480), (1811/6720)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 11 (by decide +kernel)⟩

def strip226Cell28 : CountRectangle :=
  ⟨28, 4, ⟨(1811/6720), (3623/13440)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 12 (by decide +kernel)⟩

def strip226Cell29 : CountRectangle :=
  ⟨29, 4, ⟨(3623/13440), (151/560)⟩, ⟨(11/64), (3/16)⟩, strip226From16.certified 13 (by decide +kernel)⟩

def strip226Cell30 : CountRectangle :=
  ⟨30, 4, ⟨(151/560), (227/840)⟩, ⟨(1/8), (5/32)⟩, strip226From16.certified 14 (by decide +kernel)⟩

def strip226Cell31 : CountRectangle :=
  ⟨31, 4, ⟨(151/560), (907/3360)⟩, ⟨(5/32), (11/64)⟩, strip226From16.certified 15 (by decide +kernel)⟩

def strip226Cell32 : CountRectangle :=
  ⟨32, 4, ⟨(151/560), (725/2688)⟩, ⟨(11/64), (3/16)⟩, strip226From32.certified 0 (by decide +kernel)⟩

def strip226Cell33 : CountRectangle :=
  ⟨33, 4, ⟨(725/2688), (259/960)⟩, ⟨(11/64), (3/16)⟩, strip226From32.certified 1 (by decide +kernel)⟩

def strip226Cell34 : CountRectangle :=
  ⟨34, 4, ⟨(259/960), (1209/4480)⟩, ⟨(11/64), (3/16)⟩, strip226From32.certified 2 (by decide +kernel)⟩

def strip226Cell35 : CountRectangle :=
  ⟨35, 4, ⟨(1209/4480), (907/3360)⟩, ⟨(11/64), (3/16)⟩, strip226From32.certified 3 (by decide +kernel)⟩

def strip226Cell36 : CountRectangle :=
  ⟨36, 4, ⟨(907/3360), (227/840)⟩, ⟨(5/32), (11/64)⟩, strip226From32.certified 4 (by decide +kernel)⟩

def strip226Cell37 : CountRectangle :=
  ⟨37, 4, ⟨(907/3360), (3629/13440)⟩, ⟨(11/64), (3/16)⟩, strip226From32.certified 5 (by decide +kernel)⟩

def strip226Cell38 : CountRectangle :=
  ⟨38, 4, ⟨(3629/13440), (121/448)⟩, ⟨(11/64), (3/16)⟩, strip226From32.certified 6 (by decide +kernel)⟩

def strip226Cell39 : CountRectangle :=
  ⟨39, 4, ⟨(121/448), (3631/13440)⟩, ⟨(11/64), (3/16)⟩, strip226From32.certified 7 (by decide +kernel)⟩

def strip226Cell40 : CountRectangle :=
  ⟨40, 4, ⟨(3631/13440), (227/840)⟩, ⟨(11/64), (3/16)⟩, strip226From32.certified 8 (by decide +kernel)⟩

def strip226Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(113/420), (603/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip226From32.certified 9 (by decide +kernel)⟩

def strip226Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(603/2240), (181/672)⟩, ⟨(-13/16), (-51/64)⟩, strip226From32.certified 10 (by decide +kernel)⟩

def strip226Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(113/420), (181/672)⟩, ⟨(-51/64), (-25/32)⟩, strip226From32.certified 11 (by decide +kernel)⟩

def strip226Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(181/672), (1811/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip226From32.certified 12 (by decide +kernel)⟩

def strip226Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(1811/6720), (151/560)⟩, ⟨(-13/16), (-51/64)⟩, strip226From32.certified 13 (by decide +kernel)⟩

def strip226Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(181/672), (151/560)⟩, ⟨(-51/64), (-25/32)⟩, strip226From32.certified 14 (by decide +kernel)⟩

def strip226Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(113/420), (151/560)⟩, ⟨(-25/32), (-3/4)⟩, strip226From32.certified 15 (by decide +kernel)⟩

def strip226Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(151/560), (259/960)⟩, ⟨(-13/16), (-51/64)⟩, strip226From48.certified 0 (by decide +kernel)⟩

def strip226Cell49 : CountRectangle :=
  ⟨49, 5, ⟨(259/960), (907/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip226From48.certified 1 (by decide +kernel)⟩

def strip226Cell50 : CountRectangle :=
  ⟨50, 5, ⟨(151/560), (907/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip226From48.certified 2 (by decide +kernel)⟩

def strip226Cell51 : CountRectangle :=
  ⟨51, 5, ⟨(907/3360), (121/448)⟩, ⟨(-13/16), (-51/64)⟩, strip226From48.certified 3 (by decide +kernel)⟩

def strip226Cell52 : CountRectangle :=
  ⟨52, 5, ⟨(121/448), (227/840)⟩, ⟨(-13/16), (-51/64)⟩, strip226From48.certified 4 (by decide +kernel)⟩

def strip226Cell53 : CountRectangle :=
  ⟨53, 5, ⟨(907/3360), (227/840)⟩, ⟨(-51/64), (-25/32)⟩, strip226From48.certified 5 (by decide +kernel)⟩

def strip226Cell54 : CountRectangle :=
  ⟨54, 5, ⟨(151/560), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From48.certified 6 (by decide +kernel)⟩

def strip226Cell55 : CountRectangle :=
  ⟨55, 5, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-1/2)⟩, strip226From48.certified 7 (by decide +kernel)⟩

def strip226Cell56 : CountRectangle :=
  ⟨56, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/4), 0⟩, strip226From48.certified 8 (by decide +kernel)⟩

def strip226Cell57 : CountRectangle :=
  ⟨57, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/8)⟩, strip226From48.certified 9 (by decide +kernel)⟩

def strip226Cell58 : CountRectangle :=
  ⟨58, 4, ⟨(113/420), (151/560)⟩, ⟨(1/8), (5/32)⟩, strip226From48.certified 10 (by decide +kernel)⟩

def strip226Cell59 : CountRectangle :=
  ⟨59, 4, ⟨(113/420), (181/672)⟩, ⟨(5/32), (11/64)⟩, strip226From48.certified 11 (by decide +kernel)⟩

def strip226Cell60 : CountRectangle :=
  ⟨60, 4, ⟨(113/420), (603/2240)⟩, ⟨(11/64), (3/16)⟩, strip226From48.certified 12 (by decide +kernel)⟩

def strip226Cell61 : CountRectangle :=
  ⟨61, 4, ⟨(603/2240), (181/672)⟩, ⟨(11/64), (3/16)⟩, strip226From48.certified 13 (by decide +kernel)⟩

def strip226Cell62 : CountRectangle :=
  ⟨62, 4, ⟨(181/672), (151/560)⟩, ⟨(5/32), (11/64)⟩, strip226From48.certified 14 (by decide +kernel)⟩

def strip226Cell63 : CountRectangle :=
  ⟨63, 4, ⟨(181/672), (1811/6720)⟩, ⟨(11/64), (3/16)⟩, strip226From48.certified 15 (by decide +kernel)⟩

def strip226Cell64 : CountRectangle :=
  ⟨64, 4, ⟨(1811/6720), (151/560)⟩, ⟨(11/64), (3/16)⟩, strip226From64.certified 0 (by decide +kernel)⟩

def strip226Cell65 : CountRectangle :=
  ⟨65, 4, ⟨(151/560), (227/840)⟩, ⟨(1/8), (5/32)⟩, strip226From64.certified 1 (by decide +kernel)⟩

def strip226Cell66 : CountRectangle :=
  ⟨66, 4, ⟨(151/560), (907/3360)⟩, ⟨(5/32), (11/64)⟩, strip226From64.certified 2 (by decide +kernel)⟩

def strip226Cell67 : CountRectangle :=
  ⟨67, 4, ⟨(151/560), (259/960)⟩, ⟨(11/64), (3/16)⟩, strip226From64.certified 3 (by decide +kernel)⟩

def strip226Cell68 : CountRectangle :=
  ⟨68, 4, ⟨(259/960), (907/3360)⟩, ⟨(11/64), (3/16)⟩, strip226From64.certified 4 (by decide +kernel)⟩

def strip226Cell69 : CountRectangle :=
  ⟨69, 4, ⟨(907/3360), (227/840)⟩, ⟨(5/32), (11/64)⟩, strip226From64.certified 5 (by decide +kernel)⟩

def strip226Cell70 : CountRectangle :=
  ⟨70, 4, ⟨(907/3360), (121/448)⟩, ⟨(11/64), (3/16)⟩, strip226From64.certified 6 (by decide +kernel)⟩

def strip226Cell71 : CountRectangle :=
  ⟨71, 4, ⟨(121/448), (227/840)⟩, ⟨(11/64), (3/16)⟩, strip226From64.certified 7 (by decide +kernel)⟩

def strip226Cell72 : CountRectangle :=
  ⟨72, 5, ⟨(113/420), (603/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip226From64.certified 8 (by decide +kernel)⟩

def strip226Cell73 : CountRectangle :=
  ⟨73, 5, ⟨(603/2240), (181/672)⟩, ⟨(-13/16), (-51/64)⟩, strip226From64.certified 9 (by decide +kernel)⟩

def strip226Cell74 : CountRectangle :=
  ⟨74, 5, ⟨(113/420), (181/672)⟩, ⟨(-51/64), (-25/32)⟩, strip226From64.certified 10 (by decide +kernel)⟩

def strip226Cell75 : CountRectangle :=
  ⟨75, 5, ⟨(181/672), (1811/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip226From64.certified 11 (by decide +kernel)⟩

def strip226Cell76 : CountRectangle :=
  ⟨76, 5, ⟨(1811/6720), (151/560)⟩, ⟨(-13/16), (-51/64)⟩, strip226From64.certified 12 (by decide +kernel)⟩

def strip226Cell77 : CountRectangle :=
  ⟨77, 5, ⟨(181/672), (151/560)⟩, ⟨(-51/64), (-25/32)⟩, strip226From64.certified 13 (by decide +kernel)⟩

def strip226Cell78 : CountRectangle :=
  ⟨78, 5, ⟨(113/420), (151/560)⟩, ⟨(-25/32), (-3/4)⟩, strip226From64.certified 14 (by decide +kernel)⟩

def strip226Cell79 : CountRectangle :=
  ⟨79, 5, ⟨(151/560), (259/960)⟩, ⟨(-13/16), (-51/64)⟩, strip226From64.certified 15 (by decide +kernel)⟩

def strip226Cell80 : CountRectangle :=
  ⟨80, 5, ⟨(259/960), (907/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip226From80.certified 0 (by decide +kernel)⟩

def strip226Cell81 : CountRectangle :=
  ⟨81, 5, ⟨(151/560), (907/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip226From80.certified 1 (by decide +kernel)⟩

def strip226Cell82 : CountRectangle :=
  ⟨82, 5, ⟨(907/3360), (121/448)⟩, ⟨(-13/16), (-51/64)⟩, strip226From80.certified 2 (by decide +kernel)⟩

def strip226Cell83 : CountRectangle :=
  ⟨83, 5, ⟨(121/448), (227/840)⟩, ⟨(-13/16), (-51/64)⟩, strip226From80.certified 3 (by decide +kernel)⟩

def strip226Cell84 : CountRectangle :=
  ⟨84, 5, ⟨(907/3360), (227/840)⟩, ⟨(-51/64), (-25/32)⟩, strip226From80.certified 4 (by decide +kernel)⟩

def strip226Cell85 : CountRectangle :=
  ⟨85, 5, ⟨(151/560), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From80.certified 5 (by decide +kernel)⟩

def strip226Cell86 : CountRectangle :=
  ⟨86, 5, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-1/2)⟩, strip226From80.certified 6 (by decide +kernel)⟩

def strip226Cell87 : CountRectangle :=
  ⟨87, 4, ⟨(113/420), (227/840)⟩, ⟨(-1/4), 0⟩, strip226From80.certified 7 (by decide +kernel)⟩

def strip226Cell88 : CountRectangle :=
  ⟨88, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/8)⟩, strip226From80.certified 8 (by decide +kernel)⟩

def strip226Cell89 : CountRectangle :=
  ⟨89, 4, ⟨(113/420), (227/840)⟩, ⟨0, (1/8)⟩, strip226From80.certified 9 (by decide +kernel)⟩

def strip226Cell90 : CountRectangle :=
  ⟨90, 4, ⟨(113/420), (151/560)⟩, ⟨(1/8), (5/32)⟩, strip226From80.certified 10 (by decide +kernel)⟩

def strip226Cell91 : CountRectangle :=
  ⟨91, 4, ⟨(113/420), (181/672)⟩, ⟨(5/32), (3/16)⟩, strip226From80.certified 11 (by decide +kernel)⟩

def strip226Cell92 : CountRectangle :=
  ⟨92, 4, ⟨(181/672), (151/560)⟩, ⟨(5/32), (3/16)⟩, strip226From80.certified 12 (by decide +kernel)⟩

def strip226Cell93 : CountRectangle :=
  ⟨93, 4, ⟨(151/560), (227/840)⟩, ⟨(1/8), (5/32)⟩, strip226From80.certified 13 (by decide +kernel)⟩

def strip226Cell94 : CountRectangle :=
  ⟨94, 4, ⟨(151/560), (907/3360)⟩, ⟨(5/32), (3/16)⟩, strip226From80.certified 14 (by decide +kernel)⟩

def strip226Cell95 : CountRectangle :=
  ⟨95, 4, ⟨(907/3360), (227/840)⟩, ⟨(5/32), (3/16)⟩, strip226From80.certified 15 (by decide +kernel)⟩

def strip226Cell96 : CountRectangle :=
  ⟨96, 4, ⟨(113/420), (3617/13440)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 0 (by decide +kernel)⟩

def strip226Cell97 : CountRectangle :=
  ⟨97, 4, ⟨(3617/13440), (603/2240)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 1 (by decide +kernel)⟩

def strip226Cell98 : CountRectangle :=
  ⟨98, 4, ⟨(603/2240), (517/1920)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 2 (by decide +kernel)⟩

def strip226Cell99 : CountRectangle :=
  ⟨99, 4, ⟨(517/1920), (181/672)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 3 (by decide +kernel)⟩

def strip226Cell100 : CountRectangle :=
  ⟨100, 5, ⟨(2153762737476379/8000000000000000), (181/672)⟩, ⟨(-51/64), (-25/32)⟩, strip226From96.certified 4 (by decide +kernel)⟩

def strip226Cell101 : CountRectangle :=
  ⟨101, 4, ⟨(181/672), (1207/4480)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 5 (by decide +kernel)⟩

def strip226Cell102 : CountRectangle :=
  ⟨102, 4, ⟨(1207/4480), (1811/6720)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 6 (by decide +kernel)⟩

def strip226Cell103 : CountRectangle :=
  ⟨103, 4, ⟨(1811/6720), (3623/13440)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 7 (by decide +kernel)⟩

def strip226Cell104 : CountRectangle :=
  ⟨104, 4, ⟨(3623/13440), (151/560)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 8 (by decide +kernel)⟩

def strip226Cell105 : CountRectangle :=
  ⟨105, 5, ⟨(181/672), (151/560)⟩, ⟨(-51/64), (-25/32)⟩, strip226From96.certified 9 (by decide +kernel)⟩

def strip226Cell106 : CountRectangle :=
  ⟨106, 4, ⟨(151/560), (725/2688)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 10 (by decide +kernel)⟩

def strip226Cell107 : CountRectangle :=
  ⟨107, 4, ⟨(725/2688), (259/960)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 11 (by decide +kernel)⟩

def strip226Cell108 : CountRectangle :=
  ⟨108, 4, ⟨(259/960), (1209/4480)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 12 (by decide +kernel)⟩

def strip226Cell109 : CountRectangle :=
  ⟨109, 4, ⟨(1209/4480), (907/3360)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 13 (by decide +kernel)⟩

def strip226Cell110 : CountRectangle :=
  ⟨110, 5, ⟨(151/560), (907/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip226From96.certified 14 (by decide +kernel)⟩

def strip226Cell111 : CountRectangle :=
  ⟨111, 4, ⟨(907/3360), (3629/13440)⟩, ⟨(3/16), (13/64)⟩, strip226From96.certified 15 (by decide +kernel)⟩

def strip226Cell112 : CountRectangle :=
  ⟨112, 4, ⟨(3629/13440), (121/448)⟩, ⟨(3/16), (13/64)⟩, strip226From112.certified 0 (by decide +kernel)⟩

def strip226Cell113 : CountRectangle :=
  ⟨113, 4, ⟨(121/448), (3631/13440)⟩, ⟨(3/16), (13/64)⟩, strip226From112.certified 1 (by decide +kernel)⟩

def strip226Cell114 : CountRectangle :=
  ⟨114, 4, ⟨(3631/13440), (227/840)⟩, ⟨(3/16), (13/64)⟩, strip226From112.certified 2 (by decide +kernel)⟩

def strip226Cell115 : CountRectangle :=
  ⟨115, 5, ⟨(907/3360), (227/840)⟩, ⟨(-51/64), (-25/32)⟩, strip226From112.certified 3 (by decide +kernel)⟩

def strip226Cell116 : CountRectangle :=
  ⟨116, 5, ⟨(2161575237476379/8000000000000000), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From112.certified 4 (by decide +kernel)⟩

def strip226Cell117 : CountRectangle :=
  ⟨117, 4, ⟨(113/420), (181/672)⟩, ⟨(3/16), (7/32)⟩, strip226From112.certified 5 (by decide +kernel)⟩

def strip226Cell118 : CountRectangle :=
  ⟨118, 4, ⟨(181/672), (151/560)⟩, ⟨(3/16), (7/32)⟩, strip226From112.certified 6 (by decide +kernel)⟩

def strip226Cell119 : CountRectangle :=
  ⟨119, 5, ⟨(113/420), (151/560)⟩, ⟨(-25/32), (-3/4)⟩, strip226From112.certified 7 (by decide +kernel)⟩

def strip226Cell120 : CountRectangle :=
  ⟨120, 4, ⟨(151/560), (907/3360)⟩, ⟨(3/16), (7/32)⟩, strip226From112.certified 8 (by decide +kernel)⟩

def strip226Cell121 : CountRectangle :=
  ⟨121, 4, ⟨(907/3360), (227/840)⟩, ⟨(3/16), (7/32)⟩, strip226From112.certified 9 (by decide +kernel)⟩

def strip226Cell122 : CountRectangle :=
  ⟨122, 5, ⟨(151/560), (227/840)⟩, ⟨(-25/32), (-3/4)⟩, strip226From112.certified 10 (by decide +kernel)⟩

def strip226Cell123 : CountRectangle :=
  ⟨123, 5, ⟨(113/420), (227/840)⟩, ⟨(-3/4), (-1/2)⟩, strip226From112.certified 11 (by decide +kernel)⟩

def strip226Cell124 : CountRectangle :=
  ⟨124, 5, ⟨(113/420), (227/840)⟩, ⟨(-5/8), (-1/2)⟩, strip226From112.certified 12 (by decide +kernel)⟩

def strip226Cell125 : CountRectangle :=
  ⟨125, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/2), (-1/4)⟩, strip226From112.certified 13 (by decide +kernel)⟩

def strip226Cell126 : CountRectangle :=
  ⟨126, 5, ⟨(113/420), (227/840)⟩, ⟨(-1/4), 0⟩, strip226From112.certified 14 (by decide +kernel)⟩

def strip226Cell127 : CountRectangle :=
  ⟨127, 5, ⟨(862700402526457/3200000000000000), (227/840)⟩, ⟨0, (1/2)⟩, strip226From112.certified 15 (by decide +kernel)⟩

def strip226Box0 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-34473/20000), (-40411/50000)⟩, (25443/100000), (42851/50000), (14607/25000), (5383/6250), (25443/100000), (15463/100000), (8609153413842019305196970202157497142882136299589/6497473477767759231688412216406070007821875000000), ⟨(4434647649/10000000000), (4616398403/10000000000)⟩, ⟨(-159141102146619/200000000000000), (-179208546143739/500000000000000)⟩⟩,
   [⟨⟨(113/420), (181/672)⟩, [strip226Cell0, strip226Cell1, strip226Cell3, strip226Cell4, strip226Cell7, strip226Cell13, strip226Cell15, strip226Cell16]⟩,
    ⟨⟨(181/672), (151/560)⟩, [strip226Cell0, strip226Cell1, strip226Cell5, strip226Cell6, strip226Cell7, strip226Cell13, strip226Cell15, strip226Cell16]⟩,
    ⟨⟨(151/560), (907/3360)⟩, [strip226Cell0, strip226Cell2, strip226Cell8, strip226Cell9, strip226Cell12, strip226Cell14, strip226Cell15, strip226Cell16]⟩,
    ⟨⟨(907/3360), (227/840)⟩, [strip226Cell0, strip226Cell2, strip226Cell10, strip226Cell11, strip226Cell12, strip226Cell14, strip226Cell15, strip226Cell16]⟩]⟩

theorem strip226Box0_checked : strip226Box0.check 16 = true := by decide +kernel

def strip226Box1 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-80823/100000), (33739/100000)⟩, (10893/50000), (87801/100000), (53847/100000), (15943/20000), (10893/50000), (13671/100000), (475536933147472747684488819914583075316445645384159161345550629/355454629142452964845645457102426271882421092245748525000000000), ⟨(4434647649/10000000000), (4591576169/10000000000)⟩, ⟨(-371104960707087/1000000000000000), (154915188365891/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (3617/13440)⟩, [strip226Cell17, strip226Cell18, strip226Cell19, strip226Cell20, strip226Cell21, strip226Cell41, strip226Cell43, strip226Cell47, strip226Cell55]⟩,
    ⟨⟨(3617/13440), (603/2240)⟩, [strip226Cell17, strip226Cell18, strip226Cell19, strip226Cell20, strip226Cell22, strip226Cell41, strip226Cell43, strip226Cell47, strip226Cell55]⟩,
    ⟨⟨(603/2240), (517/1920)⟩, [strip226Cell17, strip226Cell18, strip226Cell19, strip226Cell20, strip226Cell23, strip226Cell42, strip226Cell43, strip226Cell47, strip226Cell55]⟩,
    ⟨⟨(517/1920), (181/672)⟩, [strip226Cell17, strip226Cell18, strip226Cell19, strip226Cell20, strip226Cell24, strip226Cell42, strip226Cell43, strip226Cell47, strip226Cell55]⟩,
    ⟨⟨(181/672), (1207/4480)⟩, [strip226Cell17, strip226Cell18, strip226Cell19, strip226Cell25, strip226Cell26, strip226Cell44, strip226Cell46, strip226Cell47, strip226Cell55]⟩,
    ⟨⟨(1207/4480), (1811/6720)⟩, [strip226Cell17, strip226Cell18, strip226Cell19, strip226Cell25, strip226Cell27, strip226Cell44, strip226Cell46, strip226Cell47, strip226Cell55]⟩,
    ⟨⟨(1811/6720), (3623/13440)⟩, [strip226Cell17, strip226Cell18, strip226Cell19, strip226Cell25, strip226Cell28, strip226Cell45, strip226Cell46, strip226Cell47, strip226Cell55]⟩,
    ⟨⟨(3623/13440), (151/560)⟩, [strip226Cell17, strip226Cell18, strip226Cell19, strip226Cell25, strip226Cell29, strip226Cell45, strip226Cell46, strip226Cell47, strip226Cell55]⟩,
    ⟨⟨(151/560), (725/2688)⟩, [strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell31, strip226Cell32, strip226Cell48, strip226Cell50, strip226Cell54, strip226Cell55]⟩,
    ⟨⟨(725/2688), (259/960)⟩, [strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell31, strip226Cell33, strip226Cell48, strip226Cell50, strip226Cell54, strip226Cell55]⟩,
    ⟨⟨(259/960), (1209/4480)⟩, [strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell31, strip226Cell34, strip226Cell49, strip226Cell50, strip226Cell54, strip226Cell55]⟩,
    ⟨⟨(1209/4480), (907/3360)⟩, [strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell31, strip226Cell35, strip226Cell49, strip226Cell50, strip226Cell54, strip226Cell55]⟩,
    ⟨⟨(907/3360), (3629/13440)⟩, [strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell36, strip226Cell37, strip226Cell51, strip226Cell53, strip226Cell54, strip226Cell55]⟩,
    ⟨⟨(3629/13440), (121/448)⟩, [strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell36, strip226Cell38, strip226Cell51, strip226Cell53, strip226Cell54, strip226Cell55]⟩,
    ⟨⟨(121/448), (3631/13440)⟩, [strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell36, strip226Cell39, strip226Cell52, strip226Cell53, strip226Cell54, strip226Cell55]⟩,
    ⟨⟨(3631/13440), (227/840)⟩, [strip226Cell17, strip226Cell18, strip226Cell30, strip226Cell36, strip226Cell40, strip226Cell52, strip226Cell53, strip226Cell54, strip226Cell55]⟩]⟩

theorem strip226Box1_checked : strip226Box1.check 16 = true := by decide +kernel

def strip226Box2 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-80823/100000), (33739/100000)⟩, (87/400), (5491/6250), (5359/10000), (78669/100000), (87/400), (1683/12500), (5011808713478902524528800440238075646689220260783732038912637/3749562672426593141392234958013500216282706365463075000000000), ⟨(4434647649/10000000000), (4591331149/10000000000)⟩, ⟨(-371085157455627/1000000000000000), (154906921636111/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (603/2240)⟩, [strip226Cell56, strip226Cell57, strip226Cell58, strip226Cell59, strip226Cell60, strip226Cell72, strip226Cell74, strip226Cell78, strip226Cell86]⟩,
    ⟨⟨(603/2240), (181/672)⟩, [strip226Cell56, strip226Cell57, strip226Cell58, strip226Cell59, strip226Cell61, strip226Cell73, strip226Cell74, strip226Cell78, strip226Cell86]⟩,
    ⟨⟨(181/672), (1811/6720)⟩, [strip226Cell56, strip226Cell57, strip226Cell58, strip226Cell62, strip226Cell63, strip226Cell75, strip226Cell77, strip226Cell78, strip226Cell86]⟩,
    ⟨⟨(1811/6720), (151/560)⟩, [strip226Cell56, strip226Cell57, strip226Cell58, strip226Cell62, strip226Cell64, strip226Cell76, strip226Cell77, strip226Cell78, strip226Cell86]⟩,
    ⟨⟨(151/560), (259/960)⟩, [strip226Cell56, strip226Cell57, strip226Cell65, strip226Cell66, strip226Cell67, strip226Cell79, strip226Cell81, strip226Cell85, strip226Cell86]⟩,
    ⟨⟨(259/960), (907/3360)⟩, [strip226Cell56, strip226Cell57, strip226Cell65, strip226Cell66, strip226Cell68, strip226Cell80, strip226Cell81, strip226Cell85, strip226Cell86]⟩,
    ⟨⟨(907/3360), (121/448)⟩, [strip226Cell56, strip226Cell57, strip226Cell65, strip226Cell69, strip226Cell70, strip226Cell82, strip226Cell84, strip226Cell85, strip226Cell86]⟩,
    ⟨⟨(121/448), (227/840)⟩, [strip226Cell56, strip226Cell57, strip226Cell65, strip226Cell69, strip226Cell71, strip226Cell83, strip226Cell84, strip226Cell85, strip226Cell86]⟩]⟩

theorem strip226Box2_checked : strip226Box2.check 16 = true := by decide +kernel

def strip226Box3 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-80823/100000), (-26091/50000)⟩, (22007/100000), (88199/100000), (47321/100000), (1581/2000), (22007/100000), (13101/100000), (12961/9600), ⟨(4434647649/10000000000), (1148270009/2500000000)⟩, ⟨(-92806626937407/250000000000000), (-115704391810059/500000000000000)⟩⟩,
   [⟨⟨(113/420), (227/840)⟩, [strip226Cell87, strip226Cell88]⟩]⟩

theorem strip226Box3_checked : strip226Box3.check 16 = true := by decide +kernel

def strip226Box4 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-52183/100000), (-11771/50000)⟩, (22369/100000), (17601/20000), (9453/20000), (39297/50000), (22369/100000), (6651/50000), (12961/9600), ⟨(4434647649/10000000000), (57444279/125000000)⟩, ⟨(-2997614811057/12500000000000), (-52200237476379/500000000000000)⟩⟩,
   [⟨⟨(113/420), (3617/13440)⟩, [strip226Cell89, strip226Cell90, strip226Cell91, strip226Cell96]⟩,
    ⟨⟨(3617/13440), (603/2240)⟩, [strip226Cell89, strip226Cell90, strip226Cell91, strip226Cell97]⟩,
    ⟨⟨(603/2240), (2153762737476379/8000000000000000)⟩, [strip226Cell89, strip226Cell90, strip226Cell91, strip226Cell98]⟩,
    ⟨⟨(2153762737476379/8000000000000000), (517/1920)⟩, [strip226Cell89, strip226Cell90, strip226Cell91, strip226Cell98, strip226Cell100]⟩,
    ⟨⟨(517/1920), (181/672)⟩, [strip226Cell89, strip226Cell90, strip226Cell91, strip226Cell99, strip226Cell100]⟩,
    ⟨⟨(181/672), (1207/4480)⟩, [strip226Cell89, strip226Cell90, strip226Cell92, strip226Cell101, strip226Cell105]⟩,
    ⟨⟨(1207/4480), (1811/6720)⟩, [strip226Cell89, strip226Cell90, strip226Cell92, strip226Cell102, strip226Cell105]⟩,
    ⟨⟨(1811/6720), (3623/13440)⟩, [strip226Cell89, strip226Cell90, strip226Cell92, strip226Cell103, strip226Cell105]⟩,
    ⟨⟨(3623/13440), (151/560)⟩, [strip226Cell89, strip226Cell90, strip226Cell92, strip226Cell104, strip226Cell105]⟩,
    ⟨⟨(151/560), (725/2688)⟩, [strip226Cell89, strip226Cell93, strip226Cell94, strip226Cell106, strip226Cell110]⟩,
    ⟨⟨(725/2688), (259/960)⟩, [strip226Cell89, strip226Cell93, strip226Cell94, strip226Cell107, strip226Cell110]⟩,
    ⟨⟨(259/960), (1209/4480)⟩, [strip226Cell89, strip226Cell93, strip226Cell94, strip226Cell108, strip226Cell110]⟩,
    ⟨⟨(1209/4480), (907/3360)⟩, [strip226Cell89, strip226Cell93, strip226Cell94, strip226Cell109, strip226Cell110]⟩,
    ⟨⟨(907/3360), (3629/13440)⟩, [strip226Cell89, strip226Cell93, strip226Cell95, strip226Cell111, strip226Cell115]⟩,
    ⟨⟨(3629/13440), (121/448)⟩, [strip226Cell89, strip226Cell93, strip226Cell95, strip226Cell112, strip226Cell115]⟩,
    ⟨⟨(121/448), (3631/13440)⟩, [strip226Cell89, strip226Cell93, strip226Cell95, strip226Cell113, strip226Cell115]⟩,
    ⟨⟨(3631/13440), (2161575237476379/8000000000000000)⟩, [strip226Cell89, strip226Cell93, strip226Cell95, strip226Cell114, strip226Cell115]⟩,
    ⟨⟨(2161575237476379/8000000000000000), (227/840)⟩, [strip226Cell89, strip226Cell93, strip226Cell95, strip226Cell114, strip226Cell115, strip226Cell116]⟩]⟩

theorem strip226Box4_checked : strip226Box4.check 16 = true := by decide +kernel

def strip226Box5 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(-23543/100000), (33739/100000)⟩, (4271/20000), (2766/3125), (46289/100000), (38551/50000), (4271/20000), (3171/25000), (12961/9600), ⟨(4434647649/10000000000), (4588641871/10000000000)⟩, ⟨(-108030395568953/1000000000000000), (154816188085669/1000000000000000)⟩⟩,
   [⟨⟨(113/420), (181/672)⟩, [strip226Cell117, strip226Cell119, strip226Cell123]⟩,
    ⟨⟨(181/672), (151/560)⟩, [strip226Cell118, strip226Cell119, strip226Cell123]⟩,
    ⟨⟨(151/560), (907/3360)⟩, [strip226Cell120, strip226Cell122, strip226Cell123]⟩,
    ⟨⟨(907/3360), (227/840)⟩, [strip226Cell121, strip226Cell122, strip226Cell123]⟩]⟩

theorem strip226Box5_checked : strip226Box5.check 16 = true := by decide +kernel

def strip226Box6 : CountCover :=
  ⟨⟨⟨(113/420), (227/840)⟩, ⟨(16869/50000), (148299/100000)⟩, (27329/100000), (84457/100000), (29851/50000), (86891/100000), (27329/100000), (4191/25000), (85322353674293959370398811674831787580806435720723/64534466291442187235708820094556604706518750000000), ⟨(4434647649/10000000000), (925829557/2000000000)⟩, ⟨(74808071190981/500000000000000), (137299597473543/200000000000000)⟩⟩,
   [⟨⟨(113/420), (862700402526457/3200000000000000)⟩, [strip226Cell124, strip226Cell125, strip226Cell126]⟩,
    ⟨⟨(862700402526457/3200000000000000), (227/840)⟩, [strip226Cell124, strip226Cell125, strip226Cell126, strip226Cell127]⟩]⟩

theorem strip226Box6_checked : strip226Box6.check 16 = true := by decide +kernel

def strip226Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip226Box0, strip226Box0_checked⟩,
   ⟨strip226Box1, strip226Box1_checked⟩,
   ⟨strip226Box2, strip226Box2_checked⟩,
   ⟨strip226Box3, strip226Box3_checked⟩,
   ⟨strip226Box4, strip226Box4_checked⟩,
   ⟨strip226Box5, strip226Box5_checked⟩,
   ⟨strip226Box6, strip226Box6_checked⟩]

end Sharp.Step16.CountPlacement
