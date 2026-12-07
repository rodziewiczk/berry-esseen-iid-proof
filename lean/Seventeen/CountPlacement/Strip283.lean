module

public import Seventeen.Cover.Strip283

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip283Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(283/840), (71/210)⟩, ⟨(-1/2), 0⟩, strip283From0.certified 0 (by decide +kernel)⟩

def strip283Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(283/840), (27/80)⟩, ⟨0, (1/16)⟩, strip283From0.certified 1 (by decide +kernel)⟩

def strip283Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(27/80), (71/210)⟩, ⟨0, (1/16)⟩, strip283From0.certified 2 (by decide +kernel)⟩

def strip283Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(283/840), (27/80)⟩, ⟨(1/16), (3/32)⟩, strip283From0.certified 3 (by decide +kernel)⟩

def strip283Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(283/840), (1133/3360)⟩, ⟨(3/32), (1/8)⟩, strip283From0.certified 4 (by decide +kernel)⟩

def strip283Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(1133/3360), (27/80)⟩, ⟨(3/32), (1/8)⟩, strip283From0.certified 5 (by decide +kernel)⟩

def strip283Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(27/80), (71/210)⟩, ⟨(1/16), (3/32)⟩, strip283From0.certified 6 (by decide +kernel)⟩

def strip283Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(27/80), (227/672)⟩, ⟨(3/32), (1/8)⟩, strip283From0.certified 7 (by decide +kernel)⟩

def strip283Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(227/672), (71/210)⟩, ⟨(3/32), (1/8)⟩, strip283From0.certified 8 (by decide +kernel)⟩

def strip283Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(283/840), (151/448)⟩, ⟨(1/8), (9/64)⟩, strip283From0.certified 9 (by decide +kernel)⟩

def strip283Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(151/448), (1133/3360)⟩, ⟨(1/8), (9/64)⟩, strip283From0.certified 10 (by decide +kernel)⟩

def strip283Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(283/840), (151/448)⟩, ⟨(9/64), (5/32)⟩, strip283From0.certified 11 (by decide +kernel)⟩

def strip283Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(151/448), (1133/3360)⟩, ⟨(9/64), (5/32)⟩, strip283From0.certified 12 (by decide +kernel)⟩

def strip283Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(1133/3360), (2267/6720)⟩, ⟨(1/8), (9/64)⟩, strip283From0.certified 13 (by decide +kernel)⟩

def strip283Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(2267/6720), (27/80)⟩, ⟨(1/8), (9/64)⟩, strip283From0.certified 14 (by decide +kernel)⟩

def strip283Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(1133/3360), (2267/6720)⟩, ⟨(9/64), (5/32)⟩, strip283From0.certified 15 (by decide +kernel)⟩

def strip283Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(2267/6720), (27/80)⟩, ⟨(9/64), (5/32)⟩, strip283From16.certified 0 (by decide +kernel)⟩

def strip283Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(283/840), (647/1920)⟩, ⟨(5/32), (11/64)⟩, strip283From16.certified 1 (by decide +kernel)⟩

def strip283Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(647/1920), (151/448)⟩, ⟨(5/32), (11/64)⟩, strip283From16.certified 2 (by decide +kernel)⟩

def strip283Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(151/448), (4531/13440)⟩, ⟨(5/32), (11/64)⟩, strip283From16.certified 3 (by decide +kernel)⟩

def strip283Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(4531/13440), (1133/3360)⟩, ⟨(5/32), (11/64)⟩, strip283From16.certified 4 (by decide +kernel)⟩

def strip283Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(283/840), (647/1920)⟩, ⟨(11/64), (3/16)⟩, strip283From16.certified 5 (by decide +kernel)⟩

def strip283Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(647/1920), (151/448)⟩, ⟨(11/64), (3/16)⟩, strip283From16.certified 6 (by decide +kernel)⟩

def strip283Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(151/448), (4531/13440)⟩, ⟨(11/64), (3/16)⟩, strip283From16.certified 7 (by decide +kernel)⟩

def strip283Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(4531/13440), (1133/3360)⟩, ⟨(11/64), (3/16)⟩, strip283From16.certified 8 (by decide +kernel)⟩

def strip283Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(1133/3360), (2267/6720)⟩, ⟨(5/32), (11/64)⟩, strip283From16.certified 9 (by decide +kernel)⟩

def strip283Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(2267/6720), (27/80)⟩, ⟨(5/32), (11/64)⟩, strip283From16.certified 10 (by decide +kernel)⟩

def strip283Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(1133/3360), (1511/4480)⟩, ⟨(11/64), (3/16)⟩, strip283From16.certified 11 (by decide +kernel)⟩

def strip283Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(1511/4480), (2267/6720)⟩, ⟨(11/64), (3/16)⟩, strip283From16.certified 12 (by decide +kernel)⟩

def strip283Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(2267/6720), (907/2688)⟩, ⟨(11/64), (3/16)⟩, strip283From16.certified 13 (by decide +kernel)⟩

def strip283Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(907/2688), (27/80)⟩, ⟨(11/64), (3/16)⟩, strip283From16.certified 14 (by decide +kernel)⟩

def strip283Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(27/80), (227/672)⟩, ⟨(1/8), (9/64)⟩, strip283From16.certified 15 (by decide +kernel)⟩

def strip283Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(27/80), (2269/6720)⟩, ⟨(9/64), (5/32)⟩, strip283From32.certified 0 (by decide +kernel)⟩

def strip283Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(2269/6720), (227/672)⟩, ⟨(9/64), (5/32)⟩, strip283From32.certified 1 (by decide +kernel)⟩

def strip283Cell34 : CountRectangle :=
  ⟨34, 5, ⟨(227/672), (71/210)⟩, ⟨(1/8), (9/64)⟩, strip283From32.certified 2 (by decide +kernel)⟩

def strip283Cell35 : CountRectangle :=
  ⟨35, 5, ⟨(227/672), (757/2240)⟩, ⟨(9/64), (5/32)⟩, strip283From32.certified 3 (by decide +kernel)⟩

def strip283Cell36 : CountRectangle :=
  ⟨36, 5, ⟨(757/2240), (71/210)⟩, ⟨(9/64), (5/32)⟩, strip283From32.certified 4 (by decide +kernel)⟩

def strip283Cell37 : CountRectangle :=
  ⟨37, 5, ⟨(27/80), (2269/6720)⟩, ⟨(5/32), (11/64)⟩, strip283From32.certified 5 (by decide +kernel)⟩

def strip283Cell38 : CountRectangle :=
  ⟨38, 5, ⟨(2269/6720), (227/672)⟩, ⟨(5/32), (11/64)⟩, strip283From32.certified 6 (by decide +kernel)⟩

def strip283Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(27/80), (4537/13440)⟩, ⟨(11/64), (3/16)⟩, strip283From32.certified 7 (by decide +kernel)⟩

def strip283Cell40 : CountRectangle :=
  ⟨40, 5, ⟨(4537/13440), (2269/6720)⟩, ⟨(11/64), (3/16)⟩, strip283From32.certified 8 (by decide +kernel)⟩

def strip283Cell41 : CountRectangle :=
  ⟨41, 5, ⟨(2269/6720), (1513/4480)⟩, ⟨(11/64), (3/16)⟩, strip283From32.certified 9 (by decide +kernel)⟩

def strip283Cell42 : CountRectangle :=
  ⟨42, 5, ⟨(1513/4480), (227/672)⟩, ⟨(11/64), (3/16)⟩, strip283From32.certified 10 (by decide +kernel)⟩

def strip283Cell43 : CountRectangle :=
  ⟨43, 5, ⟨(227/672), (757/2240)⟩, ⟨(5/32), (11/64)⟩, strip283From32.certified 11 (by decide +kernel)⟩

def strip283Cell44 : CountRectangle :=
  ⟨44, 5, ⟨(757/2240), (71/210)⟩, ⟨(5/32), (11/64)⟩, strip283From32.certified 12 (by decide +kernel)⟩

def strip283Cell45 : CountRectangle :=
  ⟨45, 5, ⟨(227/672), (4541/13440)⟩, ⟨(11/64), (3/16)⟩, strip283From32.certified 13 (by decide +kernel)⟩

def strip283Cell46 : CountRectangle :=
  ⟨46, 5, ⟨(4541/13440), (757/2240)⟩, ⟨(11/64), (3/16)⟩, strip283From32.certified 14 (by decide +kernel)⟩

def strip283Cell47 : CountRectangle :=
  ⟨47, 5, ⟨(757/2240), (649/1920)⟩, ⟨(11/64), (3/16)⟩, strip283From32.certified 15 (by decide +kernel)⟩

def strip283Cell48 : CountRectangle :=
  ⟨48, 5, ⟨(649/1920), (71/210)⟩, ⟨(11/64), (3/16)⟩, strip283From48.certified 0 (by decide +kernel)⟩

def strip283Cell49 : CountRectangle :=
  ⟨49, 6, ⟨(283/840), (1133/3360)⟩, ⟨(-13/16), (-25/32)⟩, strip283From48.certified 1 (by decide +kernel)⟩

def strip283Cell50 : CountRectangle :=
  ⟨50, 6, ⟨(1133/3360), (27/80)⟩, ⟨(-13/16), (-25/32)⟩, strip283From48.certified 2 (by decide +kernel)⟩

def strip283Cell51 : CountRectangle :=
  ⟨51, 6, ⟨(283/840), (27/80)⟩, ⟨(-25/32), (-3/4)⟩, strip283From48.certified 3 (by decide +kernel)⟩

def strip283Cell52 : CountRectangle :=
  ⟨52, 6, ⟨(27/80), (227/672)⟩, ⟨(-13/16), (-25/32)⟩, strip283From48.certified 4 (by decide +kernel)⟩

def strip283Cell53 : CountRectangle :=
  ⟨53, 6, ⟨(227/672), (71/210)⟩, ⟨(-13/16), (-25/32)⟩, strip283From48.certified 5 (by decide +kernel)⟩

def strip283Cell54 : CountRectangle :=
  ⟨54, 6, ⟨(27/80), (71/210)⟩, ⟨(-25/32), (-3/4)⟩, strip283From48.certified 6 (by decide +kernel)⟩

def strip283Cell55 : CountRectangle :=
  ⟨55, 6, ⟨(283/840), (71/210)⟩, ⟨(-3/4), (-1/2)⟩, strip283From48.certified 7 (by decide +kernel)⟩

def strip283Cell56 : CountRectangle :=
  ⟨56, 6, ⟨(283/840), (71/210)⟩, ⟨(-1/2), (-1/4)⟩, strip283From48.certified 8 (by decide +kernel)⟩

def strip283Cell57 : CountRectangle :=
  ⟨57, 6, ⟨(283/840), (71/210)⟩, ⟨(-1/4), 0⟩, strip283From48.certified 9 (by decide +kernel)⟩

def strip283Cell58 : CountRectangle :=
  ⟨58, 6, ⟨(283/840), (71/210)⟩, ⟨0, (1/4)⟩, strip283From48.certified 10 (by decide +kernel)⟩

def strip283Cell59 : CountRectangle :=
  ⟨59, 6, ⟨(283/840), (71/210)⟩, ⟨(1/4), (1/2)⟩, strip283From48.certified 11 (by decide +kernel)⟩

def strip283Box0 : CountCover :=
  ⟨⟨⟨(283/840), (71/210)⟩, ⟨(-91067/50000), (8589/6250)⟩, (18087/100000), (8947/10000), (21867/50000), (2051/3125), (18087/100000), (283/2000), (87582700709/75000000000), ⟨(4726520319/10000000000), (1210439641/2500000000)⟩, ⟨(-110231106786947/125000000000000), (10396466076549/15625000000000)⟩⟩,
   [⟨⟨(283/840), (647/1920)⟩, [strip283Cell0, strip283Cell1, strip283Cell3, strip283Cell4, strip283Cell9, strip283Cell11, strip283Cell17, strip283Cell21, strip283Cell49, strip283Cell51, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(647/1920), (151/448)⟩, [strip283Cell0, strip283Cell1, strip283Cell3, strip283Cell4, strip283Cell9, strip283Cell11, strip283Cell18, strip283Cell22, strip283Cell49, strip283Cell51, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(151/448), (4531/13440)⟩, [strip283Cell0, strip283Cell1, strip283Cell3, strip283Cell4, strip283Cell10, strip283Cell12, strip283Cell19, strip283Cell23, strip283Cell49, strip283Cell51, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(4531/13440), (1133/3360)⟩, [strip283Cell0, strip283Cell1, strip283Cell3, strip283Cell4, strip283Cell10, strip283Cell12, strip283Cell20, strip283Cell24, strip283Cell49, strip283Cell51, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(1133/3360), (1511/4480)⟩, [strip283Cell0, strip283Cell1, strip283Cell3, strip283Cell5, strip283Cell13, strip283Cell15, strip283Cell25, strip283Cell27, strip283Cell50, strip283Cell51, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(1511/4480), (2267/6720)⟩, [strip283Cell0, strip283Cell1, strip283Cell3, strip283Cell5, strip283Cell13, strip283Cell15, strip283Cell25, strip283Cell28, strip283Cell50, strip283Cell51, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(2267/6720), (907/2688)⟩, [strip283Cell0, strip283Cell1, strip283Cell3, strip283Cell5, strip283Cell14, strip283Cell16, strip283Cell26, strip283Cell29, strip283Cell50, strip283Cell51, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(907/2688), (27/80)⟩, [strip283Cell0, strip283Cell1, strip283Cell3, strip283Cell5, strip283Cell14, strip283Cell16, strip283Cell26, strip283Cell30, strip283Cell50, strip283Cell51, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(27/80), (4537/13440)⟩, [strip283Cell0, strip283Cell2, strip283Cell6, strip283Cell7, strip283Cell31, strip283Cell32, strip283Cell37, strip283Cell39, strip283Cell52, strip283Cell54, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(4537/13440), (2269/6720)⟩, [strip283Cell0, strip283Cell2, strip283Cell6, strip283Cell7, strip283Cell31, strip283Cell32, strip283Cell37, strip283Cell40, strip283Cell52, strip283Cell54, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(2269/6720), (1513/4480)⟩, [strip283Cell0, strip283Cell2, strip283Cell6, strip283Cell7, strip283Cell31, strip283Cell33, strip283Cell38, strip283Cell41, strip283Cell52, strip283Cell54, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(1513/4480), (227/672)⟩, [strip283Cell0, strip283Cell2, strip283Cell6, strip283Cell7, strip283Cell31, strip283Cell33, strip283Cell38, strip283Cell42, strip283Cell52, strip283Cell54, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(227/672), (4541/13440)⟩, [strip283Cell0, strip283Cell2, strip283Cell6, strip283Cell8, strip283Cell34, strip283Cell35, strip283Cell43, strip283Cell45, strip283Cell53, strip283Cell54, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(4541/13440), (757/2240)⟩, [strip283Cell0, strip283Cell2, strip283Cell6, strip283Cell8, strip283Cell34, strip283Cell35, strip283Cell43, strip283Cell46, strip283Cell53, strip283Cell54, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(757/2240), (649/1920)⟩, [strip283Cell0, strip283Cell2, strip283Cell6, strip283Cell8, strip283Cell34, strip283Cell36, strip283Cell44, strip283Cell47, strip283Cell53, strip283Cell54, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩,
    ⟨⟨(649/1920), (71/210)⟩, [strip283Cell0, strip283Cell2, strip283Cell6, strip283Cell8, strip283Cell34, strip283Cell36, strip283Cell44, strip283Cell48, strip283Cell53, strip283Cell54, strip283Cell55, strip283Cell56, strip283Cell57, strip283Cell58, strip283Cell59]⟩]⟩

theorem strip283Box0_checked : strip283Box0.check 17 = true := by decide +kernel

def strip283Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip283Box0, strip283Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
