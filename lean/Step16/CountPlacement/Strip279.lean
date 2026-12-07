module

public import Step16.Cover.Strip279

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip279Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 0 (by decide +kernel)⟩

def strip279Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 1 (by decide +kernel)⟩

def strip279Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(93/280), (1/3)⟩, ⟨0, (1/8)⟩, strip279From0.certified 2 (by decide +kernel)⟩

def strip279Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(93/280), (559/1680)⟩, ⟨(1/8), (3/16)⟩, strip279From0.certified 3 (by decide +kernel)⟩

def strip279Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(559/1680), (1/3)⟩, ⟨(1/8), (3/16)⟩, strip279From0.certified 4 (by decide +kernel)⟩

def strip279Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(93/280), (1/3)⟩, ⟨(3/16), (1/4)⟩, strip279From0.certified 5 (by decide +kernel)⟩

def strip279Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(93/280), (1/3)⟩, ⟨(1/4), (1/2)⟩, strip279From0.certified 6 (by decide +kernel)⟩

def strip279Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(41594300303263/125000000000000), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 7 (by decide +kernel)⟩

def strip279Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From0.certified 8 (by decide +kernel)⟩

def strip279Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(93/280), (1/3)⟩, ⟨0, (1/16)⟩, strip279From0.certified 9 (by decide +kernel)⟩

def strip279Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(93/280), (559/1680)⟩, ⟨(1/16), (1/8)⟩, strip279From0.certified 10 (by decide +kernel)⟩

def strip279Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(559/1680), (1/3)⟩, ⟨(1/16), (1/8)⟩, strip279From0.certified 11 (by decide +kernel)⟩

def strip279Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(93/280), (1117/3360)⟩, ⟨(1/8), (9/64)⟩, strip279From0.certified 12 (by decide +kernel)⟩

def strip279Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(93/280), (893/2688)⟩, ⟨(9/64), (5/32)⟩, strip279From0.certified 13 (by decide +kernel)⟩

def strip279Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(893/2688), (319/960)⟩, ⟨(9/64), (5/32)⟩, strip279From0.certified 14 (by decide +kernel)⟩

def strip279Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(319/960), (1489/4480)⟩, ⟨(9/64), (5/32)⟩, strip279From0.certified 15 (by decide +kernel)⟩

def strip279Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(1489/4480), (1117/3360)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 0 (by decide +kernel)⟩

def strip279Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(1117/3360), (559/1680)⟩, ⟨(1/8), (9/64)⟩, strip279From16.certified 1 (by decide +kernel)⟩

def strip279Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(1117/3360), (4469/13440)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 2 (by decide +kernel)⟩

def strip279Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(4469/13440), (149/448)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 3 (by decide +kernel)⟩

def strip279Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(149/448), (4471/13440)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 4 (by decide +kernel)⟩

def strip279Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(4471/13440), (559/1680)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 5 (by decide +kernel)⟩

def strip279Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(93/280), (1117/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip279From16.certified 6 (by decide +kernel)⟩

def strip279Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(1117/3360), (559/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip279From16.certified 7 (by decide +kernel)⟩

def strip279Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(559/1680), (373/1120)⟩, ⟨(1/8), (9/64)⟩, strip279From16.certified 8 (by decide +kernel)⟩

def strip279Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(559/1680), (213/640)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 9 (by decide +kernel)⟩

def strip279Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(213/640), (2237/6720)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 10 (by decide +kernel)⟩

def strip279Cell27 : CountRectangle :=
  ⟨27, 5, ⟨(2237/6720), (895/2688)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 11 (by decide +kernel)⟩

def strip279Cell28 : CountRectangle :=
  ⟨28, 5, ⟨(895/2688), (373/1120)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 12 (by decide +kernel)⟩

def strip279Cell29 : CountRectangle :=
  ⟨29, 5, ⟨(373/1120), (1/3)⟩, ⟨(1/8), (9/64)⟩, strip279From16.certified 13 (by decide +kernel)⟩

def strip279Cell30 : CountRectangle :=
  ⟨30, 5, ⟨(373/1120), (4477/13440)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 14 (by decide +kernel)⟩

def strip279Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(4477/13440), (2239/6720)⟩, ⟨(9/64), (5/32)⟩, strip279From16.certified 15 (by decide +kernel)⟩

def strip279Cell32 : CountRectangle :=
  ⟨32, 5, ⟨(2239/6720), (1493/4480)⟩, ⟨(9/64), (5/32)⟩, strip279From32.certified 0 (by decide +kernel)⟩

def strip279Cell33 : CountRectangle :=
  ⟨33, 5, ⟨(1493/4480), (1/3)⟩, ⟨(9/64), (5/32)⟩, strip279From32.certified 1 (by decide +kernel)⟩

def strip279Cell34 : CountRectangle :=
  ⟨34, 6, ⟨(559/1680), (373/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip279From32.certified 2 (by decide +kernel)⟩

def strip279Cell35 : CountRectangle :=
  ⟨35, 6, ⟨(373/1120), (1/3)⟩, ⟨(-27/32), (-13/16)⟩, strip279From32.certified 3 (by decide +kernel)⟩

def strip279Cell36 : CountRectangle :=
  ⟨36, 6, ⟨(93/280), (1/3)⟩, ⟨(-13/16), (-3/4)⟩, strip279From32.certified 4 (by decide +kernel)⟩

def strip279Cell37 : CountRectangle :=
  ⟨37, 6, ⟨(93/280), (1/3)⟩, ⟨(-3/4), (-1/2)⟩, strip279From32.certified 5 (by decide +kernel)⟩

def strip279Cell38 : CountRectangle :=
  ⟨38, 6, ⟨(1330941360861473/4000000000000000), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From32.certified 6 (by decide +kernel)⟩

def strip279Cell39 : CountRectangle :=
  ⟨39, 5, ⟨(93/280), (66597906938123/200000000000000)⟩, ⟨0, (1/2)⟩, strip279From32.certified 7 (by decide +kernel)⟩

def strip279Cell40 : CountRectangle :=
  ⟨40, 6, ⟨(93/280), (1/3)⟩, ⟨(-1/2), 0⟩, strip279From32.certified 8 (by decide +kernel)⟩

def strip279Box0 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(-1949/1250), (-19149/25000)⟩, (173/1250), (45729/50000), (4049/10000), (3927/6250), (173/1250), (10711/100000), (11785113019/10000000000), ⟨(294363707/625000000), (300307279/625000000)⟩, ⟨(-585298886771/781250000000), (-5636770625343/15625000000000)⟩⟩,
   [⟨⟨(93/280), (1/3)⟩, [strip279Cell0]⟩]⟩

theorem strip279Box0_checked : strip279Box0.check 16 = true := by decide +kernel

def strip279Box1 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(-76597/100000), (9139/25000)⟩, (15023/100000), (4533/5000), (20567/50000), (63613/100000), (15023/100000), (11977/100000), (11785113019/10000000000), ⟨(294363707/625000000), (150393883/312500000)⟩, ⟨(-11519720256151/31250000000000), (1374449696737/7812500000000)⟩⟩,
   [⟨⟨(93/280), (559/1680)⟩, [strip279Cell1, strip279Cell2, strip279Cell3, strip279Cell5, strip279Cell6]⟩,
    ⟨⟨(559/1680), (41594300303263/125000000000000)⟩, [strip279Cell1, strip279Cell2, strip279Cell4, strip279Cell5, strip279Cell6]⟩,
    ⟨⟨(41594300303263/125000000000000), (1/3)⟩, [strip279Cell1, strip279Cell2, strip279Cell4, strip279Cell5, strip279Cell6, strip279Cell7]⟩]⟩

theorem strip279Box1_checked : strip279Box1.check 16 = true := by decide +kernel

def strip279Box2 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(-76597/100000), (9139/25000)⟩, (16309/100000), (17983/20000), (42031/100000), (64397/100000), (16309/100000), (2511/20000), (11785113019/10000000000), ⟨(294363707/625000000), (4820947493/10000000000)⟩, ⟨(-369270115121321/1000000000000000), (44058639138527/250000000000000)⟩⟩,
   [⟨⟨(93/280), (893/2688)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell12, strip279Cell13, strip279Cell22, strip279Cell36, strip279Cell37]⟩,
    ⟨⟨(893/2688), (319/960)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell12, strip279Cell14, strip279Cell22, strip279Cell36, strip279Cell37]⟩,
    ⟨⟨(319/960), (1489/4480)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell12, strip279Cell15, strip279Cell22, strip279Cell36, strip279Cell37]⟩,
    ⟨⟨(1489/4480), (1117/3360)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell12, strip279Cell16, strip279Cell22, strip279Cell36, strip279Cell37]⟩,
    ⟨⟨(1117/3360), (4469/13440)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell17, strip279Cell18, strip279Cell23, strip279Cell36, strip279Cell37]⟩,
    ⟨⟨(4469/13440), (149/448)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell17, strip279Cell19, strip279Cell23, strip279Cell36, strip279Cell37]⟩,
    ⟨⟨(149/448), (4471/13440)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell17, strip279Cell20, strip279Cell23, strip279Cell36, strip279Cell37]⟩,
    ⟨⟨(4471/13440), (1330941360861473/4000000000000000)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell17, strip279Cell21, strip279Cell23, strip279Cell36, strip279Cell37]⟩,
    ⟨⟨(1330941360861473/4000000000000000), (559/1680)⟩, [strip279Cell8, strip279Cell9, strip279Cell10, strip279Cell17, strip279Cell21, strip279Cell23, strip279Cell36, strip279Cell37, strip279Cell38]⟩,
    ⟨⟨(559/1680), (213/640)⟩, [strip279Cell8, strip279Cell9, strip279Cell11, strip279Cell24, strip279Cell25, strip279Cell34, strip279Cell36, strip279Cell37, strip279Cell38]⟩,
    ⟨⟨(213/640), (2237/6720)⟩, [strip279Cell8, strip279Cell9, strip279Cell11, strip279Cell24, strip279Cell26, strip279Cell34, strip279Cell36, strip279Cell37, strip279Cell38]⟩,
    ⟨⟨(2237/6720), (895/2688)⟩, [strip279Cell8, strip279Cell9, strip279Cell11, strip279Cell24, strip279Cell27, strip279Cell34, strip279Cell36, strip279Cell37, strip279Cell38]⟩,
    ⟨⟨(895/2688), (373/1120)⟩, [strip279Cell8, strip279Cell9, strip279Cell11, strip279Cell24, strip279Cell28, strip279Cell34, strip279Cell36, strip279Cell37, strip279Cell38]⟩,
    ⟨⟨(373/1120), (4477/13440)⟩, [strip279Cell8, strip279Cell9, strip279Cell11, strip279Cell29, strip279Cell30, strip279Cell35, strip279Cell36, strip279Cell37, strip279Cell38]⟩,
    ⟨⟨(4477/13440), (2239/6720)⟩, [strip279Cell8, strip279Cell9, strip279Cell11, strip279Cell29, strip279Cell31, strip279Cell35, strip279Cell36, strip279Cell37, strip279Cell38]⟩,
    ⟨⟨(2239/6720), (1493/4480)⟩, [strip279Cell8, strip279Cell9, strip279Cell11, strip279Cell29, strip279Cell32, strip279Cell35, strip279Cell36, strip279Cell37, strip279Cell38]⟩,
    ⟨⟨(1493/4480), (1/3)⟩, [strip279Cell8, strip279Cell9, strip279Cell11, strip279Cell29, strip279Cell33, strip279Cell35, strip279Cell36, strip279Cell37, strip279Cell38]⟩]⟩

theorem strip279Box2_checked : strip279Box2.check 16 = true := by decide +kernel

def strip279Box3 : CountCover :=
  ⟨⟨⟨(93/280), (1/3)⟩, ⟨(7311/20000), (115493/100000)⟩, (10293/100000), (23391/25000), (459/1250), (59061/100000), (10293/100000), (1009/12500), (11785113019/10000000000), ⟨(294363707/625000000), (149431/312500)⟩, ⟨(2152093061877/12500000000000), (17258234483/31250000000)⟩⟩,
   [⟨⟨(93/280), (66597906938123/200000000000000)⟩, [strip279Cell39, strip279Cell40]⟩,
    ⟨⟨(66597906938123/200000000000000), (1/3)⟩, [strip279Cell40]⟩]⟩

theorem strip279Box3_checked : strip279Box3.check 16 = true := by decide +kernel

def strip279Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip279Box0, strip279Box0_checked⟩,
   ⟨strip279Box1, strip279Box1_checked⟩,
   ⟨strip279Box2, strip279Box2_checked⟩,
   ⟨strip279Box3, strip279Box3_checked⟩]

end Sharp.Step16.CountPlacement
