module

public import Step15.Cover.Strip298

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip298Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 0 (by decide +kernel)⟩

def strip298Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From0.certified 1 (by decide +kernel)⟩

def strip298Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(149/420), (299/840)⟩, ⟨0, (1/16)⟩, strip298From0.certified 2 (by decide +kernel)⟩

def strip298Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(149/420), (199/560)⟩, ⟨(1/16), (1/8)⟩, strip298From0.certified 3 (by decide +kernel)⟩

def strip298Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(199/560), (299/840)⟩, ⟨(1/16), (1/8)⟩, strip298From0.certified 4 (by decide +kernel)⟩

def strip298Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(149/420), (1193/3360)⟩, ⟨(1/8), (9/64)⟩, strip298From0.certified 5 (by decide +kernel)⟩

def strip298Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(149/420), (4769/13440)⟩, ⟨(9/64), (5/32)⟩, strip298From0.certified 6 (by decide +kernel)⟩

def strip298Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(4769/13440), (159/448)⟩, ⟨(9/64), (5/32)⟩, strip298From0.certified 7 (by decide +kernel)⟩

def strip298Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(159/448), (4771/13440)⟩, ⟨(9/64), (5/32)⟩, strip298From0.certified 8 (by decide +kernel)⟩

def strip298Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(4771/13440), (1193/3360)⟩, ⟨(9/64), (5/32)⟩, strip298From0.certified 9 (by decide +kernel)⟩

def strip298Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1193/3360), (199/560)⟩, ⟨(1/8), (9/64)⟩, strip298From0.certified 10 (by decide +kernel)⟩

def strip298Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(1193/3360), (1591/4480)⟩, ⟨(9/64), (5/32)⟩, strip298From0.certified 11 (by decide +kernel)⟩

def strip298Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1591/4480), (341/960)⟩, ⟨(9/64), (5/32)⟩, strip298From0.certified 12 (by decide +kernel)⟩

def strip298Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(341/960), (955/2688)⟩, ⟨(9/64), (5/32)⟩, strip298From0.certified 13 (by decide +kernel)⟩

def strip298Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(955/2688), (199/560)⟩, ⟨(9/64), (5/32)⟩, strip298From0.certified 14 (by decide +kernel)⟩

def strip298Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(149/420), (1193/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip298From0.certified 15 (by decide +kernel)⟩

def strip298Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(1193/3360), (199/560)⟩, ⟨(-27/32), (-13/16)⟩, strip298From16.certified 0 (by decide +kernel)⟩

def strip298Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(199/560), (239/672)⟩, ⟨(1/8), (9/64)⟩, strip298From16.certified 1 (by decide +kernel)⟩

def strip298Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(199/560), (4777/13440)⟩, ⟨(9/64), (5/32)⟩, strip298From16.certified 2 (by decide +kernel)⟩

def strip298Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(4777/13440), (2389/6720)⟩, ⟨(9/64), (5/32)⟩, strip298From16.certified 3 (by decide +kernel)⟩

def strip298Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(2389/6720), (1593/4480)⟩, ⟨(9/64), (5/32)⟩, strip298From16.certified 4 (by decide +kernel)⟩

def strip298Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(1593/4480), (239/672)⟩, ⟨(9/64), (5/32)⟩, strip298From16.certified 5 (by decide +kernel)⟩

def strip298Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(239/672), (299/840)⟩, ⟨(1/8), (9/64)⟩, strip298From16.certified 6 (by decide +kernel)⟩

def strip298Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(239/672), (683/1920)⟩, ⟨(9/64), (5/32)⟩, strip298From16.certified 7 (by decide +kernel)⟩

def strip298Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(683/1920), (797/2240)⟩, ⟨(9/64), (5/32)⟩, strip298From16.certified 8 (by decide +kernel)⟩

def strip298Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(797/2240), (4783/13440)⟩, ⟨(9/64), (5/32)⟩, strip298From16.certified 9 (by decide +kernel)⟩

def strip298Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(4783/13440), (299/840)⟩, ⟨(9/64), (5/32)⟩, strip298From16.certified 10 (by decide +kernel)⟩

def strip298Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(199/560), (239/672)⟩, ⟨(-27/32), (-13/16)⟩, strip298From16.certified 11 (by decide +kernel)⟩

def strip298Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(239/672), (299/840)⟩, ⟨(-27/32), (-13/16)⟩, strip298From16.certified 12 (by decide +kernel)⟩

def strip298Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(149/420), (299/840)⟩, ⟨(-13/16), (-3/4)⟩, strip298From16.certified 13 (by decide +kernel)⟩

def strip298Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(149/420), (299/840)⟩, ⟨(-3/4), (-1/2)⟩, strip298From16.certified 14 (by decide +kernel)⟩

def strip298Cell31 : CountRectangle :=
  ⟨31, 6, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From16.certified 15 (by decide +kernel)⟩

def strip298Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(149/420), (299/840)⟩, ⟨(-1/2), 0⟩, strip298From32.certified 0 (by decide +kernel)⟩

def strip298Box0 : CountCover :=
  ⟨⟨⟨(149/420), (299/840)⟩, ⟨(-75673/50000), (-76753/100000)⟩, (12713/100000), (45637/50000), (39743/100000), (1193/2000), (12713/100000), (2143/20000), (633331505187/560000000000), ⟨(4784411099/10000000000), (4875711403/10000000000)⟩, ⟨(-368959708999219/500000000000000), (-367217905081547/1000000000000000)⟩⟩,
   [⟨⟨(149/420), (299/840)⟩, [strip298Cell0]⟩]⟩

theorem strip298Box0_checked : strip298Box0.check 15 = true := by decide +kernel

def strip298Box1 : CountCover :=
  ⟨⟨⟨(149/420), (299/840)⟩, ⟨(-38377/50000), (40427/100000)⟩, (7841/50000), (17849/20000), (41781/100000), (31157/50000), (7841/50000), (1641/12500), (633331505187/560000000000), ⟨(4784411099/10000000000), (244798361/500000000)⟩, ⟨(-9394626700097/25000000000000), (9896463340147/50000000000000)⟩⟩,
   [⟨⟨(149/420), (4769/13440)⟩, [strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell5, strip298Cell6, strip298Cell15, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(4769/13440), (159/448)⟩, [strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell5, strip298Cell7, strip298Cell15, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(159/448), (4771/13440)⟩, [strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell5, strip298Cell8, strip298Cell15, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(4771/13440), (1193/3360)⟩, [strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell5, strip298Cell9, strip298Cell15, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(1193/3360), (1591/4480)⟩, [strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell10, strip298Cell11, strip298Cell16, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(1591/4480), (341/960)⟩, [strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell10, strip298Cell12, strip298Cell16, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(341/960), (955/2688)⟩, [strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell10, strip298Cell13, strip298Cell16, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(955/2688), (199/560)⟩, [strip298Cell1, strip298Cell2, strip298Cell3, strip298Cell10, strip298Cell14, strip298Cell16, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(199/560), (4777/13440)⟩, [strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell17, strip298Cell18, strip298Cell27, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(4777/13440), (2389/6720)⟩, [strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell17, strip298Cell19, strip298Cell27, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(2389/6720), (1593/4480)⟩, [strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell17, strip298Cell20, strip298Cell27, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(1593/4480), (239/672)⟩, [strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell17, strip298Cell21, strip298Cell27, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(239/672), (683/1920)⟩, [strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell22, strip298Cell23, strip298Cell28, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(683/1920), (797/2240)⟩, [strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell22, strip298Cell24, strip298Cell28, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(797/2240), (4783/13440)⟩, [strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell22, strip298Cell25, strip298Cell28, strip298Cell29, strip298Cell30, strip298Cell31]⟩,
    ⟨⟨(4783/13440), (299/840)⟩, [strip298Cell1, strip298Cell2, strip298Cell4, strip298Cell22, strip298Cell26, strip298Cell28, strip298Cell29, strip298Cell30, strip298Cell31]⟩]⟩

theorem strip298Box1_checked : strip298Box1.check 15 = true := by decide +kernel

def strip298Box2 : CountCover :=
  ⟨⟨⟨(149/420), (299/840)⟩, ⟨(20213/50000), (108523/100000)⟩, (1767/20000), (23461/25000), (17781/50000), (11067/20000), (1767/20000), (3769/50000), (633331505187/560000000000), ⟨(4784411099/10000000000), (969825311/2000000000)⟩, ⟨(96707301544087/500000000000000), (105248352225653/200000000000000)⟩⟩,
   [⟨⟨(149/420), (299/840)⟩, [strip298Cell32]⟩]⟩

theorem strip298Box2_checked : strip298Box2.check 15 = true := by decide +kernel

def strip298Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip298Box0, strip298Box0_checked⟩,
   ⟨strip298Box1, strip298Box1_checked⟩,
   ⟨strip298Box2, strip298Box2_checked⟩]

end Sharp.Step15.CountPlacement
