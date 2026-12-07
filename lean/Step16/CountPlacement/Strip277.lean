module

public import Step16.Cover.Strip277

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip277Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From0.certified 0 (by decide +kernel)⟩

def strip277Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From0.certified 1 (by decide +kernel)⟩

def strip277Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(277/840), (139/420)⟩, ⟨0, (1/8)⟩, strip277From0.certified 2 (by decide +kernel)⟩

def strip277Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(277/840), (37/112)⟩, ⟨(1/8), (3/16)⟩, strip277From0.certified 3 (by decide +kernel)⟩

def strip277Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(37/112), (139/420)⟩, ⟨(1/8), (3/16)⟩, strip277From0.certified 4 (by decide +kernel)⟩

def strip277Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(277/840), (139/420)⟩, ⟨(-13/16), (-3/4)⟩, strip277From0.certified 5 (by decide +kernel)⟩

def strip277Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(277/840), (139/420)⟩, ⟨(1/4), (1/2)⟩, strip277From0.certified 6 (by decide +kernel)⟩

def strip277Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From0.certified 7 (by decide +kernel)⟩

def strip277Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(277/840), (139/420)⟩, ⟨0, (1/16)⟩, strip277From0.certified 8 (by decide +kernel)⟩

def strip277Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(277/840), (37/112)⟩, ⟨(1/16), (1/8)⟩, strip277From0.certified 9 (by decide +kernel)⟩

def strip277Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(37/112), (139/420)⟩, ⟨(1/16), (1/8)⟩, strip277From0.certified 10 (by decide +kernel)⟩

def strip277Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(277/840), (1109/3360)⟩, ⟨(1/8), (9/64)⟩, strip277From0.certified 11 (by decide +kernel)⟩

def strip277Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(277/840), (739/2240)⟩, ⟨(9/64), (5/32)⟩, strip277From0.certified 12 (by decide +kernel)⟩

def strip277Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(739/2240), (1109/3360)⟩, ⟨(9/64), (5/32)⟩, strip277From0.certified 13 (by decide +kernel)⟩

def strip277Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(1109/3360), (37/112)⟩, ⟨(1/8), (9/64)⟩, strip277From0.certified 14 (by decide +kernel)⟩

def strip277Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(1109/3360), (317/960)⟩, ⟨(9/64), (5/32)⟩, strip277From0.certified 15 (by decide +kernel)⟩

def strip277Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(317/960), (37/112)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 0 (by decide +kernel)⟩

def strip277Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(277/840), (1109/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip277From16.certified 1 (by decide +kernel)⟩

def strip277Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(1109/3360), (37/112)⟩, ⟨(-27/32), (-13/16)⟩, strip277From16.certified 2 (by decide +kernel)⟩

def strip277Cell19 : CountRectangle :=
  ⟨19, 5, ⟨(37/112), (1111/3360)⟩, ⟨(1/8), (9/64)⟩, strip277From16.certified 3 (by decide +kernel)⟩

def strip277Cell20 : CountRectangle :=
  ⟨20, 5, ⟨(37/112), (2221/6720)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 4 (by decide +kernel)⟩

def strip277Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(2221/6720), (1111/3360)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 5 (by decide +kernel)⟩

def strip277Cell22 : CountRectangle :=
  ⟨22, 5, ⟨(1111/3360), (139/420)⟩, ⟨(1/8), (9/64)⟩, strip277From16.certified 6 (by decide +kernel)⟩

def strip277Cell23 : CountRectangle :=
  ⟨23, 5, ⟨(1111/3360), (127/384)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 7 (by decide +kernel)⟩

def strip277Cell24 : CountRectangle :=
  ⟨24, 5, ⟨(127/384), (741/2240)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 8 (by decide +kernel)⟩

def strip277Cell25 : CountRectangle :=
  ⟨25, 5, ⟨(741/2240), (4447/13440)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 9 (by decide +kernel)⟩

def strip277Cell26 : CountRectangle :=
  ⟨26, 5, ⟨(4447/13440), (139/420)⟩, ⟨(9/64), (5/32)⟩, strip277From16.certified 10 (by decide +kernel)⟩

def strip277Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(37/112), (1111/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip277From16.certified 11 (by decide +kernel)⟩

def strip277Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(1111/3360), (139/420)⟩, ⟨(-27/32), (-13/16)⟩, strip277From16.certified 12 (by decide +kernel)⟩

def strip277Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(277/840), (139/420)⟩, ⟨(-13/16), (-3/4)⟩, strip277From16.certified 13 (by decide +kernel)⟩

def strip277Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(277/840), (139/420)⟩, ⟨(-3/4), (-1/2)⟩, strip277From16.certified 14 (by decide +kernel)⟩

def strip277Cell31 : CountRectangle :=
  ⟨31, 5, ⟨(277/840), (139/420)⟩, ⟨0, (1/2)⟩, strip277From16.certified 15 (by decide +kernel)⟩

def strip277Cell32 : CountRectangle :=
  ⟨32, 6, ⟨(277/840), (139/420)⟩, ⟨(-1/2), 0⟩, strip277From32.certified 0 (by decide +kernel)⟩

def strip277Box0 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(-1949/1250), (-19149/25000)⟩, (6967/50000), (91441/100000), (5091/12500), (63273/100000), (6967/50000), (2137/20000), (20720593169/17500000000), ⟨(470126569/1000000000), (47972039/100000000)⟩, ⟨(-93497504011/125000000000), (-9002453669781/25000000000000)⟩⟩,
   [⟨⟨(277/840), (139/420)⟩, [strip277Cell0]⟩]⟩

theorem strip277Box0_checked : strip277Box0.check 16 = true := by decide +kernel

def strip277Box1 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(-76597/100000), (9139/25000)⟩, (15171/100000), (90609/100000), (41367/100000), (64059/100000), (15171/100000), (1499/12500), (20720593169/17500000000), ⟨(470126569/1000000000), (4805255223/10000000000)⟩, ⟨(-368068134316131/1000000000000000), (43915227482997/250000000000000)⟩⟩,
   [⟨⟨(277/840), (37/112)⟩, [strip277Cell1, strip277Cell2, strip277Cell3, strip277Cell5, strip277Cell6]⟩,
    ⟨⟨(37/112), (139/420)⟩, [strip277Cell1, strip277Cell2, strip277Cell4, strip277Cell5, strip277Cell6]⟩]⟩

theorem strip277Box1_checked : strip277Box1.check 16 = true := by decide +kernel

def strip277Box2 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(-76597/100000), (9139/25000)⟩, (2063/12500), (89843/100000), (42299/100000), (64959/100000), (2063/12500), (1573/12500), (20720593169/17500000000), ⟨(470126569/1000000000), (601739539/1250000000)⟩, ⟨(-46091443468783/125000000000000), (5499297646921/31250000000000)⟩⟩,
   [⟨⟨(277/840), (739/2240)⟩, [strip277Cell7, strip277Cell8, strip277Cell9, strip277Cell11, strip277Cell12, strip277Cell17, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(739/2240), (1109/3360)⟩, [strip277Cell7, strip277Cell8, strip277Cell9, strip277Cell11, strip277Cell13, strip277Cell17, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(1109/3360), (317/960)⟩, [strip277Cell7, strip277Cell8, strip277Cell9, strip277Cell14, strip277Cell15, strip277Cell18, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(317/960), (37/112)⟩, [strip277Cell7, strip277Cell8, strip277Cell9, strip277Cell14, strip277Cell16, strip277Cell18, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(37/112), (2221/6720)⟩, [strip277Cell7, strip277Cell8, strip277Cell10, strip277Cell19, strip277Cell20, strip277Cell27, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(2221/6720), (1111/3360)⟩, [strip277Cell7, strip277Cell8, strip277Cell10, strip277Cell19, strip277Cell21, strip277Cell27, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(1111/3360), (127/384)⟩, [strip277Cell7, strip277Cell8, strip277Cell10, strip277Cell22, strip277Cell23, strip277Cell28, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(127/384), (741/2240)⟩, [strip277Cell7, strip277Cell8, strip277Cell10, strip277Cell22, strip277Cell24, strip277Cell28, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(741/2240), (4447/13440)⟩, [strip277Cell7, strip277Cell8, strip277Cell10, strip277Cell22, strip277Cell25, strip277Cell28, strip277Cell29, strip277Cell30]⟩,
    ⟨⟨(4447/13440), (139/420)⟩, [strip277Cell7, strip277Cell8, strip277Cell10, strip277Cell22, strip277Cell26, strip277Cell28, strip277Cell29, strip277Cell30]⟩]⟩

theorem strip277Box2_checked : strip277Box2.check 16 = true := by decide +kernel

def strip277Box3 : CountCover :=
  ⟨⟨⟨(277/840), (139/420)⟩, ⟨(7311/20000), (29201/25000)⟩, (211/2000), (93441/100000), (37109/100000), (11939/20000), (211/2000), (4099/50000), (20720593169/17500000000), ⟨(470126569/1000000000), (2387554463/5000000000)⟩, ⟨(3437095345959/20000000000000), (69718977874063/125000000000000)⟩⟩,
   [⟨⟨(277/840), (139/420)⟩, [strip277Cell31, strip277Cell32]⟩]⟩

theorem strip277Box3_checked : strip277Box3.check 16 = true := by decide +kernel

def strip277Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip277Box0, strip277Box0_checked⟩,
   ⟨strip277Box1, strip277Box1_checked⟩,
   ⟨strip277Box2, strip277Box2_checked⟩,
   ⟨strip277Box3, strip277Box3_checked⟩]

end Sharp.Step16.CountPlacement
