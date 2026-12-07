module

public import Step15.Cover.Strip278

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip278Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(139/420), (93/280)⟩, ⟨(-13/16), (-3/4)⟩, strip278From0.certified 0 (by decide +kernel)⟩

def strip278Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(139/420), (93/280)⟩, ⟨(-3/4), (-1/2)⟩, strip278From0.certified 1 (by decide +kernel)⟩

def strip278Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From0.certified 2 (by decide +kernel)⟩

def strip278Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(139/420), (93/280)⟩, ⟨(-1/2), (-1/4)⟩, strip278From0.certified 3 (by decide +kernel)⟩

def strip278Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(139/420), (93/280)⟩, ⟨(-1/4), 0⟩, strip278From0.certified 4 (by decide +kernel)⟩

def strip278Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(139/420), (93/280)⟩, ⟨0, (1/16)⟩, strip278From0.certified 5 (by decide +kernel)⟩

def strip278Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(139/420), (557/1680)⟩, ⟨(1/16), (1/8)⟩, strip278From0.certified 6 (by decide +kernel)⟩

def strip278Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(557/1680), (93/280)⟩, ⟨(1/16), (1/8)⟩, strip278From0.certified 7 (by decide +kernel)⟩

def strip278Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(139/420), (557/1680)⟩, ⟨(1/8), (3/16)⟩, strip278From0.certified 8 (by decide +kernel)⟩

def strip278Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(557/1680), (93/280)⟩, ⟨(1/8), (3/16)⟩, strip278From0.certified 9 (by decide +kernel)⟩

def strip278Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(139/420), (93/280)⟩, ⟨0, (1/2)⟩, strip278From0.certified 10 (by decide +kernel)⟩

def strip278Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(139/420), (93/280)⟩, ⟨(-1/2), 0⟩, strip278From0.certified 11 (by decide +kernel)⟩

def strip278Box0 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(-79223/50000), (-7727/10000)⟩, (16957/100000), (44441/50000), (2243/5000), (67929/100000), (16957/100000), (3247/25000), (3307527551989/2800000000000), ⟨(294097469/625000000), (4828339739/10000000000)⟩, ⟨(-382515559142797/500000000000000), (-2272491142963/6250000000000)⟩⟩,
   [⟨⟨(139/420), (93/280)⟩, [strip278Cell0, strip278Cell1, strip278Cell2]⟩]⟩

theorem strip278Box0_checked : strip278Box0.check 15 = true := by decide +kernel

def strip278Box1 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(-77271/100000), (20041/50000)⟩, (5011/25000), (43423/50000), (5889/12500), (35073/50000), (5011/25000), (15369/100000), (3307527551989/2800000000000), ⟨(294097469/625000000), (969920917/2000000000)⟩, ⟨(-74946759177507/200000000000000), (19438185097597/100000000000000)⟩⟩,
   [⟨⟨(139/420), (557/1680)⟩, [strip278Cell3, strip278Cell4, strip278Cell5, strip278Cell6, strip278Cell8]⟩,
    ⟨⟨(557/1680), (93/280)⟩, [strip278Cell3, strip278Cell4, strip278Cell5, strip278Cell7, strip278Cell9]⟩]⟩

theorem strip278Box1_checked : strip278Box1.check 15 = true := by decide +kernel

def strip278Box2 : CountCover :=
  ⟨⟨⟨(139/420), (93/280)⟩, ⟨(40081/100000), (24953/20000)⟩, (12351/100000), (45941/50000), (9999/25000), (62609/100000), (12351/100000), (9549/100000), (3307527551989/2800000000000), ⟨(294097469/625000000), (959287193/2000000000)⟩, ⟨(11787720654989/62500000000000), (23937093326929/40000000000000)⟩⟩,
   [⟨⟨(139/420), (93/280)⟩, [strip278Cell10, strip278Cell11]⟩]⟩

theorem strip278Box2_checked : strip278Box2.check 15 = true := by decide +kernel

def strip278Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip278Box0, strip278Box0_checked⟩,
   ⟨strip278Box1, strip278Box1_checked⟩,
   ⟨strip278Box2, strip278Box2_checked⟩]

end Sharp.Step15.CountPlacement
