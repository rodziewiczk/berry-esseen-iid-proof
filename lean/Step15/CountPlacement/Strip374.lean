module

public import Step15.Cover.Strip374

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip374Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(187/420), (25/56)⟩, ⟨0, (1/2)⟩, strip374From0.certified 0 (by decide +kernel)⟩

def strip374Cell1 : CountRectangle :=
  ⟨1, 7, ⟨(187/420), (25/56)⟩, ⟨(-1/2), 0⟩, strip374From0.certified 1 (by decide +kernel)⟩

def strip374Cell2 : CountRectangle :=
  ⟨2, 7, ⟨(187/420), (25/56)⟩, ⟨(-1/2), 0⟩, strip374From0.certified 2 (by decide +kernel)⟩

def strip374Cell3 : CountRectangle :=
  ⟨3, 7, ⟨(187/420), (25/56)⟩, ⟨0, (1/2)⟩, strip374From0.certified 3 (by decide +kernel)⟩

def strip374Box0 : CountCover :=
  ⟨⟨⟨(187/420), (25/56)⟩, ⟨(-90577/100000), (21347/50000)⟩, (3931/100000), (1213/1250), (31597/100000), (18839/50000), (901/25000), (3931/100000), (284854009/280000000), ⟨(2484960431/5000000000), (2498753533/5000000000)⟩, ⟨(-226329598758541/500000000000000), (53340891668951/250000000000000)⟩⟩,
   [⟨⟨(187/420), (25/56)⟩, [strip374Cell0, strip374Cell1]⟩]⟩

theorem strip374Box0_checked : strip374Box0.check 15 = true := by decide +kernel

def strip374Box1 : CountCover :=
  ⟨⟨⟨(187/420), (25/56)⟩, ⟨(42693/100000), (13733/20000)⟩, (477/25000), (98533/100000), (15007/50000), (17701/50000), (883/50000), (477/25000), (284854009/280000000), ⟨(2484960431/5000000000), (2491997703/5000000000)⟩, ⟨(106090415680683/500000000000000), (34222604455299/100000000000000)⟩⟩,
   [⟨⟨(187/420), (25/56)⟩, [strip374Cell2, strip374Cell3]⟩]⟩

theorem strip374Box1_checked : strip374Box1.check 15 = true := by decide +kernel

def strip374Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip374Box0, strip374Box0_checked⟩,
   ⟨strip374Box1, strip374Box1_checked⟩]

end Sharp.Step15.CountPlacement
