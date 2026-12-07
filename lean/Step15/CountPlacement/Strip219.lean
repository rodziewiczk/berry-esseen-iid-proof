module

public import Step15.Cover.Strip219

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip219Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(73/280), (439/1680)⟩, ⟨(1/16), (1/8)⟩, strip219From0.certified 0 (by decide +kernel)⟩

def strip219Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(439/1680), (11/42)⟩, ⟨(1/16), (1/8)⟩, strip219From0.certified 1 (by decide +kernel)⟩

def strip219Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(73/280), (439/1680)⟩, ⟨(1/8), (3/16)⟩, strip219From0.certified 2 (by decide +kernel)⟩

def strip219Cell3 : CountRectangle :=
  ⟨3, 4, ⟨(439/1680), (11/42)⟩, ⟨(1/8), (3/16)⟩, strip219From0.certified 3 (by decide +kernel)⟩

def strip219Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(73/280), (439/1680)⟩, ⟨(3/16), (1/4)⟩, strip219From0.certified 4 (by decide +kernel)⟩

def strip219Cell5 : CountRectangle :=
  ⟨5, 4, ⟨(439/1680), (11/42)⟩, ⟨(3/16), (7/32)⟩, strip219From0.certified 5 (by decide +kernel)⟩

def strip219Cell6 : CountRectangle :=
  ⟨6, 4, ⟨(439/1680), (293/1120)⟩, ⟨(7/32), (1/4)⟩, strip219From0.certified 6 (by decide +kernel)⟩

def strip219Cell7 : CountRectangle :=
  ⟨7, 4, ⟨(293/1120), (11/42)⟩, ⟨(7/32), (1/4)⟩, strip219From0.certified 7 (by decide +kernel)⟩

def strip219Cell8 : CountRectangle :=
  ⟨8, 4, ⟨(73/280), (877/3360)⟩, ⟨(1/4), (9/32)⟩, strip219From0.certified 8 (by decide +kernel)⟩

def strip219Cell9 : CountRectangle :=
  ⟨9, 4, ⟨(877/3360), (439/1680)⟩, ⟨(1/4), (9/32)⟩, strip219From0.certified 9 (by decide +kernel)⟩

def strip219Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(73/280), (439/1680)⟩, ⟨(-23/32), (-11/16)⟩, strip219From0.certified 10 (by decide +kernel)⟩

def strip219Cell11 : CountRectangle :=
  ⟨11, 4, ⟨(439/1680), (293/1120)⟩, ⟨(1/4), (9/32)⟩, strip219From0.certified 11 (by decide +kernel)⟩

def strip219Cell12 : CountRectangle :=
  ⟨12, 4, ⟨(293/1120), (11/42)⟩, ⟨(1/4), (9/32)⟩, strip219From0.certified 12 (by decide +kernel)⟩

def strip219Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(439/1680), (11/42)⟩, ⟨(-23/32), (-11/16)⟩, strip219From0.certified 13 (by decide +kernel)⟩

def strip219Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(73/280), (11/42)⟩, ⟨(-11/16), (-5/8)⟩, strip219From0.certified 14 (by decide +kernel)⟩

def strip219Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(73/280), (11/42)⟩, ⟨(-5/8), (-1/2)⟩, strip219From0.certified 15 (by decide +kernel)⟩

def strip219Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(73/280), (11/42)⟩, ⟨(-1/2), 0⟩, strip219From16.certified 0 (by decide +kernel)⟩

def strip219Box0 : CountCover :=
  ⟨⟨⟨(73/280), (11/42)⟩, ⟨(18877/50000), (15627/10000)⟩, (14751/50000), (81761/100000), (32897/50000), (93719/100000), (14751/50000), (18363/100000), (12961/9600), ⟨(1097560781/2500000000), (4614961079/10000000000)⟩, ⟨(20718654862937/125000000000000), (72117996781533/100000000000000)⟩⟩,
   [⟨⟨(73/280), (877/3360)⟩, [strip219Cell0, strip219Cell2, strip219Cell4, strip219Cell8, strip219Cell10, strip219Cell14, strip219Cell15, strip219Cell16]⟩,
    ⟨⟨(877/3360), (439/1680)⟩, [strip219Cell0, strip219Cell2, strip219Cell4, strip219Cell9, strip219Cell10, strip219Cell14, strip219Cell15, strip219Cell16]⟩,
    ⟨⟨(439/1680), (293/1120)⟩, [strip219Cell1, strip219Cell3, strip219Cell5, strip219Cell6, strip219Cell11, strip219Cell13, strip219Cell14, strip219Cell15, strip219Cell16]⟩,
    ⟨⟨(293/1120), (11/42)⟩, [strip219Cell1, strip219Cell3, strip219Cell5, strip219Cell7, strip219Cell12, strip219Cell13, strip219Cell14, strip219Cell15, strip219Cell16]⟩]⟩

theorem strip219Box0_checked : strip219Box0.check 15 = true := by decide +kernel

def strip219Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip219Box0, strip219Box0_checked⟩]

end Sharp.Step15.CountPlacement
