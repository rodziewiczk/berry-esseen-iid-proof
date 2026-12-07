module

public import Seventeen.Cover.Strip288

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip288Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(12/35), (289/840)⟩, ⟨0, (1/16)⟩, strip288From0.certified 0 (by decide +kernel)⟩

def strip288Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(12/35), (577/1680)⟩, ⟨(1/16), (1/8)⟩, strip288From0.certified 1 (by decide +kernel)⟩

def strip288Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(577/1680), (289/840)⟩, ⟨(1/16), (1/8)⟩, strip288From0.certified 2 (by decide +kernel)⟩

def strip288Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(12/35), (577/1680)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 3 (by decide +kernel)⟩

def strip288Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(12/35), (577/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip288From0.certified 4 (by decide +kernel)⟩

def strip288Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(577/1680), (11/32)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 5 (by decide +kernel)⟩

def strip288Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(11/32), (289/840)⟩, ⟨(1/8), (5/32)⟩, strip288From0.certified 6 (by decide +kernel)⟩

def strip288Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(577/1680), (289/840)⟩, ⟨(-27/32), (-13/16)⟩, strip288From0.certified 7 (by decide +kernel)⟩

def strip288Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(12/35), (289/840)⟩, ⟨(-13/16), (-3/4)⟩, strip288From0.certified 8 (by decide +kernel)⟩

def strip288Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(12/35), (289/840)⟩, ⟨(-3/4), (-1/2)⟩, strip288From0.certified 9 (by decide +kernel)⟩

def strip288Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(12/35), (289/840)⟩, ⟨(-1/2), 0⟩, strip288From0.certified 10 (by decide +kernel)⟩

def strip288Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(12/35), (289/840)⟩, ⟨0, (1/4)⟩, strip288From0.certified 11 (by decide +kernel)⟩

def strip288Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(12/35), (289/840)⟩, ⟨(1/4), (1/2)⟩, strip288From0.certified 12 (by decide +kernel)⟩

def strip288Box0 : CountCover :=
  ⟨⟨⟨(12/35), (289/840)⟩, ⟨(-17073/10000), (128381/100000)⟩, (3943/25000), (90703/100000), (41271/100000), (1946/3125), (3943/25000), (1583/12500), (388045921607/336000000000), ⟨(4746642207/10000000000), (4847231189/10000000000)⟩, ⟨(-82756778089797/100000000000000), (622292387275009/1000000000000000)⟩⟩,
   [⟨⟨(12/35), (577/1680)⟩, [strip288Cell0, strip288Cell1, strip288Cell3, strip288Cell4, strip288Cell8, strip288Cell9, strip288Cell10, strip288Cell11, strip288Cell12]⟩,
    ⟨⟨(577/1680), (11/32)⟩, [strip288Cell0, strip288Cell2, strip288Cell5, strip288Cell7, strip288Cell8, strip288Cell9, strip288Cell10, strip288Cell11, strip288Cell12]⟩,
    ⟨⟨(11/32), (289/840)⟩, [strip288Cell0, strip288Cell2, strip288Cell6, strip288Cell7, strip288Cell8, strip288Cell9, strip288Cell10, strip288Cell11, strip288Cell12]⟩]⟩

theorem strip288Box0_checked : strip288Box0.check 17 = true := by decide +kernel

def strip288Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip288Box0, strip288Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
