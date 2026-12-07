module

public import Seventeen.Cover.Strip287

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip287Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 0 (by decide +kernel)⟩

def strip287Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(41/120), (12/35)⟩, ⟨0, (1/16)⟩, strip287From0.certified 1 (by decide +kernel)⟩

def strip287Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(41/120), (115/336)⟩, ⟨(1/16), (1/8)⟩, strip287From0.certified 2 (by decide +kernel)⟩

def strip287Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(115/336), (12/35)⟩, ⟨(1/16), (1/8)⟩, strip287From0.certified 3 (by decide +kernel)⟩

def strip287Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(41/120), (383/1120)⟩, ⟨(1/8), (5/32)⟩, strip287From0.certified 4 (by decide +kernel)⟩

def strip287Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(383/1120), (115/336)⟩, ⟨(1/8), (5/32)⟩, strip287From0.certified 5 (by decide +kernel)⟩

def strip287Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(41/120), (383/1120)⟩, ⟨(5/32), (3/16)⟩, strip287From0.certified 6 (by decide +kernel)⟩

def strip287Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(383/1120), (115/336)⟩, ⟨(5/32), (3/16)⟩, strip287From0.certified 7 (by decide +kernel)⟩

def strip287Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(115/336), (1151/3360)⟩, ⟨(1/8), (5/32)⟩, strip287From0.certified 8 (by decide +kernel)⟩

def strip287Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1151/3360), (12/35)⟩, ⟨(1/8), (5/32)⟩, strip287From0.certified 9 (by decide +kernel)⟩

def strip287Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(115/336), (1151/3360)⟩, ⟨(5/32), (3/16)⟩, strip287From0.certified 10 (by decide +kernel)⟩

def strip287Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(1151/3360), (12/35)⟩, ⟨(5/32), (3/16)⟩, strip287From0.certified 11 (by decide +kernel)⟩

def strip287Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(41/120), (12/35)⟩, ⟨(-13/16), (-3/4)⟩, strip287From0.certified 12 (by decide +kernel)⟩

def strip287Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(41/120), (12/35)⟩, ⟨(-3/4), (-1/2)⟩, strip287From0.certified 13 (by decide +kernel)⟩

def strip287Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 14 (by decide +kernel)⟩

def strip287Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(41/120), (12/35)⟩, ⟨0, (1/4)⟩, strip287From0.certified 15 (by decide +kernel)⟩

def strip287Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(41/120), (12/35)⟩, ⟨(1/4), (1/2)⟩, strip287From16.certified 0 (by decide +kernel)⟩

def strip287Box0 : CountCover :=
  ⟨⟨⟨(41/120), (12/35)⟩, ⟨(-173327/100000), (26091/20000)⟩, (8137/50000), (22609/25000), (5229/12500), (31529/50000), (8137/50000), (13007/100000), (101274598903/87500000000), ⟨(189707377/400000000), (2423216167/5000000000)⟩, ⟨(-420008788577609/500000000000000), (63224133013197/100000000000000)⟩⟩,
   [⟨⟨(41/120), (383/1120)⟩, [strip287Cell0, strip287Cell1, strip287Cell2, strip287Cell4, strip287Cell6, strip287Cell12, strip287Cell13, strip287Cell14, strip287Cell15, strip287Cell16]⟩,
    ⟨⟨(383/1120), (115/336)⟩, [strip287Cell0, strip287Cell1, strip287Cell2, strip287Cell5, strip287Cell7, strip287Cell12, strip287Cell13, strip287Cell14, strip287Cell15, strip287Cell16]⟩,
    ⟨⟨(115/336), (1151/3360)⟩, [strip287Cell0, strip287Cell1, strip287Cell3, strip287Cell8, strip287Cell10, strip287Cell12, strip287Cell13, strip287Cell14, strip287Cell15, strip287Cell16]⟩,
    ⟨⟨(1151/3360), (12/35)⟩, [strip287Cell0, strip287Cell1, strip287Cell3, strip287Cell9, strip287Cell11, strip287Cell12, strip287Cell13, strip287Cell14, strip287Cell15, strip287Cell16]⟩]⟩

theorem strip287Box0_checked : strip287Box0.check 17 = true := by decide +kernel

def strip287Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip287Box0, strip287Box0_checked⟩]

end Sharp.Seventeen.CountPlacement
