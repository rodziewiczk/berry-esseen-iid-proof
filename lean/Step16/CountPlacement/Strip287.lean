module

public import Step16.Cover.Strip287

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip287Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 0 (by decide +kernel)⟩

def strip287Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(41/120), (12/35)⟩, ⟨0, (1/4)⟩, strip287From0.certified 1 (by decide +kernel)⟩

def strip287Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(41/120), (115/336)⟩, ⟨(1/16), (1/8)⟩, strip287From0.certified 2 (by decide +kernel)⟩

def strip287Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(115/336), (12/35)⟩, ⟨(1/16), (1/8)⟩, strip287From0.certified 3 (by decide +kernel)⟩

def strip287Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(41/120), (383/1120)⟩, ⟨(1/8), (5/32)⟩, strip287From0.certified 4 (by decide +kernel)⟩

def strip287Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(383/1120), (115/336)⟩, ⟨(1/8), (5/32)⟩, strip287From0.certified 5 (by decide +kernel)⟩

def strip287Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(41/120), (383/1120)⟩, ⟨(-27/32), (-13/16)⟩, strip287From0.certified 6 (by decide +kernel)⟩

def strip287Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(383/1120), (115/336)⟩, ⟨(-27/32), (-13/16)⟩, strip287From0.certified 7 (by decide +kernel)⟩

def strip287Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(115/336), (1151/3360)⟩, ⟨(1/8), (5/32)⟩, strip287From0.certified 8 (by decide +kernel)⟩

def strip287Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(1151/3360), (12/35)⟩, ⟨(1/8), (5/32)⟩, strip287From0.certified 9 (by decide +kernel)⟩

def strip287Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(115/336), (1151/3360)⟩, ⟨(-27/32), (-13/16)⟩, strip287From0.certified 10 (by decide +kernel)⟩

def strip287Cell11 : CountRectangle :=
  ⟨11, 6, ⟨(1151/3360), (12/35)⟩, ⟨(-27/32), (-13/16)⟩, strip287From0.certified 11 (by decide +kernel)⟩

def strip287Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(41/120), (12/35)⟩, ⟨(-13/16), (-3/4)⟩, strip287From0.certified 12 (by decide +kernel)⟩

def strip287Cell13 : CountRectangle :=
  ⟨13, 6, ⟨(41/120), (12/35)⟩, ⟨(-3/4), (-1/2)⟩, strip287From0.certified 13 (by decide +kernel)⟩

def strip287Cell14 : CountRectangle :=
  ⟨14, 6, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 14 (by decide +kernel)⟩

def strip287Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(41/120), (12/35)⟩, ⟨(-1/2), 0⟩, strip287From0.certified 15 (by decide +kernel)⟩

def strip287Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(683475332621673/2000000000000000), (12/35)⟩, ⟨0, (1/2)⟩, strip287From16.certified 0 (by decide +kernel)⟩

def strip287Box0 : CountCover :=
  ⟨⟨⟨(41/120), (12/35)⟩, ⟨(-76307/50000), (-9503/12500)⟩, (79/625), (46017/50000), (19521/50000), (30111/50000), (79/625), (1273/12500), (101274598903/87500000000), ⟨(189707377/400000000), (4829141979/10000000000)⟩, ⟨(-368497336991553/500000000000000), (-1802789203631/5000000000000)⟩⟩,
   [⟨⟨(41/120), (12/35)⟩, [strip287Cell0, strip287Cell1]⟩]⟩

theorem strip287Box0_checked : strip287Box0.check 16 = true := by decide +kernel

def strip287Box1 : CountCover :=
  ⟨⟨⟨(41/120), (12/35)⟩, ⟨(-3041/4000), (36937/100000)⟩, (15579/100000), (4509/5000), (20473/50000), (62513/100000), (15579/100000), (12467/100000), (101274598903/87500000000), ⟨(189707377/400000000), (2424061661/5000000000)⟩, ⟨(-7371571511101/20000000000000), (89537565572357/500000000000000)⟩⟩,
   [⟨⟨(41/120), (383/1120)⟩, [strip287Cell2, strip287Cell4, strip287Cell6, strip287Cell12, strip287Cell13, strip287Cell14]⟩,
    ⟨⟨(383/1120), (115/336)⟩, [strip287Cell2, strip287Cell5, strip287Cell7, strip287Cell12, strip287Cell13, strip287Cell14]⟩,
    ⟨⟨(115/336), (1151/3360)⟩, [strip287Cell3, strip287Cell8, strip287Cell10, strip287Cell12, strip287Cell13, strip287Cell14]⟩,
    ⟨⟨(1151/3360), (12/35)⟩, [strip287Cell3, strip287Cell9, strip287Cell11, strip287Cell12, strip287Cell13, strip287Cell14]⟩]⟩

theorem strip287Box1_checked : strip287Box1.check 16 = true := by decide +kernel

def strip287Box2 : CountCover :=
  ⟨⟨⟨(41/120), (12/35)⟩, ⟨(4617/12500), (110697/100000)⟩, (9333/100000), (94029/100000), (35483/100000), (56723/100000), (9333/100000), (238/3125), (101274598903/87500000000), ⟨(189707377/400000000), (600961791/1250000000)⟩, ⟨(875878959609/5000000000000), (66524667378327/125000000000000)⟩⟩,
   [⟨⟨(41/120), (683475332621673/2000000000000000)⟩, [strip287Cell15]⟩,
    ⟨⟨(683475332621673/2000000000000000), (12/35)⟩, [strip287Cell15, strip287Cell16]⟩]⟩

theorem strip287Box2_checked : strip287Box2.check 16 = true := by decide +kernel

def strip287Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip287Box0, strip287Box0_checked⟩,
   ⟨strip287Box1, strip287Box1_checked⟩,
   ⟨strip287Box2, strip287Box2_checked⟩]

end Sharp.Step16.CountPlacement
