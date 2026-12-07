module

public import Eighteen.Cover.Strip262

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip262Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From0.certified 0 (by decide +kernel)⟩

def strip262Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(131/420), (5/16)⟩, ⟨0, (1/16)⟩, strip262From0.certified 1 (by decide +kernel)⟩

def strip262Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(5/16), (263/840)⟩, ⟨0, (1/16)⟩, strip262From0.certified 2 (by decide +kernel)⟩

def strip262Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(131/420), (5/16)⟩, ⟨(1/16), (1/8)⟩, strip262From0.certified 3 (by decide +kernel)⟩

def strip262Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(5/16), (263/840)⟩, ⟨(1/16), (1/8)⟩, strip262From0.certified 4 (by decide +kernel)⟩

def strip262Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(131/420), (1049/3360)⟩, ⟨(1/8), (5/32)⟩, strip262From0.certified 5 (by decide +kernel)⟩

def strip262Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(1049/3360), (5/16)⟩, ⟨(1/8), (5/32)⟩, strip262From0.certified 6 (by decide +kernel)⟩

def strip262Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(131/420), (1049/3360)⟩, ⟨(5/32), (3/16)⟩, strip262From0.certified 7 (by decide +kernel)⟩

def strip262Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(1049/3360), (5/16)⟩, ⟨(5/32), (3/16)⟩, strip262From0.certified 8 (by decide +kernel)⟩

def strip262Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(5/16), (1051/3360)⟩, ⟨(1/8), (5/32)⟩, strip262From0.certified 9 (by decide +kernel)⟩

def strip262Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1051/3360), (263/840)⟩, ⟨(1/8), (5/32)⟩, strip262From0.certified 10 (by decide +kernel)⟩

def strip262Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(5/16), (1051/3360)⟩, ⟨(5/32), (3/16)⟩, strip262From0.certified 11 (by decide +kernel)⟩

def strip262Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(1051/3360), (263/840)⟩, ⟨(5/32), (3/16)⟩, strip262From0.certified 12 (by decide +kernel)⟩

def strip262Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(131/420), (699/2240)⟩, ⟨(3/16), (13/64)⟩, strip262From0.certified 13 (by decide +kernel)⟩

def strip262Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(699/2240), (1049/3360)⟩, ⟨(3/16), (13/64)⟩, strip262From0.certified 14 (by decide +kernel)⟩

def strip262Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(131/420), (1049/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip262From0.certified 15 (by decide +kernel)⟩

def strip262Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(1049/3360), (2099/6720)⟩, ⟨(3/16), (13/64)⟩, strip262From16.certified 0 (by decide +kernel)⟩

def strip262Cell17 : CountRectangle :=
  ⟨17, 6, ⟨(2099/6720), (5/16)⟩, ⟨(-13/16), (-51/64)⟩, strip262From16.certified 1 (by decide +kernel)⟩

def strip262Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(1049/3360), (5/16)⟩, ⟨(-51/64), (-25/32)⟩, strip262From16.certified 2 (by decide +kernel)⟩

def strip262Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(131/420), (5/16)⟩, ⟨(-25/32), (-3/4)⟩, strip262From16.certified 3 (by decide +kernel)⟩

def strip262Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(5/16), (2101/6720)⟩, ⟨(-13/16), (-51/64)⟩, strip262From16.certified 4 (by decide +kernel)⟩

def strip262Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(2101/6720), (1051/3360)⟩, ⟨(-13/16), (-51/64)⟩, strip262From16.certified 5 (by decide +kernel)⟩

def strip262Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(5/16), (1051/3360)⟩, ⟨(-51/64), (-25/32)⟩, strip262From16.certified 6 (by decide +kernel)⟩

def strip262Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(1051/3360), (701/2240)⟩, ⟨(-13/16), (-51/64)⟩, strip262From16.certified 7 (by decide +kernel)⟩

def strip262Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(701/2240), (263/840)⟩, ⟨(-13/16), (-51/64)⟩, strip262From16.certified 8 (by decide +kernel)⟩

def strip262Cell25 : CountRectangle :=
  ⟨25, 6, ⟨(1051/3360), (263/840)⟩, ⟨(-51/64), (-25/32)⟩, strip262From16.certified 9 (by decide +kernel)⟩

def strip262Cell26 : CountRectangle :=
  ⟨26, 6, ⟨(5/16), (263/840)⟩, ⟨(-25/32), (-3/4)⟩, strip262From16.certified 10 (by decide +kernel)⟩

def strip262Cell27 : CountRectangle :=
  ⟨27, 6, ⟨(131/420), (263/840)⟩, ⟨(-3/4), (-1/2)⟩, strip262From16.certified 11 (by decide +kernel)⟩

def strip262Cell28 : CountRectangle :=
  ⟨28, 6, ⟨(131/420), (263/840)⟩, ⟨(-1/2), 0⟩, strip262From16.certified 12 (by decide +kernel)⟩

def strip262Cell29 : CountRectangle :=
  ⟨29, 6, ⟨(131/420), (263/840)⟩, ⟨0, (1/4)⟩, strip262From16.certified 13 (by decide +kernel)⟩

def strip262Cell30 : CountRectangle :=
  ⟨30, 6, ⟨(131/420), (263/840)⟩, ⟨(1/4), (1/2)⟩, strip262From16.certified 14 (by decide +kernel)⟩

def strip262Box0 : CountCover :=
  ⟨⟨⟨(131/420), (263/840)⟩, ⟨(-5711/3125), (4403/3125)⟩, (18859/100000), (11261/12500), (22129/50000), (3409/5000), (18859/100000), (667/5000), (20982327251740407020631124542599160582756220420110245086144513/17129263772517140238372303740528020520762361347269020000000000), ⟨(1158177937/2500000000), (2374572763/5000000000)⟩, ⟨(-13561185049493/15625000000000), (10455243875489/15625000000000)⟩⟩,
   [⟨⟨(131/420), (699/2240)⟩, [strip262Cell0, strip262Cell1, strip262Cell3, strip262Cell5, strip262Cell7, strip262Cell13, strip262Cell15, strip262Cell19, strip262Cell27, strip262Cell28, strip262Cell29, strip262Cell30]⟩,
    ⟨⟨(699/2240), (1049/3360)⟩, [strip262Cell0, strip262Cell1, strip262Cell3, strip262Cell5, strip262Cell7, strip262Cell14, strip262Cell15, strip262Cell19, strip262Cell27, strip262Cell28, strip262Cell29, strip262Cell30]⟩,
    ⟨⟨(1049/3360), (2099/6720)⟩, [strip262Cell0, strip262Cell1, strip262Cell3, strip262Cell6, strip262Cell8, strip262Cell16, strip262Cell18, strip262Cell19, strip262Cell27, strip262Cell28, strip262Cell29, strip262Cell30]⟩,
    ⟨⟨(2099/6720), (5/16)⟩, [strip262Cell0, strip262Cell1, strip262Cell3, strip262Cell6, strip262Cell8, strip262Cell17, strip262Cell18, strip262Cell19, strip262Cell27, strip262Cell28, strip262Cell29, strip262Cell30]⟩,
    ⟨⟨(5/16), (2101/6720)⟩, [strip262Cell0, strip262Cell2, strip262Cell4, strip262Cell9, strip262Cell11, strip262Cell20, strip262Cell22, strip262Cell26, strip262Cell27, strip262Cell28, strip262Cell29, strip262Cell30]⟩,
    ⟨⟨(2101/6720), (1051/3360)⟩, [strip262Cell0, strip262Cell2, strip262Cell4, strip262Cell9, strip262Cell11, strip262Cell21, strip262Cell22, strip262Cell26, strip262Cell27, strip262Cell28, strip262Cell29, strip262Cell30]⟩,
    ⟨⟨(1051/3360), (701/2240)⟩, [strip262Cell0, strip262Cell2, strip262Cell4, strip262Cell10, strip262Cell12, strip262Cell23, strip262Cell25, strip262Cell26, strip262Cell27, strip262Cell28, strip262Cell29, strip262Cell30]⟩,
    ⟨⟨(701/2240), (263/840)⟩, [strip262Cell0, strip262Cell2, strip262Cell4, strip262Cell10, strip262Cell12, strip262Cell24, strip262Cell25, strip262Cell26, strip262Cell27, strip262Cell28, strip262Cell29, strip262Cell30]⟩]⟩

theorem strip262Box0_checked : strip262Box0.check 18 = true := by decide +kernel

def strip262Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip262Box0, strip262Box0_checked⟩]

end Sharp.Eighteen.CountPlacement
