module

public import Step15.Cover.Strip380

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip380Cell0 : CountRectangle :=
  ⟨0, 6, ⟨(19/42), (127/280)⟩, ⟨(-1/2), 0⟩, strip380From0.certified 0 (by decide +kernel)⟩

def strip380Cell1 : CountRectangle :=
  ⟨1, 6, ⟨(19/42), (127/280)⟩, ⟨0, (1/16)⟩, strip380From0.certified 1 (by decide +kernel)⟩

def strip380Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(19/42), (761/1680)⟩, ⟨(1/16), (1/8)⟩, strip380From0.certified 2 (by decide +kernel)⟩

def strip380Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(761/1680), (127/280)⟩, ⟨(1/16), (1/8)⟩, strip380From0.certified 3 (by decide +kernel)⟩

def strip380Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(19/42), (3041/6720)⟩, ⟨(1/8), (9/64)⟩, strip380From0.certified 4 (by decide +kernel)⟩

def strip380Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(3041/6720), (507/1120)⟩, ⟨(1/8), (9/64)⟩, strip380From0.certified 5 (by decide +kernel)⟩

def strip380Cell6 : CountRectangle :=
  ⟨6, 7, ⟨(19/42), (507/1120)⟩, ⟨(-55/64), (-27/32)⟩, strip380From0.certified 6 (by decide +kernel)⟩

def strip380Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(507/1120), (3043/6720)⟩, ⟨(1/8), (9/64)⟩, strip380From0.certified 7 (by decide +kernel)⟩

def strip380Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(3043/6720), (761/1680)⟩, ⟨(1/8), (9/64)⟩, strip380From0.certified 8 (by decide +kernel)⟩

def strip380Cell9 : CountRectangle :=
  ⟨9, 7, ⟨(507/1120), (761/1680)⟩, ⟨(-55/64), (-27/32)⟩, strip380From0.certified 9 (by decide +kernel)⟩

def strip380Cell10 : CountRectangle :=
  ⟨10, 7, ⟨(19/42), (761/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip380From0.certified 10 (by decide +kernel)⟩

def strip380Cell11 : CountRectangle :=
  ⟨11, 7, ⟨(761/1680), (1523/3360)⟩, ⟨(-7/8), (-27/32)⟩, strip380From0.certified 11 (by decide +kernel)⟩

def strip380Cell12 : CountRectangle :=
  ⟨12, 7, ⟨(1523/3360), (127/280)⟩, ⟨(-7/8), (-27/32)⟩, strip380From0.certified 12 (by decide +kernel)⟩

def strip380Cell13 : CountRectangle :=
  ⟨13, 7, ⟨(761/1680), (127/280)⟩, ⟨(-27/32), (-13/16)⟩, strip380From0.certified 13 (by decide +kernel)⟩

def strip380Cell14 : CountRectangle :=
  ⟨14, 7, ⟨(19/42), (127/280)⟩, ⟨(-13/16), (-3/4)⟩, strip380From0.certified 14 (by decide +kernel)⟩

def strip380Cell15 : CountRectangle :=
  ⟨15, 7, ⟨(19/42), (127/280)⟩, ⟨(-3/4), (-1/2)⟩, strip380From0.certified 15 (by decide +kernel)⟩

def strip380Cell16 : CountRectangle :=
  ⟨16, 7, ⟨(19/42), (127/280)⟩, ⟨(-1/2), (-1/4)⟩, strip380From16.certified 0 (by decide +kernel)⟩

def strip380Cell17 : CountRectangle :=
  ⟨17, 7, ⟨(19/42), (127/280)⟩, ⟨(-1/4), 0⟩, strip380From16.certified 1 (by decide +kernel)⟩

def strip380Cell18 : CountRectangle :=
  ⟨18, 7, ⟨(19/42), (127/280)⟩, ⟨0, (1/4)⟩, strip380From16.certified 2 (by decide +kernel)⟩

def strip380Cell19 : CountRectangle :=
  ⟨19, 7, ⟨(19/42), (127/280)⟩, ⟨(1/4), (1/2)⟩, strip380From16.certified 3 (by decide +kernel)⟩

def strip380Cell20 : CountRectangle :=
  ⟨20, 8, ⟨(19/42), (127/280)⟩, ⟨(-1/2), 0⟩, strip380From16.certified 4 (by decide +kernel)⟩

def strip380Box0 : CountCover :=
  ⟨⟨⟨(19/42), (127/280)⟩, ⟨(-189399/100000), (18423/10000)⟩, (16479/100000), (44949/50000), (25219/50000), (32611/50000), (13403/100000), (16479/100000), (405199668271/400000000000), ⟨(4977272609/10000000000), (1017507519/2000000000)⟩, ⟨(-192714906591081/200000000000000), (18745541022537/20000000000000)⟩⟩,
   [⟨⟨(19/42), (3041/6720)⟩, [strip380Cell0, strip380Cell1, strip380Cell2, strip380Cell4, strip380Cell6, strip380Cell10, strip380Cell14, strip380Cell15, strip380Cell16, strip380Cell17, strip380Cell18, strip380Cell19, strip380Cell20]⟩,
    ⟨⟨(3041/6720), (507/1120)⟩, [strip380Cell0, strip380Cell1, strip380Cell2, strip380Cell5, strip380Cell6, strip380Cell10, strip380Cell14, strip380Cell15, strip380Cell16, strip380Cell17, strip380Cell18, strip380Cell19, strip380Cell20]⟩,
    ⟨⟨(507/1120), (3043/6720)⟩, [strip380Cell0, strip380Cell1, strip380Cell2, strip380Cell7, strip380Cell9, strip380Cell10, strip380Cell14, strip380Cell15, strip380Cell16, strip380Cell17, strip380Cell18, strip380Cell19, strip380Cell20]⟩,
    ⟨⟨(3043/6720), (761/1680)⟩, [strip380Cell0, strip380Cell1, strip380Cell2, strip380Cell8, strip380Cell9, strip380Cell10, strip380Cell14, strip380Cell15, strip380Cell16, strip380Cell17, strip380Cell18, strip380Cell19, strip380Cell20]⟩,
    ⟨⟨(761/1680), (1523/3360)⟩, [strip380Cell0, strip380Cell1, strip380Cell3, strip380Cell11, strip380Cell13, strip380Cell14, strip380Cell15, strip380Cell16, strip380Cell17, strip380Cell18, strip380Cell19, strip380Cell20]⟩,
    ⟨⟨(1523/3360), (127/280)⟩, [strip380Cell0, strip380Cell1, strip380Cell3, strip380Cell12, strip380Cell13, strip380Cell14, strip380Cell15, strip380Cell16, strip380Cell17, strip380Cell18, strip380Cell19, strip380Cell20]⟩]⟩

theorem strip380Box0_checked : strip380Box0.check 15 = true := by decide +kernel

def strip380Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip380Box0, strip380Box0_checked⟩]

end Sharp.Step15.CountPlacement
