module

public import Eighteen.Cover.Strip236

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip236Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(59/210), (9/32)⟩, ⟨(3/16), (7/32)⟩, strip236From0.certified 0 (by decide +kernel)⟩

def strip236Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(9/32), (473/1680)⟩, ⟨(3/16), (7/32)⟩, strip236From0.certified 1 (by decide +kernel)⟩

def strip236Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(59/210), (9/32)⟩, ⟨(-25/32), (-3/4)⟩, strip236From0.certified 2 (by decide +kernel)⟩

def strip236Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(9/32), (473/1680)⟩, ⟨(-25/32), (-3/4)⟩, strip236From0.certified 3 (by decide +kernel)⟩

def strip236Cell4 : CountRectangle :=
  ⟨4, 4, ⟨(473/1680), (5075665300517131/18000000000000000)⟩, ⟨(3/16), (7/32)⟩, strip236From0.certified 4 (by decide +kernel)⟩

def strip236Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(473/1680), (79/280)⟩, ⟨(-25/32), (-3/4)⟩, strip236From0.certified 5 (by decide +kernel)⟩

def strip236Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(59/210), (473/1680)⟩, ⟨(-3/4), (-11/16)⟩, strip236From0.certified 6 (by decide +kernel)⟩

def strip236Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(473/1680), (79/280)⟩, ⟨(-3/4), (-11/16)⟩, strip236From0.certified 7 (by decide +kernel)⟩

def strip236Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(59/210), (79/280)⟩, ⟨(-11/16), (-5/8)⟩, strip236From0.certified 8 (by decide +kernel)⟩

def strip236Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(59/210), (79/280)⟩, ⟨(-5/8), (-1/2)⟩, strip236From0.certified 9 (by decide +kernel)⟩

def strip236Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), (-3/8)⟩, strip236From0.certified 10 (by decide +kernel)⟩

def strip236Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(59/210), (473/1680)⟩, ⟨(-3/8), (-5/16)⟩, strip236From0.certified 11 (by decide +kernel)⟩

def strip236Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(473/1680), (79/280)⟩, ⟨(-3/8), (-5/16)⟩, strip236From0.certified 12 (by decide +kernel)⟩

def strip236Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(59/210), (79/280)⟩, ⟨(-5/16), (-1/4)⟩, strip236From0.certified 13 (by decide +kernel)⟩

def strip236Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From0.certified 14 (by decide +kernel)⟩

def strip236Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(59/210), (79/280)⟩, ⟨0, (1/4)⟩, strip236From0.certified 15 (by decide +kernel)⟩

def strip236Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(59/210), (79/280)⟩, ⟨0, (1/4)⟩, strip236From16.certified 0 (by decide +kernel)⟩

def strip236Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(59/210), (79/280)⟩, ⟨(1/4), (1/2)⟩, strip236From16.certified 1 (by decide +kernel)⟩

def strip236Cell18 : CountRectangle :=
  ⟨18, 6, ⟨(59/210), (79/280)⟩, ⟨(-1/2), 0⟩, strip236From16.certified 2 (by decide +kernel)⟩

def strip236Box0 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-184441/100000), (-15221/20000)⟩, (23969/100000), (88067/100000), (51427/100000), (7737/10000), (23969/100000), (14761/100000), (997116587049908398883005480504139613031734501824946089973/769122682227685536070168923955606366981619077396484375000), ⟨(4494642817/10000000000), (4646013091/10000000000)⟩, ⟨(-856915300517131/1000000000000000), (-68412958317557/200000000000000)⟩⟩,
   [⟨⟨(59/210), (9/32)⟩, [strip236Cell0, strip236Cell2, strip236Cell6, strip236Cell8, strip236Cell9, strip236Cell10, strip236Cell11, strip236Cell13]⟩,
    ⟨⟨(9/32), (473/1680)⟩, [strip236Cell1, strip236Cell3, strip236Cell6, strip236Cell8, strip236Cell9, strip236Cell10, strip236Cell11, strip236Cell13]⟩,
    ⟨⟨(473/1680), (5075665300517131/18000000000000000)⟩, [strip236Cell4, strip236Cell5, strip236Cell7, strip236Cell8, strip236Cell9, strip236Cell10, strip236Cell12, strip236Cell13]⟩,
    ⟨⟨(5075665300517131/18000000000000000), (79/280)⟩, [strip236Cell5, strip236Cell7, strip236Cell8, strip236Cell9, strip236Cell10, strip236Cell12, strip236Cell13]⟩]⟩

theorem strip236Box0_checked : strip236Box0.check 18 = true := by decide +kernel

def strip236Box1 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(-38053/50000), (32231/100000)⟩, (8637/50000), (91417/100000), (44523/100000), (69691/100000), (8637/50000), (10797/100000), (3776224759132067218283742846803351371128425354805822291/2888035933315985188570141643496550613916678518886718750), ⟨(4494642817/10000000000), (575726351/1250000000)⟩, ⟨(-21908114834603/62500000000000), (18556236019081/125000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell14, strip236Cell15]⟩]⟩

theorem strip236Box1_checked : strip236Box1.check 18 = true := by decide +kernel

def strip236Box2 : CountCover :=
  ⟨⟨⟨(59/210), (79/280)⟩, ⟨(3223/10000), (140567/100000)⟩, (13937/100000), (4659/5000), (21767/50000), (69197/100000), (13937/100000), (8707/100000), (77196889059283879131820102723847132978692842139269/58978825738720564575552755699346316992671875000000), ⟨(4494642817/10000000000), (2292820551/5000000000)⟩, ⟨(14486233799191/100000000000000), (322294906392417/500000000000000)⟩⟩,
   [⟨⟨(59/210), (79/280)⟩, [strip236Cell16, strip236Cell17, strip236Cell18]⟩]⟩

theorem strip236Box2_checked : strip236Box2.check 18 = true := by decide +kernel

def strip236Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip236Box0, strip236Box0_checked⟩,
   ⟨strip236Box1, strip236Box1_checked⟩,
   ⟨strip236Box2, strip236Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
