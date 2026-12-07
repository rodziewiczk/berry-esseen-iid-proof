module

public import Eighteen.Cover.Strip244

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Eighteen.CountPlacement

open Sharp.Eighteen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip244Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From0.certified 0 (by decide +kernel)⟩

def strip244Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), (-3/8)⟩, strip244From0.certified 1 (by decide +kernel)⟩

def strip244Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/8), (-1/4)⟩, strip244From0.certified 2 (by decide +kernel)⟩

def strip244Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/4), 0⟩, strip244From0.certified 3 (by decide +kernel)⟩

def strip244Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 4 (by decide +kernel)⟩

def strip244Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(61/210), (7/24)⟩, ⟨0, (1/8)⟩, strip244From0.certified 5 (by decide +kernel)⟩

def strip244Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(61/210), (7/24)⟩, ⟨(1/8), (1/4)⟩, strip244From0.certified 6 (by decide +kernel)⟩

def strip244Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(61/210), (7/24)⟩, ⟨(1/4), (1/2)⟩, strip244From0.certified 7 (by decide +kernel)⟩

def strip244Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(61/210), (7/24)⟩, ⟨0, (1/2)⟩, strip244From0.certified 8 (by decide +kernel)⟩

def strip244Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 9 (by decide +kernel)⟩

def strip244Box0 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-36849/20000), (-75957/100000)⟩, (11433/50000), (17687/20000), (987/2000), (18699/25000), (11433/50000), (14653/100000), (2359798423571031647647737695692133089374018261679695588155447/1854389001261820379463855221884018581084073775923680000000000), ⟨(4539821287/10000000000), (2341476861/5000000000)⟩, ⟨(-86281080850989/100000000000000), (-344831205496659/1000000000000000)⟩⟩,
   [⟨⟨(61/210), (7/24)⟩, [strip244Cell0, strip244Cell1, strip244Cell2, strip244Cell3]⟩]⟩

theorem strip244Box0_checked : strip244Box0.check 18 = true := by decide +kernel

def strip244Box1 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-37979/50000), (3233/10000)⟩, (16587/100000), (11449/12500), (42901/100000), (16933/25000), (16587/100000), (10807/100000), (791038452676603161611707350883437609960437126270749173164931/617372148287517188712274603100881209300109800788240000000000), ⟨(4539821287/10000000000), (4645559409/10000000000)⟩, ⟨(-176433700794411/500000000000000), (15019093569297/100000000000000)⟩⟩,
   [⟨⟨(61/210), (7/24)⟩, [strip244Cell4, strip244Cell5, strip244Cell6, strip244Cell7]⟩]⟩

theorem strip244Box1_checked : strip244Box1.check 18 = true := by decide +kernel

def strip244Box2 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(32329/100000), (32751/25000)⟩, (12153/100000), (46947/50000), (4031/10000), (16429/25000), (12153/100000), (7967/100000), (669464131892162808365674746151792453434132221641729/521292770946540758844379182006989102315760000000000), ⟨(4539821287/10000000000), (923794109/2000000000)⟩, ⟨(146767882387423/1000000000000000), (30255180863859/50000000000000)⟩⟩,
   [⟨⟨(61/210), (7/24)⟩, [strip244Cell8, strip244Cell9]⟩]⟩

theorem strip244Box2_checked : strip244Box2.check 18 = true := by decide +kernel

def strip244Boxes : List {c : CountCover // c.check 18 = true} :=
  [⟨strip244Box0, strip244Box0_checked⟩,
   ⟨strip244Box1, strip244Box1_checked⟩,
   ⟨strip244Box2, strip244Box2_checked⟩]

end Sharp.Eighteen.CountPlacement
