module

public import Step16.Cover.Strip271

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip271Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(271/840), (34/105)⟩, ⟨(1/4), (1/2)⟩, strip271From0.certified 0 (by decide +kernel)⟩

def strip271Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(271/840), (34/105)⟩, ⟨(-1/2), 0⟩, strip271From0.certified 1 (by decide +kernel)⟩

def strip271Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(271/840), (34/105)⟩, ⟨(-1/2), 0⟩, strip271From0.certified 2 (by decide +kernel)⟩

def strip271Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(271/840), (181/560)⟩, ⟨0, (1/16)⟩, strip271From0.certified 3 (by decide +kernel)⟩

def strip271Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(181/560), (34/105)⟩, ⟨0, (1/16)⟩, strip271From0.certified 4 (by decide +kernel)⟩

def strip271Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(271/840), (181/560)⟩, ⟨(1/16), (3/32)⟩, strip271From0.certified 5 (by decide +kernel)⟩

def strip271Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(271/840), (31/96)⟩, ⟨(3/32), (1/8)⟩, strip271From0.certified 6 (by decide +kernel)⟩

def strip271Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(31/96), (181/560)⟩, ⟨(3/32), (1/8)⟩, strip271From0.certified 7 (by decide +kernel)⟩

def strip271Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(181/560), (34/105)⟩, ⟨(1/16), (3/32)⟩, strip271From0.certified 8 (by decide +kernel)⟩

def strip271Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(181/560), (1087/3360)⟩, ⟨(3/32), (1/8)⟩, strip271From0.certified 9 (by decide +kernel)⟩

def strip271Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(1087/3360), (34/105)⟩, ⟨(3/32), (1/8)⟩, strip271From0.certified 10 (by decide +kernel)⟩

def strip271Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(271/840), (31/96)⟩, ⟨(1/8), (5/32)⟩, strip271From0.certified 11 (by decide +kernel)⟩

def strip271Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(31/96), (181/560)⟩, ⟨(1/8), (5/32)⟩, strip271From0.certified 12 (by decide +kernel)⟩

def strip271Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(271/840), (31/96)⟩, ⟨(5/32), (3/16)⟩, strip271From0.certified 13 (by decide +kernel)⟩

def strip271Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(31/96), (181/560)⟩, ⟨(5/32), (3/16)⟩, strip271From0.certified 14 (by decide +kernel)⟩

def strip271Cell15 : CountRectangle :=
  ⟨15, 5, ⟨(181/560), (1087/3360)⟩, ⟨(1/8), (5/32)⟩, strip271From0.certified 15 (by decide +kernel)⟩

def strip271Cell16 : CountRectangle :=
  ⟨16, 5, ⟨(1087/3360), (34/105)⟩, ⟨(1/8), (5/32)⟩, strip271From16.certified 0 (by decide +kernel)⟩

def strip271Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(181/560), (1087/3360)⟩, ⟨(5/32), (3/16)⟩, strip271From16.certified 1 (by decide +kernel)⟩

def strip271Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(1087/3360), (34/105)⟩, ⟨(5/32), (3/16)⟩, strip271From16.certified 2 (by decide +kernel)⟩

def strip271Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(271/840), (34/105)⟩, ⟨(-13/16), (-3/4)⟩, strip271From16.certified 3 (by decide +kernel)⟩

def strip271Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(271/840), (34/105)⟩, ⟨(-3/4), (-1/2)⟩, strip271From16.certified 4 (by decide +kernel)⟩

def strip271Cell21 : CountRectangle :=
  ⟨21, 5, ⟨(271/840), (34/105)⟩, ⟨0, (1/2)⟩, strip271From16.certified 5 (by decide +kernel)⟩

def strip271Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(271/840), (34/105)⟩, ⟨(-1/2), 0⟩, strip271From16.certified 6 (by decide +kernel)⟩

def strip271Box0 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(-158519/100000), (-3839/5000)⟩, (15093/100000), (11359/12500), (10553/25000), (65507/100000), (15093/100000), (11217/100000), (630641966177/525000000000), ⟨(4674783393/10000000000), (2389508533/5000000000)⟩, ⟨(-378782503142627/500000000000000), (-17946493445727/50000000000000)⟩⟩,
   [⟨⟨(271/840), (34/105)⟩, [strip271Cell0, strip271Cell1]⟩]⟩

theorem strip271Box0_checked : strip271Box0.check 16 = true := by decide +kernel

def strip271Box1 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(-76781/100000), (36433/100000)⟩, (3637/20000), (5559/6250), (44389/100000), (33801/50000), (3637/20000), (424/3125), (630641966177/525000000000), ⟨(4674783393/10000000000), (4799193069/10000000000)⟩, ⟨(-368486843030889/1000000000000000), (174849001082877/1000000000000000)⟩⟩,
   [⟨⟨(271/840), (31/96)⟩, [strip271Cell2, strip271Cell3, strip271Cell5, strip271Cell6, strip271Cell11, strip271Cell13, strip271Cell19, strip271Cell20]⟩,
    ⟨⟨(31/96), (181/560)⟩, [strip271Cell2, strip271Cell3, strip271Cell5, strip271Cell7, strip271Cell12, strip271Cell14, strip271Cell19, strip271Cell20]⟩,
    ⟨⟨(181/560), (1087/3360)⟩, [strip271Cell2, strip271Cell4, strip271Cell8, strip271Cell9, strip271Cell15, strip271Cell17, strip271Cell19, strip271Cell20]⟩,
    ⟨⟨(1087/3360), (34/105)⟩, [strip271Cell2, strip271Cell4, strip271Cell8, strip271Cell10, strip271Cell16, strip271Cell18, strip271Cell19, strip271Cell20]⟩]⟩

theorem strip271Box1_checked : strip271Box1.check 16 = true := by decide +kernel

def strip271Box2 : CountCover :=
  ⟨⟨⟨(271/840), (34/105)⟩, ⟨(2277/6250), (120833/100000)⟩, (1137/10000), (93053/100000), (19137/50000), (30757/50000), (1137/10000), (8561/100000), (630641966177/525000000000), ⟨(4674783393/10000000000), (2377305019/5000000000)⟩, ⟨(10644481785861/62500000000000), (287256897360827/500000000000000)⟩⟩,
   [⟨⟨(271/840), (34/105)⟩, [strip271Cell21, strip271Cell22]⟩]⟩

theorem strip271Box2_checked : strip271Box2.check 16 = true := by decide +kernel

def strip271Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip271Box0, strip271Box0_checked⟩,
   ⟨strip271Box1, strip271Box1_checked⟩,
   ⟨strip271Box2, strip271Box2_checked⟩]

end Sharp.Step16.CountPlacement
