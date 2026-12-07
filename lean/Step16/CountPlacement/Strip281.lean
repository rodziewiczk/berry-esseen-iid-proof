module

public import Step16.Cover.Strip281

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip281Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 0 (by decide +kernel)⟩

def strip281Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(8377184535467/25000000000000), (47/140)⟩, ⟨0, (1/4)⟩, strip281From0.certified 1 (by decide +kernel)⟩

def strip281Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(281/840), (2684507104608369/8000000000000000)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 2 (by decide +kernel)⟩

def strip281Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(281/840), (47/140)⟩, ⟨0, (1/8)⟩, strip281From0.certified 3 (by decide +kernel)⟩

def strip281Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(281/840), (563/1680)⟩, ⟨(1/8), (3/16)⟩, strip281From0.certified 4 (by decide +kernel)⟩

def strip281Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(563/1680), (47/140)⟩, ⟨(1/8), (3/16)⟩, strip281From0.certified 5 (by decide +kernel)⟩

def strip281Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(281/840), (47/140)⟩, ⟨(3/16), (1/4)⟩, strip281From0.certified 6 (by decide +kernel)⟩

def strip281Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(281/840), (47/140)⟩, ⟨(1/4), (1/2)⟩, strip281From0.certified 7 (by decide +kernel)⟩

def strip281Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 8 (by decide +kernel)⟩

def strip281Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(281/840), (2684808202053579/8000000000000000)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 9 (by decide +kernel)⟩

def strip281Cell10 : CountRectangle :=
  ⟨10, 5, ⟨(281/840), (47/140)⟩, ⟨0, (1/16)⟩, strip281From0.certified 10 (by decide +kernel)⟩

def strip281Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(281/840), (563/1680)⟩, ⟨(1/16), (1/8)⟩, strip281From0.certified 11 (by decide +kernel)⟩

def strip281Cell12 : CountRectangle :=
  ⟨12, 5, ⟨(563/1680), (47/140)⟩, ⟨(1/16), (1/8)⟩, strip281From0.certified 12 (by decide +kernel)⟩

def strip281Cell13 : CountRectangle :=
  ⟨13, 5, ⟨(281/840), (75/224)⟩, ⟨(1/8), (5/32)⟩, strip281From0.certified 13 (by decide +kernel)⟩

def strip281Cell14 : CountRectangle :=
  ⟨14, 5, ⟨(75/224), (563/1680)⟩, ⟨(1/8), (5/32)⟩, strip281From0.certified 14 (by decide +kernel)⟩

def strip281Cell15 : CountRectangle :=
  ⟨15, 6, ⟨(281/840), (75/224)⟩, ⟨(-27/32), (-13/16)⟩, strip281From0.certified 15 (by decide +kernel)⟩

def strip281Cell16 : CountRectangle :=
  ⟨16, 6, ⟨(75/224), (563/1680)⟩, ⟨(-27/32), (-13/16)⟩, strip281From16.certified 0 (by decide +kernel)⟩

def strip281Cell17 : CountRectangle :=
  ⟨17, 5, ⟨(563/1680), (161/480)⟩, ⟨(1/8), (5/32)⟩, strip281From16.certified 1 (by decide +kernel)⟩

def strip281Cell18 : CountRectangle :=
  ⟨18, 5, ⟨(161/480), (47/140)⟩, ⟨(1/8), (5/32)⟩, strip281From16.certified 2 (by decide +kernel)⟩

def strip281Cell19 : CountRectangle :=
  ⟨19, 6, ⟨(563/1680), (161/480)⟩, ⟨(-27/32), (-13/16)⟩, strip281From16.certified 3 (by decide +kernel)⟩

def strip281Cell20 : CountRectangle :=
  ⟨20, 6, ⟨(161/480), (47/140)⟩, ⟨(-27/32), (-13/16)⟩, strip281From16.certified 4 (by decide +kernel)⟩

def strip281Cell21 : CountRectangle :=
  ⟨21, 6, ⟨(281/840), (47/140)⟩, ⟨(-13/16), (-3/4)⟩, strip281From16.certified 5 (by decide +kernel)⟩

def strip281Cell22 : CountRectangle :=
  ⟨22, 6, ⟨(281/840), (47/140)⟩, ⟨(-3/4), (-1/2)⟩, strip281From16.certified 6 (by decide +kernel)⟩

def strip281Cell23 : CountRectangle :=
  ⟨23, 6, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From16.certified 7 (by decide +kernel)⟩

def strip281Cell24 : CountRectangle :=
  ⟨24, 6, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From16.certified 8 (by decide +kernel)⟩

def strip281Box0 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(-152917/100000), (-19149/25000)⟩, (12917/100000), (11497/12500), (9883/25000), (3077/5000), (12917/100000), (5061/50000), (821163124249/700000000000), ⟨(29488983/62500000), (2403556371/5000000000)⟩, ⟨(-367544629584207/500000000000000), (-564684535467/1562500000000)⟩⟩,
   [⟨⟨(281/840), (8377184535467/25000000000000)⟩, [strip281Cell0]⟩,
    ⟨⟨(8377184535467/25000000000000), (47/140)⟩, [strip281Cell0, strip281Cell1]⟩]⟩

theorem strip281Box0_checked : strip281Box0.check 16 = true := by decide +kernel

def strip281Box1 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(-76597/100000), (9139/25000)⟩, (14533/100000), (90921/100000), (20269/50000), (2511/4000), (14533/100000), (467/4000), (821163124249/700000000000), ⟨(29488983/62500000), (2408803277/5000000000)⟩, ⟨(-184507104608369/500000000000000), (22014053148503/125000000000000)⟩⟩,
   [⟨⟨(281/840), (563/1680)⟩, [strip281Cell2, strip281Cell3, strip281Cell4, strip281Cell6, strip281Cell7, strip281Cell8]⟩,
    ⟨⟨(563/1680), (2684507104608369/8000000000000000)⟩, [strip281Cell2, strip281Cell3, strip281Cell5, strip281Cell6, strip281Cell7, strip281Cell8]⟩,
    ⟨⟨(2684507104608369/8000000000000000), (47/140)⟩, [strip281Cell3, strip281Cell5, strip281Cell6, strip281Cell7, strip281Cell8]⟩]⟩

theorem strip281Box1_checked : strip281Box1.check 16 = true := by decide +kernel

def strip281Box2 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(-76597/100000), (9139/25000)⟩, (7873/50000), (18043/20000), (4143/10000), (31807/50000), (7873/50000), (2451/20000), (821163124249/700000000000), ⟨(29488983/62500000), (2412734207/5000000000)⟩, ⟨(-184808202053579/500000000000000), (22049977917773/125000000000000)⟩⟩,
   [⟨⟨(281/840), (75/224)⟩, [strip281Cell9, strip281Cell10, strip281Cell11, strip281Cell13, strip281Cell15, strip281Cell21, strip281Cell22, strip281Cell23]⟩,
    ⟨⟨(75/224), (563/1680)⟩, [strip281Cell9, strip281Cell10, strip281Cell11, strip281Cell14, strip281Cell16, strip281Cell21, strip281Cell22, strip281Cell23]⟩,
    ⟨⟨(563/1680), (161/480)⟩, [strip281Cell9, strip281Cell10, strip281Cell12, strip281Cell17, strip281Cell19, strip281Cell21, strip281Cell22, strip281Cell23]⟩,
    ⟨⟨(161/480), (2684808202053579/8000000000000000)⟩, [strip281Cell9, strip281Cell10, strip281Cell12, strip281Cell18, strip281Cell20, strip281Cell21, strip281Cell22, strip281Cell23]⟩,
    ⟨⟨(2684808202053579/8000000000000000), (47/140)⟩, [strip281Cell10, strip281Cell12, strip281Cell18, strip281Cell20, strip281Cell21, strip281Cell22, strip281Cell23]⟩]⟩

theorem strip281Box2_checked : strip281Box2.check 16 = true := by decide +kernel

def strip281Box3 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(7311/20000), (114287/100000)⟩, (2011/20000), (23419/25000), (18213/50000), (58477/100000), (2011/20000), (3983/50000), (821163124249/700000000000), ⟨(29488983/62500000), (957694271/2000000000)⟩, ⟨(215593954713/1250000000000), (109452005149777/200000000000000)⟩⟩,
   [⟨⟨(281/840), (47/140)⟩, [strip281Cell24]⟩]⟩

theorem strip281Box3_checked : strip281Box3.check 16 = true := by decide +kernel

def strip281Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip281Box0, strip281Box0_checked⟩,
   ⟨strip281Box1, strip281Box1_checked⟩,
   ⟨strip281Box2, strip281Box2_checked⟩,
   ⟨strip281Box3, strip281Box3_checked⟩]

end Sharp.Step16.CountPlacement
