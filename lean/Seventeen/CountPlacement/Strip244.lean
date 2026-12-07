module

public import Seventeen.Cover.Strip244

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip244Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(61/210), (309721046182057/1062500000000000)⟩, ⟨(1/8), (3/16)⟩, strip244From0.certified 0 (by decide +kernel)⟩

def strip244Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(61/210), (7/24)⟩, ⟨(-13/16), (-3/4)⟩, strip244From0.certified 1 (by decide +kernel)⟩

def strip244Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(61/210), (7/24)⟩, ⟨(-3/4), (-1/2)⟩, strip244From0.certified 2 (by decide +kernel)⟩

def strip244Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 3 (by decide +kernel)⟩

def strip244Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/2), (-1/4)⟩, strip244From0.certified 4 (by decide +kernel)⟩

def strip244Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(61/210), (7/24)⟩, ⟨(-1/4), 0⟩, strip244From0.certified 5 (by decide +kernel)⟩

def strip244Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(61/210), (7/24)⟩, ⟨0, (1/4)⟩, strip244From0.certified 6 (by decide +kernel)⟩

def strip244Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(61/210), (7/24)⟩, ⟨0, (1/2)⟩, strip244From0.certified 7 (by decide +kernel)⟩

def strip244Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(61/210), (7/24)⟩, ⟨(-1/2), 0⟩, strip244From0.certified 8 (by decide +kernel)⟩

def strip244Box0 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-10321/6250), (-76213/100000)⟩, (3303/20000), (9119/10000), (1401/3125), (70441/100000), (3303/20000), (10727/100000), (8870785926391466592711425711111570663595237215050306493063409/6930554176490750426207562480062546037303216250296560000000000), ⟨(4539821287/10000000000), (4650934617/10000000000)⟩, ⟨(-48002296182057/62500000000000), (-345993399746131/1000000000000000)⟩⟩,
   [⟨⟨(61/210), (309721046182057/1062500000000000)⟩, [strip244Cell0, strip244Cell1, strip244Cell2, strip244Cell3]⟩,
    ⟨⟨(309721046182057/1062500000000000), (7/24)⟩, [strip244Cell1, strip244Cell2, strip244Cell3]⟩]⟩

theorem strip244Box0_checked : strip244Box0.check 17 = true := by decide +kernel

def strip244Box1 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(-38107/50000), (877/2500)⟩, (19549/100000), (89489/100000), (46927/100000), (14343/20000), (19549/100000), (1281/10000), (90909053849012378119791352572974940876232131386509843376089/71147335453063846918884100970547186489672284590900000000000), ⟨(4539821287/10000000000), (2335040867/5000000000)⟩, ⟨(-88981402318769/250000000000000), (2047830840359/12500000000000)⟩⟩,
   [⟨⟨(61/210), (7/24)⟩, [strip244Cell4, strip244Cell5, strip244Cell6]⟩]⟩

theorem strip244Box1_checked : strip244Box1.check 17 = true := by decide +kernel

def strip244Box2 : CountCover :=
  ⟨⟨⟨(61/210), (7/24)⟩, ⟨(35079/100000), (65693/50000)⟩, (3181/25000), (23291/25000), (8169/20000), (66541/100000), (3181/25000), (4173/50000), (455020306643548342813806536510034426847984356607/354361393001040282185016593899478295195000000000), ⟨(4539821287/10000000000), (4626898833/10000000000)⟩, ⟨(159252390926673/1000000000000000), (303954865036269/500000000000000)⟩⟩,
   [⟨⟨(61/210), (7/24)⟩, [strip244Cell7, strip244Cell8]⟩]⟩

theorem strip244Box2_checked : strip244Box2.check 17 = true := by decide +kernel

def strip244Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip244Box0, strip244Box0_checked⟩,
   ⟨strip244Box1, strip244Box1_checked⟩,
   ⟨strip244Box2, strip244Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
