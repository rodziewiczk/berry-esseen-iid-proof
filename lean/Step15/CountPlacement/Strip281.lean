module

public import Step15.Cover.Strip281

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip281Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(281/840), (47/140)⟩, ⟨(-3/4), (-1/2)⟩, strip281From0.certified 0 (by decide +kernel)⟩

def strip281Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 1 (by decide +kernel)⟩

def strip281Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(281/840), (47/140)⟩, ⟨(-1/2), (-1/4)⟩, strip281From0.certified 2 (by decide +kernel)⟩

def strip281Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(281/840), (47/140)⟩, ⟨(-1/4), 0⟩, strip281From0.certified 3 (by decide +kernel)⟩

def strip281Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(281/840), (563/1680)⟩, ⟨0, (1/16)⟩, strip281From0.certified 4 (by decide +kernel)⟩

def strip281Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(563/1680), (47/140)⟩, ⟨0, (1/16)⟩, strip281From0.certified 5 (by decide +kernel)⟩

def strip281Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(281/840), (563/1680)⟩, ⟨(1/16), (1/8)⟩, strip281From0.certified 6 (by decide +kernel)⟩

def strip281Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(563/1680), (47/140)⟩, ⟨(1/16), (1/8)⟩, strip281From0.certified 7 (by decide +kernel)⟩

def strip281Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(281/840), (563/1680)⟩, ⟨(1/8), (3/16)⟩, strip281From0.certified 8 (by decide +kernel)⟩

def strip281Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(563/1680), (47/140)⟩, ⟨(1/8), (3/16)⟩, strip281From0.certified 9 (by decide +kernel)⟩

def strip281Cell10 : CountRectangle :=
  ⟨10, 6, ⟨(281/840), (47/140)⟩, ⟨(-13/16), (-3/4)⟩, strip281From0.certified 10 (by decide +kernel)⟩

def strip281Cell11 : CountRectangle :=
  ⟨11, 5, ⟨(281/840), (47/140)⟩, ⟨0, (1/2)⟩, strip281From0.certified 11 (by decide +kernel)⟩

def strip281Cell12 : CountRectangle :=
  ⟨12, 6, ⟨(281/840), (47/140)⟩, ⟨(-1/2), 0⟩, strip281From0.certified 12 (by decide +kernel)⟩

def strip281Box0 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(-78889/50000), (-7727/10000)⟩, (643/4000), (89397/100000), (43783/100000), (16603/25000), (643/4000), (12487/100000), (821163124249/700000000000), ⟨(29488983/62500000), (4834530699/10000000000)⟩, ⟨(-381391292313411/500000000000000), (-227861371641/625000000000)⟩⟩,
   [⟨⟨(281/840), (47/140)⟩, [strip281Cell0, strip281Cell1]⟩]⟩

theorem strip281Box0_checked : strip281Box0.check 15 = true := by decide +kernel

def strip281Box1 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(-77271/100000), (20041/50000)⟩, (3861/20000), (17451/20000), (9227/20000), (13767/20000), (3861/20000), (14973/100000), (821163124249/700000000000), ⟨(29488983/62500000), (971349997/2000000000)⟩, ⟨(-75057185618187/200000000000000), (19466825289877/100000000000000)⟩⟩,
   [⟨⟨(281/840), (563/1680)⟩, [strip281Cell2, strip281Cell3, strip281Cell4, strip281Cell6, strip281Cell8, strip281Cell10]⟩,
    ⟨⟨(563/1680), (47/140)⟩, [strip281Cell2, strip281Cell3, strip281Cell5, strip281Cell7, strip281Cell9, strip281Cell10]⟩]⟩

theorem strip281Box1_checked : strip281Box1.check 15 = true := by decide +kernel

def strip281Box2 : CountCover :=
  ⟨⟨⟨(281/840), (47/140)⟩, ⟨(40081/100000), (121741/100000)⟩, (2333/20000), (11533/12500), (19569/50000), (61323/100000), (2333/20000), (4583/50000), (821163124249/700000000000), ⟨(29488983/62500000), (2402014107/5000000000)⟩, ⟨(1181947927623/6250000000000), (292423599400287/500000000000000)⟩⟩,
   [⟨⟨(281/840), (47/140)⟩, [strip281Cell11, strip281Cell12]⟩]⟩

theorem strip281Box2_checked : strip281Box2.check 15 = true := by decide +kernel

def strip281Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip281Box0, strip281Box0_checked⟩,
   ⟨strip281Box1, strip281Box1_checked⟩,
   ⟨strip281Box2, strip281Box2_checked⟩]

end Sharp.Step15.CountPlacement
