module

public import Seventeen.Cover.Strip241

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip241Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(241/840), (122421062304821/425000000000000)⟩, ⟨0, (1/8)⟩, strip241From0.certified 0 (by decide +kernel)⟩

def strip241Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(241/840), (121/420)⟩, ⟨(1/8), (3/16)⟩, strip241From0.certified 1 (by decide +kernel)⟩

def strip241Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(241/840), (121/420)⟩, ⟨(-13/16), (-3/4)⟩, strip241From0.certified 2 (by decide +kernel)⟩

def strip241Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(241/840), (121/420)⟩, ⟨(-3/4), (-1/2)⟩, strip241From0.certified 3 (by decide +kernel)⟩

def strip241Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 4 (by decide +kernel)⟩

def strip241Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/2), (-1/4)⟩, strip241From0.certified 5 (by decide +kernel)⟩

def strip241Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(241/840), (121/420)⟩, ⟨(-1/4), 0⟩, strip241From0.certified 6 (by decide +kernel)⟩

def strip241Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(241/840), (121/420)⟩, ⟨0, (1/4)⟩, strip241From0.certified 7 (by decide +kernel)⟩

def strip241Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(241/840), (121/420)⟩, ⟨0, (1/2)⟩, strip241From0.certified 8 (by decide +kernel)⟩

def strip241Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(1220478397542897/4250000000000000), (121/420)⟩, ⟨(-1/2), 0⟩, strip241From0.certified 9 (by decide +kernel)⟩

def strip241Box0 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-20807/12500), (-9553/12500)⟩, (16853/100000), (45541/50000), (45447/100000), (17829/25000), (16853/100000), (1343/12500), (64079342249304524864363052739509644941795544683673761/49708565088164896891695278444565207979323300000000000), ⟨(4523167247/10000000000), (927383203/2000000000)⟩, ⟨(-19296062304821/25000000000000), (-43209816710591/125000000000000)⟩⟩,
   [⟨⟨(241/840), (122421062304821/425000000000000)⟩, [strip241Cell0, strip241Cell1, strip241Cell2, strip241Cell3, strip241Cell4]⟩,
    ⟨⟨(122421062304821/425000000000000), (121/420)⟩, [strip241Cell1, strip241Cell2, strip241Cell3, strip241Cell4]⟩]⟩

theorem strip241Box0_checked : strip241Box0.check 17 = true := by decide +kernel

def strip241Box1 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(-3057/4000), (34939/100000)⟩, (10063/50000), (17851/20000), (2991/6250), (14549/20000), (10063/50000), (809/6250), (108466543150339601779884240368914586684824493039062260442625339/84327776543168454773087474565169327033359127905793575000000000), ⟨(4523167247/10000000000), (18630521/40000000)⟩, ⟨(-56953502697/160000000000), (650931773219/4000000000000)⟩⟩,
   [⟨⟨(241/840), (121/420)⟩, [strip241Cell5, strip241Cell6, strip241Cell7]⟩]⟩

theorem strip241Box1_checked : strip241Box1.check 17 = true := by decide +kernel

def strip241Box2 : CountCover :=
  ⟨⟨⟨(241/840), (121/420)⟩, ⟨(17469/50000), (133963/100000)⟩, (13227/100000), (581/625), (10411/25000), (67539/100000), (13227/100000), (4257/50000), (62653961061050764636940671614558206979016412629786181/48433245847531352395956115880919299100234300000000000), ⟨(4523167247/10000000000), (1153464781/2500000000)⟩, ⟨(79015208637843/500000000000000), (154521602457103/250000000000000)⟩⟩,
   [⟨⟨(241/840), (1220478397542897/4250000000000000)⟩, [strip241Cell8]⟩,
    ⟨⟨(1220478397542897/4250000000000000), (121/420)⟩, [strip241Cell8, strip241Cell9]⟩]⟩

theorem strip241Box2_checked : strip241Box2.check 17 = true := by decide +kernel

def strip241Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip241Box0, strip241Box0_checked⟩,
   ⟨strip241Box1, strip241Box1_checked⟩,
   ⟨strip241Box2, strip241Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
