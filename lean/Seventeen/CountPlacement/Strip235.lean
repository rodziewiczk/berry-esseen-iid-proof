module

public import Seventeen.Cover.Strip235

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Seventeen.CountPlacement

open Sharp.Seventeen.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip235Cell0 : CountRectangle :=
  ⟨0, 4, ⟨(47/168), (47735648383183/170000000000000)⟩, ⟨(-1/2), 0⟩, strip235From0.certified 0 (by decide +kernel)⟩

def strip235Cell1 : CountRectangle :=
  ⟨1, 4, ⟨(47/168), (59/210)⟩, ⟨0, (1/8)⟩, strip235From0.certified 1 (by decide +kernel)⟩

def strip235Cell2 : CountRectangle :=
  ⟨2, 4, ⟨(47/168), (59/210)⟩, ⟨(1/8), (3/16)⟩, strip235From0.certified 2 (by decide +kernel)⟩

def strip235Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(47/168), (59/210)⟩, ⟨(-13/16), (-3/4)⟩, strip235From0.certified 3 (by decide +kernel)⟩

def strip235Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From0.certified 4 (by decide +kernel)⟩

def strip235Cell5 : CountRectangle :=
  ⟨5, 5, ⟨(47/168), (59/210)⟩, ⟨(-3/4), (-1/2)⟩, strip235From0.certified 5 (by decide +kernel)⟩

def strip235Cell6 : CountRectangle :=
  ⟨6, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), (-1/4)⟩, strip235From0.certified 6 (by decide +kernel)⟩

def strip235Cell7 : CountRectangle :=
  ⟨7, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/4), 0⟩, strip235From0.certified 7 (by decide +kernel)⟩

def strip235Cell8 : CountRectangle :=
  ⟨8, 5, ⟨(47/168), (59/210)⟩, ⟨(-1/2), 0⟩, strip235From0.certified 8 (by decide +kernel)⟩

def strip235Cell9 : CountRectangle :=
  ⟨9, 5, ⟨(47/168), (59/210)⟩, ⟨0, (1/2)⟩, strip235From0.certified 9 (by decide +kernel)⟩

def strip235Box0 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-16789/10000), (-38947/50000)⟩, (8737/50000), (90891/100000), (2343/5000), (14621/20000), (8737/50000), (431/4000), (109530016837631157018837985883923070905882456488794838381483/83713114182059126741966506524636695270959876381346875000000), ⟨(561102683/1250000000), (460756947/1000000000)⟩, ⟨(-7735648383183/10000000000000), (-21853266194801/62500000000000)⟩⟩,
   [⟨⟨(47/168), (47735648383183/170000000000000)⟩, [strip235Cell0, strip235Cell1, strip235Cell2, strip235Cell3, strip235Cell4]⟩,
    ⟨⟨(47735648383183/170000000000000), (59/210)⟩, [strip235Cell1, strip235Cell2, strip235Cell3, strip235Cell4]⟩]⟩

theorem strip235Box0_checked : strip235Box0.check 17 = true := by decide +kernel

def strip235Box1 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(-15579/20000), (33959/100000)⟩, (21231/100000), (22199/25000), (24841/50000), (74753/100000), (21231/100000), (13257/100000), (2329079134094188281139029320448579370595498133686651018600501/1785447989382921243371885304337410691827856322746037500000000), ⟨(561102683/1250000000), (2315744827/5000000000)⟩, ⟨(-36076988659833/100000000000000), (78640378580093/500000000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell5, strip235Cell6, strip235Cell7]⟩]⟩

theorem strip235Box1_checked : strip235Box1.check 17 = true := by decide +kernel

def strip235Box2 : CountCover :=
  ⟨⟨⟨(47/168), (59/210)⟩, ⟨(16979/50000), (70529/50000)⟩, (737/5000), (923/1000), (11/25), (70147/100000), (737/5000), (4573/50000), (3334501812263029886345662338190565371051225906859179/2540619080860849972801369410174959855989931250000000), ⟨(561102683/1250000000), (143440131/312500000)⟩, ⟨(9526962454657/62500000000000), (10116688999299/15625000000000)⟩⟩,
   [⟨⟨(47/168), (59/210)⟩, [strip235Cell8, strip235Cell9]⟩]⟩

theorem strip235Box2_checked : strip235Box2.check 17 = true := by decide +kernel

def strip235Boxes : List {c : CountCover // c.check 17 = true} :=
  [⟨strip235Box0, strip235Box0_checked⟩,
   ⟨strip235Box1, strip235Box1_checked⟩,
   ⟨strip235Box2, strip235Box2_checked⟩]

end Sharp.Seventeen.CountPlacement
