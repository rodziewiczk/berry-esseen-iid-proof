module

public import Step16.Cover.Strip290

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip290Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 0 (by decide +kernel)⟩

def strip290Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(29/84), (97/280)⟩, ⟨0, (1/4)⟩, strip290From0.certified 1 (by decide +kernel)⟩

def strip290Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(29/84), (55253121792469/160000000000000)⟩, ⟨(1/8), (5/32)⟩, strip290From0.certified 2 (by decide +kernel)⟩

def strip290Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(29/84), (83/240)⟩, ⟨(-27/32), (-13/16)⟩, strip290From0.certified 3 (by decide +kernel)⟩

def strip290Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(83/240), (97/280)⟩, ⟨(-27/32), (-13/16)⟩, strip290From0.certified 4 (by decide +kernel)⟩

def strip290Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(29/84), (97/280)⟩, ⟨(-13/16), (-3/4)⟩, strip290From0.certified 5 (by decide +kernel)⟩

def strip290Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(29/84), (97/280)⟩, ⟨(-3/4), (-1/2)⟩, strip290From0.certified 6 (by decide +kernel)⟩

def strip290Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 7 (by decide +kernel)⟩

def strip290Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(29/84), (97/280)⟩, ⟨(-1/2), 0⟩, strip290From0.certified 8 (by decide +kernel)⟩

def strip290Cell9 : CountRectangle :=
  ⟨9, 6, ⟨(29/84), (97/280)⟩, ⟨0, (1/2)⟩, strip290From0.certified 9 (by decide +kernel)⟩

def strip290Box0 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(-74851/50000), (-9503/12500)⟩, (1471/12500), (18503/20000), (38037/100000), (58759/100000), (1471/12500), (9621/100000), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (2417492587/5000000000)⟩, ⟨(-180951737629537/250000000000000), (-45181618773889/125000000000000)⟩⟩,
   [⟨⟨(29/84), (97/280)⟩, [strip290Cell0, strip290Cell1]⟩]⟩

theorem strip290Box0_checked : strip290Box0.check 16 = true := by decide +kernel

def strip290Box1 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(-3041/4000), (36937/100000)⟩, (14791/100000), (90607/100000), (20059/50000), (15323/25000), (14791/100000), (12023/100000), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (1213621109/2500000000)⟩, ⟨(-3690621792469/10000000000000), (44827522903133/250000000000000)⟩⟩,
   [⟨⟨(29/84), (55253121792469/160000000000000)⟩, [strip290Cell2, strip290Cell3, strip290Cell5, strip290Cell6, strip290Cell7]⟩,
    ⟨⟨(55253121792469/160000000000000), (83/240)⟩, [strip290Cell3, strip290Cell5, strip290Cell6, strip290Cell7]⟩,
    ⟨⟨(83/240), (97/280)⟩, [strip290Cell4, strip290Cell5, strip290Cell6, strip290Cell7]⟩]⟩

theorem strip290Box1_checked : strip290Box1.check 16 = true := by decide +kernel

def strip290Box2 : CountCover :=
  ⟨⟨⟨(29/84), (97/280)⟩, ⟨(4617/12500), (54491/50000)⟩, (563/6250), (23547/25000), (17543/50000), (27947/50000), (563/6250), (1863/25000), (3219775807313/2800000000000), ⟨(4754458463/10000000000), (4817113413/10000000000)⟩, ⟨(21951334723671/125000000000000), (262489326987783/500000000000000)⟩⟩,
   [⟨⟨(29/84), (97/280)⟩, [strip290Cell8, strip290Cell9]⟩]⟩

theorem strip290Box2_checked : strip290Box2.check 16 = true := by decide +kernel

def strip290Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip290Box0, strip290Box0_checked⟩,
   ⟨strip290Box1, strip290Box1_checked⟩,
   ⟨strip290Box2, strip290Box2_checked⟩]

end Sharp.Step16.CountPlacement
