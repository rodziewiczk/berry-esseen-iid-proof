module

public import Step15.Cover.Strip308

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step15.CountPlacement

open Sharp.Step15.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip308Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 0 (by decide +kernel)⟩

def strip308Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(11/30), (103/280)⟩, ⟨0, (1/2)⟩, strip308From0.certified 1 (by decide +kernel)⟩

def strip308Cell2 : CountRectangle :=
  ⟨2, 5, ⟨(11/30), (42986068519511/117187500000000)⟩, ⟨0, (1/8)⟩, strip308From0.certified 2 (by decide +kernel)⟩

def strip308Cell3 : CountRectangle :=
  ⟨3, 5, ⟨(11/30), (103/280)⟩, ⟨(1/8), (1/4)⟩, strip308From0.certified 3 (by decide +kernel)⟩

def strip308Cell4 : CountRectangle :=
  ⟨4, 5, ⟨(11/30), (103/280)⟩, ⟨(1/4), (1/2)⟩, strip308From0.certified 4 (by decide +kernel)⟩

def strip308Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 5 (by decide +kernel)⟩

def strip308Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 6 (by decide +kernel)⟩

def strip308Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(5500483927900253/15000000000000000), (103/280)⟩, ⟨0, (1/2)⟩, strip308From0.certified 7 (by decide +kernel)⟩

def strip308Box0 : CountCover :=
  ⟨⟨⟨(11/30), (103/280)⟩, ⟨(-72589/50000), (-76753/100000)⟩, (2451/25000), (23269/25000), (36691/100000), (54643/100000), (2451/25000), (8653/100000), (3106007283571/2800000000000), ⟨(2409472049/5000000000), (4889522117/10000000000)⟩, ⟨(-354925520950913/500000000000000), (-184934208176897/500000000000000)⟩⟩,
   [⟨⟨(11/30), (103/280)⟩, [strip308Cell0, strip308Cell1]⟩]⟩

theorem strip308Box0_checked : strip308Box0.check 15 = true := by decide +kernel

def strip308Box1 : CountCover :=
  ⟨⟨⟨(11/30), (103/280)⟩, ⟨(-38377/50000), (40427/100000)⟩, (2699/20000), (18099/20000), (19739/50000), (58421/100000), (2699/20000), (11867/100000), (3106007283571/2800000000000), ⟨(2409472049/5000000000), (76790943/156250000)⟩, ⟨(-2947006019511/7812500000000), (3104427452661/15625000000000)⟩⟩,
   [⟨⟨(11/30), (42986068519511/117187500000000)⟩, [strip308Cell2, strip308Cell3, strip308Cell4, strip308Cell5]⟩,
    ⟨⟨(42986068519511/117187500000000), (103/280)⟩, [strip308Cell3, strip308Cell4, strip308Cell5]⟩]⟩

theorem strip308Box1_checked : strip308Box1.check 15 = true := by decide +kernel

def strip308Box2 : CountCover :=
  ⟨⟨⟨(11/30), (103/280)⟩, ⟨(20213/50000), (102469/100000)⟩, (239/3125), (23631/25000), (34233/100000), (52309/100000), (239/3125), (6819/100000), (3106007283571/2800000000000), ⟨(2409472049/5000000000), (4874801863/10000000000)⟩, ⟨(48702658526437/250000000000000), (499516072099747/1000000000000000)⟩⟩,
   [⟨⟨(11/30), (5500483927900253/15000000000000000)⟩, [strip308Cell6]⟩,
    ⟨⟨(5500483927900253/15000000000000000), (103/280)⟩, [strip308Cell6, strip308Cell7]⟩]⟩

theorem strip308Box2_checked : strip308Box2.check 15 = true := by decide +kernel

def strip308Boxes : List {c : CountCover // c.check 15 = true} :=
  [⟨strip308Box0, strip308Box0_checked⟩,
   ⟨strip308Box1, strip308Box1_checked⟩,
   ⟨strip308Box2, strip308Box2_checked⟩]

end Sharp.Step15.CountPlacement
