module

public import Step16.Cover.Strip308

public import Sharp.CountCover

@[expose] public section

namespace Sharp.Step16.CountPlacement

open Sharp.Step16.Cover

set_option maxHeartbeats 0

set_option maxRecDepth 65536

def strip308Cell0 : CountRectangle :=
  ⟨0, 5, ⟨(11/30), (103/280)⟩, ⟨0, (1/4)⟩, strip308From0.certified 0 (by decide +kernel)⟩

def strip308Cell1 : CountRectangle :=
  ⟨1, 5, ⟨(11/30), (103/280)⟩, ⟨(1/4), (1/2)⟩, strip308From0.certified 1 (by decide +kernel)⟩

def strip308Cell2 : CountRectangle :=
  ⟨2, 6, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 2 (by decide +kernel)⟩

def strip308Cell3 : CountRectangle :=
  ⟨3, 6, ⟨(11/30), (103/280)⟩, ⟨0, (1/4)⟩, strip308From0.certified 3 (by decide +kernel)⟩

def strip308Cell4 : CountRectangle :=
  ⟨4, 6, ⟨(11/30), (2940747820367511/8000000000000000)⟩, ⟨0, (1/16)⟩, strip308From0.certified 4 (by decide +kernel)⟩

def strip308Cell5 : CountRectangle :=
  ⟨5, 6, ⟨(11/30), (617/1680)⟩, ⟨(1/16), (1/8)⟩, strip308From0.certified 5 (by decide +kernel)⟩

def strip308Cell6 : CountRectangle :=
  ⟨6, 6, ⟨(617/1680), (103/280)⟩, ⟨(1/16), (1/8)⟩, strip308From0.certified 6 (by decide +kernel)⟩

def strip308Cell7 : CountRectangle :=
  ⟨7, 6, ⟨(11/30), (617/1680)⟩, ⟨(1/8), (3/16)⟩, strip308From0.certified 7 (by decide +kernel)⟩

def strip308Cell8 : CountRectangle :=
  ⟨8, 6, ⟨(617/1680), (103/280)⟩, ⟨(1/8), (3/16)⟩, strip308From0.certified 8 (by decide +kernel)⟩

def strip308Cell9 : CountRectangle :=
  ⟨9, 7, ⟨(11/30), (103/280)⟩, ⟨(-13/16), (-3/4)⟩, strip308From0.certified 9 (by decide +kernel)⟩

def strip308Cell10 : CountRectangle :=
  ⟨10, 7, ⟨(11/30), (103/280)⟩, ⟨(-3/4), (-1/2)⟩, strip308From0.certified 10 (by decide +kernel)⟩

def strip308Cell11 : CountRectangle :=
  ⟨11, 7, ⟨(11/30), (103/280)⟩, ⟨(-1/2), 0⟩, strip308From0.certified 11 (by decide +kernel)⟩

def strip308Box0 : CountCover :=
  ⟨⟨⟨(11/30), (103/280)⟩, ⟨(-19339/12500), (18781/50000)⟩, (6403/50000), (11449/12500), (38791/100000), (56967/100000), (6403/50000), (9/80), (3106007283571/2800000000000), ⟨(2409472049/5000000000), (4904508287/10000000000)⟩, ⟨(-94848285762293/125000000000000), (92111570138147/500000000000000)⟩⟩,
   [⟨⟨(11/30), (103/280)⟩, [strip308Cell0, strip308Cell1, strip308Cell2, strip308Cell3]⟩]⟩

theorem strip308Box0_checked : strip308Box0.check 16 = true := by decide +kernel

def strip308Box1 : CountCover :=
  ⟨⟨⟨(11/30), (103/280)⟩, ⟨(37561/100000), (150211/100000)⟩, (17501/100000), (44449/50000), (48641/100000), (69117/100000), (17501/100000), (15503/100000), (3106007283571/2800000000000), ⟨(2409472049/5000000000), (1233583171/2500000000)⟩, ⟨(90502179632489/500000000000000), (185297761699081/250000000000000)⟩⟩,
   [⟨⟨(11/30), (617/1680)⟩, [strip308Cell4, strip308Cell5, strip308Cell7, strip308Cell9, strip308Cell10, strip308Cell11]⟩,
    ⟨⟨(617/1680), (2940747820367511/8000000000000000)⟩, [strip308Cell4, strip308Cell6, strip308Cell8, strip308Cell9, strip308Cell10, strip308Cell11]⟩,
    ⟨⟨(2940747820367511/8000000000000000), (103/280)⟩, [strip308Cell6, strip308Cell8, strip308Cell9, strip308Cell10, strip308Cell11]⟩]⟩

theorem strip308Box1_checked : strip308Box1.check 16 = true := by decide +kernel

def strip308Boxes : List {c : CountCover // c.check 16 = true} :=
  [⟨strip308Box0, strip308Box0_checked⟩,
   ⟨strip308Box1, strip308Box1_checked⟩]

end Sharp.Step16.CountPlacement
